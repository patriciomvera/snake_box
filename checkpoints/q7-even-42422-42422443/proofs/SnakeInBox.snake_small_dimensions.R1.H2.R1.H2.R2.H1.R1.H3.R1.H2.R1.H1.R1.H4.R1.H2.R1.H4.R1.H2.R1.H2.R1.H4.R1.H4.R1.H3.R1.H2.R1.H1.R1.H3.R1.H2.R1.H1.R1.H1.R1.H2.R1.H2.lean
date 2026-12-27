import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s23981 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506553) (lf 155653) (lf 155653)) (node (lf 1026913085091496068) (lf 8855392010868080934952) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7583965257) (lf 127555697705016) (lf 7583965257) (lf 7583965257)) (lf 1958119)) (node (node (lf 85771571798154) (lf 1080971124227833896) (lf 85771571798154) (lf 85771571798154)) (node (lf 26941055082509) (lf 136351925076026) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104422856248573974) (lf 828739301008605196) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16712130791)) (node (node (lf 954848893111279762) (lf 1008922875703066708) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12416639145) (lf 884831) (lf 12416639145) (lf 12416639145)) (node (lf 123709890977949) (lf 765702103854563364) (lf 123709890977949) (lf 123709890977949)) (lf 1007727)) (node (node (lf 88521223348365) (lf 9298167898639304491024) (lf 88521223348365) (lf 88521223348365)) (node (lf 125357547602052) (lf 107762072190996) (lf 125357547602052) (lf 125357547602052)) (node (lf 6912794663) (lf 1098986069003108400) (lf 6912794663) (lf 6912794663)) (lf 3277107))) (node (node (node (lf 1409392645) (lf 878287698908119056) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 12482723884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033618231379) (lf 111063962566726) (lf 50033618231379) (lf 50033618231379)) (lf 132507192074449)) (node (node (lf 1433743) (lf 131952334995500) (lf 1433743) (lf 1433743)) (node (lf 96218744414351) (lf 138553095848026) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711852185) (lf 8560136003903971360780) (lf 16711852185) (lf 16711852185)) (lf 136905775554793)) (node (node (lf 12282159239) (lf 1117024662070427760) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393267) (lf 90167202013220) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843297) (lf 882795694166409252) (lf 1843297) (lf 1843297)) (lf 3187075)) (node (node (lf 221207) (lf 963853888912949272) (lf 221207) (lf 221207)) (node (lf 1477237857751474246) (lf 111061680865316) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 66528037642313) (lf 846774593728774194) (lf 66528037642313) (lf 66528037642313)) (lf 3162443))) (node (node (node (lf 9666409167489918418951) (lf 107212584615960) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 10920940896786848227364) (lf 116553870278700) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 8929206034056095482002) (lf 134154378182736) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16443662515)) (node (node (lf 1543675923) (lf 14228676692) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672361) (lf 1135024762163740744) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510733373595) (lf 945832894810177548) (lf 121510733373595) (lf 121510733373595)) (lf 16980599019)) (node (node (lf 828750302635278484) (lf 8855193839290336739344) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723570745373) (lf 1044943972181205062) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990885) (lf 8117450189224807006246) (lf 1990885) (lf 1990885)) (lf 3277077)) (node (node (lf 2214830097) (lf 10469572636) (lf 2214830097) (lf 2214830097)) (node (lf 6241738765) (lf 134151559610406) (lf 6241738765) (lf 6241738765)) (node (lf 1117020816129425576) (lf 8117513256112264724548) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3490139))) (node (node (node (lf 13624270987) (lf 963877533110681628) (lf 13624270987) (lf 13624270987)) (node (lf 837765199679471754) (lf 1135043453861691436) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14295916693) (lf 6125057699778824273932) (lf 14295916693) (lf 14295916693)) (lf 139104933028069)) (node (node (lf 15944596496403) (lf 963877534855512118) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107957927) (lf 9298239996915272777818) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605909) (lf 7748515297854340235284) (lf 68725718605909) (lf 68725718605909)) (lf 114852675792889672121417788)) (node (node (lf 1286173) (lf 116557896908816) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 103363488743436) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 990885383758381098) (lf 7047258149) (lf 7047258149)) (lf 3178789)) (node (node (lf 319523) (lf 1116985074618040360) (lf 319523) (lf 319523)) (node (lf 16040730827) (lf 13556596784) (lf 16040730827) (lf 16040730827)) (node (lf 8389533805) (lf 8117513262709334491216) (lf 8389533805) (lf 8389533805)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 8855446054063609479208) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583965201) (lf 115461338054716) (lf 7583965201) (lf 7583965201)) (lf 62129856946281)) (node (node (lf 1140973579) (lf 1335340) (lf 1140973579) (lf 1140973579)) (node (lf 59926672416781) (lf 16107044936) (lf 59926672416781) (lf 59926672416781)) (node (lf 16577650887) (lf 936825693676109836) (lf 16577650887) (lf 16577650887)) (lf 16577880247)) (node (node (lf 1677910035) (lf 981902379597906006) (lf 1677910035) (lf 1677910035)) (node (lf 136901614297257) (lf 990868890211549196) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103322218709) (lf 936838887815643172) (lf 139103322218709) (lf 139103322218709)) (lf 115457138689183988937637950)) (node (node (lf 103914386137229) (lf 783709901133545496) (lf 103914386137229) (lf 103914386137229)) (node (lf 47833655336967) (lf 120956211920916) (lf 47833655336967) (lf 47833655336967)) (node (lf 15638257831) (lf 111057922768944) (lf 15638257831) (lf 15638257831)) (lf 3522871))) (node (node (node (lf 4630683653) (lf 13087408144) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 14630469676) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438002440724053245970) (lf 127556637229126) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 132507124957392)) (node (node (lf 10035389081661512728588) (lf 878301994572759086) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 96218677297294) (lf 136355548954736) (lf 96218677297294) (lf 96218677297294)) (node (lf 1117015867253227672) (lf 8117450174931155845132) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 16712130745)) (node (node (lf 1253401) (lf 6198808649475800924176) (lf 1253401) (lf 1253401)) (node (lf 102816351084699) (lf 882808887433527356) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095471648) (lf 9002920925262728740900) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3293443)) (node (node (lf 516119) (lf 92369446043676) (lf 516119) (lf 516119)) (node (lf 6107521035) (lf 127554355527716) (lf 6107521035) (lf 6107521035)) (node (lf 108807751488355205487820840) (lf 1098979471933669432) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3342673))) (node (node (node (lf 13355901063) (lf 878304192119652376) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160357) (lf 131948912115756) (lf 128105521160357) (lf 128105521160357)) (node (lf 51132995624981) (lf 134154512400466) (lf 51132995624981) (lf 51132995624981)) (lf 16846315699)) (node (node (lf 5570453523) (lf 16107044899) (lf 5570453523) (lf 5570453523)) (node (lf 1466419) (lf 1080987063388209224) (lf 1466419) (lf 1466419)) (node (lf 138003407790235) (lf 1098955282677858316) (lf 138003407790235) (lf 138003407790235)) (lf 16846315707)) (node (node (lf 6107144219) (lf 819734300642869264) (lf 6107144219) (lf 6107144219)) (node (lf 16980091037) (lf 111057922941002) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 9003001991155533185062) (lf 1990887) (lf 1990887)) (lf 3408153)) (node (node (lf 6509830161) (lf 138548935098396) (lf 6509830161) (lf 6509830161)) (node (lf 5436383245) (lf 103365502009386) (lf 5436383245) (lf 5436383245)) (node (lf 7449976939) (lf 990899677409542212) (lf 7449976939) (lf 7449976939)) (lf 3440993))) (node (node (node (lf 1155085) (lf 1135014318951071772) (lf 1155085) (lf 1155085)) (node (lf 8633913991695749628042) (lf 123156980039726) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832803989) (lf 6936714439023520940044) (lf 14832803989) (lf 14832803989)) (lf 1135043461982863588)) (node (node (lf 10182981046451145187346) (lf 107214866546746) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 135802102669479) (lf 9932890132) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321749) (lf 9002893894868871446548) (lf 6510321749) (lf 6510321749)) (lf 139105067049149)) (node (node (lf 51129237020685) (lf 138548129792016) (lf 51129237020685) (lf 51129237020685)) (node (lf 1614019) (lf 114358605185036) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 990893079265738800) (lf 7852564549) (lf 7852564549)) (lf 3309861)) (node (node (lf 1368227) (lf 8855220874082240544808) (lf 1368227) (lf 1368227)) (node (lf 16040730767) (lf 15570108464) (lf 16040730767) (lf 16040730767)) (node (lf 110016824881924623630630956) (lf 8560280157574954451026) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 819750793317302316) (lf 100617059377319) (lf 100617059377319)) (node (lf 62128917192721) (lf 108864805060676) (lf 62128917192721) (lf 62128917192721)) (lf 70926084186161)) (node (node (lf 9731956875) (lf 107214866432044) (lf 9731956875) (lf 9731956875)) (node (lf 59927477723149) (lf 131955623329876) (lf 59927477723149) (lf 59927477723149)) (node (lf 1108003719927611542) (lf 76973062094860) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9150697582724241866934)) (node (node (lf 5838659591) (lf 1135024766928781398) (lf 5838659591) (lf 5838659591)) (node (lf 16711622809) (lf 891794096455729172) (lf 16711622809) (lf 16711622809)) (node (lf 1135030266232520916) (lf 801730900873592868) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 16779231470)) (node (node (lf 8117288054694580748428) (lf 1134990677302935576) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15503909063) (lf 91270471270436) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 1044950569250865200) (lf 16577781927) (lf 16577781927)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 963877532305375248) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061861) (lf 16912449580) (lf 31339370061861) (lf 31339370061861)) (node (lf 133605092925651) (lf 120959835799626) (lf 133605092925651) (lf 133605092925651)) (lf 7852679251)) (node (node (lf 10035389090458612408332) (lf 981891932828155950) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 1071952929991475342) (lf 963886874261880904) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1794139) (lf 7674755338759085572108) (lf 1794139) (lf 1794139)) (lf 1121531563521933496)) (node (node (lf 10330428900450345598996) (lf 7822122127965194256400) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1126003273486450858) (lf 891820484734795844) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15101206689) (lf 8117513238520078680100) (lf 15101206689) (lf 15101206689)) (lf 3457287)) (node (node (lf 1319063) (lf 819740897712635932) (lf 1319063) (lf 1319063)) (node (lf 1053962173196812426) (lf 11140464678) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132506789404841) (lf 9002902928456405270596) (lf 132506789404841) (lf 132506789404841)) (lf 3342675))) (node (node (node (lf 2885787659) (lf 878294296783290396) (lf 2885787659) (lf 2885787659)) (node (lf 127555698237606) (lf 1080980466318344236) (lf 127555698237606) (lf 127555698237606)) (node (lf 64327672045637) (lf 15570141288) (lf 64327672045637) (lf 64327672045637)) (lf 68727597867123)) (node (node (lf 14161191059) (lf 16643981347) (lf 14161191059) (lf 14161191059)) (node (lf 1089973376620322978) (lf 8855446078252865290324) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1126020867820175514) (lf 846758097833033748) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 9298289549712696230074)) (node (node (lf 12550643867) (lf 1008885487811002384) (lf 12550643867) (lf 12550643867)) (node (lf 516143) (lf 120953527591004) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 1044928579018031146) (lf 1925315) (lf 1925315)) (lf 3522841)) (node (node (lf 15100813469) (lf 1116978477548503068) (lf 15100813469) (lf 15100813469)) (node (lf 7315628101) (lf 120957688315946) (lf 7315628101) (lf 7315628101)) (node (lf 7181262891) (lf 8560280150977884684358) (lf 7181262891) (lf 7181262891)) (lf 3539297))) (node (node (node (lf 1946296333) (lf 11275624488) (lf 1946296333) (lf 1946296333)) (node (lf 59926672416811) (lf 116560447045686) (lf 59926672416811) (lf 59926672416811)) (node (lf 134705007206597) (lf 738667311950757900) (lf 134705007206597) (lf 134705007206597)) (lf 1135043461982748884)) (node (node (lf 86321931657363) (lf 1135014320964337722) (lf 86321931657363) (lf 86321931657363)) (node (lf 1107986675685277846) (lf 13154115652) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6510321693) (lf 9002956945263654748180) (lf 6510321693) (lf 6510321693)) (lf 1139548161054572732)) (node (node (lf 85837127663781805736280084) (lf 1008885487811231760) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 9396125708) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1044938474622779440) (lf 15638241477) (lf 15638241477)) (lf 3424553)) (node (node (lf 10773096719422698307588) (lf 116559507521576) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 16040648847) (lf 111062620389426) (lf 16040648847) (lf 16040648847)) (node (lf 7584210991) (lf 1098999263142969436) (lf 7584210991) (lf 7584210991)) (lf 3178869)))) (node (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 6715398561535624495238) (lf 1080959575597105196) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16174948497) (lf 120959433146436) (lf 16174948497) (lf 16174948497)) (lf 111225344864161882050265136)) (node (node (lf 11745222795) (lf 117660831105068) (lf 11745222795) (lf 11745222795)) (node (lf 26941189349415) (lf 136353804124246) (lf 26941189349415) (lf 26941189349415)) (node (lf 16711950551) (lf 9002839847275296391180) (lf 16711950551) (lf 16711950551)) (lf 13872528070710259515448)) (node (node (lf 12282175639) (lf 1080987066810892384) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124558541550665754) (lf 891802892548751396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232471708) (lf 7674692301558441803812) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8658034801)) (node (node (lf 270363) (lf 116558433779736) (lf 270363) (lf 270363)) (node (lf 57729259987013) (lf 101166076067876) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500754985) (lf 120953527566384) (lf 66527500754985) (lf 66527500754985)) (lf 3162439))) (node (node (node (lf 1105927) (lf 1080971122617221136) (lf 1105927) (lf 1105927)) (node (lf 10920724719606218145828) (lf 1135007169977434156) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8929206034056162730178) (lf 115462680232016) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 7718199347)) (node (node (lf 936836693155233932) (lf 12483584058) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 26941189333009) (lf 1135023662652096584) (lf 26941189333009) (lf 26941189333009)) (node (lf 121510733439179) (lf 9002920912068589207564) (lf 121510733439179) (lf 121510733439179)) (lf 8389615707)) (node (node (lf 12416393367) (lf 756683905188560912) (lf 12416393367) (lf 12416393367)) (node (lf 1548349) (lf 1044942872669577284) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 1044925280752042020) (lf 942187) (lf 942187)) (lf 3457297)) (node (node (lf 1237135) (lf 1080949679992438812) (lf 1237135) (lf 1237135)) (node (lf 6241738821) (lf 111061815083046) (lf 6241738821) (lf 6241738821)) (node (lf 136904835899561) (lf 9002920942854914785348) (lf 136904835899561) (lf 136904835899561)) (lf 3424599))) (node (node (node (lf 10403029131) (lf 878301993364799516) (lf 10403029131) (lf 10403029131)) (node (lf 90068884478223274941366282) (lf 1117015860944044076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544308438262509879364) (lf 666609713886167052) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 13724936101522781798484)) (node (node (lf 14161240211) (lf 16912769148) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 9150566962934502342742) (lf 1499191) (lf 1499191)) (node (lf 6510321755) (lf 990873288056373268) (lf 6510321755) (lf 6510321755)) (lf 68727329366077)) (node (node (lf 12550627467) (lf 95667175669776) (lf 12550627467) (lf 12550627467)) (node (lf 12617973920) (lf 91268860657676) (lf 12617973920) (lf 12617973920)) (node (lf 8929278100447367282850) (lf 9002839863767970807850) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490077)) (node (node (lf 1319057) (lf 11274649640) (lf 1319057) (lf 1319057)) (node (lf 12249052440094292082700) (lf 12348489776) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16846250155) (lf 9002956974950468698186) (lf 16846250155) (lf 16846250155)) (lf 3342691))) (node (node (node (lf 86321394720901) (lf 963877533915988008) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538124898317) (lf 138550679928886) (lf 33538124898317) (lf 33538124898317)) (node (lf 1761367) (lf 6789167508031340363788) (lf 1761367) (lf 1761367)) (lf 8121147447)) (node (node (lf 117108257235077) (lf 123158389325896) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772715033) (lf 14093639762) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718556701) (lf 6272640672762163413028) (lf 68725718556701) (lf 68725718556701)) (lf 1056887)) (node (node (lf 86322065875085) (lf 8265123208911926280208) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681115941660810297348) (lf 9932505108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 945863679390810160) (lf 15369543845) (lf 15369543845)) (lf 3391789)) (node (node (lf 10773348923200854310916) (lf 138549740404776) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130855843971214) (lf 107764488110136) (lf 130855843971214) (lf 130855843971214)) (lf 1974511) (lf 3252619))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 9150539916047970631720) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436416017) (lf 12348915768) (lf 5436416017) (lf 5436416017)) (lf 16040911023)) (node (node (lf 85771370446980) (lf 1135014319756378152) (lf 85771370446980) (lf 85771370446980)) (node (lf 59926672416805) (lf 14227767368) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430134471) (lf 846753699786522636) (lf 14430134471) (lf 14430134471)) (lf 16712130775)) (node (node (lf 954848892909928580) (lf 1008922877850550356) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416639129) (lf 16375513151) (lf 12416639129) (lf 12416639129)) (node (lf 139103053766869) (lf 828752495148138532) (lf 139103053766869) (lf 139103053766869)) (lf 1007711)) (node (node (lf 103914654638221) (lf 702645109585575960) (lf 103914654638221) (lf 103914654638221)) (node (lf 1026937276495052932) (lf 108861583835156) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040927463) (lf 936859778536783920) (lf 16040927463) (lf 16040927463)) (lf 3326259))) (node (node (node (lf 2483134469) (lf 878294295977984016) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 589868) (lf 1384489) (lf 1384489)) (node (lf 63227757764691) (lf 114362497499206) (lf 63227757764691) (lf 63227757764691)) (lf 132507124957392)) (node (node (lf 1187857) (lf 131954482479148) (lf 1187857) (lf 1187857)) (node (lf 131403384971431) (lf 131956428636256) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711950489) (lf 846753703007846412) (lf 16711950489) (lf 16711950489)) (lf 16712130805)) (node (node (lf 14429642887) (lf 684626311150501904) (lf 14429642887) (lf 14429642887)) (node (lf 103916399583387) (lf 882798991828877354) (lf 103916399583387) (lf 103916399583387)) (node (lf 12987084341976450695248) (lf 9002893903664964468772) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3219847)) (node (node (lf 221199) (lf 1008889885857742872) (lf 221199) (lf 221199)) (node (lf 1477237857751474244) (lf 114360215797796) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 66528037642281) (lf 9003001997752602951730) (lf 66528037642281) (lf 66528037642281)) (lf 3391821))) (node (node (node (lf 11208351879) (lf 878297595049787416) (lf 11208351879) (lf 11208351879)) (node (lf 101716168335525) (lf 117653516124204) (lf 101716168335525) (lf 101716168335525)) (node (lf 1744981) (lf 120960372670546) (lf 1744981) (lf 1744981)) (lf 16577880275)) (node (node (lf 3422724115) (lf 14362894422) (lf 3422724115) (lf 3422724115)) (node (lf 62125695672337) (lf 1008926169741606984) (lf 62125695672337) (lf 62125695672337)) (node (lf 138003407855819) (lf 8560280119092047478796) (lf 138003407855819) (lf 138003407855819)) (lf 16980599003)) (node (node (lf 1269787) (lf 9297915697060171284496) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 108858899685446) (lf 12685107357) (lf 12685107357)) (node (lf 1876163) (lf 882796793678037030) (lf 1876163) (lf 1876163)) (lf 3293461)) (node (node (lf 6509830173) (lf 123155772080156) (lf 6509830173) (lf 6509830173)) (node (lf 7315480589) (lf 11408900138) (lf 7315480589) (lf 7315480589)) (node (lf 1117024664621465768) (lf 945863681135755332) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3318163))) (node (node (node (lf 11476885643) (lf 981891931620196380) (lf 11476885643) (lf 11476885643)) (node (lf 1053944579064422562) (lf 100067235512366) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121510330785989) (lf 6272631652368769122316) (lf 121510330785989) (lf 121510330785989)) (lf 136905641205973)) (node (node (lf 15944596496389) (lf 1008913531129298998) (lf 15944596496389) (lf 15944596496389)) (node (lf 101717107957911) (lf 9298240000213807661152) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369947) (lf 8117450179329202356244) (lf 8389369947) (lf 8389369947)) (lf 114852675792886373586534460)) (node (node (lf 15944730714125) (lf 123154966773776) (lf 15944730714125) (lf 15944730714125)) (node (lf 581699) (lf 107761535320076) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 9003001993354556440618) (lf 7852630117) (lf 7852630117)) (lf 3195173)) (node (node (lf 352291) (lf 1134999473395957800) (lf 352291) (lf 352291)) (node (lf 14027415695) (lf 13959299120) (lf 14027415695) (lf 14027415695)) (node (lf 68727060930605) (lf 945870278205522000) (lf 68727060930605) (lf 68727060930605)) (lf 3375473)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 9298167911833444024360) (lf 56628540203047) (lf 56628540203047)) (node (lf 62128917192777) (lf 120958896275516) (lf 62128917192777) (lf 62128917192777)) (lf 70926084186217)) (node (node (lf 1140973575) (lf 548908) (lf 1140973575) (lf 1140973575)) (node (lf 33538124849165) (lf 16643981384) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430036119) (lf 945832893065068556) (lf 14430036119) (lf 14430036119)) (lf 16577781975)) (node (node (lf 1677910023) (lf 1008923977362178134) (lf 1677910023) (lf 1677910023)) (node (lf 136901614297241) (lf 1044912086343999500) (lf 136901614297241) (lf 136901614297241)) (node (lf 123709890928797) (lf 990882084149395492) (lf 123709890928797) (lf 123709890928797)) (lf 2056439)) (node (node (lf 121506572181645) (lf 10200907800) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687883271) (lf 127553281785876) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911047) (lf 990906273405468720) (lf 16040911047) (lf 16040911047)) (lf 3359035))) (node (node (node (lf 4630814725) (lf 878301992559493136) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061863) (lf 15033172012) (lf 31339370061863) (lf 31339370061863)) (node (lf 102158438020455122562727954) (lf 13288439878) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16175136976)) (node (node (lf 10035389090457605750796) (lf 878304193596047406) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 130853629149350) (lf 138554572243056) (lf 130853629149350) (lf 130853629149350)) (node (lf 136353804877976) (lf 8560172032700990390284) (lf 136353804877976) (lf 136353804877976)) (lf 16712114409)) (node (node (lf 31337759301653) (lf 702640709660016656) (lf 31337759301653) (lf 31337759301653)) (node (lf 138001260109995) (lf 891816086688284732) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450596896) (lf 7748569349845961801764) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3482023)) (node (node (lf 778263) (lf 756690504137375772) (lf 778263) (lf 778263)) (node (lf 12175328519691862294538) (lf 11006738468) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 108807456308923179341512744) (lf 936852083834486844) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162451))) (node (node (node (lf 13356032135) (lf 107212584845336) (lf 13356032135) (lf 13356032135)) (node (lf 101166412513444) (lf 136347495497772) (lf 101166412513444) (lf 101166412513444)) (node (lf 64327135158341) (lf 127558113624156) (lf 64327135158341) (lf 64327135158341)) (lf 16309182643)) (node (node (lf 10134659219) (lf 16107462768) (lf 10134659219) (lf 10134659219)) (node (lf 11289920813158002606098) (lf 1117015860944044104) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1126020867820241098) (lf 7231862348601457147924) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 16846250203)) (node (node (lf 6107389979) (lf 837748699420786704) (lf 6107389979) (lf 6107389979)) (node (lf 138551150198940) (lf 1044950569250971730) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892547) (lf 846770192460939306) (lf 1892547) (lf 1892547)) (lf 3424537)) (node (node (lf 10805813401) (lf 954848888547246108) (lf 10805813401) (lf 10805813401)) (node (lf 7315628113) (lf 107763548586026) (lf 7315628113) (lf 7315628113)) (node (lf 8255283307) (lf 9003002007648207601732) (lf 8255283307) (lf 8255283307)) (lf 3473761))) (node (node (node (lf 1946263563) (lf 92369915838504) (lf 1946263563) (lf 1946263563)) (node (lf 26941055131685) (lf 131953073193006) (lf 26941055131685) (lf 26941055131685)) (node (lf 16443416773) (lf 7231862344203410636812) (lf 16443416773) (lf 16443416773)) (lf 1135043461982863572)) (node (node (lf 10182981044251920580612) (lf 963877535123947578) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135801968418983) (lf 11006631972) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057749) (lf 8117504222524730900500) (lf 68725987057749) (lf 68725987057749)) (lf 139104664395965)) (node (node (lf 51131384569877) (lf 954842291477479440) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630403) (lf 115458116829196) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 882808885621522480) (lf 7852564517) (lf 7852564517)) (lf 3326245)) (node (node (lf 1400995) (lf 100066832859176) (lf 1400995) (lf 1400995)) (node (lf 16040681671) (lf 884784) (lf 16040681671) (lf 16040681671)) (node (lf 1957999) (lf 990907373990936658) (lf 1957999) (lf 1957999)) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 1597575) (lf 1597575)) (node (lf 96218610196615) (lf 837765192095219756) (lf 96218610196615) (lf 96218610196615)) (node (lf 12396716473473078722576) (lf 111063828348996) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 62129722499121)) (node (node (lf 9731956871) (lf 10939334700) (lf 9731956871) (lf 9731956871)) (node (lf 90673421238059478307651596) (lf 136353669906516) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15101255893) (lf 1098955282677366796) (lf 15101255893) (lf 15101255893)) (lf 2039929)) (node (node (lf 5838921751) (lf 1008926176385433690) (lf 5838921751) (lf 5838921751)) (node (lf 1116994424628641944) (lf 990873288258060308) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1008927827197329564) (lf 828752498637864996) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 8658067577)) (node (node (lf 8117414157133615939732) (lf 95667712540696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14430036103) (lf 93469494558756) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 115455969345584) (lf 15503777959) (lf 15503777959)) (lf 3178821))) (node (node (node (lf 11074183301) (lf 981891930814890000) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128485) (lf 100060390408236) (lf 57727649128485) (lf 57727649128485)) (node (lf 118211795902611) (lf 127556905664586) (lf 118211795902611) (lf 118211795902611)) (lf 7852679219)) (node (node (lf 114908697059469) (lf 1008913530592428078) (lf 114908697059469) (lf 114908697059469)) (node (lf 26941189365801) (lf 1008922871206674504) (lf 26941189365801) (lf 26941189365801)) (node (lf 51133398278219) (lf 7748542315054057996300) (lf 51133398278219) (lf 51133398278219)) (lf 2056315)) (node (node (lf 1261038684137005078) (lf 7895909104260166680592) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1126003273486450842) (lf 909834883244310596) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123709823778976) (lf 8560280132286187012132) (lf 123709823778976) (lf 123709823778976)) (lf 3375377)) (node (node (lf 1319055) (lf 85766739165212) (lf 1319055) (lf 1319055)) (node (lf 5436432453) (lf 101166210285606) (lf 5436432453) (lf 5436432453)) (node (lf 136904835915945) (lf 7674755369545411149892) (lf 136904835915945) (lf 136904835915945)) (lf 3490133))) (node (node (node (lf 5033271307) (lf 878297595318222876) (lf 5033271307) (lf 5033271307)) (node (lf 127555698237604) (lf 1135023662652096556) (lf 127555698237604) (lf 127555698237604)) (node (lf 51132995510293) (lf 134155988795496) (lf 51132995510293) (lf 51132995510293)) (lf 68727597867109)) (node (node (lf 12013723795) (lf 16644333688) (lf 12013723795) (lf 12013723795)) (node (lf 1089971177395601554) (lf 9150666041026793046100) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1126020317460381850) (lf 882786895388868628) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2072701)) (node (node (lf 14698127515) (lf 1080943082922672144) (lf 14698127515) (lf 14698127515)) (node (lf 12685090977) (lf 127550597431391) (lf 12685090977) (lf 12685090977)) (node (lf 1990851) (lf 93465736511530) (lf 1990851) (lf 1990851)) (lf 3375389)) (node (node (lf 10805780625) (lf 9298140883638609985564) (lf 10805780625) (lf 10805780625)) (node (lf 6241689613) (lf 127554758180906) (lf 6241689613) (lf 6241689613)) (node (lf 16040943819) (lf 9003002008747719229510) (lf 16040943819) (lf 16040943819)) (lf 3162467))) (node (node (node (lf 3020038157) (lf 13087604776) (lf 3020038157) (lf 3020038157)) (node (lf 33538124898341) (lf 119858981978166) (lf 33538124898341) (lf 33538124898341)) (node (lf 121510330671253) (lf 6272640659568023879692) (lf 121510330671253) (lf 121510330671253)) (lf 2023543)) (node (node (lf 117108525670547) (lf 117660831105096) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107986675685179542) (lf 13288333382) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725987057693) (lf 8560280123490093989908) (lf 68725987057693) (lf 68725987057693)) (lf 139104999932092)) (node (node (lf 85837127663781805736280076) (lf 1080943082922901520) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5704851525) (lf 134149814779916) (lf 5704851525) (lf 5704851525)) (node (lf 15638241445) (lf 103361341259824) (lf 15638241445) (lf 15638241445)) (lf 3457321)) (node (node (lf 10773348923201055662114) (lf 123156577386536) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 130855844004038) (lf 115460666966066) (lf 130855844004038) (lf 130855844004038)) (lf 7449927727) (lf 3277173)))) (node (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 8486322024707362447522) (lf 1116988373152940076) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 132506252353681) (lf 127556503011396) (lf 132506252353681) (lf 132506252353681)) (lf 111225898279995991998988336)) (node (node (lf 1171595) (lf 119859854393388) (lf 1171595) (lf 1171595)) (node (lf 25841409253391) (lf 123159932829786) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101255833) (lf 7231970430594467725324) (lf 15101255833) (lf 15101255833)) (lf 13872496543863466164280)) (node (node (lf 14429659287) (lf 1080987068958376032) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550600218) (lf 909817291058266148) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794719) (lf 846766897147379748) (lf 794719) (lf 794719)) (lf 8658034785)) (node (node (lf 270359) (lf 131951596797976) (lf 270359) (lf 270359)) (node (lf 57729796874311) (lf 103365099356196) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642341) (lf 1098999263142838320) (lf 66528037642341) (lf 66528037642341)) (lf 3211591))) (node (node (node (lf 4764852231) (lf 878287699444989976) (lf 4764852231) (lf 4764852231)) (node (lf 10920940892388331929636) (lf 102259413696556) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8043744303020015894674) (lf 120960238452816) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16577896691)) (node (node (lf 936836693155233932) (lf 13087752250) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 62125695688745) (lf 981902372551442504) (lf 62125695688745) (lf 62125695688745)) (node (lf 138003542139091) (lf 8117504218126684389388) (lf 138003542139091) (lf 138003542139091)) (lf 8389615675)) (node (node (lf 10805780629) (lf 6420223621556246741008) (lf 10805780629) (lf 10805780629)) (node (lf 33539064438813) (lf 107759388057668) (lf 33539064438813) (lf 33539064438813)) (node (lf 106994141370981130044981282) (lf 1098968476817391652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490065)) (node (node (lf 87971266216078) (lf 1116978477548273692) (lf 87971266216078) (lf 87971266216078)) (node (lf 7315480645) (lf 120957419880486) (lf 7315480645) (lf 7315480645)) (node (lf 136905372803241) (lf 8117504248913009967172) (lf 136905372803241) (lf 136905372803241)) (lf 3539287))) (node (node (node (lf 11476770955) (lf 878304192388087836) (lf 11476770955) (lf 11476770955)) (node (lf 90068884532266470469812234) (lf 1135030259721961516) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14832804051) (lf 7231790286609372577804) (lf 14832804051) (lf 14832804051)) (lf 139104933028083)) (node (node (lf 14161436819) (lf 16913031292) (lf 14161436819) (lf 14161436819)) (node (lf 31339772796967) (lf 9150666042126304673878) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 1044916484390125588) (lf 68725987057755) (lf 68725987057755)) (lf 68727329235005)) (node (node (lf 14698111115) (lf 8855220860888101011472) (lf 14698111115) (lf 14698111115)) (node (lf 1540256) (lf 93467883945996) (lf 1540256) (lf 1540256)) (node (lf 1876069) (lf 8560136020396645777450) (lf 1876069) (lf 1876069)) (lf 3522845)) (node (node (lf 15100813457) (lf 92363808931880) (lf 15100813457) (lf 15100813457)) (node (lf 12249124504285802479628) (lf 12616958000) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 15772246187) (lf 990902975944425546) (lf 15772246187) (lf 15772246187)) (lf 3178857))) (node (node (node (lf 702640716170477700) (lf 981891932425502760) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 59927477723179) (lf 12482838586) (lf 59927477723179) (lf 59927477723179)) (node (lf 65426781003847) (lf 6936741460621285212172) (lf 65426781003847) (lf 65426781003847)) (lf 7986798679)) (node (node (lf 117108525670533) (lf 131954482479176) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524279136297) (lf 14764703807) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369885) (lf 6936723459416915230756) (lf 8389369885) (lf 8389369885)) (lf 1056879)) (node (node (lf 121506572230805) (lf 8855419019271705673744) (lf 121506572230805) (lf 121506572230805)) (node (lf 125908377182341) (lf 97866467393556) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099005867796758692) (lf 990899676335603760) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3359023)) (node (node (lf 125905424130181) (lf 954855485617012776) (lf 125905424130181) (lf 125905424130181)) (node (lf 130855441318030) (lf 108863999754296) (lf 130855441318030) (lf 130855441318030)) (lf 16175194287) (lf 3375481))))) (node (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 125355399856260) (lf 8265123222106065813544) (lf 125355399856260) (lf 125355399856260)) (node (lf 7584096337) (lf 134152767569976) (lf 7584096337) (lf 7584096337)) (lf 1958063)) (node (node (lf 85771571798148) (lf 107214061027372) (lf 85771571798148) (lf 85771571798148)) (node (lf 33538393350157) (lf 14630469704) (lf 33538393350157) (lf 33538393350157)) (node (lf 16577650899) (lf 882782497342357516) (lf 16577650899) (lf 16577650899)) (lf 16712130743)) (node (node (lf 954848893111279748) (lf 1080980471888609364) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 16711622839) (lf 16375513183) (lf 16711622839) (lf 16711622839)) (node (lf 121510733455517) (lf 846766893926055972) (lf 121510733455517) (lf 121510733455517)) (lf 974959)) (node (node (lf 121506840682637) (lf 756688303235072024) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026937276495052932) (lf 111060607123476) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577798375) (lf 945866977925742640) (lf 16577798375) (lf 16577798375)) (lf 3359031))) (node (node (node (lf 4630618117) (lf 107212047745040) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 14227767340) (lf 26940786663461) (lf 26940786663461)) (node (lf 102158438020456222141603906) (lf 115462009143366) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16175186152)) (node (node (lf 26939175854093) (lf 11678277678) (lf 26939175854093) (lf 26939175854093)) (node (lf 131403384971407) (lf 136354475212896) (lf 131403384971407) (lf 131403384971407)) (node (lf 136354475983060) (lf 7453367388276404027404) (lf 136354475983060) (lf 136354475983060)) (lf 16712130793)) (node (node (lf 14429905047) (lf 83572547584016) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393259) (lf 127550328922160) (lf 138001394393259) (lf 138001394393259)) (node (lf 12986944728738600452128) (lf 7748542328248197529636) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3260675)) (node (node (lf 778267) (lf 1080947480969412632) (lf 778267) (lf 778267)) (node (lf 1663051) (lf 115459727441956) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 8560280143281303289912) (lf 62129453998121) (lf 62129453998121)) (lf 3490125))) (node (node (node (lf 13355835527) (lf 13087473688) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402149) (lf 119852807815212) (lf 128104447402149) (lf 128104447402149)) (node (lf 51132995625029) (lf 127557442535506) (lf 51132995625029) (lf 51132995625029)) (lf 16577880243)) (node (node (lf 5570207763) (lf 14631329882) (lf 5570207763) (lf 5570207763)) (node (lf 62125695639569) (lf 1080983764853276744) (lf 62125695639569) (lf 62125695639569)) (node (lf 120410684874907) (lf 990868891083964428) (lf 120410684874907) (lf 120410684874907)) (lf 16980598971)) (node (node (lf 1946378251) (lf 783705503087034384) (lf 1946378251) (lf 1946378251)) (node (lf 16980091067) (lf 990902975072010314) (lf 16980091067) (lf 16980091067)) (node (lf 1876131) (lf 9002893904764476096550) (lf 1876131) (lf 1876131)) (lf 3326229)) (node (node (lf 2214797329) (lf 131951865233436) (lf 2214797329) (lf 2214797329)) (node (lf 6241787973) (lf 97867943788586) (lf 6241787973) (lf 6241787973)) (node (lf 1117024664621449384) (lf 9002956971651933814852) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3375457))) (node (node (node (lf 13624369291) (lf 1008913529384468508) (lf 13624369291) (lf 13624369291)) (node (lf 1053937981793255562) (lf 11677532206) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14832804037) (lf 738667307924226060) (lf 14832804037) (lf 14832804037)) (lf 139104664461525)) (node (node (lf 46731190542357) (lf 1080971125167358006) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669491) (lf 9396019212) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241869853) (lf 8560172037099036901396) (lf 6241869853) (lf 6241869853)) (lf 139105067245789)) (node (node (lf 18143888187405) (lf 131951059927056) (lf 18143888187405) (lf 18143888187405)) (node (lf 614467) (lf 108861046964236) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 882806686598234160) (lf 7315693637) (lf 7315693637)) (lf 3227941)) (node (node (lf 417827) (lf 95668786282536) (lf 417827) (lf 417827)) (node (lf 16040730823) (lf 14093533232) (lf 16040730823) (lf 16040730823)) (node (lf 7584194605) (lf 990906274479308880) (lf 7584194605) (lf 7584194605)) (lf 3408241)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 56628003266567) (lf 9298239969427482083368) (lf 56628003266567) (lf 56628003266567)) (node (lf 53331750363153) (lf 127555966140476) (lf 53331750363153) (lf 53331750363153)) (lf 62129722695761)) (node (node (lf 3154255887) (lf 1597484) (lf 3154255887) (lf 3154255887)) (node (lf 59927477723173) (lf 16912449608) (lf 59927477723173) (lf 59927477723173)) (node (lf 16577650839) (lf 990868890009862156) (lf 16577650839) (lf 16577650839)) (lf 16577781943)) (node (node (lf 3691192343) (lf 1080981571400237142) (lf 3691192343) (lf 3691192343)) (node (lf 12416524441) (lf 76973062479884) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218653) (lf 1044925280483147812) (lf 139103322218653) (lf 139103322218653)) (lf 2056431)) (node (node (lf 121508719730837) (lf 83567715909656) (lf 121508719730837) (lf 121508719730837)) (node (lf 12027736550504451858498) (lf 9932996628) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911015) (lf 114356457701424) (lf 16040911015) (lf 16040911015)) (lf 3391803))) (node (node (node (lf 10000375941) (lf 878304191582781456) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128487) (lf 16107044908) (lf 57727649128487) (lf 57727649128487)) (node (lf 102158438020456222074355730) (lf 134153707094086) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 1990771)) (node (node (lf 82209907429036952849072140) (lf 107214061240366) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 130853629149326) (lf 138555109113976) (lf 130853629149326) (lf 130853629149326)) (node (lf 136354475983000) (lf 882782500026875916) (lf 136354475983000) (lf 136354475983000)) (lf 16712114361)) (node (node (lf 10330428900450345598996) (lf 85771570872336) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001260044443) (lf 909830485197799484) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101305041) (lf 8117504231320823922724) (lf 15101305041) (lf 15101305041)) (lf 3383707)) (node (node (lf 86441664369572614215221262) (lf 783712100156801052) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15772377291) (lf 134151425392676) (lf 15772377291) (lf 15772377291)) (node (lf 108807751456828358694338600) (lf 8117459212916736180292) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3195219))) (node (node (node (lf 891803995751956615) (lf 1080971123154092056) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 127554691580068) (lf 138546787188780) (lf 127554691580068) (lf 127554691580068)) (node (lf 46734814781461) (lf 14764834908) (lf 46734814781461) (lf 46734814781461)) (lf 9224480056519836713138)) (node (node (lf 10403094675) (lf 16107044931) (lf 10403094675) (lf 10403094675)) (node (lf 11289920815357025861650) (lf 1135039055815114824) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 990912328639266970) (lf 7674584206371291693076) (lf 990912328639266970) (lf 990912328639266970)) (lf 16846250171)) (node (node (lf 10537361555) (lf 79169669398544) (lf 10537361555) (lf 10537361555)) (node (lf 516155) (lf 115455969452114) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 882798990016774186) (lf 1892515) (lf 1892515)) (lf 3473689)) (node (node (lf 10805813393) (lf 963856087936204828) (lf 10805813393) (lf 10805813393)) (node (lf 6241787917) (lf 108863060230186) (lf 6241787917) (lf 6241787917)) (node (lf 7315742795) (lf 9003056050843736145988) (lf 7315742795) (lf 7315742795)) (lf 3490145))) (node (node (node (lf 15944059559941) (lf 107213658357800) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538393350187) (lf 136351119769646) (lf 33538393350187) (lf 33538393350187)) (node (lf 14295802005) (lf 8117306059743079727116) (lf 14295802005) (lf 14295802005)) (lf 1117027414004498644)) (node (node (lf 10182981046450943836164) (lf 981891933633462330) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 828762948696850582) (lf 11140849702) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332555767837) (lf 936830093601931284) (lf 53332555767837) (lf 53332555767837)) (lf 139105000128732)) (node (node (lf 51131384569869) (lf 963849490866438160) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663171) (lf 120955675049996) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 936852081955274800) (lf 6778560549) (lf 6778560549)) (lf 3162407)) (node (node (lf 1466531) (lf 102265856147496) (lf 1466531) (lf 1466531)) (node (lf 13624729743) (lf 16375513136) (lf 13624729743) (lf 13624729743)) (node (lf 7584211051) (lf 9003002015344788996178) (lf 7584211051) (lf 7584211051)) (lf 3506545)))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 127005338443943) (lf 95662343831596) (lf 127005338443943) (lf 127005338443943)) (node (lf 16175079633) (lf 114362363281476) (lf 16175079633) (lf 16175079633)) (lf 62129454063665)) (node (node (lf 11745239183) (lf 13086818348) (lf 11745239183) (lf 11745239183)) (node (lf 90673421238057828838834188) (lf 138552693194836) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16711868629) (lf 801717706734059532) (lf 16711868629) (lf 16711868629)) (lf 66528306077753)) (node (node (lf 10268893331) (lf 1080983770423492698) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 1044916484390510612) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520860) (lf 7231970443788607258660) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8658067569)) (node (node (lf 8117414155484147122316) (lf 100065759117336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035945575395639430) (lf 11006246948) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 1098993765584617520) (lf 1908841) (lf 1908841)) (lf 3260741))) (node (node (node (lf 13221666949) (lf 1008895936393117712) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999397) (lf 954863182198259756) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605361361107) (lf 13556875338) (lf 133605361361107) (lf 133605361361107)) (lf 7986896979)) (node (node (lf 114909770817677) (lf 1080971124630487086) (lf 114909770817677) (lf 114909770817677)) (node (lf 26941189365777) (lf 1080980466318344264) (lf 26941189365777) (lf 26941189365777)) (node (lf 104576584825608357357961242) (lf 8117477196528920117260) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8389615731)) (node (node (lf 1261038684137005076) (lf 9150287701274697891856) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 1126003273486385306) (lf 945863680263340100) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 942181) (lf 990882085223497764) (lf 942181) (lf 942181)) (lf 3408145)) (node (node (lf 1269911) (lf 981870486713892892) (lf 1269911) (lf 1269911)) (node (lf 7315529803) (lf 103365233573926) (lf 7315529803) (lf 7315529803)) (node (lf 136905372803301) (lf 8117477227315245695044) (lf 136905372803301) (lf 136905372803301)) (lf 3359063))) (node (node (node (lf 5033517067) (lf 10940022812) (lf 5033517067) (lf 5033517067)) (node (lf 1400875) (lf 1008926169741606956) (lf 1400875) (lf 1400875)) (node (lf 64327672045589) (lf 16375513196) (lf 64327672045589) (lf 64327672045589)) (lf 68727597867093)) (node (node (lf 14161207443) (lf 16643981379) (lf 14161207443) (lf 14161207443)) (node (lf 1089973376418857106) (lf 9298239993616737894484) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1810525) (lf 936830091722620948) (lf 1810525) (lf 1810525)) (lf 70926889558125)) (node (node (lf 12550627475) (lf 1116971880478507024) (lf 12550627475) (lf 12550627475)) (node (lf 12617973920) (lf 81373255860236) (lf 12617973920) (lf 12617973920)) (node (lf 1990819) (lf 801734199408476202) (lf 1990819) (lf 1990819)) (lf 3391773)) (node (node (lf 1319065) (lf 9298239962830412316700) (lf 1319065) (lf 1319065)) (node (lf 7315431437) (lf 11409391658) (lf 7315431437) (lf 7315431437)) (node (lf 16040943787) (lf 936859780415881290) (lf 16040943787) (lf 16040943787)) (lf 3260771))) (node (node (node (lf 3020136461) (lf 878301994170105896) (lf 3020136461) (lf 3020136461)) (node (lf 24741897609229) (lf 131953610063926) (lf 24741897609229) (lf 24741897609229)) (node (lf 134705007206549) (lf 9002758782482003574796) (lf 134705007206549) (lf 134705007206549)) (lf 8121147495)) (node (node (lf 86321931657349) (lf 119859854393416) (lf 86321931657349) (lf 86321931657349)) (node (lf 1107986125593821334) (lf 13556768842) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8389369941) (lf 9003001981259928535060) (lf 8389369941) (lf 8389369941)) (lf 139104597278908)) (node (node (lf 85837127663780156267462668) (lf 7896161305839299887120) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 6778691653) (lf 90169885884436) (lf 6778691653) (lf 6778691653)) (node (lf 16443547845) (lf 909834881834975280) (lf 16443547845) (lf 16443547845)) (lf 3162411)) (node (node (lf 88255274378863047984037892) (lf 131952670539816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114362766901390) (lf 120958225186866) (lf 114362766901390) (lf 114362766901390)) (lf 16175194347) (lf 3309941)))) (node (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 1135002771930857516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131956429430928) (lf 13154222148) (lf 131956429430928) (lf 131956429430928)) (lf 111225898279995991730552880)) (node (node (lf 11745222791) (lf 123156241842220) (lf 11745222791) (lf 11745222791)) (node (lf 91277957943850287122169870) (lf 131956025983066) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16711950549) (lf 7453331359479384997900) (lf 16711950549) (lf 16711950549)) (lf 13872528070710259417144)) (node (node (lf 12282159251) (lf 1117015865977405536) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648939) (lf 990882084351082532) (lf 103916399648939) (lf 103916399648939)) (node (lf 778331) (lf 7453367401470543560740) (lf 778331) (lf 778331)) (lf 8657969249)) (node (node (lf 270351) (lf 136349643374616) (lf 270351) (lf 270351)) (node (lf 57729796874309) (lf 107763145932836) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454227497) (lf 127550597431344) (lf 62129454227497) (lf 62129454227497)) (lf 3342663))) (node (node (node (lf 4764917767) (lf 878294296514854936) (lf 4764917767) (lf 4764917767)) (node (lf 10920940896786378440740) (lf 1080966172666970156) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8929188018558074372242) (lf 127557308317776) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16846332147)) (node (node (lf 114359947894926) (lf 1597512) (lf 114359947894926) (lf 114359947894926)) (node (lf 62125695688721) (lf 1080981565829988424) (lf 62125695688721) (lf 62125695688721)) (node (lf 121510733439131) (lf 936825695555420172) (lf 121510733439131) (lf 121510733439131)) (lf 8255135803)) (node (node (lf 12416393365) (lf 92368640737296) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860077) (lf 909835982755938374) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892581) (lf 765703199339659302) (lf 1892581) (lf 1892581)) (lf 3522833)) (node (node (lf 1318945) (lf 1134992876326191132) (lf 1318945) (lf 1318945)) (node (lf 5033730061) (lf 127554489745446) (lf 5033730061) (lf 5033730061)) (node (lf 1117024664621465828) (lf 936856481880997956) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359067))) (node (node (node (lf 13624254603) (lf 107212853280796) (lf 13624254603) (lf 13624254603)) (node (lf 102816082649227) (lf 1117024657037197356) (lf 102816082649227) (lf 102816082649227)) (node (lf 14295916741) (lf 7674512144379207122956) (lf 14295916741) (lf 14295916741)) (lf 136905641320661)) (node (node (lf 7748434236364146507923) (lf 878304194132918326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 9298239994716249522262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 1098959680723877908) (lf 53332555816989) (lf 53332555816989)) (lf 114852675792889672658419804)) (node (node (lf 14698373275) (lf 100065222246416) (lf 14698373275) (lf 14698373275)) (node (lf 1507488) (lf 9395634188) (lf 1507488) (lf 1507488)) (node (lf 7852597349) (lf 846770195682263082) (lf 7852597349) (lf 7852597349)) (lf 3359007)) (node (node (lf 1843361) (lf 1008898681950535720) (lf 1843361) (lf 1843361)) (node (lf 12249124504285802430476) (lf 13153894448) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7584194667) (lf 9003002010946742485066) (lf 7584194667) (lf 7584194667)) (lf 3211625))) (node (node (node (lf 702640716170477700) (lf 1008913530189774888) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 59926403964941) (lf 116560715481146) (lf 59926403964941) (lf 59926403964941)) (node (lf 47834326425623) (lf 7231889365801174908940) (lf 47834326425623) (lf 47834326425623)) (lf 7986667575)) (node (node (lf 702645114753925252) (lf 138551552344136) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524279136281) (lf 14764728412) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890978005) (lf 765702099828031524) (lf 123709890978005) (lf 123709890978005)) (lf 1056863)) (node (node (lf 103914386186381) (lf 9150566924451595370512) (lf 103914386186381) (lf 103914386186381)) (node (lf 125358554259650) (lf 101165002326036) (lf 125358554259650) (lf 125358554259650)) (node (lf 7047274567) (lf 1044942872669356080) (lf 7047274567) (lf 7047274567)) (lf 3244337)) (node (node (lf 92370051022980) (lf 1008898681950765096) (lf 92370051022980) (lf 92370051022980)) (node (lf 1712209) (lf 111063023042616) (lf 1712209) (lf 1712209)) (lf 1958123) (lf 3424633))))) (node (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 9298140890235679752232) (lf 1368103) (lf 1368103)) (node (lf 6510223377) (lf 111063291478076) (lf 6510223377) (lf 6510223377)) (lf 1974385)) (node (node (lf 1171471) (lf 360483) (lf 1171471) (lf 1171471)) (node (lf 59927477755949) (lf 15033172040) (lf 59927477755949) (lf 59927477755949)) (node (lf 14430134423) (lf 909804095509233676) (lf 14430134423) (lf 14430134423)) (lf 16577880279)) (node (node (lf 1237015) (lf 1135023667417153620) (lf 1237015) (lf 1237015)) (node (lf 101717107875993) (lf 738667311078342668) (lf 101717107875993) (lf 101717107875993)) (node (lf 139103053766813) (lf 882795691481890852) (lf 139103053766813) (lf 139103053766813)) (lf 974943)) (node (node (lf 121508719763613) (lf 92369177608216) (lf 121508719763613) (lf 121508719763613)) (node (lf 1630279) (lf 114359142055956) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 990902974870536240) (lf 15638257863) (lf 15638257863)) (lf 3424567))) (node (node (node (lf 2483200005) (lf 878297594512916496) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174565) (lf 14362001452) (lf 31338833174565) (lf 31338833174565)) (node (lf 102157552558725185994768402) (lf 120959567364166) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16175186128)) (node (node (lf 44533509398541) (lf 13087653934) (lf 44533509398541) (lf 44533509398541)) (node (lf 131403384938639) (lf 138553498501216) (lf 131403384938639) (lf 131403384938639)) (node (lf 123159665344664) (lf 7674728317161321299980) (lf 123159665344664) (lf 123159665344664)) (lf 136905775456441)) (node (node (lf 7896026202252887867526) (lf 8043465042451602014224) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001394393243) (lf 7248535600) (lf 138001394393243) (lf 138001394393243)) (node (lf 12987084341976450695200) (lf 8117477209723059650596) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3285391)) (node (node (lf 188431) (lf 8855401009271242670104) (lf 188431) (lf 188431)) (node (lf 7181393995) (lf 120957285662756) (lf 7181393995) (lf 7181393995)) (node (lf 66527500509225) (lf 990893080339775544) (lf 66527500509225) (lf 66527500509225)) (lf 3244369))) (node (node (node (lf 11208417415) (lf 878301993096364056) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160359) (lf 123151745351724) (lf 128105521160359) (lf 128105521160359)) (node (lf 64327672045651) (lf 14093746258) (lf 64327672045651) (lf 64327672045651)) (lf 16846315731)) (node (node (lf 5570256915) (lf 15033983072) (lf 5570256915) (lf 5570256915)) (node (lf 11215841098488869093392) (lf 1117012562409111624) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 138003407855771) (lf 1044912086612508684) (lf 138003407855771) (lf 138003407855771)) (lf 16846315739)) (node (node (lf 3959660571) (lf 9664036880) (lf 3959660571) (lf 3959660571)) (node (lf 139100906021021) (lf 1044946171204460618) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925351) (lf 936839989206581286) (lf 1925351) (lf 1925351)) (lf 3375385)) (node (node (lf 6509830169) (lf 136349911810076) (lf 6509830169) (lf 6509830169)) (node (lf 7315529797) (lf 101166478721066) (lf 7315529797) (lf 7315529797)) (node (lf 1925227) (lf 8560280149878373056580) (lf 1925227) (lf 1925227)) (lf 3408225))) (node (node (node (lf 13624500363) (lf 1080971123422527516) (lf 13624500363) (lf 13624500363)) (node (lf 1053944578863022218) (lf 116559910174766) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443482325) (lf 6789140486433576091660) (lf 16443482325) (lf 16443482325)) (lf 9298276040563618513108)) (node (node (lf 10182728842672787832836) (lf 1135014320695902262) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101717107859607) (lf 9932627988) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605853) (lf 882786898073387028) (lf 68725718605853) (lf 68725718605853)) (lf 139105067245757)) (node (node (lf 33537050976269) (lf 136349106503696) (lf 33537050976269) (lf 33537050976269)) (node (lf 680003) (lf 111060070252556) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 891813885987192880) (lf 7315693605) (lf 7315693605)) (lf 3260709)) (node (node (lf 1351843) (lf 783718698971414568) (lf 1351843) (lf 1351843)) (node (lf 14027382927) (lf 14764703792) (lf 14027382927) (lf 14027382927)) (node (lf 8389500973) (lf 1098992666073202768) (lf 8389500973) (lf 8389500973)) (lf 3441009)))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 11677319212) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843385361) (lf 12617351228) (lf 62127843385361) (lf 62127843385361)) (lf 62129722695729)) (node (node (lf 3154239495) (lf 107214597963820) (lf 3154239495) (lf 3154239495)) (node (lf 59926403915789) (lf 123159530176596) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804116164807) (lf 1044912086343614476) (lf 135804116164807) (lf 135804116164807)) (lf 16577650871)) (node (node (lf 5838675991) (lf 1117010368419266646) (lf 5838675991) (lf 5838675991)) (node (lf 16711622825) (lf 882786897200971796) (lf 16711622825) (lf 16711622825)) (node (lf 139103053717661) (lf 90167201628196) (lf 139103053717661) (lf 139103053717661)) (lf 2023663)) (node (node (lf 121508719730829) (lf 1116976278525018136) (lf 121508719730829) (lf 121508719730829)) (node (lf 12027736550504384708614) (lf 134150351650836) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 990907372917112880) (lf 16577781959) (lf 16577781959)) (lf 3350935))) (node (node (node (lf 11074117765) (lf 107212047974416) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999399) (lf 16643981356) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410953392339) (lf 115462277578826) (lf 120410953392339) (lf 120410953392339)) (lf 7986913395)) (node (node (lf 10035389090458612408334) (lf 963877534318641198) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 130853629116558) (lf 8265123232001670463546) (lf 130853629116558) (lf 130853629116558)) (node (lf 136354475966616) (lf 9002893890470824935436) (lf 136354475966616) (lf 136354475966616)) (lf 16712016057)) (node (node (lf 1261025489527685140) (lf 702640711539064848) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 846779546229620890) (lf 1044938474623066172) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101304993) (lf 9002947946860493013028) (lf 15101304993) (lf 15101304993)) (lf 3408135)) (node (node (lf 1319067) (lf 10469343260) (lf 1319067) (lf 1319067)) (node (lf 14698504331) (lf 93469628776486) (lf 14698504331) (lf 14698504331)) (node (lf 136905372803303) (lf 891820485607211076) (lf 136905372803303) (lf 136905372803303)) (lf 3277139))) (node (node (node (lf 1006739467) (lf 1135014318682636312) (lf 1006739467) (lf 1006739467)) (node (lf 1044936279962468516) (lf 981901273039798316) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 64327135158293) (lf 134155183489116) (lf 64327135158293) (lf 64327135158293)) (lf 2007157)) (node (node (lf 12013707411) (lf 16107724912) (lf 12013707411) (lf 12013707411)) (node (lf 837769598262853778) (lf 8265123246295321624660) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1126020867820241050) (lf 765693307761541140) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 16846119099)) (node (node (lf 10537361547) (lf 954842291477250064) (lf 10537361547) (lf 10537361547)) (node (lf 516151) (lf 1044956066809110620) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 990885382684278826) (lf 1990891) (lf 1990891)) (lf 3490073)) (node (node (lf 1319069) (lf 1008892084880998428) (lf 1319069) (lf 1319069)) (node (lf 7315529741) (lf 111062083518506) (lf 7315529741) (lf 7315529741)) (node (lf 7315742763) (lf 1098986069003436100) (lf 7315742763) (lf 7315742763)) (lf 3514795))) (node (node (node (lf 24740957921293) (lf 878297596123529256) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055131661) (lf 1080959575597318190) (lf 26941055131661) (lf 26941055131661)) (node (lf 16443416725) (lf 8560027917512914272268) (lf 16443416725) (lf 16443416725)) (lf 1135041812513980628)) (node (node (lf 10182981046451145187332) (lf 1008913531397734458) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1107986675685277862) (lf 12348809272) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8389402717) (lf 8117513229723985657876) (lf 8389402717) (lf 8389402717)) (lf 139105000128700)) (node (node (lf 85837127537679366701088780) (lf 981863889644355600) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1728707) (lf 127552744914956) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 990895278289027120) (lf 16443580645) (lf 16443580645)) (lf 3211559)) (node (node (lf 1351717) (lf 11274879016) (lf 1351717) (lf 1351717)) (node (lf 16040681615) (lf 107764085456946) (lf 16040681615) (lf 16040681615)) (node (lf 7584211047) (lf 9003056064037875679324) (lf 7584211047) (lf 7584211047)) (lf 3539313)))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 127005875298439) (lf 1008901980485435436) (lf 127005875298439) (lf 127005875298439)) (node (lf 15101206673) (lf 115461874925636) (lf 15101206673) (lf 15101206673)) (lf 111225898279995991999184976)) (node (node (lf 1187983) (lf 116561319460908) (lf 1187983) (lf 1187983)) (node (lf 1433647) (lf 123159664394326) (lf 1433647) (lf 1433647)) (node (lf 14430150809) (lf 828739304498331660) (lf 14430150809) (lf 14430150809)) (lf 13872528070710259515496)) (node (node (lf 10268893319) (lf 1135026965952036954) (lf 10268893319) (lf 10268893319)) (node (lf 33539064487979) (lf 81371108990996) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135028616763703452) (lf 7453331372673524531236) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8658067553)) (node (node (lf 8117414157133615890572) (lf 10201137176) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 44535120453701) (lf 97867541135396) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454243913) (lf 1044956066809086000) (lf 62129454243913) (lf 62129454243913)) (lf 3342661))) (node (node (node (lf 13221798021) (lf 1008913528579162128) (lf 13221798021) (lf 13221798021)) (node (lf 57728186064937) (lf 1116992771199516716) (lf 57728186064937) (lf 57728186064937)) (node (lf 133605361377491) (lf 134153975529546) (lf 133605361377491) (lf 133605361377491)) (lf 8255332435)) (node (node (lf 87970662170764) (lf 13087719478) (lf 87970662170764) (lf 87970662170764)) (node (lf 62125695688749) (lf 1117009263874179144) (lf 62125695688749) (lf 62125695688749)) (node (lf 104576584825608357357895706) (lf 909804097791148044) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8389615723)) (node (node (lf 10268893333) (lf 9297861653864642740240) (lf 10268893333) (lf 10268893333)) (node (lf 1126002723126591642) (lf 990899676537126980) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 942183) (lf 9003001990056021557284) (lf 942183) (lf 942183)) (lf 3440913)) (node (node (lf 1269903) (lf 1008892084880769052) (lf 1269903) (lf 1269903)) (node (lf 5436432397) (lf 107763280150566) (lf 5436432397) (lf 5436432397)) (node (lf 132506789388457) (lf 909834884116725828) (lf 132506789388457) (lf 132506789388457)) (lf 3408215))) (node (node (node (lf 9597722763) (lf 13087506460) (lf 9597722763) (lf 9597722763)) (node (lf 32438747504683) (lf 1135026961187029036) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135043605) (lf 6051198665889813790732) (lf 64327135043605) (lf 64327135043605)) (lf 13724918087124272316500)) (node (node (lf 12013756563) (lf 16644595832) (lf 12013756563) (lf 12013756563)) (node (lf 8929061901273685835922) (lf 8855419057754612645974) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555817045) (lf 945837291111579668) (lf 53332555817045) (lf 53332555817045)) (lf 68727329366109)) (node (node (lf 14698111123) (lf 1134986279256424464) (lf 14698111123) (lf 14698111123)) (node (lf 1540280) (lf 90169349013516) (lf 1540280) (lf 1540280)) (node (lf 1597603) (lf 828755797172748330) (lf 1597603) (lf 1597603)) (lf 3473693)) (node (node (lf 15100813465) (lf 783718697226567720) (lf 15100813465) (lf 15100813465)) (node (lf 7315628045) (lf 11945787440) (lf 7315628045) (lf 7315628045)) (node (lf 16846250187) (lf 945866979670638666) (lf 16846250187) (lf 16846250187)) (lf 3309923))) (node (node (node (lf 86321394720907) (lf 92369916067880) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403964965) (lf 136351656640566) (lf 59926403964965) (lf 59926403964965)) (node (lf 9003002017000365523092) (lf 765688905688498188) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121147479)) (node (node (lf 117108525703317) (lf 123156241842248) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515577) (lf 13959422032) (lf 1515577) (lf 1515577)) (node (lf 6241820701) (lf 9003056024455457079316) (lf 6241820701) (lf 6241820701)) (lf 1056891)) (node (node (lf 85837127663781805736230924) (lf 9298122862643030704144) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5704818693) (lf 93468420816916) (lf 5704818693) (lf 5704818693)) (node (lf 16443547813) (lf 936856480001851440) (lf 16443547813) (lf 16443547813)) (lf 3195179)) (node (node (lf 10773348921001831055364) (lf 136350717116456) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 130855844003982) (lf 11946262578) (lf 130855844003982) (lf 130855844003982)) (lf 16175194343) (lf 3342709)))) (node (node (node (node (lf 1089541) (lf 878285499884830736) (lf 1089541) (lf 1089541)) (node (lf 8486322021408760414342) (lf 12214255660) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728595) (lf 134153572876356) (lf 1728595) (lf 1728595)) (lf 111225898279994892218925104)) (node (node (lf 1171591) (lf 123158389325868) (lf 1171591) (lf 1171591)) (node (lf 91277957943850287122137102) (lf 136354072559706) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15101239449) (lf 7674692288364302270476) (lf 15101239449) (lf 15101239449)) (lf 13872528070710125199416)) (node (node (lf 14429642899) (lf 1135030264486920288) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648923) (lf 1044925280483532836) (lf 103916399648923) (lf 103916399648923)) (node (lf 778327) (lf 8117450188125295378468) (lf 778327) (lf 778327)) (lf 3162371)) (node (node (lf 778273) (lf 138548666662936) (lf 778273) (lf 778273)) (node (lf 1477224663142154308) (lf 108862657576996) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 57731139051561) (lf 134148204101680) (lf 57731139051561) (lf 57731139051561)) (lf 3424585))) (node (node (node (lf 4765048839) (lf 89620398571544) (lf 4765048839) (lf 4765048839)) (node (lf 10920940896786848227366) (lf 1116994970222805036) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 8929206032956583854226) (lf 13959528528) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16443662547)) (node (node (lf 114359947894924) (lf 14228414548) (lf 114359947894924) (lf 114359947894924)) (node (lf 26941055115281) (lf 1117010363385823304) (lf 26941055115281) (lf 26941055115281)) (node (lf 138003542139083) (lf 9002947933666353479692) (lf 138003542139083) (lf 138003542139083)) (lf 16980599027)) (node (node (lf 12416458905) (lf 756683907067609104) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860061) (lf 945864779774967878) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 6936741474914936373286) (lf 1925349) (lf 1925349)) (lf 3178773)) (node (node (lf 2214830105) (lf 95667980976156) (lf 2214830105) (lf 2214830105)) (node (lf 7315628107) (lf 11140956198) (lf 7315628107) (lf 7315628107)) (node (lf 1080992019110461608) (lf 9002947964452679057476) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3391835))) (node (node (node (lf 11476787339) (lf 954870333855924252) (lf 11476787339) (lf 11476787339)) (node (lf 129205167055019) (lf 1135039055815114796) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443416787) (lf 8559955859918876213260) (lf 16443416787) (lf 16443416787)) (lf 139104664576213)) (node (node (lf 1220629) (lf 107214598111286) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 9150666044325327929434) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241869909) (lf 7674728321559367811092) (lf 6241869909) (lf 6241869909)) (lf 114852675792889672658288700)) (node (node (lf 8043618171440365453450) (lf 9664266256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 101164465455116) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 936842188229836842) (lf 7047258181) (lf 7047258181)) (lf 3490079)) (node (node (lf 303139) (lf 1080956277062205480) (lf 303139) (lf 303139)) (node (lf 14027415751) (lf 13288128560) (lf 14027415751) (lf 14027415751)) (node (lf 68726792478765) (lf 1098989367538319434) (lf 68726792478765) (lf 68726792478765)) (lf 3244397))) (node (node (node (lf 79174300680324) (lf 1080956280485314600) (lf 79174300680324) (lf 79174300680324)) (node (lf 33538393350181) (lf 131953878499386) (lf 33538393350181) (lf 33538393350181)) (node (lf 12618104422856248672278) (lf 765688909715030028) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16712130803)) (node (node (lf 7822122132367603810436) (lf 981901280086278228) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 66524279021593) (lf 15570108511) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103322218715) (lf 6936741473815424745508) (lf 139103322218715) (lf 139103322218715)) (lf 1007735)) (node (node (lf 121506572230797) (lf 9298140877041540218896) (lf 121506572230797) (lf 121506572230797)) (node (lf 116561454579844) (lf 103364025614356) (lf 116561454579844) (lf 116561454579844)) (node (lf 7449927719) (lf 107759387836464) (lf 7449927719) (lf 7449927719)) (lf 3162419)) (node (node (lf 125355601207458) (lf 1080956277062434856) (lf 125355601207458) (lf 125355601207458)) (node (lf 6510223433) (lf 114361557975096) (lf 6510223433) (lf 6510223433)) (lf 16040943791) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p23981 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15c470c4e098a0e382270dc0351c3507f60f381fc83ff079c0ff426183d60982132c1eb04c9098e0f5826286ff0da41bf437d86d20df2338c1ed0ce110e61b78438843f07a410f421b83d2086a110c1e90441099e0f58266859f07b416742d383da0b4a220c36f088110ee1b7843a843307a410c439586d60e5216bc1ed05ad0b460f682d085ab07b416a426983d609a21d8c36d076110fe1b7843e9bfb0db46fe4ecd83d63b32101c57704053a560e78e949cbb07b472e4f1b80621dda70fc1e91c3d3a262b7866881db030c1658e8901d91d5628d85270f8e20343aa834d028e38ec0b9808700d202da78cca6d012a06ea78bc7f10cad3c560988f138f921d2e3ff874a9e23086410f858d05593c3e2fd82ac9e1b00a41b04f0b8a9219a23b8c7ff0ee11e1e3ff87869e13010c0dd4f0795523c162fd86249e0711a40804f0183aa0d6a1bcc7430fe90a9e38882a70375027604e809900390d861b083789dff00342a180849dfb152c009821c9adf33646b7816719193bee04a8e2a9df3113c6e04ef78e36147c77984210f7a1efc40b880d0f8a1edc293819b08fd3bd638d84ed1dca070c3e881710eb71e443ad4ef382961af421084b49de3074c0a04eef8d8a0cc2295c51b0a553bb62c485c09dd717dc2fa85589dd3146c38d85270d2e3b9e3e487fd8ffe1ff2772c51b038613b42934ee39dc63b940b5816d16a93b965c4816716d93b8e5bf8b6102d2302a65cc3bb07aa32e2754c5791d513b8667a8dcb089a37b276fc70b0dd93b766c08cdd089a365276dc36d0bb6156276cc1af036a050276bc5910b1a1c42165c1e505953b56143829118c93b4e3628332887b0dbc21e4ed183d2162410d429f811a0a7a767c6c506693b362ed806704cd3b2e0e78354840b079c2bb820498ef31dc7648c7b04e2328a764cdf504da31fa63bcc77190609ec6484ec78c0617fc2ac425b83c6014412d4ec395522a7c74c8aac996b32d47618ca907763312761ccb51d860ee46564ec583ce090c17882209d870efc65accb7196a0f446524ec1806603f275fcbbf17d608b46284ebd8e2a1b7a75dc63d0c820cda75cc3c1077a372275bc1e300aa096a757c1e71d5d3ad60628027089e38f4759ce3701d51d0e3e187429d6300bc0fe4eaf805e0812756c6eb1d57119c33547458f1e1d12754c03701093a9e1e883d316e13a96752845508923122752cc43089e313a751c5470a921b426d9c5931b653a8620b809707ed3a7e0ee83589d3b07741ad4e9b8be20d4415e808d05393a6638a86b90bc2138c370861b101620343f24e97812a02ea74ac34906b53a4e2f885e30c353a4628d871d082214a2747c1d906b53a362b385cf03c6014472582591d171dd43b04e898efe1cfa743ce050e213a160ed82009d071a9c3884e8180aa09623bfc8050efd39fe2f285e114b5080e0f38033040502e604b80b89a47348c2b585671b9d348e69085631a450b761a782dc9cfb00bc0424e7b9c1a00740a681ba8ef7205c3bd4e798a3614a40b78e778f8e39d640687549c0b1b0435f85589bab0764100c095017902160f38200810302040038084843b07a410e4db383d238126c1cd8d0776360a658c30506b9329e6588dbd194e36ca658ccb1077a0eec65e4cb19baa0f546584e73834602b205fc1d9017d39c60a484b6994f0f0c1dd8ca69cdf01741d84e6d982a30fc1ea8b689cd739ac6de83d3197939ae1e883d7194d32ee65d8de507aa36ea3e6c7cf0f9939a60ec80bc9ccf1af40a583189ccb1b34731c5f50e2139863678710870300d41c04e5f83ba0d7272ec64b01b60b4a72dc095032f076405b4195832a06bc0cb4e5988ae030c0764e578ac207da72ac5fb0c4d394e0b085169ca31b143884e4f8e421e4a726c6d708aa1962725c1df00460a3c0fc4e49864606ea3efc7f90fbd391e0be81ba9c8b1b6432c4e438d1e04941784e418c921b3c16a4e3f889e03140764e3d8ad607e271dc1c3035a149c3ae88170f8938e60768e378ece1d063f087408d431a843884e35821e19dc0998e338d3a38c63a787cf100138be2fc86269c5b06cc0d882af0e1e0bca715c5fb055d38a61a7810d0cf20b7c34e8785102e1fea082c57303fd04060828009020138967128e2785060a045b84e2596ae0a245d54e2380b601ea710c6a50e21387e2c4824705ce011c10f4e1d819a032c0dd47dd8c0a0fea3d0c7090c3a205440b87e28f3320143d047218e421e623bac8050ee91ebe08d81ba8e4f1c9c3d747238e461f723c0c7270f011e6e391879a9c370da4236837e900f0da42bc83808eef0da42b883808edf1dbc40387769c3311b41c1c369070532ae6558c6b0ae231ba3b6c8050ed9385e1b483809c2b079c1024cab8ae615e46554e13838e146c20385291c2302c4707c7cb0e731fac39c4e0d823e048c00e411d8242047400e4e0b822e045400e4e098d86381e0a984ce9c0b012c10f4e0386861cb60e7835a8e5717c4202871d0a3a02340e485290f8a1f2c396872b0f7a1ce43f484b7015a0f0c30d4671819e0b4a335c6710a8219aa700cdff18ee0a3c6a94dff85060a041358c7e99fb3194687827d19f937f60a78153076107d60ef81f49bf7010c02381ba870b00c41c24df9805a040a6fbcdf716ea008c5aa4df78042009c5ab4df585220a1c13d8c769be709ec143828d19f9) (q (ReplayFast.packedGroup 6 0x2e540ff857717da1b5c5f5424183460c6a11ccaad0a162a9438b80c1145e2a640e58a8b13ee0d7417b830314ee234c4b3840d03920afc29487c90ee208e412082090b2a16947838a6c91a72a6406081cb06ba0c0c1a18d3d145e072c4fb88d711a605f403c818f00ee382c7588d0b05663c6269eca77150228bc4fb8e5b016e29b404980910566095c104821904c234f2285c0c1145e2a6454589f71d8a142c0e58ed49d8b0afc159896714da3cac6ea4a998182073c5568ec5154a1c5c4ce81c71e3e1f1c3f087c50f161f243b8874b01820ce41a18a2f15021aec370835d133a27dc17b83130266041c0d0810f06320c6c54c82c904e21a3c11c820705e93b160608a2f151627dc1ae83131d8a3cb4285c9671df62f9c754850b17ba0dcc5494f2d81823b5620b8533031e02fa762ca2f057e398c159896705ce29b479580951c8e3a5a14ac3fd0f75030614a80c11ded33563e687ec8c5f3b540574295938e2ab427d8a8b13ee26744e381bf01822ab47628295154a1c5c78f87cb0e720d740ec8cd4873f181415642959cbe03064e38aad01820a5427984f9154a127c549429586a6271c5458aad073e2a9438b81c3052a3ac43178f1f0f961ce43b98cd592ce10343ddc07101611dce04b80b68c5f3ac44fb8ead12ce396c2cfca6d056628ba14ac9c7073e2a940e18aad0e2e27dc19c8f1f0f8e1de45178b95057e0acc160896714da2aa404a8e5b0bf60ab403482550bce0a5225ac5870b810e7e060839f1d5212d409e849f0cd62a4c5ee8bed08ae2de225aceb113ee3ab44b38f2b017d0e7e5ca830314ee0bdc09e849b1532127c089867d16ea27dc3358a93175a39e422b8b9d08fe1eec3c482df045a2ea40d4c57106f903061a982f7138e2ab418984fb0181038e0578ed50c39030654589f7133a271c0df8aad0672167c552851b0e2e3c7c3e487c50f8e1d2c3cf87710f7a39d43f08133026a041c0d081a9021e030408580e301ca05cc54c8a930d1e12d42488387073e1ad43b986df048218bc2ca85a50fa62aa42f586248ee70ce435a86e1051228ba2cfc59f1d522a2c4fb899d138e06fc5568f2f1e5a040454980e519b204d4669852d0e9a33543b9839d04813cb6754899d155a2f9c19c8f2d07fa06fc27e8a9f0292105c4b3807102e602c439c87569e5f3aa44fb899d037e0ce475689671e5614cc7968a9301ca04d43a48e7502ee01a405f4f2d837e0ce424984fd15322a7c08781490d7204cc3a387490f7a39d43e78173074a0edc0348ca69e57106c5548f17858228ba756ceb513ed167e4ce89c7037e2ab47958aa50e2e13cc78f87c90f8a1d2c3de8133026a068408780c101ca2a6454984b50b3e2e9a3cac7270f29167e5498ead08ca3c5a1cfc8d511a213cc38b83ff00d60e841cf871f0b3e0f543f886570dc53c5e5d68ba5173a18c421485690f563c5a25ac41f085e2a7c35c84b49e57271c55684fb133a271c5568f2b02022a4c0728b749e5726740df84931532043c09987470f7a2e9c296846509fa2e8c5ce8a9f0d720ecc3e74f298dc23c9e3f087c69e4b3a44791ce0f015d3c863e987c49e23073c1ae4e118392101c0398e110a511cc600187309df72e9c0c7807316ad3bde0ea835c9de702b430d8ed58e7a1fba764c5f907f13b161ae81d91d73259c75ac2bf145d18a62fc86289d2713bc5524e8d89e63c7a740c44b19a539e65ba844f175939c65ae8beb04fa2f0a735c5fb0555398e15982c1057e29b45548efb12cd39663a581328eab070c3aa4e579d8a087271dc51b1c751cae26c872a9c9b07a47884e3d8cee3bda714c1c31cf132ee1428ec88a4f1c6c293481d8e2a3a4a40dc5631c9920662b58e44902f0bf471448159cd632ea406c51d1de5202e1e18eb8900b1b0473147ff851a3b5214fc351053d1fe60ef8eb48fe70a3c74647eb8ba23a023e7c51d1ce11f0e0138e3c8f83077c72b4791805239620f8c1df03e10a761a8829c84b3078c12c43ab86ca0eaa294c51b0a510e361b1838c85bf0d3c16f420f83c2083a0fbc1df03ed07ce0ef81f283f3077c0fc42cd83ca0b32214c36708510e3e1b1838e884b0d9c212442d86ce10b2213c367084d12de28e84b68f131e443c447518f221d4239ec7910e7906b63e781ac8f671f3c3d947598f9e1d623d2c7cf0f491e3e3e787c08e771f3c39d474f8f9e1d3a3b5c78f0ed51e0e3c7878280071f0c00147298fd61ca23f4c7eb0fd11dce3f587728f731ffc3dc479f8ffe1e7a3f0c80d10151efe40687be8f4720343d1478d901a1e323bcc80d0ef11f4e40b87d28e5f205c39747bd902e1ef23dac8170f691e2e40b878a8f0b205c3c247d98fc21fca3d3c7f90f4d1df63fc877c8ebf20143af471f900a1c7a3d5c8050f551c2640d87088faf206438447d5903a1c223e9c8150e1114ee3ea853a8ebf1f4c29d475d8fb214ea398c7d70a7506b63af81ac8e5f1d740d640418e5e0102394c7310081000e39480028e4b1c94001471f8e3e000a18cc34d06310c6e1a6831a896b147425a447f8a3e11fa240c51f090110ae1b3842a9e3f146c29345238a36148a292c51b0a490e161b483849db707ac76d4eb183ce3ac2748c1c91d213ade2e88eb69d2f076474b4e6f86da39ba725c5671c9539060f68e409ccf0d34733410583ce04121c0c36907013c760188e169c33) (ReplayFast.packedGroup 6 0x259c0a2859715520d2455685e1082e36323d2caa911aa05142cb81d1018228bc03987e506ba267417b8301038a29dc08687a5016123561618a2e8b2f2aa40a28aa50b2e0d245568aa515521784277871d028a0ce41a18a810d761b8440887cd0a451dee0e487798a563c4c099429580de1dea0a2c1450c321de45544145852a235455281451552106c7174145945e271c0a2829511aa2a9403a8a8b03b6179473185330a1232f454983731b7a3a16018837e9cc723545528417052923561ed8145138e070c5178339068a2a040a384f100ea23526afc2a9055e17fc133429592ce0eac6af8aa5145e259c14a8aa91cc60ad45368e73882a3952731c2951552357c55289c7145e259c0378081082a322214acd5f154a271c517896700de03041618081191207043f28e5f133a0bdc1808a77021a1e9414a4e598e961cda6afc967080e05144b389c7145e01bc0e0833909e20d145408d47828e23560b98e750f8e1492468c76b0f2d204e707852a8ef70b0c0468257015a3a6c399c77b0e6515760e98753052706e40a04145955a271c1498aa5145e0d2c2ae8aa90ef228bc279871703860ce429487c70f461f8403a85e707ba1b8c2b481448fdb1b3c26947e583aa0c341ae455d8aba165e2058a8a8abb0ce4279829d12ce07642f18717038614a43e487c70f961d2c3f087e90dc21b8c38086b70d721ad430d8617153e0adc0ae8a6d012a06ec0838a8b0aba070c06088d511a2165c3af87f10cae0d7417b830d133a0394098429d83861044161806f1d220a743e581a30e7202b23adc14709e6070c3e38e7500e205ca3a9c1d3016d0a4e1498aad138e03043a98a2f00ea179c0ee8e5f0eb6020420a8cbc8f4b396439b475b955a28bc2f3841b0eb51e6600482d28eb7189c3158e551b1a17d41238a6d1a8e02f414c809104ca357a3abc02d00f91d4e5568aa90bc20a4c5178753082e363415b8e8514d91d4e4e38a2f00ea259c04082c319210f663ad881285270a4c4b383ab88062a2a149c1db07fa095205cc3fd0171095604b80bc81830eac1ec87ed154a13c40e187a505260eac0608339068a28bc5408075028e05cc3a987571cea1e2c39c87c70a521bdc18d825504d6095c53685fb055a021c04a80ad12cd0f6e1ff8a8a87572ab473187a50fca0a4a0a2c717038613cc29487c70fc21e8c73a80750bce3b141ee817302ee0f6c37186b70d721ad40a284570cae1fc43cc83aa9cc71fb45528aad06720ff47318eb912ce072473989c706863b565178a810d763b1638b84ef0bce3b0e79485289ce71fb455281c90e2e0ce427985290f8e1f2c73a87391ce601bc5174e739ce605ca75cc4190525398e4fb8eb907fa03043f68aa5155a1c5c19c81d906ba13bc7318343145e2a0413582830d761b8440888090f9a1e2c29481990635398e3f68aa5155a13bc4fb82930182089411887170672271c0e185290f921f1c3c38e750fc228bc1a580751cc60acc141817314da1b840d081490bf61bfc54f8e6105be0ba453b4e938b1208723f2ca2f0bce1f946c647ed8fda1e945f182930fda1f9451747ed882a0a4a286c1d10a1a14ca3f2c9f705661f8e72a8a6c8f4b0a4c3bcc3fd1c5d1cee0a984d08df7164c1ca461f8292139c35c84b68c331004545429d83863a4a11cc2390c35090635d881d0be2095c3f1877b0f16090414e43a381ca05c2149c3a305260f661a489c6852727dc5548f17151616942008a2f0bca01d427e87ed0e760a4c4b381c101610a4e517834515020ce44fb8aa91e2e179454585a5080213f43f287790526095c53682550fc61dec1ec82ad0c06170c6ce44fd8c3e1bec30c43a393ee2aa454585a508020ce455687150bc23c5c30f87ed0fca1f343d287e109fa271c1d18aa509de1b8435d834315010e8e54589f7155210042d28aad1e2e178438a861f0fda1f343d287e50fc213f44e3873b0fce1e7c19c81d107461b843808ec51d850e8e26a84f50a662a4c24f899d082e0e8c4b383d3038a02c227ecaa9155a178438a8401067213ec37086b30e021aec7618a8102ba28bc03a83dd07b60dcc1d28a9309a213f455281c30a513b162808d9887b3021c04a8a6d0be2095c14e40c181820d241ec4ead812a0ab2749ce911a7b39dc0b94749812a3c3a1ecc9c707b22a9454584f107b22a944e3874901812a662b785c08e93070c3a483ff0a491d260e183390f8e39d41a28a2f1502051c03a81728e6b0174041459f878e3212285c1731cee14a21ecc9c70a160f6424f8d3c87b3075c06089f70672167c4b381c11d6a1d242998a8b093e0ff454982950e6a39d43d1807106e605cc1ec814302920e9454f86c309a11d260e084ff153e01c40a481730eae1ce454584030161167e0eb8749018214245498a8b06e627dc2cf8417172a3aa47588d7f1aee0f3c642459f9e2e2aa420d8e550b3d142e4e3850b1532259c4fb8eb5172a3ac40388b5c9a7b13dc5494a9989aa235e0ed8749882e14ca285c9c7133a1d244b389f70182142c7568be68a1726744e3850902022a4c072850a8e93076c4fb80c10672234c3a4853308362aa478b8be68e9306fc28484ff15262a7c0728149026a05c473a874891a70bdc1ae450b92ce271c0388a2f01020afc62c423999aa14aa060c239155a3a4c11c84d501822ab40e8853313ee105c4b38a2f057e))) (q (ReplayFast.packedGroup 6 0x14ec5b687d90e82196471f86d31ca516660ef87b10e4e1eac3b587f10f821f0c32c86570b32177c29d43a783be0e9c3d887450ed638fc03a87c2874f3e3c0ef8631018a0d9c214842b08f212c41ca83b1185630d42be84b3189a0edc1d38c3f0a7614b43a08f790a251fd672281670fea1d0c71f4f9b8b9e09f412d4f9985c2087a7cbc6c50ddd3e565b98c55175a0a3c5124f9385c20b4a7c8c5e115693e365c58c5318a2156c7c88b6e81d703ac32b842902523e327c8cba91f1f18c406281df051e1fe43e181290ec21d9c3d587d90852195c7c6c4790d2612aa7c5ceb31c953cb63478f2c9f1300ac0fc4f8780462d8a7c2c01501053e0e00a807e9f0315bc31f86ab0cd93dfe064863908551e0e16687830eb93df62348a2e9ef714fc2a786669ef3058471f4f77801e01fa7bac0091ee7005403e4e45889e18c472245ab8afa18341cd85aa9ee31aac2de45978b2e07da7b7c52d08393db62ed806704d11cae3af81f38ec207ca0a5c14b0d7a1caa75bc3191d6d3dae2c9804b04413da6007807c9ecf120c1ca438d8afa0e327b2c4b91cdd3d8e2ba837c9ec314b425343858aea0e127afc63f0ccd0e1623883849c3300d470c4f5d8fbe17a27adc0370af20e0a7acc56f0cd93d5e02d82609c6f009c0758e3703ed3d562418f538b0e0e527a8c7d90ecd3d3e7078f389d8717c47614ec988323b227a6c34d0d761f4a324c5bb0c49191632486449e971aec37041f1804e07c2395c2bd0e553d2633b86969e8f1c3c3124f4583aa0d527a1c15d0d9e133a7a0c0910126007279fc1470d760c6279ec1dd0a653cee0e087c50f961cbc39c816301513ce60e4840d0a553cde33e811305bd3cd60ec8f33861e0d72798ce031abd28f61a0833f147936d627981728fa32f64600823317311e262958cc70f121f4269ec1c30292137469ccd3d1e3d344e17e8db49a071e2c0a24cc785fa043433c82de98df31bc14782891a1931be647828318dd319e6638c810506319a663c28f0512340a52bcc970502344a4decd391b3a0a0466349b5936a295c26e89bc936b136c27989b49e5f3b340f584d300c6055c133855100393cb609284909c271ae47094ddb8cee1a626dac10d1e51036665a880b1b6a0f546ed40d581b203540dd43a18b4a0e82795c42f0959274e27784f109b2274a69ac2891a693ca638d8779838e1de2793c005001e020a78cc15103753c5e28085329e0f054419a4efb8c0a02841fc4ef39a0a320c13a8d4a849f16f41274e63868e398a76ac1511da51716320866c8b87170c29e85c49d7b235472ece0f0159204e0e48813015d0b3e72e8157059d2aa63028aa89cbb397475e82d09d9f17641334ec58386101446a4ec3857a186a75ec649099d39063858e4105e13a6e27581c71d353ae627586bb1d7a3c9c7484e9b9e3e3c9c36f4e7b888211da709c7171d852ab61b7836d09992aa605082ae954b069c0574a9f8e2a07042f1806f1de52a060db83f694ef0c041ae4a2f827a04021ecc3d90dbd259e0db84d0873f02841cf423f840e165412840b9817208fc747896693ef074429949c79e4e3c7a1d5c1b7017908fe1d5823e933b360c6bb48d18a7e153c33647e38aee07fa11fce9b047d1eee072816e8eb715dc336459791a20d8211fce1312ce271c51780b915520d6c0ea899d035e0d5c74e8aa50a361d6c11f85970f921f143c387bb0fc60bdc05c8351011a0ae44fb830114ee04343978149028e2a7c54086cf06660b2416e86730bf21c423ddc75b01723a7455285970f961ce43dd459791aa2ab42cb8524945f271c4b3823f145e01bc161808119111e0603c8e7a8e4b042c08482cb0f021c92060c14701813ad60a6814f003908fe11f8e9b83b202e41ad40c1867e030274bc10d0265038e2d280e29cc7054476741358a563c4c09a423f847e384e05c872c9b7b09147764203848a080a549c3bd1afd1a1e343871095171b2419986458c8a1c42536c0331c291d6e05c81c91d3a2a92379c71f0ec207e211fc23f01723a7211fca930de627dc4e38aa509e2259c03881c101720d6c1ab81b305ee36f45368e2b040e3ad411f4737867e1d6a11fc0b10e6e1dc4545823e9b7b0ae405887390f961492549c6f313ee271c55284f112ce01c405c8aa9058a1c747098f0113391bce552841d138e259c05c835b06ae06cc3798a6d1c56091c78246f38fca267405c8357060229dc086834f05ee0d6c0d784f1011a2a4c5568dbd0292051c54f8a810d863b4c37786f31cba190428184d30cda0f842db86249b7b146c0e0872f0f8a1492549ca77021a1c5c3bd48d589e61c5c2944619811a02ba2cbc0b909aa137437986c3153d0f6e3868334828b051c060c6bb063502e60a28619039a03041fe80b9031e165c1ed80c08b2f14cc55240c18b2e051430c81cd01820ce41a483430fca2ab45178a81133a1aec549818f0a6623545524a938c3202fc2cbc6190b2e106c55280c1028a0ce41a483430fca2ab45178a81133a1aec46ac1c71d8918664b383ab12ce235430c4a8b8b2a3c1246ac14503a20d245568a2f11aa14cc0c785e700e632f246ac4150b2d18664b3861915491e9607a80f1003918660e4814506720d241a18ed51559165e554861911aa1e944b381450b2e2aa451782b714da2a2c0e88533031e3a5a545c7a512ce105c2cb48d58f4a) (q (ReplayFast.packedGroup 6 0x15ac047806b07120514164803b000609d43e187610ed21d9c3ba87ab0e861f642158e3f0cb2195c0b181690e261ae4370881110121e3c3c58eb7096d00ee3188443003e001c72585370ec205a43d5842b09620ec423283c31861000e00f808f0b5215ac211844300d60e240ef863106ce039c3e187f90ec21da43b387ab0e861f6421584291c7e196432b851d021e05940b181690e261ae433b86e1101e20443dc878f090212dc0298003007606b42328afa81cf051400f808f0b5215ac211844300d60e240208031006a001c07381f90e8638fc31a8267063a119477141f98ad61da42ee842d181d051600f808f0b52108c0358007028a0a3c0fc80e7851e039a0fcc4651899051600f856b08860e240ef86310f861fe43b087690ece1db43bf87ab0e861f6421584291c7e196432b851d021e05940b181690d721c4c33b80c7059a0b2c1a682fd1c6a04cc3a387850f161ed439787d31e6e0514240829b0afe08a40f2c03f041d031e2328bf480d7023c2d4856b008218c42118443006a007c003806b05022de2035c1f90ec21eac21584b107622e14259806a811f01042d48423000e00d431880c501922dec2b5801f011e07e43b387d9088615ac32c8b8d0dae01aa047c28b04ea2dfc2168b76808316a42118035018e01040628b85078201ae2328b888083108c2d480c70c62110c01b8035003e00140208b75170a077c2b58053011e1d84035408f8a8e171c1b387ab0ebe1c7c2148479071611ea035ce4b1719010621185a9018e00dc03585a9084601040f285c70c62110c00f83670ad60e240478e4b0a6e3e2c3b0876702ca1dfc3d5875f0fb20b34165842b0852196432b86bd02260bf428e86d50266182c6818746811f16a42b58423008207942e386310886007c1b3847d0f861fe43b087690ece1dfc3d5875f0e861f6416584291c7e196432b82fd011e0594389857d1c6901062cc825b0ad600dc0208259018e151c2e38631088600f400f83670f621fdc3ae84290cae1a4c047857d071617240fb82230b8231422e4c7610e3e014c61a408f800a151c23c8395018e30841e0808e8b33096c01b804104b21dac3e1847d85022faa12dc037018e01aa12cc1df1755010606380370082077c035c20d174101062b185c70c620d9c020806b0ebd0106020801f0ac61fd42a7803700121d840888b93172e16645cd420d878216aa088c28f0f8501ae00f80c70a8e18c42218037000a0d9c3d5842908f20e54035871f0716308423e808f88ca309a035c053174201ac29b4041803e158c3fa85c70c62110c1b381e304fa023c020875e811f09f40f187610f86023a020c05103c61dd412d804104b1031e01b80c71756023e01b85c880830d9c3d5871f085610a4088808f041a0e2c733878d0081031e2e582c9003e00d422185db0b8e18c41b381df0ad618242ee80c5018e1d843b38ae915ce2e345bb87750ebe1f6414788190fe6096c32c86570be61aec38986750fae1e3418c45cb806a172c30480c9018a2dea304c4430ad6001400f86310bb617743b387d90cae196438981df0b8e0d9c3b0875f0f56151c21584290a3a11e435c83950c120f5c305863588ca2f42305c67b03be01443f9871f06a217cc088808f041a0e2c39487088c132f54615805107161c7a2eece4b03f209d45ea45cb806e2eac2e4c3d70b5711945d345a9803e00d45c780c5006e2eb4211844318aa14dc0b48465189d0e2614583888a6f38e4725447d889e18c40628169096638fc21587ab0e7d11ee1ca8b82885b0c741334423807a0df21d3c6c309950e260b38e3903f10dee2a3821c81cf077c2278631018a05a471f873f0e821eac3b3842b0f8612c42598275186a2f54027c5db076100f60188037006a007c0038005083e14f42ad853f0aea0dec2b883a70bba113c0628c5318aa3a9473c8b0516e62c0c1478e4b0ec21da43b287210e861f7c02785390a6e18d42118637079e310429683c3186e0ec425f83df07c230b41c7803d0076039c0b0816502c614640d686d30c11039e07381291f19013e72587630e461d843d580c5009e31041da8c37076212c42168479072a30b477d85ab044608a410e8bc0809f392c3b187230ed21d0c3b087ab03be2c0c58280c506ce14b41e18c37076212fc1ef83e1096230b4216857d08fa11ec23c875f094a129c2e485cb0d2604a4073816502c61c443548c05046a16b42d483890c161c7c3ea804f035918262f4860b0c121f522eec5dd17153e3629d87108bbb0d9c5c68b75171e2d540ef8631088e2e2472587610ec61c8c7c78f8d078617745c24f8d8a7e0f0c5c283b109823e327c7c23316f117762ad860d170e0f7c5c1857d0bba1d7a7c6c55b079e2e1c1ef83e30a5a2e0c2be85a90d261a542578b7d1ef304fc729c13903751c9e28881530a31177e0a984d28a7712bc34184a6874f00240038f8d074e14ea2ccc31d05a914ee2a0853f171a2dd45c78b550c62392c3b087670eea1eac3ec881916fe14ec5bd8f7f09620ec41e18b848a770b5418a831d1f362dda1d3c53f0ab614f400f8007000a03147ca8631074e2eac5ab853b0f621eac3a287f1175618c471f8659103605843698ba70a3214b41e78ba28a7710ac25883b107862e821d3c631018a0d9c0ef83a716e21664214842b08f212c41ca83b116ca2d9c2be85cd0966) (ReplayFast.packedGroup 6 0x286e15e8a1a9377283c15e8946837b06f40aa479994b226ec3aa8a3e837b06f418780b90b42288a220c1891ee603f21e0c18f01010b2e06a8440837b15cc29e8eb103fa00141a982cb043a3afc0de42cb85963ac472d83c1058a168c4aa42cb8a7a15cc0fe8005060a087c75f89d8837b275c15e8773127105560aa8b03037a0d5a0fcc2cb0a5506f60fc81bc841f119c25741f98aee15bc5d441bd8e1a1bbc1078b7b050e308438686ef041e2dec3cc828705ee184c308830f1d3a0d6c18081bd180a298452d8a3903f214aa612c6790d39308e6118d1f077e3472611c3bb07a2349a0fcc7c90cf207e23ccc2870f3230866028a5e8f330a1c3cc8c058db22eb25bdc20f16f62f065c1835b0e5a07640404b7b945a184c68c89e39d3a0d6c0ec841c8f333a3c4f1420f8e1a1bbc2a0853f0ae62f041078289050e09c465087991ab5083e38686ef16f6083c6024c0d9dce14aa602c57318a52f062b98bc105120a1c7588ca0978315cc1ad81d916f6314c36c89e314bd2dee2b98c0c93c7278c16289568f33016c304870d06b61cb418081af03b201ec3cc83328c2f1c6430b4b0382aa26e45d546178cf2185c34e87e78ffa1f9a51ec7cb0fd2185a506c6af0b8526e62b98c5082ab05541ab492b93be0f064f085a113b505562ca853f125605544a1828704e20f045c189b919fd0f060aa892b12860a1c144853f0e1a15e40fd83c1141a0f8451e8c9d0776326a506c2870512283458183c719352836506805b00fe020c1328095039a02f21e0c271050e0a2429f8b610c122f220aac92b0b2a14fc0aa83c10aee346c5c1826d1a0226e602d8265054609321e0c1551256165429f870d0dde0f0468d8b830af609b4680860916f609321e0c1fb078226e451e8c0f172f0a145b849b9981e2e5c30a8c3e878314fc607828504da2f543048b7082ab24ac2ca89b907820554126433180b601fa0aac5410a7e14f4386833105c20b4c008815504420a8c19a43c1937216541268d1b0a8214fc4a58d010782344418b8a2096f71c340188b7b141926e62bc857703f6303c5168615137230fc1f08a3d183a30d41de8b70976b373c6ef83bd199128f62a0853f0e1a283402d8265010601fc1528151016a28f24dcc70d0dde26e251ec3331e320b8c06982d2941b0cd47838159010526e65188a21067e1cb44d7492b9256283430789b9045a28b4143827119f628f467f49b98e1a26e44ef86ef050e15d468a83bb078e345c1f08d18941b24ac5d549b9941a277a495c70d0aee1bbc2bc892b0c1e2ed414389d914be26e411686d9178235141ea8eb118e92ed6495860f0e1a15dc3778943051228341168bb5147a3ac463b4a0d8bce28324a1c60f145924ae38685770dde24ac607894305822e5a4a1cb970e5a250a495cc0f13b2165475f870d0aee1bbc4ec8bc112552f4608787789783150429f870d147a0cc419a82e101ae0b4a5cbcaab06821cb44e24b8397060a1c1428c70970731a41448d1a947b14fc29e8a3c92870b0c1ad81d912860d044944b7f839a02da5bdc2a308f526e639689b896072c0c143828519792c0e64f82891b5528f6151821d001e0992198c70d06620ccc151806304c9252e151826292570d6c39689b9058a0764495894b067e255a4dcc9b9147a297a09ac1c7026913ae22484ea80771c4c01d47f58ac61fd226dc4db1c2526f663789bc95f7070c6da4ae78e2e3a6a571c1c51d2d090619e82408ef710343bd4675838619d231ac1c90c69052626e814895c3009c0fb45a98abe16a2088c1df0221207615b881c93ab1c6c40b48d580563e1a403c33f1e7d1fae0e88f168faf070c46a47c383c61faa3dac1df0f851e3e04b8ec88f1b15e47574165889e059211bc7d1046208dc5d4477f89720ec23b6cd5f04c1040e70e81028ec7160c2c287108ebb19e416e4747849615cc128474180b6015c156473f802a002405a818500f91cbe2a585430b791cae622839b18491ca60da81b10321011602281ba8e47114422b8cf28dc31c8c3708c150736306a391c6e118211bee6d78db10dae36b2370c6e1187a0e6461146e1873a0e5c61446d59dae087c08b8f088d73191416a467b812e06ea33ac4dd1e3d195e2ed80670a0e0ec231bc5fd0ab118d615e808d08223974748460b80ca13041d8460980b6099a2f9c70d0dd915760e5855d00f201dc2eece0b028105260a485c88b97070c0b845c9838605ca2d5c71b1bb5059601381648b530e647864599858a02ba2cbc0271c7207da2bfc577048602122b0c71b1a7914de0ef87c31d161faa293c5a70cad13ae0b586db02c912de7a881f68903077c2e8826b0e5511f6015859688f7016c132442d831237e21e0c2e105a10e264ea8ae109ba2b8a1bcc0230ac20a0411981f486cf335430d42cd8ada3e220b2c63102ca38fa165cee70d3908360b0820c859318cc32c429b801210ea12dc46506f909660078e56841f1b64518420d8da6145201bc037100d07e63fe869c835b15dc757416586f219620b1c03304090516047852881cf03143188730811f335430e406b83aa0c441ae404180961bea01dc51b09d619542938ee70d31000e21185a90082000c01b803516ea03143188443003e001c0358ba1076212c421587b10e8a00ea035c037041900ee71f81690b55000e02085a90c62108c221801f03be)))) (q (q (ReplayFast.packedGroup 6 0x1dbc1638bb71822304c0f28bca858f00ac0fa87650efa0b1c1dd8bb905322f3a4d6cf2b095d1f0e2a28b03054d17762a285430bb91dd62a28d5f054d1dbe5df8bd5186a30ac0f2c29903ca1dbc3e141f38b020e3a0f7c2230a7e07bc14b847b1abe0f941f08a2303e6183c29bcc330776306c018837f077e1194625448188ca386c22e8cf3018a37a20f9c55b17aa30ac6288c3506c615f41cc8c1d0aea00c41bf8c5508ba311c318848083df07bc12682230a7e156c4d683e507c207cc23d8a150eea2f546158c51186a0e6460e85751c36315429b8b8c83e70f84103855b054607cc3bac60f17a630cc3e187750ec207d401580271836386c5c541f387c2156c50e8c350f861dd40f949ad935a30fa153c107054e07bc7128c9c999f04941794c9d820e0a9c5168e27193928f674a866a902f1c6440b4a17805607da153c177020e14fc50b828304d60a9a50bca17145928765ea82a3177d285e50b828301023a5464d4a178446150429f855b193a09ac161808102c21cb47018e95039e063c0c4860906ba333c6b0830105a23554061896909ea165a509cf5d0ec926b63078c3c8f0b072429580a99c1e02a20f2c58103c905de64b81771809142e3c282de863f035c18f4177820e05dc13582830a7e0a9e302847b17a905de64b8c5302ed06660c788d682ef28b464b81d906b60ce44ec8069057605dc1a483450c0a26b450b8a130e3a070c20284f1028e142a0bbc9d90576041c1198c970a7a17ac0bb8605135a287450b87150bc23b142028a3c82ef07641ad807702fa248c0ec8b03012a0a9c798417582ea06640bb4c9f804e07d250cca1912a505c60d08170854f1c343878d15054d325e4a98a1912a60b04162894692a7254c4fa4a19945a0afc4b2495393b20b0c49e493f93b60b0c49f4945927625144ef89530572286263cc6051ab509666ab82c3193d06f623c84ac82ab12bc256845b0921041e08381bd02aa14fc29e870f1b620d7458181b103aa325c3a382590ae629a4151894b04ca0c7400782f1044109663a3870f04a615dc358825918f236d464f821119c936d616182b71aae08444ac4d578172249417e895c84b314fc29e870f054609644a54c979606181449d4259863a09641324c7998f2325c1378d5698f30a241388c789b63041c610c35d1606308264fc0b914ea0bf44cd4047808e087a115c22b172129a65348c9e9b5f11941bf498980b226224a0c05d00fd24ee4a082c3056e0b0449d4dad94ca0adc5444a6f9b5a27fc1598a6e9b5b0adc16089e69abf025c7344cf782ba0cda614c03114212b362f38acc820f30a408381bd02aa14fc1a987730c0a33da6adc04b043934765c8822d175134560238d1499ef11ec52c4ca18062020a614cc2903792b8e33c8e3315c5327e680826f18e131be04c8c6e985333dc6144a69851209c46314a59975609c45c94a378e1a29624f4c6790075041e51b81bd020e314c61442a9836e327c154495b82ba054c1a5494193d22504159895a93d30ad415f89e892e701242458394863f0c7c16a41fb93fe0afc4b94107946e05542bb81bd0a86150429f870d14d207ec6148d1d06a61f94180830f0ee602cc650860508f628440dd83371546041c19c870d1ab60d2c37684d50172271453f871b0ea9356e03b8e0d095934760aa81bd146e30a41a9825499cb259415a8a6a9853259415a860514d529a67588c0514d22504159860512b529a615a82bf0c0a27a251bc155037a28dc17b8c2906a61f941808cf718a609541fe82b70c0a299405c8a63132633945344d17950e27042b08a8499ef0adc161860512b1339633c81c70e3a16840fc4c53882e3352614c155037a0c3c51b4c2399ca1c8c67b4a3785820adc1618eb106a61dcc302893a93af387c0dd41bd837a28b24c7c71b0f33071c29541bd837a1e6468b835d160607544c785b904962e644dd82111851263e581860512891b5638686d51ab6087a4c4c17d00f525164eb82bb058a2512220c02d0881252608687789247276415d8a0e8f3334742b7859502aa0d4c17b81bd141a0c34180830f124609541fe841707ca12bc2568bab0c221e644c4894918a5262619c870d0e1e0d241a286ed09aa116c2488107145626bc3aa8a20929339fc0e381f90cf2287a3ccc98f146e04343cc49238ae2165405c87191756184c6af860512920f8433c869d10021d3c4c489230a5a308a4c4c2bd15c62622491c92312a2071c0fc4d5f8c262e8a6adc0051421349e2d080b89a3b06f468bcbab0c1e2ea268ac2e7043d34462f08a4c93af24e415e89d69a0711947424a1180b205f4041494994220af44a44cfb93b60b144a64cd583b6095264fc32300c6357a4dcc32304cd06f60de8a2c92871c6c0fc41bd837a2c0c64e41bd837a184c4a1857313720c3c1868301193a02e464f898a99430b4c168831f01a7034c0dd4c9f987a287c689841714551e6619c870d012e02f420b85e114c21bb41a4834509aa1e6264ec6051375326e2f08a3098eb06340804c6f80b60aa2629c5e1132130b678a852a93733ac44ec82bb058a283c72d89469287250c0dec1bd137130a605c898b05fa287a613c35d1843073c0404c0583b21dca5bdc1b9016d06f60de8a2c94b3142437641bd837a2962581c1d906b929662bb85730e1e1ac405c8c550d2a300a51fc6bd1e41) (q (ReplayFast.packedGroup 6 0x9e46fa8d529d03352c6b982771a09387612b8c7c9abb070c6a34d1b895e387425642398e3a08e2651cca31aba09d468d4e5781aa10ea71cc00b002e020a11cc4050bca08e2718c7c30b42023a716c5a10c3933be677844b19c532d67408cd686cf0d9c29247bb837e1eea3c1ceef0f063b4a219c4af086612b22d5c71b181a16aa466c5d504d2233402f81ba9017140c37640d9996a036440583d707a636da707c487024d36c623484ae874713e41d14cfb8e263a32663c5e11e951cee280873a987b094c173824c96f7379c2968df095f707247074a9d8fc21b72054c0a90a5129fe06d843e94eb13fc37641f3807e07ca3acc1c90e3610340fc4393835e14ca026c393009905d63ac817493ab18544ea4a6b800a3da252cc70d0e1e395a4e3c4f3138d02ee0ed8097082e02ea466c063119928fe2f08df0938b271430a860f187d271661e861318a1256604b83f4927f024c02648cd8baa09a2465c56f1d3523262b88e9a8ebb06c45bd4755886a0932218c70f092210c41b786368d6b06c43aa46038caa372a21ac70d08690eae2d08c4a8553016402b81ba81c303841d582a9020e07541ae81ff06b604e40bb867502e105de15182a502ed07ee49f81fa8b373a540404285850a397472442a985520eac2cd42a981c2074c1d586b50c06025415480b68d6b03841d581070eba39f435a475d83a605c408380b7012207fc3ae42a996060d6c18182a88ebb29a435bc5d504c91ad60e981710bfa38e433aca5904d60a0c5ea464d80c606ea21aced704410eae3f280e0859f05e404140e18bf205c4070860513260adc4cd42b3835e0eaa070c0b915f6314c070416f89da2562070c5f901c205c453584350c0a041c3268aa31d1e0d1458182f71d2a0acc1a8870d0bd61c3c38d89c513ea233c4658a7f02de3a5c5488a750cf218dc32f8131059e2a72098c51b147e19d2070c5f901c210d455140e181c229ac21a86050bf205c415983510c9a271470189f51d2e2aac38d81c70a3617ac53f8a750d7619e43e987c509de3c7a070c17114d60acc21a8afb0bf205840ec835b06960c5419c8b0305ee1c6c0e3851b06a217ac46688c9155627d42798e971e3e04c453a87c90f8a038433c810d0f0e1ff43e98699198e1d7435a86b70ca638c264ec2fd14c529ae30284350bf229aa57dc4350c0a05c42fc8ce48df313cc67d8afa8c9b33940b8459b857e05c20b7c71b02dd10d605c86051b6205c42cd8e9716060bdc15b85eb0bca10d22cdc605193910d6531859b14c90a162ea826282df071c276895301ca3b9437c82850f8e068473a816e859f140c21a82cf0c9910c621884909c2700bc7114c67854638b252bcc6714ad2866151833692a71be40d080e51de908fe17e823e8583254c1608a18913307a40f3824a886f10dc32642ef86de0dac796889882430bc4177812104391e0e0ac82648eab06e405e423f838e383c773823e82e305c42fc8a2c847f1c6c11f4617835e0d6a0b8c60502e23274105c7e5131505c60b88e8b0c0a3cd464e417181723a2c0ec835b012e05c410584170a66063c05d420b9d1618140b88c9d1d2e082a0b8ce8b03b2025c0b88417017900ee0e3803a8b37100430b420b94561c647018e950bd6146c0e384050a561f1450f8a311c2628820b8c171041628aa16ec02d01f9082e38c8e8b03b20d6c19c8b0305ee18142f589af04160d1450f8a21021a13c43aa420b935e0ce41a583151462071c28d871909e6287c507888711163c7c098834f021a19e43e487c501c21e1c3fe87d305be0b7434e86b50d6e082c2cd87829d6f175423d4ea59dce1a6a0b8c6051d163a5c64e4131837e3c7c3e487c70e9639d40b881309d37160c2de4e9786022c0a31bc6010c6d3a2e3028db09cff1c4c32a86989cf33c4c0974e53801a00640414a7783ba3cca44fc1ed06de192c2ac4841860229dc3c4c2111c5908fe3c4823f184920fe41f88410ab1227644e889f0ab11be60e380e51e2a3b92218c431095d1b562d085a713bd0aa636a82a91ca51a7e6da898a8d371a7c37c869a9cef1bac3354e678e2e13bc2914e5d80be099272bc4d31c9706d424849bf81ca26fa4e3c9c71e9537fe2568dff095d38e623d8e3584ca017c05b4e33846608945de47798e2e1de24a4c949143d38c610587829c4f03142cb4e1d88ba12426ffc42f1e590a9e3898655054d29a66ff8a6895cf14b462746ff838e00ec32a86ff15cd041e2fc81069c2719e47a64e0f8e3614aa4d9c071136507960f280b892b33c5429242f5824a0bd249ec4d308b6146215fc93d057e0acc4ac493d927a0ad44f242b9928e276415c8a0e8227044c23f4df9938a03945484db5935e03945124db19376358615b82c312b1355618286b099f739dc78f4b7796ea09ac5bb4c9d92460b0415b89e48c2f168430b493f99f60b0449f4c118586257a0e6c1cd0cf52f3e06f847697730dcc27b8ca8971706847144a1d987a08cc5d14a158e361e260e387888f871c74295477d8e3a148a3bac37309ee0394671476f89fe1342371c5a1102d041e302810682ef0aa40dd41078a8a041c0bb828104d60a0c29f8bd508f62dc2163ce1d024d0a9e27a86e283df38c409941e59a26287a0bbca2d0c0a15141538c050eea14fc1f083e50a8a0a9c3e183fd014605dc11181070ab607bc23d8571048e) (ReplayFast.packedGroup 6 0x2d241d98b3a95c70ed41e38b3295733e4455c415782ae0072562c1b707da134a4bec2fd15c5249e201892692f7100c4be496f92f625bc562497b880610044bd4b0b8a3a2c2c200809712df10244b74b0b8a3a2b1404b840312f52c2604b840312f10fd61f983f50e1e2b760dc8490923306dc26948f78d86134a41ac63711ee20d420789189503147c28d8a9692cf0fcc1fa870d12cd25de26584cd0e1a2a023f6c15d0fd90e4e47b8403106905961fe83930a3e2b04200840315ba05944bb439389fe0e4c3b74b0787e60fdc2418391036e1b1c2694ad189121c4255eca5907e51b1e36386cb0ab11b6e2b584470db63c524b6cfb9166d24ce1fe8f3c83a3147428f83fd0a6636dc0e88933157625b44e683af00e213dc5848757162524ce28f840306e624cc27b8b3695670ff4558c1d70a651ea65a0839716711e9e04b83f88f2b15a43ca46159562100c4ba46138e1e0fac24845798a362aca293cad108022aca1bccee311ed029e7d983791602029c7d983cb079e385c0188b0888e700c402e807c86f3029c12d41658bf23a82053cb051f66029c58081650ae22bfa0b2c39b0a7a0594209837f000a2bcc7b38af882cb15e42ad803d06fe05946d783788827117457c4379888618c47da87b10f561dac3f883cb06f211b45894379804e149a0b2cdaf07962c72053cfb302ca15c4053841307fa18ac30683788827029c2b883fd164e18ac30a83798a3e146c55e8ac909263a12053c579014e2c841e78b06814f2b9405383cf164d05967d9857102ca2c2c2b883cf16a505967d985790ae22c7c5a9853f160a0de40b083cb076a2d3c5a38f650316063c5a58b15165e1b640b243799f6600c42bc8571163e2d4c582851b164a184c141837900fa028c20987a90ed61ed458a83cb169e11cc742437980ba0ed45a340a78a3618541bc80a70f4d3eee1e58b3a9f730f1c5a84fb7878a2d423cac44b06c21e547dac51d0a3e18c421247c195e20e7457f45278a4e1f027d9caf1078e2c021c6c51f07193ec628e851f018a109a3d3c4130f4e1d927d7c71d0a513eb636c85630bd13eae27f8f3c9f531a1438842df8ce61c3c16f8207055d013e033804e9f4f16d42d785589f4b1a0c3584fa38bf214cc0d983f89f0700247c14fa18016005c03f4f9f9bf60882496cba9128e01d44964ba980e201cc4d749b380e626ca5cfcba9173a0e645cf4f9d8bf638ac7c3cf8705553e6e2a3853f0b813e565468f8915053e3e46d8f891181275e4eb8e2a9f17003c04c821f1c553e2632a80b88c87191c32187109d9f0c947674f878132099a7c2c24902093dce2c4821e9ed31abc25a463b8c7a18ec388466f848e3bb207dc1c1068201bc0b940f38aee19ba04ec0f301f602727aec5a11ea33644382869c8cff1a0433f855883b7076c1ae4f499cbe12b2099c1c502653bc638e8ef09e431c642088ef10f921f2c3fe87e90d2e1c1430e4ef1839210442954a0186923a3a071c5f1011a038a4fdca0113f5163e2c787109dbb1d8c2de4cdd99ba170a76ac13d1cbd39e60208605055d391607a80f1013a06ec0a787a490ef3bd443b4e3d8b4227d2158c1e9056138b676682b08fcf16842f887e71e91364638c8e2c9afb04640a0424f83d215342a281e7049d337612585890b79224e44988950039280e66e8d7b1b36115c66c47e78fce1872500ca030b42280266dcd911afa113466d4035806a0dfa71bc70d0c4938c638c840b1c6138ce2da85af1c0938062d885b71c0903be2b6844d018a38da074c0ef000203a2506c2471419359e1ae81b31c55051638e81c3028933462c18f7082db05a40b68cd09acb169427e41658ad605926adc5631c891fd601087f484830adc12044d789ae38f213aca6904e91dbe361876e929717544a54ccf8d1e333a2c9c5931ab5329e1a38ed481c7103c0714725821a1c92652cd650732359a63cc58d18f10ede65383b7078e0f3c1da8ca49b6f076c2994cfd838e39e2651cc63194509d667e8ef11c0209d46484d818b0615c42df4cb7921a2454210890498c7318c6c043b7996e0edc1e48db6996f32b41d98cb698c70a4413d828d18c536066c08c6904ee31ea6c0c28f1c6533e64ff840513f928262008a0898c3318413c8cf8996b3c8465a8edc99bb360466e845119a5360622a84531b011cae3958c389e7f025405b4f178b1a086a1b3c71d06cd30066008f169de333f413b8e0082df070c072816e9c6709f41488cfe972709f41478b92845331445d58229177d2d965b2839916dd2b4e2d385a515a531ce145827318e51cc601f87309a3b382c7784c019c6634725dec56b1b3d08be5de8ba9172208bc5cc4bbd980208d41138bbc98033cfc6004f4d8b1a087279fc2291765015601f81e100aa1cc278bcbe91e2e2e5279bcbe9046a2e52798cbe717ba3cae1dc8be09e433b7422784571af13c7e0048f849e2f08a45d84f158c621962789cbeb172a09dc5e14f0d97ba2f8c1cb8bde9e133cb42564f0797c62fa41ce8bdc9deb2fa45ef839917b93b9625784a502361242771c3ff08022462764c5fd1cde2562762c5090a653a6e15186b694ff192c53f41f78ace07da746c5651a453a060e182389aa7354c7404d519a1a354413b8d9c9d1729a40b84df3876a0f1c6ba4d4d9a9a09dc6834d539be6354c1398d0e9a97352c13e8d729beb))) (q (ReplayFast.packedGroup 6 0x2a8c20389648f7f1a0c3dbc68f06251ece0d982ae8f531d04041447d8ada11f23cfc095055d108e211837e87ef025c2fc841907ed0e8620587c30f921e7c20583a08edf0ce463b8cbb1be91cce19c873304fe2e0a399c7ff1a1e0a2c64842f58d1e0bd2398c4b914fd1c560ea8d7c84fb36a413e8c988e0f035425c845b1cae1974243854f0e0d1bf64d9894c86f70ec437e837a8e0f182c0dd47038bae12fc1d846fd809e0e7a260c5490a8216f20bdc4c102f6144a01ec03d07aa2fba063c21f1da2010c156403d807a0f5c06346638ae2096a01ec3c307ae00f232ec4b9087d00f61be837f0a7e2fd45f88007007a1dfc5f9463d861a3d120a2c405028906762a485410b8102c632282d6815702ac0ce80b08c4702045ae4615856a023405646138e2a331a306c1d9068a0d6a13ec27d1ab114ce130805f80be193214fc2c5041202342f8829f0e6602ba113c22717b114be15e85f1011f1c747788411011d0a560e082948a4f12ec21c450b8a8e153c16a812089f313e46648caf078e32fa1e6c3cd079632b227cc4f907920f546f344f99b9e0f3c6df44e18b6616e42ac42c7858e06ea25bc70b092109ce638827318fd12d62a685450b7907e61e381f8891f17942f38ad488b314f41ca442f8a8e14fc2de42b183d60ac220fc57109690fc6775862487df10544fb43d9876e14b406c43af802a001c07e41f986e220541e483c51989066e3558a9882db1c6c2d382fb041230940fc87fb0336142a0b5c16d18b205ac64141e183c21cc21d1c56b096e3c521cec0c5089e18c4215439b8142164a1c9c4e110190e461a28ed286f306c41ae43558f7e1eda0f8c6630cba15620d5c1c31a71055e0ad8156833f1f942e0416583b20d5205dc56f0b79029e05381ab08ce029c0cf81650176146c31d85f90a4d067e0d5819f02ca02ec053851b07fa07c41bc846712020e4c31b8b07075a1564345839107390e4e28d81650176029c0d5846707fa15bc314852686f30dbc1b6836b157907c60d581650176029c28e851b08ce2b3a0d5c51d0a36059454d819f07fa06ac4bb848312cd06ae0cf8165035606dc1f783910e16121426741ab875a067c05383fd073a06ac385870d0c7a07c400585451c2e29ca0f8c36d014e15642ba8a728357029c0cf81ab07fa0e741d6836d03e215642ba837883e3059405d851b03e224020d5c63f099e06d40d541f1833e0ff421784cf036a184c1cd41d7860a3b2a0e8c1f1004e030c759419f95020596053893308ce059405d851f07fa067c66a8974833f147c05d8165014618520b2c933014e119c49980a70a5e126473b835a817705941fe80bb033e1a4c22181d10a66075c25541d183a2067c05d851d0a3e0ff427f8e2f15ae100455d4333901e1ff473f41ef86720bdc74f41d182ca1a4c493415d82ba1b3c19941a586223d120cfc0bb1501059605d8a810176110c053851f07fa07bc3f58165033e06942558ab308022b6c2fc86290c7615bc27f8666834b02ec053851f07fa128c35584010c52269a0cfc0bb014e110c7b1812909561aac3e04165814e110c7b1864f0e0606940cf86fd0a3e2afc4e684a30d5a2684072839302ca2b0427f81d087270e8c19c8e9e83df02ec28e851f15b22aec28e80bb0a3e0ff405386ab0c52100456b40bb8a3a02ec04b81ef07260ebc24c897b158d0ebe28e851b12f2100c56143938a3614740f78393158607bc05d83930a3a146c584439387260ff405d81b30a66135434981ef0372029c32787070dfa0ebc2ca869710021ecc3d483d9072e2bca1ecc56f0c9e116420f84910e1638bc76e43af81760ff40f7862916150e4e05d81b307fa14cc34981ef012e110c053851d07e2122431d87110dca199c2b7862312dd07be05d81b30886029c1fe81ef093214cc27f866a83df0ebc1fe80bb07220f641f983ad06da1a2c053863b012e110c053851b07fa3d8c1c985590ade07bc311897108122b221ecc70b091e2b121c8c09703720ff438883d906d60e441f6851b07262c7c36343d98922130c1f943af8176025c0dc80a70e1e0fc41f7849106de18fc1ec8499075d0f6638780bb03720fc424880a70c7e0dbc1f78097036e110c1d7876f163e199a1d7c5f90a362c7c41a439b95a20fe21bcca8512d902ee1ec80bb0886029c7b18b1507361a8c3558a73075e0db405384431ec6146c2fc83eb06f207bc5648a850c1a13e21cdc0a708863d8c58a83d90176146c257811b15be17e41cd88cb0c262b2425c8b2095bf02ec58a83fd07f21224539ca8514e513e65a884b90c2638345a68b3b089a0f2458b802d16190f6624c8443014e2b7c33543a389f20f641d14adf81760ff47d54a85878a3eea539c711097e25b2493c4430cd6029a3d4c51d150902ee05384431ec6147405d8a848c0315bc333439d8c020e441fc439b814e17e41f588cb03df1ea41ce839b166102ee22180bb03de029c4938f5915fd249e1ce8af083df147428d81ee8177147428d8ae3017607be24c8a9a817714740538a85017618ec28e85f908022b7a05dc0a70c7e02ec08d81ab8c2618ea05dc51d014e2a14320854f088612bc0d58e6f0176249a0d5c51d03560bdc17e8e4314e506ae053864f0e0e067c0d586fd03de1a62571c44316022b8c2a0837c964318347db8b3a8c1b0f1c3068b38963f029c2ba8b1595c6) (q (ReplayFast.packedGroup 6 0x244c44d871b1266218c500883307ee2a04458414b8172052c38d816d14022234499885682db052c05c80fd0e362a041fa84d70032003403f82ef080e3bfc2d5816c880f03f42a9854306d60dbc39687e50a260d6c33681b10de212dc25442ef86720d2455d882882db006c0098019001a221441282ef10da101c447816d112516ae77e8019062a154413485ab1152209c4378679086222b22d5c25707ee208c47282091a7e31cc63043f7880e072457d80730f961ce430a43f5912e24cc74a885e8297052c07e8903150222cc00c83150aa209a42a9854306d2152c006836d07ee20dc47c8373113a01fc0398e1c82271084089414b8b5602e407e836b06da0dbc0a589051236245426b890d083a0fd20a5ca81123a0d3405c869b0a3a1af40a588e31166239c41b8709057a10243f48d9111f1052e35e851d150224741a680b906d60db426c84050a461f340a587d50bd610741f9414b8cee19e4454814b11c91a6e07e88ff122622c441984e9080a148c04682bd03923c8a2d5c0fd06d60dbc04b870f1dc90eae4d9833c86b319b4377433d86da0dbc26987270995067e6f58dc9089637c207ec0b9033e25bc07e419f833e0d6446380fd092e23cc19e836d081a102c41883f712190cf60cf80fd092e23844798359118e2a04457816d0fca21e207ec359118e0dac1b783ab1e5a03f419e884507fa1c6c6898557105629fc043878500e6223a2abc36d07ed10c62d382fb0eb10cf61b583ab06da0dbc1fa40fd86d60dbc1d5836d07ea0dac1b783ab1e5a0d64463871b067a006c1b4800d07fa16ac3a7843111a6155c3e487fd0d36193c23b87e70de20d2407e47e786d60db41b7870b0e1a2b6a2abc98f15f6207a218c5570a860dac1b681b1036610c41fd474f8e5e0dac1b783ab1e5a004c2a1854b001a2a041108b031c2a0934189469b8d321a6c33c88de8b570dac1d58359067a155c2a1850f083a27342188e530eb90eae256835995b2067c24988f3121a168419e8509092623cc397874f06da0eac619419f8b56127c46387e706b216ac24f8895033e235e2fc8624912b0da41b5872f105f107437047e786b21f9c4178afb0f961ce40e4889500e6185454088ac8fcf101c417435986b216ac24f88c68f07038431243598e3616ac0e98677067a1d3c54083590fce3a5446288571176229c487813086b3154c00d8551068a1e0c1ac830305a5025e1b5836d012d1f9e1a6835111551d3e28183a68b5716ac006801b01fa1d3c0de833d06d20dbc28484770c9e22f43f388d710511f9e5408ad9114e233c15e87e68e9f0cf41fe874f118e20062848f3c8b570cf44228aa30b560ff428688c70e9f1d3c20388288e9f0ff41b5836d12b116ae087833d0a1e16ac463850d0e9e04cc20b88288e9f22f43a6874f0fd220045408ad9082e229c46788290e320af47ae45ab821e0da41b7871b038e16ac616864f179d2a8e17b8abe8fcf1c643f3433d867a236a0cbc36b06de19dc0cb490f86d617c43c788ce8e6f0dac1b786770cf21cda19ec88d0a86003419e8e15003215445408265001a020c13a40c1918e215c0a480c092130bfc05c433d8a86003470a80190aa22a0413285530cd20cf4562836906de063c551433d867a00640068e8f00fd0cf62a1800d1c2a0cf400c855115020994651888c867b223419e83411176380c42b419f8a86152c0cf48e386d60dbc33b867911c512ce2d0897c87570dbc487890d1212168425983aa9243394c1ec48e586d60dbc49041978cf2065a46fc8e50b42237a454c36b06de22a479688ae90b30dac1b786770cf2216254eca9d0f8d27361b5836d1223107404bc09707f5239e2f88a811165201e1b5878f00e220da39bc8b70de73cb4461405383be008c02986f28e4b15b40fa41e38d621c2c377419791ce3cb4488414987fa2732060c8db067206fc29287c71cea2a042a180190aa200341b6836f01821fb44628e1504ca22340a48b9309b5030645d8717067206fc29287c70fc239d43e2878b06be0d340a38d470d76030440385cb00d2008436f81e300a218cc39b87251c76021c0cb8828847317c415b823895b72b741fd48f786da0dbc47b49cd86d60db44e64ad986d60db42fc841507e513fe27f83a695af154c00d82d3194d16660e2859895ab0ba410f4ac9839e3cca563c3030232390247ac36d06de23a43f688f4958b09d444648e391c63cb44854ac382c20064006807d15830da41b683d8924320ac7968830923b2b0448e871d12412b0638c871b12352afe0e7834906b12af600c800d00fe25ea43dc87b09ba21f242cc8591e5a21821d3c36d06de0e9a55dc857118e231405c8ba90ac12ace0d98f0e955b0d1430b8ed29547062423b4a998a02269a542c33f1e9512ce2598c44950318141b5836d01420fea53fc36b06da17e41fd4a7386d20dbc21083731b8127362fc83f293671c2c77249a782a62ab24d0c4f509be245a4bdc36906da03624bcc0a10fb925de182835692eb0c1434282f1036232c21f8c53d0a9216bc1f840359d0a00d40c8497183963c624b7c1d506060d72261c7110986259a4b6c1d91961259e321843e92b7256c1938ea2929b120c23b416d8cf205b2499c14709e20cec03a81aa8f671ecc1ad492793e20b144b049019bf2266a465cecf0e2120d631f843e8fff196c33085588f83) (ReplayFast.packedGroup 6 0x6c2a982d70032154413481431176095c4464143978a0b6c5d74131872e02ba060c2f701820d5a07ec68505e503061b7836d0fda0bdc04b80c90672215c46988db118a22340ee81d909ce231c0608829053a233a064c3431d95025e1a28356807719e401d4055812e052402a8ad9012d015625980fd00aa13540cf83a701910156259805506da0dbc09884b10fda23bc0a5814306e623d20a1c36f06da1fb402a8e0910b6070c47b81430d8602e438d85230f8e1e8c73a836f06da1fb442d801306d200344488f2f1ca601d463e83dd04f605ca0a5c36f026203f41b583aa826312cc02a80b901fa154c2a183690296244c47a813106e6199c2888603122d052e04b84b300aa03f42a98543029623bc47c837302ea1b140cb8513068e0d620cbc8f906d61e3c00c8369001a0dbc539890b1e5a2b5c432807d100e2ee20bac4b3017203f42a9854306d2199c2888603123d052e04b836b0f1e03f40988511157904c604b8a7f036e0dac54080fd0aa6006c00c855106de04c43628265066e065c1694131812e0dac3c78a8100aa02e441688ab07ee224204bc097119d032627b84f5026221a204bc4b300aa03f42a98543012e03240ba814b074e23b426f866d054d05d606480970966015405c80fd0aa6150c333817511e1052e26a80c9012e12cc1b4836f029632d40ed8e9500aa03f41b4836b0a2614b478688e883b7037c05c871900aa0dbc27f8e0911ee23bc42d8143035e06dc2028e2900d201c405b882c82971bac0a5861711ed065e79684a4829703f474a81ee8193025c07e854306da0dbc3f681970192076c0a581ef0b8a329a0a5c1db01920b641b7836d0fda12cc07e855306d232d40a585130ce2329a0edc0c906de0db43f684b301fa154c2a183690cce144428b8cb503162b02064c36f06da1fb425980fd0aa6150c064866713420a9a064c4b301fa154c2a1866d0d8a0dbc1b687ed054e067c06486f0832f025c0ed8196854f0da41b78d9b1b1e112c6bd41db86de0db43f684b303b6108446241ef86d20db428981ef1aea36241e3852d1b0507be1b481ef1afe0ecc2968d8c83df0da41b68df3077614b46bb41db86d20db41b78d791b0a0eec6c94197916e0dbc1b586f282eb19542f08d9e812f12cc02a80b901fa154c2a1836906da0dbc04b86770cf2076c3f681751342199c0cb86550bc20a9c6ef8dcf03de14420bac09706de19cc07e836b02ea3b920edc36b06de23ac79688dc812f01541b6836f012e0c540ed87ed1121076e04b81db01fa0da41b68e951ca6144c06c4315856e0b0c54088270c1a22aa0cfc4e909be244a04bc1db01721c6425980fd0aa6150c1b6836f0cce025c3f689a10a220a9c48f84050a461f243fe819f0c1e3e3c34b419f86d20dbc0cf42a78caa28fa04bc5530a8603f433380b90e3212cc02a836906da23bc47884ef0caa17846ef8dcf1be2025c28886b30679076e0ba8ac10966015405c8019001a3a7472f833905ee076c4788e030105076e2f08333054d05d602a814b150222ac15b889082973a74064c36906da0d1c490405580aa12ca04bc4ef07660eec54e8e6680ab18542a9854301fa052c33383150172006c00980190aa20d7c1b4854b06d60db41b7865509ea05d416b8a8104d2088402a80fd012e052c28c8615017219542a985430cce0da41b681db176a32e46dc83c3195d025e05c814b012e18540ba8857062a006c2a982d709ea19542a180fd0cce004c00c855106be0da42a5836b06da0dbc540826904420d3402acddd1bda372c6e98da31ac6352431c80c906ea0ddc2c085d100a90d361b4836d0a5a0edc0edc18f0e5905d630a84f50172195404b85530a8603f40a5866706d205d40ed89a707ea372a0edc39302ea0dac1b78f2d0c2a13d405c87130d76025c1a684071532218428f81db0fa617ac1b5836d0a5a0fca203c36b06de3cb407e84a4872705d41b5836f1e5a02e404b80fd00360db442c8a990bbe2b1c25441ef87760ecc5bd417586d60dbc79686150172195438985530a8603f40a58667118605d446241db8caa1c4c35d87fb1012376c0f786de82eb13d435d836906da0dbc21083931b8a37643de83bb10121b7201dc2fd007504c626a89a71341025e04b833f0d76052c0b080fd0b56145c27b85530a86199c05c8019001a04c40ba8ac103b601f20bac097067e02e4389814701fa240c0e186f900d2135a098c71306d20db41b786551bba37b46e586df077a11340ba8810812f052c0b080fd0b56145c27b834d0172065c48b8407123e1c6c09885eb012e1432203c0fd120e058400d8369001a101c07f884f0eea23f2203c0fd120e126c20388fc89ef13ec27b890683b702e4389814b01fa076c7c782f70dbe203c3fe87370d3118560a588da8b5716ac0b08019001a020c56045ab829603f41b5836f0755143600c800d02c201f426bc0fd0296058428c897a8297052c1b78e0910ae052c27f80b909ae1c6c46344d7829613fc4638933111912de45388b7041221ca259c0fd118105b638c84b2829705b40a584b7082e2b0a25bc16d07fa231435e851d02960d3405c8a811d2a2164429841715b22084433885d0e320af42d085f10f41101e05c80fd06d20dbc1b98dc115b232dc39785a11b8d0fd61b9885c85df1234348416d829614341b4836d1ca60eda0a5c0b90296))))) (q (q (q (ReplayFast.packedGroup 6 0x1e9613f8eaf020e00bc3a0807f04fe3abc083879f048605923d1cccf09591e866288c1d073230aa3c7cbcb179a0e645e9478580ea01cc4974287826e04ec0dd426d84da0a1c5ea4781981e09c45e44775981e0a245b04759850e2e5a3a7c53d043d1d362c88ad48e93006c2894737820e3aba397c1b70366064a392c70b0d611c560c2817f03751c260e587ae8df30b9433346f380620cc2378c63b067909fe13f8bc08dbf08847cf81511e4d1b7623d854700b6098449d824d060208840028e031c4509fe141827f181d1b36312841c8d8f3dac12646bd8e5a0202359c48900811a8e05c8c9d13251a6e6368d351a15055e0ab84ce8cff3424644828b1ad919f61d584ca84ef342c6a782771b3115ae2b58ae08cef1b5c1d1467180d6170a333c64505a5131e26387108c9b0eac26846478d86057a31cc7630b810ae615f82b88c6f04c438843b3933a37cc6c483b31afd106620c8e2e852706cc14943db8b0e25ca1bac11b03960dd40a0425d875a1b2c48c83fa82b309740ac83db055918be1f287108c2f18c42934021804205a471f4103820605e40dd46158c2a185c678845119c1185e222844719d118566778cf48c1b17ec0ec8b03012a18344eb86248c1b1d245818e8f0bf60c8c03188cb04ce3c143538f9a8c070ba4173864d119517463428d548b8b17146888a488b8b179456643f392ea3ea432283f28b570bdc11b8f368597190c165458f8a9215042df458b8a9219b22aec6af0cdd156600a82668aaf063c28a4553831a3df22a8c5890b7d0b262b582c88a9713dc5534545800a3dda2a1c1831c45149e062844d0851143622e81a889ff13bc2718a9a89ef13ec4e144e19f42079c0f582751111137e0378ebc89bb0f5c6bf40ad839202b207dce7501f50116024804489af0e5c0c8406780ce176c13244b7813e0072259cf27016d0d1e03b8079068d112e20881c91e4910ae062842a88631b0c37742cf80b20b3a210c625080f1c3c35843f7867a20142de43f5838a18bc6c843f38bb20cf20b9c58b0b1d044e0b98112801b00343ff43f1801a0fc21eec00d09c107c600681f0875700343634157801a055a04ec00d01390e9e0068780872f003475a4393801a38021bcc00d1c650dde006867e86eb0034722436f801a18da1b6c00d0ab90dae0068f4086d300343d2435f801a3b1a1acc00d1dd50d560068e86869b0034702411d801a04721a3c00d1c150d060068e0c803b003400e433d801a1562199c1050c490cbe2a2854d0b810c563578b0284df070c13742f38cf210c20fcc3fd03f1089e112822685af1b0c40542b18ade33420bbc17704d10a9e0158724853b191c293429586061c52142c46b1ec50a0620a8fa284f7016c76740a7814e2bda054c1c9015109be38b89c684d73b243d342698baa0a1212bc71b12a508160df8cfa82d703045ca4017802e3a540b541ef8a8a15342df416b82d622220f6c4dd0f9d05ae0f681eb002e3bbc0f78e3902d5005e74788d90e5a21544448341002d01ee1878356802f005c005872d00f605aa0f7c88911720cec42a41e183ce07a460041db83660d720cfc8a5032f028430282b082eb079c2a281e90a9a16fc357824a82e70d54406416b83ce07ac0b5817318d209bc67f417384d60a0463d416b83ce07ac779415589120e52096c1c50259052e30b832e8293003468e41438d461c42098c00d0d921b347d340858b02078202ac16b1add006e26984cd0d86146200cc1250d1e0552009cc871aea0f546c4400d8032088c2a1854b0026181c2df800d00aa231c45e849d0036169429680848033003402a88c714ee21ca006c0191502003400988bd1052229c2d2852e8033003454081310026006402a836906d622f44148873114e14bc1878ca48263004c41482bd114d0036098822315023bf4006413180aa3cd4439408586d20dbc6228c1b189611144604013919e050c02a830f150201540a185bb0262004c2a5822104a1003602a8543001a0214581414380260524098854b043e052c0a18054829700641b4836d17f22ff41dd8c02829304c444088750aae208c0a48019029620f40868133038a1d2c3e4817315b221f20b9c0190a421de4292888309aa3a541d3887b10a1050e2a1800d010b1abc0428c008263015418280550d0a00340988175114616ec0b9814282eb0154540817482630154540813102eb3bf41bc80fc82632a0402a8f3502ea052c1b5836f1e5a006402a83690b76213448688b5107223ec08781c5011a0ad4099874d17f22fec39c813082eb0154342800d0d6205ce1028252822719f408940978946107200dc36906d61b8200cc05500d600642a985430aa2152c41f8197003221340b9805500363cd440f840f1502210c17b809710920a54120883b157e213a04bc197003221340b9805500363cd440f840f1502210c04685f102ea0bdc04b80c9109e2a7c41d419780aa01ac54081971dfa0064421883d00aa05d400c82f706ba2ec40d8820901fa211a0cbc05502ea05cc1b4836b0b763bd20bac01905ee01542a985430aa2152c5408b0300d6207c42182b5107d05ce00c884b029701ac02a41438b761ac2060c2271761006e5408efd001a0bdc02a854306ba06c407e84b7010a2e445d8823110e500665408019018201542a9801b05aa25d200cc8a7018222dc009854b0442) (q (ReplayFast.packedGroup 6 0x1ace35a81068c831d1c757824a8c23011c2db8eae859f0a8c01682ce8a6710bc23d44358e2209c673282708867392429943a780ee0e9a203c43306d50d662ec861084d31b3c67b41ff82c61c420f0c1830d65041e1548082808f078413484e1008e1bcc36f8625020e0d6418781fe86b30d64203864103fe3854128800512ea10d2379c1e10c4a19d40238eb71c491b7e3c181e08d17003c3e64611864a098a193c64308790b1e1f381ba84d30784023826d058e189408381ff064e1d7474581d904d10c9e0f08625020e07fc0238eb70ce90b1e0f086251e6a03820f0c04703c208da141c26104c6001c29f8e1483c3078460242379ac233920f0c0470506078449d8301184d078614181e11d2e3ac20f0c1d9050609b416381e1046e01dc03c817d023a19ea11bc283058e011c11b81d905060b1c78f804704aa3c9c4b680e104da0c9c34541e1833e078415b887e846f08dc30843278e9a0874173871105520a8c193864712b50b1e180825285070a0c023878d1e3a14fc161c47b0ce90a0e141802f04da0b1c4c48331010201fc0e782a91d5e1dd429e82c309161b760228394858f09b4141802f14223ac40ec80471d5e14f47cf8251061a0b1c151853f08f625cc1618dac858f3abc2a08eb11e6a00bc50881d903ce1ad405e82a906d6020c1a1818f03120b4479e87fa85070a0c023893b04a61b7433a4283808e0b1c53782830b261a2e60086108d0f37ec10c461193ca0adc4fa42c7808e093479a8f6b01c20b1c74a8f270442151c76b86c31cde1e9c301c0b307f50b1e023824d1e6a094c186826d03d2076430180b30c220d2c03b807902fa063c0dd8f9f1bf60d0429e85490cd20b1a308c0e1008e3dac0ec86df0a8e16447308e6f07f5180e023824d1ed63cd407087a68bff0a8c154815e8a871ba4388428983660a22151c0b5016606ea144ce5d0a8e3e7a023c047073d07ee385832105e10276021821e808f09b40fd828901c218940238e5b013a0b02144c9750ba232c42a1831d039e1b9c1a541fb808e396c04e8f0503f6389475482a3051217765b28b62854736cc5544047813a09b413d804705463ac42a180e10c4a07ec37982831552010434787108a8732c41828c671f51133e1a986028547011c136809503b225b407082af0c062c0a023caa904da027415082a31b6618942678eb1008e00c414181fa808f388c2a18046899f0a84136827b013a07640238f2706d1011e1a1817d0c1206ec2a380468713146428a845b0fd90a2614487a11d5238921bac1fd03fe00143a742dd9e3e0b721b4ced7043d0aae3e78df0852f114c30a427d8c2a115c77042718d920cf2108c6870d160cf20edc54f04cd058e29d8477090a12b204ecf0501390506192834a813b08440a081db06ea21041558ac9039e3a5412880e104260ab4138809d0526202204ec0e1055a026414b819f02c602741b4878104b209f2138c0e1055a0264136802f1d5e06242ee8259180609c45e34375812a3ab439b8b7e85871e3c13887a083b705041088297033e09b41558251042a076c79981af03660ab4083840706be0b0c75d834a83b703840ed82ac85870a5c0cf80e10bfe00360068406828308440a08ac904da0d0c3cc8ecd10820a5c0cf8e5b0ffe094410982a110120dd416141418ffe09443ff8211108209b410a87a91c2605042bb8e15000e3b3c3f282a305421f4c12c87110c761a0c76d82c380821f720a0c21110821ffc3d48e13042a397c01b82c3099e07540a089730711133e72f87d304b23e940208389905e1dd2161c21110821ffc3d48e130546397c01b826d14da1f9429f8ec1100e005406680d10e16099c1a288091f4a3c0c02084cf05860a2440242c384da0ce45b88b7316da1b5c1c482c30c2224dc4c08d3d12fd202612c87d28f530a8c3d448079d82005446547a99cb600bc3d448058f421dd23ffc21104862aa23eac5470cf910de1d584368fa72d7c1448c028f331f54757468d81aa10f2155c243061e038415546898d1a1a2419e421184a6084471242ef8dce1c42108c24d042a0c3c070884104da1d04108817d068619d41a982a1119618240dd854f05dd084610880808d673e0c03f81270551175e2eb871084bf33f43cc421184da093410a82110426097c33a82a31e6a396c02d827b0e221f4c650826d04f61c4435982828ff710cc06e4283973e0a0c3d0425f849a084c108821504da3cd472d80e10e823ab446587d31942097a3e9c1d9012a0a5c0cf8343074e182433ec54f0d21097e12682131cb602540ec8f3501c23ab413687411d9e094c465830d1baa084410a867d1e3e097c31d869109261f9a12fc57b04be0d2c2968ede8cfb093472d809503b23cd40708ead04da094c3a088cb00d20c3410882150fa618ec33e86908fcf19ac33683450fab14fc304467d852e067c1368339095e083c242848d03760c8c1a58ecd0cca19f468b80b88fa709b407087411d9e15ec25684890d0e3b6c3ee425f852e067c12f8323067a06ec34381268f9f115c22a8dc88f9b005409342c7837612ac163812701aa11da3d2c48d09591e063c0896105862a423c0cf8915560b0c4b4477598222a223acc9d5142909fe354871084db1d6413f826d1d621dd23acc27f04da3ac43ac426d8f0209b43ba47818eb209b613f8eaf0a7e1e9423d826d0f01) (ReplayFast.packedGroup 6 0x284c0fa48058b4a2972368cb5d00062f92039c07500e624c21a3c5d90da1034e06982d28457062400b8346844f18144bc80a11c59035e06b81ba82d70fe404f8e92818305ac11380c104551ffe3b1833c8ff701d4039892888fb11f45ca40c78b12031a3f6cbeb172a0a3c5ae412d9cb204b2285ce930022142a3eec9ef1212265a3e9c9d91212262a17cc98b13b20be450f42d581a60b523e7c409080a258a3d3c4670a310f363d3839483f320540fc83cd1b920f3c654427398c609ca3d3cea302e518561ff8a08833f011c0cf41838306391a15dc53d1e150a5e05c87a7017227ac17e8986833f067c43582bb114109f613e861508aa0a5a137c9ed04de27ca3d3c2ff0f9d1dfe0ca89ae8cff276c52585a3149119763bf854f0cb9035e263867e81a7035c06945a78172169c4f785a31511169e2d38e3c8e471e3c4fa44dd8ba60ec2199c333190a13746bd433386660f441e98c90866736641ea8c8c80270ccc00945d798461c8c3d345d38ba6175a137c9f904de26a23e8c92715211f3e17d89948f9b3bec03340238056008a391cc230e46114c6f7433386662a4c648463382ba2ab4701851486670eec1e18c8481870e7c7668978804b009419940238046009c62d4085809e05747b640518c66030c02885cf01091ede1b783f88f530d7c15747a79b9a11546e34277808e09da3ccc0471aa11e3e2f28c9a8543011c708428985420a223c0c0471d0117f60238d5284bb17f412e4159813205623bac4b908c614fc1d880150a8210fa029c36500a505d60ba84b4828b13c40a240e3858a038a3b7c45f1ebd05c602381708e9f341c6bf828f19090bb61e88d8a812302440f482ec852f112414b8dc48b3f1d3c648859f19111d3e3a78d7707aa36323a7c3cf079235fa399cf1b006e094a36fc01706d51b765fc83d518051ade37a84310a251a9e3538b6707762dc2353c3d5077a30d2306c60d17cd09f6770827d1df21852344c93d0a2919fe06a89668ceb1c5c54e85288ce30e4c388421184221c4219fc3791d0509be19f826e83cb262c0f28a2a844f2e64060c0c1044e08c45d9464186f23882308c07700f20072306cbbb044a2e9a2d5c3210d7112ee25d85108413082450f45758c763d622a5c6c30e21134e256868f1a35134676b821a887b3c1c4f7441b8f5e1b721b1c5ab0fa10cce0148c5685571344269845b087909e622982aa803300642564273994609cc13c828b1a0109b6023826c865f17641314121867a1a243228120810b0d8c042431f8bb21c4217aceb705810b462ba8e1685871dbc0238d4b18ed09b61368d7e8583011c78942bf8b0a1a4215bc0470cfd0ad602387331a0a320c1478d7284db011c6a64237808e39c20a0c9d30a9504762b38bbc81231a241784047808e047404881410ce106660dc8e1f055d05061368141012201ac023811d1f3607541ae80a11ef23c3c0afc06313710246023811d0122041471240918122011c3578198812305041cf826d033203840a08741023a024446582c11ce61edc256414181220afc08ec04702be16e42d982370122138413682b5023a29a43528ac90c0a38841aa8140823b057c564811c856b011c11b82451551096618e82d10a9e18220afc237008e0adc3f282b50586057c0488a57046e210412c42c3812209b4161834301010b0e070823702be011c21780a10c120ab215ac0e1046e057c04880470ae6091453682af052621043208808846f057c048823682bf057c02382b5056f091c55442b5808e057c6b382451c4a0666788811c82bf1f940af8e25008e09147c285bb1cbe12b4667815f0fa602446ab82b50d45057e308826d0cea0472092c13d049504760488080817f3b3c7104091823a396c08e80bf008e09b40ec8b03016e3e14353809114d21adc46540bf808e02fc0af85c2817f02fc0af860c817f0494023811d02be09b405f862116060ccc741835914d10496070811d02be011c7cd81d9066638d4534411d808e057c08e806b0b86057c306811d00d6057c02381991f360b0a08ec11d1606011c0af826d0d5e03843a0809501c20c4c1578ead05d2232a08ecb03008e1abc0af811d0b86011a08ecb03008e1abc15b8b0302be011c136832f024a01dc0be8079054604741894125856e057c023819d083612b405980b5160609b47938e930626049417a831f03750ade58180470c4e1abc07041998ae639f20afcb0302be0adc023415f833209b40af82dd83120b7234ec7190d39057e0af804716060ade1248e2482bf057c0ccc30d1605057e13686df03321b7c20c8f3501c2011c58182470f3e0c04136824903b23c9c78f853316ee0adc249812705521d3c1a28ec50e6e0b5c0af82a28e9f011c20c8f350dbe2c0c07082470f3e09b41808533085e3c7c333834b04d239bc75042b792020adc53389bf13251b7e20c8f3501c2011c13686df1d2a063c1a186f31e3610bc257816308ee1c444d686430da115a62b4856d1d1a34ea36fc26d0dbe0d2c79a804701c210640ec842f095a12bc6af80b30e6e0b5c78f8e6f0bfe122c1fd47378ade1b9c76e46df9e6a011c070826d068a1b7c379c56f0c7619a236fcd5f0166011c78d8f35095e2c0c18080e1048e1e7c20c86df095a10bc13683451e3e199c1348e6f0a2a25341fd46df8a66011a33ac3431eae19d2367c05d07f5))) (q (ReplayFast.packedGroup 6 0x1dcc1008033016601dc03c80f703a63ac411781038456040a117c22f0291045e09c8773040202cc7bc814d0306005c308893f02a61c5409e830d022e0c2c3548123096d045e100877301ee3a1418684191d2a0aa207ac22b020610b436f403384022264129836d006603c407a836b022e184207ac20101e203d4167836b86d6216a1bdc17307290c0e353884e856720945ee41db9dce1a72032c3fb00ca076c38841198d520fec13f806502310aa615485a70bad0aa62e182a915222a542f08c50855327ec5698832840301ac581877303a604e4100802f020d08063f284190b860aa415981d304021f94181868706f630044ec437b83a60aa4159820102721f943b9810700620dec18186871802011c21e437b8fca10642e142a98fca1dcc7588417098a1dcc09c82a303a60aa418184190fca03dc79385c313b20dec60044c5882e1dcc09c82a303a60aa418184190fca04f407b8f27020e00c42e184c906f736cc25b874d06f6131477244c9894a011c6008aa910963bd424189f10b4e336a24bc0b9145628a42b089ae865b3e2451842d585aa1c42194c6e50e210b56196831e809715a4691401d83d2012c00e41db89920ec20bac53d0b15046626484dc80c7018c19481db05a9044e51d8a411466290c0898a4481f30cd441140f78ee6046475880f90ee601e407b80770232079c1868148823303e43b9807700f203dc20c8119029222640ba822e823303e439681390ee603e40e9817d0cf503e624b81190ee6074c07c8295092f125c780426f93ea27e42f0826e89ef13dc42b4497892e2c0a250c04717d503e607c8106892f125c0dc81d3036e19ea24bc773092e01647bc449783a6125c7bc813909421b540af81770a8e153c34888ca8dab0c343b98eb1083212842e186d5000a393460087988dab020c3b94533849a2aa4299467f925619fc36a88049097279c4d589ff13fa212c4ed436b83ce0daa42dc24d03d20daa0cfc19f10ed1dce0e98772845f07a4117887090b3102c51143ff94460ffc5154857939213c45534845908a2952365cf431d9a099c36584ca90ab074c12a46158c2a33e2425c5f10f011e662d3879913b11f564da884a8c6f29142718a4c829f053c6fe87d509b910d621a863690a70f146bf4851997a33b40b38daa904b209460d484f983a304c1e18b62909b25540238a1b14b911f623e8bdc8f8302e44c58a2b142a287a27fc4ff0f8108c61188bfe8f5317ec7a644ff89fe136455044f789de13da3a7c74f151e13d4553474f89d213bc54a406180c21eda373c0470e9d137e02384de8bff1aac3734197832e1ea22eac3451f2d0a260db828887e315341f842a58baa0a92207c0b50bfd040e016810287eb103c1fa45ab8e1a16aa425ca5b14aa139c4db4849946226bc2798a2a908f011c4dd8a2c908b13944db484380e2253a41fc82302ba030a41ec32b0e210a961528e5c860f0c1c6be44b79b6625e425b483b9b1e33642278d9a907311847844837919a0fea06bc487090a035a419cab50b462ada40ac4ad135a2052418c2bd02da298a364c99b124a0af44c94335814239e20a5c14b066a1b24169482f892639ea416c311061a170a1b3c70106cd20ae1198ba690530e7c2c946c786021b1a3aac3010ea91a6638d8698904f14b413e482584662e72411c39f009e25e2410c2e704411d4e28a8be68c1728745f1436b86d61d4a25bc59304323c5c02183fa8137026c25b429f838a0a7a19bc60b066d207e544840912bd205672584cc901700447cc47cf8b4613f23e0c4ff154d1e8e0a984cc8f0b1c2c38782108e8f1f3c3e0464784363b5c362821b04321a1c76b800f0022191a2accea7183a0f5c5b1423f817228ac50f823f13150cae2ec832b0ab202c2064c0c907991bf64a88071136d137e0e484de8d2f1c6c606871b0d2d1b9e2378f588cb3179c32c447b88f617f21a6c34d0ddd027e77b809e8d9f01140dd809b00391ae61ff840312a11a8e4ec80b905f6287a344ce5d086518de06786b889871e842ee81ff87ae07fa1e4c7850df90e261e48de3089a33b2128c3930dd908de24284c2813f397c04f41f188ce202a04fc237013e0d740d98e2b04a2106415c409f846e027c7a386b1083213841f886250bea07c4006835d039e14640408332868f0034728433787c606ea197c6e70285003620c84e10bea17dc00641e1810201fc00781e085b70cac1a342998832138431b86b8850705c43134237813e0d740e783570b6a16bc20c84e10d4a38bc310863706aa0d2a091c5d31cdd0136091804c83ff0f5460c409f865e027c128838882b7015c367409f846e1a241ae81af04961d1c1ab8a6d1e22359c2d8832f083212b4667809f1c2a355c351800903fe1b740b8815b05060cdc14c83d5007a01c45db82db13610a665ac829916b51b765ee835996ba0f545f54337977e0a645ea42378f46027c344835d035e092c3a3835714da3c446b385b11c2a00240ff85f902b60a0c11b415b8832138421a83450e161bcc0ad833683ff17e4333415b80ce0d640ad81fe8d130cbc1c4c4ad199e0a5a04fc419184d013604f804c863f0c7c304432f86ba073c20c808104c31b745af415b865e14541c4815b04c10cbe1c4832f0d11204632f86650679203e154807c901b190c21c480b8c761802118c231174520260028394900f) (q (ReplayFast.packedGroup 6 0x4da195c5630c62113c1ce87b10f561dac3f886590f690af638786f880470dc4011408d857a023422542f58a163b4211bc237064d07c635581f085e70f541c441eb83d60fca0eac70d0655067e74e863282731b0c53a40a191ae3c0477b81d51f0a067c05086271caa0bd413a813902ed028603587e51dee3e140cf8f9b03aa1884050826384c60b02050c4190142099e70180808143188477b8f011f0a01ac3f2819d033e3e6c4b781d504ea057c13183250e220afc08d87af01421a220cfc06b017225bc50f8419128e1f944ec8a2305e628ac7398ed10572067c5d8426384c6099c0cc805e86ef12ec388436d8ff626bc038893880c301841d842f18f0a0bc21b5c4651e790d7e0138b86815b10347a780ac86a31f9425640d59eca12e42a783e3087e1cfc06a430b8ae60c2a1a6c71514d50c1e52c85df07f61c2c56e42f186ee12b203cc079135d04f624687a5060e0afa08bc46f027a045c080409d83720bc404e434b8102062439643418eae015c02c8287075d03fe23480fe851f011c34d8c8d051e366219ac03112810c8626c84e31415064e0a883430325094e00d8252821f02e4515810f144d02462ec897306aa0eac0198090820f1c2c76b8106827700dc0a64137803a04ec09b880e861709142a842e98ade3dc2134c2690b850b8e357835685bb1a1435842db8972013a124c57304923da2167c3e7030509f62b786ab08ce09f430042cb8c761d6a154c0170b6616e41a642a59d4a263a13ec6e50c761ffa01fc38f007e2eda0a6c249029909a6776809e84bf106427083791c6d09562b38806849f138400480111f06135a120c37d06fe14f440442398dda08e436086bf07b9032e06582a284731c94376422f9d9e0a94388410f93161c6c0878a2d045e21645e8422f821e28b442c810f145a1a4c3e9898b05fa287c4208a0f05ee263c3e58739045e2c0c4a3422f838e0af430c410f8e36262c349810f144610644a385210a36262c2068f3904be1dec0f282f70fa621047888a0f135e0d440468f3a845702e44c58a2d1446283c0e98946842b3c441a542138a8214f44058f92812f007404b4209882a38ba100c1a7102507be190834a83cf0bfc3bc41d3811a17c415e83f4837f1c6c38b8a60833f283c10489d8804b090454a4023804600920abc5870f6d006600c81e4829b091404f41499886000c5b6410785d2086a081c67f17d1034e0b68a38810b0fec41f8084812736cc25b8237092101a604984b2809b142437a401b980a3a3c00d801d05b9006e7478c050036091c1248f350602013474a834518a610642178609067201a400e84af05ae0b0424b404d88323cd426084b503b2314c12a84190166034c299806906720074256804d074e0d2c1348515028209dc24b40f78e0a250a07accc11b860ef46eb40d788b2385a00dc01b1abd020e023808280c70b8c03181ba803707641ad80d7003607643638f3f016a0cd41f28ad081af0c040ec8f330036093410380d7016e0a2413a81490171035e0ec835b01660c040ec8f33003609341fe8223029a03d407b801b06020764799824d040e088c00e87c1008e041c2218a03196a12a40c780d71e4e1d5207ac20702063c7407a414d86020764799801b049a088c10a814d02ae076410381e9033e09641cf419f8af602cc1fe801d0f82011c0838443140632d4254818f01ae1214289843706bd055e10380f58172052402380f4829b02d400d824d042607a40188e8508ba11940ab88228293007420c8a1f145a262c3718a2281eb3bd407a41079dea11f2081c53d0af630a47cf40f79e3a00c429e8a111f3d03d603b847c81e30efc61740bd877e2e8205ac70d04f63ab2041c01d083228cc5258a47131a1d64524407989e2211203bc52d1405006e7478c05005e079c00e878d003601dc03c847703b23ccc79e8407017901e603b801b003a07647998f3d095d01de00d8c050f1a00bc0f3801d016602d403c847701aa3ccc1808a1101060a8c03b8341082e007425640839e4e383c083401b803630147578541005e063c1a581d906021acc00e80b301a63c9c78f81070106049c02d82690a2e124c28a401b980a1e34017801b1dbe17cc07a847701e202cc05a80d51d2a0d142a5840f090e0b2a07acc05005e01e4078c6b503b23a540834079980a105c05a801d1e6612ba00dcc05005e063c374801b0a12020c02b8e69180a00bc041824318de28443c6801d05460c04345848d0e2217ac0b883e51dea288c4e0841900f206fc5448a6504722a1a03cc01d083226943c089a28037006c35a8c05005e063c0ec810680371ba4602802f031e1cd47578541016a041c5088f1f0a5a144c00d8487055500ce32282db0e21007610080f703a61dcc03c803301e208043b9807700f2007400b8148803b08043b9818f02fa03c407b801d035201dc03c81d308320a4c0a487af0aaa07bc127868d0d5609f445f40f1803a1064416401d803a2152019c0f101e900763b980b3040203dc0e98103003a1dcc059820100ee01e40e9814d02923b642a6841a803b1dcc059820101ee074c081801d0ee606b40a680f70ee63a14100807700f210640198363033e05220a6c01d040203dc08bc6ad1479007611587730166080409c8f79022e060c1008077016604e44b8814d00f200743b6830d1d6230042fe89d88457) (ReplayFast.packedGroup 6 0x109400085350c5a0d841cc8ae90bfe2bfa022c7b10f5a1dac3cd8045016306545768ae9026e2bfc1cc80b0826f00a42b786ab04063bb45808aeb044600ac0fb40458f5a1e6c0ca87b10ed60dc4014804515fe2bb42b786ab0b123bb458085bd044605342b28ae115d5047e08881cb15c90446014828515e103362b786a10c7102c61c68afe812f0a1401440458732053c2d44035812e00a601a8ae5008a2ba40148e85006e00a4582851d08262c041958aea808b386c014403d8d5e10b2014c02915e200be57e83d1160100a6578803d014e032c01e8029019a01743818ae9014e0f842968b050a3a115c022802f07322bfc5808af91c420e7419587ad15d61e6c2b981951b7a2bb2017c0a707be2c1428e8b4301620e7419587ab16321fc40178d5b1656063c39a40cd96020eec57a4029960a00a43ca80a70a5a2ba422b857908b62be2058c0a70a5a2c145888b3f1686115c02283bb167900a60148ae8808b147428d845b09722b3a01ecae5006b029c58083d5007a2bc401a804515fa0f5c5804045826e2bd201acaf1006a2c045828045006e2be47da87b10ed60f5c232846d163a0444589404588462be201ec3c3160100d62218b051602054401a8191039600f459a844f161e2c04296803d0a36064c1ef83e307c205ec1438f610a760334248811f008a195c5534045831a2ca41488f2d0a362c8c52d851d0a36141c73180b1008a2aba01ec52d0a3a146c0c984b90e620b6c1f185110a2600f46538b230e0e2abc0c383171651072e1ea8b00832b147c0f9419182a206440ca8b00806b05440c88b01006a06561ea8b36806b14b436984430a3e146c288819509720f8425f83ad152e1b4c29685190a2200d47c6419582a22c040c9c3c307aa2cca0a8c19116022bf46d7815107862bd20a8c13702a10646582845108aa2bc470d8ae882a3000c57c414f9c9e0e32091caeb046a2bfa08dc3990719044e3c78a2d0bce2aaa022c317007900d60a981cb02361ebc19b83e7060d00966178c4707862daa00ac1cb1d2a127c24d8ed5008a00541fe852d022605fc20a80251d0a00dc142837f06fa00d43948195000e14fc0db815106720ec41fd830b0bd605c42078275086d009600a84150396127c24d811302fe14b41fe80451daa128c74a866b104e053c14a8193144a048c4bc8024824739bc2a38122829f3b5400a81cb0936044c251852d032203644b7814e824739bc33e812282ff395c1f4880c822700542968ed50936127c0e5801d02a6044c0bf8f790536093c193429b87c613320bfc1cb06b9044e38683e10e7500965338a7d004a2a4200ac0150142128c3f285c2802b1fac022849b093e0054064c6e1022a0a6c1bf4015802a011c76a849b093e3a5431b8e03052a044a00ac4a3093e3a5400a82851ef60ecc737859e802b126c24f80c9087610e400480150a9e0dfc1d883b2819302840228ed50946127c74a80c9022b1b84211872a81933e546ca8d9f084632d455c40458396126c08a80c91d2a14040228e0307990456064849b0a023b542518115052a053a08ac0c909363a542808151079a00146d7817f07b1032679e83e709363cf41ef849f1d2a072c21e81bb008a3de408a83e5064e1334064443d9e7a126c74a815102a60f3424f800506fe0f7c06c801d0a8910de5278a531d322942219ce831f350c2e4bc830a88630bdc788442f9bf60da2216c4190036170a207c83b081e335c2238b8e82d305a45c6441b92ce124202fc05f1d9d103e41d844908aa3652206c6c30ec5102e357809e880f02e44a38a23145a287c0b6898a87eb071405743f39f0e065a1eecd7319060f546b543bd808e34341468d9c84e311ec15a422f8e1609c207bce310b42102c07b40bb857602ea04cc5fb1c561ecc04c822e83d717ec65881eb15650ed6338862480ab0ad402a877e87370f445f543599d2a144a157c177055e10ca185cf6d106d08b6050831283fb0c2c0fe83d51d7d07f60fe8c0104460d641168ea9176d0d6660082231d52306a185c1fd1802088c185822d1d622d62185cc0104463ac45b741fd844630047548bdd03fa00bc1ac41fd844607f4600416b8bf23bec0b542498ae609242c38245061631e4020839b1dda36cc2c984891e1e024471040eb8c62113c06280ea875f01cc42189ae8753011c04a82c100ce02cc5f58be3076a2f821d3c5f90839050e33c8698812f14b423383e50286129425386ab0c4a025a0a1c3e507be14b42338483091612241d387490752083c35581cd028638dc20e43a988ce14b41ef848307ca12241d3874907ce1c221d3c3290e4d0e3e3728ed682d32dc40b48c4c87171884379438998a601f21c1c60f1b350de60d087c71cea1eea1afc35f17450d962ac8c4d18320f545b641df9cbe12ba07fc52d031e03fa0c5c01d083904de3ba84630706001c004865c81af30cc1e1853716dd00e668181370ace077c61983c307760efc2e683651b8e330c018818b1d0a386c221845d08d612046798de91bde009c3da832b0c621d841d4875f0f561c7c214803908f20e2c06b8dd08317011c6cb413798660eec1df81371b8e00dc6994137826e30cc1dd8c1a826f30cc1e183bb1a0632ac12d40ff8dd61e9a066c0cd0a32144c29d85430861033623387a70dca3e32065c02d031604dc07f80cd01963dd209bc18b005a)))) (q (q (ReplayFast.packedGroup 6 0xa9c015803f07a21d843d58045000616ec0678477095611e45c48c4f0c2e310a067c02b005a0f1c1e88045187600b401583d1077601142db85bb0b62106427086210c860cf406782090959033e24285d3186100fe0018045007e0d92015c045189a00ac111802d054e1d9c3ec87610f56000c62a83d3078a2e340c380d1013e033c15e8c3f0b6e16c420c84e10c4210d2068c02d078a11440228003029a16dc2d88419030e049406d80df01a2188461f40df807e330206dc6db01b63dfc27182c881b732542208da081a31064270846101a204ea015c223005a0a9c3b387d90ed21d0c022800304f200ac6268c5517ee1e4427d82c88057088c01682a70ece1f643b487430ec21eac0158003029a012c02285b70b62037c06d80e91be203ac6f540db8832138406d889f0bea04ea074c02d0446000c022827918aa052462340df81be011400185b70b6211dc44f811101d200b40228c4d077203d2088c5b70b6201140018477113e17d432580db029a16ec20c84e1092620bc1d5871102360afa07ac129008a000c2dd81630ba630d2074c223005a0a9c3b48743088603a4022841909c2094462684fb133e058424f84f6805b000c01685590006011460c402d800600b460e405d8832138430386d31022171c12a402f89c21dbc22f8e951eea04ea016c003029a03d4025802f005a011411186070222009c64f87670fb2307c02e8c188223000c0a68b9c81eb10642cd85bb0716011400180f50796306207ac045000636ec1e580030b760e2c60a405d8dae206c29c8254805f000c07a402d8006053420c805d005e011c373826d19a600b4198405d808a000c0a68d1f199634841eb803f18d500be1048003005e2e0401fc419069500be00188d5008a05342dd8223083213842ca80d903f204441ef8187024a064425684af04a2012c23c883903ea1d8401787210df600fc2c08d411a861b5c6a240458006054423480451702000c022805d01eb011c5ee405d8446000c0a8844308b6119c717852d037a01142dd814d08d2009c02581f50ec21eac0c9404582a211a40228b8d00ba0f545aa405d82a2106471780f50a5a0f8c31085bb00ba1c0c388808100ba11a42828715030a0ec42a7813c81eb05442348045170a0eec5c6404582a2119c02280f518aa0eec61b40f582a2110c22d84671c5e06f401582230832000c0a684690a5a072c02382a7008a31243b087ab0c4216dc2dd85b109c2181c1f18c5507aa2dcc02e87030e2203d425883ad085618b419e40f580ba088c1d885c70a9e095436985150e2a061409e4045837a088c001814d02a2110c22d84671c5e14b40e58047054e1da43a187610f5600ac31085b70b6206fc0e883df008a03d41dd83d519650116717852d07ce16c431085b708321384022819483a300ac15387610f561da43a181bf03a230bc1dd8c4683a300ac15387610f561da43a181bf0eca1f7c20c84e10c0e311c1ea8b6b00ba1c0c38881d10b8e097412a8fad0da6155c60441d1867a0bc4322812903a22fca0e5c02b0096285c3b087690f561d0c5f68be5037f18c421583a31c7e12c410641bd800605340a8846916ea16ec001814d02a238bc5ce846708b62eb45d2852d037a1eac3f88bad1756356c1ea841916ae0f045cd404589121c441da8044837b185c23c8350832b25cc1f3834d1ea5064e5c08c17032a307a0a8c209037a16ec25285b70b62106427085f903261c44108848902a2097474a8510837b16dc2d8841909c20eac1c985108293009c0de413b846e0c9c4b3864d090a131a001ce19044604ec3bb8f1b035214341428443029237dc0018b7116d62dcc33b8b568007000c1eb8c46837b15ac3b487430ec21eac1d1839d09ce38fa0a4cf1b050a198c28681490eed065606286310ff210a409481bc80330ff4296801883271294242864307ee0dda0c8c62108de06362dd8574830f1f9420c834b0b7616dc33781df030e38642dd85b70cde3d24234833308d20364023849308321ae40fc83df107208fa0c3ca2308320d2c122817b808e1fb20a8c25d0a25053e16284110e360bfc1008f28826f0a1409c412393e604dc74a89f909de048a09bc9f313ea27942f889a90f022762091c9f50e3a101429187cb0fd2279440e89d8823f17f475782c282370b94175824a8223338c67383d718b503fe34183548003000479d40d581aa36344298d9881ab03546bb83cb1af503561e382ec819728ac50789470a5e28b2058c28f0c1209da053c4110f9d025e38e8b8b02dd01265648080808b0eac4b987150a2900d62b786f0805f28e452d895714c226440df897c80030444053800115e600d4017402980920044016817903021b3a000c001008a00a4088839915fd00a6014845f1f0100060008af8808b000457c809715e202c4022802908be18fc33686ab15fd02c6022802908be18fc2ca855f0afa046c39087db0cda02c434986ad0b5a048c57740b1823e00a43368e7d0d26088c2d640458052117c0538045005215bc08f8b530a6e0f4406a8b4e808b2c0408d879d0ed600a42bb80a7023e0eec1e88045168a2c6c07f8b2d051a0b32022c02908be029c08f80d5005d000608f800100620b44014400195e20004222844d023e029c57480cb15f9000600087930f2e1c843d5876b1f6202c2000c0290a3a147c0228fb1084e) (q (ReplayFast.packedGroup 6 0x119404e8b6d078630ec1ef8c30813b02741fe836b07fa0274056862b0796119401b82850e8e094c05ac01917cd02b62b885870eee025400284951ea50276211837f000a0df429e839509063a141e78b6a81330a146f38de50132110c22e846d1bc60524676409986fa0dfc211853d000a3d9c6f14097988e2e3462a8149189902562e080030b79021606486e1022a36bc1be8775097a00242a082aa80bb317466f83d519d9014e1748003033500be0808b8e8033011c00c802f13b1006600c8607192e0064023892300a6006430380471cb6170c758836313b1014e747801902e2011c491879f003a3ab404a84cf0625006602389d9008e0064516841900a639cc15c40538142011c4c5802f01721064023894708320ae40b8805d00a61654312405d87fa0a0a029c0a1005e05c40298345155a39441ab87b30c8a164417587bf0d21014e0238a31014200bc023810f0e260bfc0238e03135e0284017817103ca28ac424868f040a0a940f3805d1cc21f243e28653034e0424085820714521dc43de80a90c3e014c11e4019805e011c0b88019135e3a54049841901423c44218872d06260ce416c86250c4e16541fe80b9128e288415c8a311316071473987130d76043c515852b0f7e0a940f386ff026a1f243e2805d0ca206843b8878b040e08f418c802701d9006604281610102021404b81710c4a0264038802f014205c4023810516ae08945ac8eed0ae2189c2ac830316da0f7c00c4099808e251a04bc085192d024e0238a2c810b011c20c8a2c80cb03942768096806b00d406685890d8a3e72008c01103fa1abc11181fd020a0302008c22300ca00441a98099010a024c302827e8133027474a8646812706dc0da870d00be0ab2042c22300ca00441a98db30d0e021406140918b8a2faa042c22300ca00441a980988023088c1ba8db300ca0d741b181af03663dcc76880110186021418e82d31e1e163a042ced1010a1c3419280c6810b2864710406584460b8c0fe8db300ca0d6c0ec81b30e5a01ac042862507f20ff411183751b66030c04082b5128e287c4c58a0f053e28b2042c22303fa36cc0618f1680cb0d5c357835b035e088c0fe8065043608642a3800f002209940a54065844607f41ba835b03b206bc3968e9d005e0564042821f0022052c74d866702ba3b4c0328752810b088c0fe837506b607640d9872d1d3a00bc340858d1dae398415681d50d8a01940cf8be680cb1f545ed8b950516188a017c223005e07f40f4809102e2024c25b8db306ea0d8c032835b035e06cc0ec8945073e030c2ed8a8b015a0cf41098084815b07f41118db302e21a0441e808480cb36cc0b883530132030c10d8687020e151c0db8064813312dc1a28099073e027610d868712b6134204cc5db02be0c94217409382e200bc34285d1060a25d44bb8fa905de3c440f7409191ae00be18a84e10446024c0e781dd013210741d385b50b5e00a40178305067e3a0c1d58515028202441ef8db301b23aa430640918446208c76881050c1900be04c83150126077420e85af0b6a0e9c2708223013a0244017809f006e0302017ced1043a1a14007802e81230d5c2d785b5044607ac048839e813b16bc2da8223013a03046d981eb0b25027601b8249013d026604981dd03660c5427082230d5e38bc2c78747046215cc0ab85be81271abc1ae403980723142048cf8b017d017604c8e6a80930da405a8218808b25cc16740438006093201fce5f0142062a01ec4191b023cd4464403388320ac401e8b02805713bc50240298832012401486af11ad00a620c8029006600fc0188e8508d601fc01586b0807f10642a2809f0f521894019c4191f0613842d785b51e36188471086a5013e04c401f829900660274787403f88321384385822f063d00ce10d82f5024100be021821700460fea016c71b015900a620c802f1c3600a4016818102f218bc3868033013e010424582c680671abc312402d805e10641a0402989c200b40148a6a805f00bc20c849d092a0e9c02086251e36102a017c4191d0a00bc7ba83e50c920044016871108321384004839707e23a5431289730b6a1abc7aa83ab013e03740198828805f00bc742841909c20f940168711007e000c2d785b50d5e3d4c4b9809f01260244414403f87ca1892017c4190a8900b6385868306f500ae387815a80471c441d584dc8007000c0a6802f02f600bc0158045000616ec01180cf0665008e015802f007e00b40228003029a16ec2d8822303f20e2c0118e95135e05a41e883d500ba31b2067c0e1031900be0178003029a2eac0178003008a05345d383d1005900be01680cf07a200bc01f8b8c805f00b406783b90446114c2b685bb01a2038401580450b6e16c420c84e1006a00bc62380c5186a165c27884e504120eb454d40cf808a313401f8045171200b411180cf0b760344070802b0b6215b415387650fbe036c02285b70ede310c3b087ab01de04a410484ad08f2149c316866881b71064270860701b5034602280d117cd036e36980350b8e17a2068c39b0059033e00180cf008a011c06a40cf80060534022802d005616c420c84e10c4200d4067804704ee36642ed83bb1b0d00ae022802b008e2f9c015802d019f011c1cd402b80060534016802b019e0f445d540cf800605340158045174d00ae3f2802d0446) (ReplayFast.packedGroup 6 0xe2012c419044619fc0124049865a289201cc01d083227744ed898513c2277c0e380f680670074019804900720134189403980920b04028805b075200cc00e831300721db44a584ce80730b0402883a903b2007402480330626018c20c85c3008e0c8c1c881bb05ce00e2024c1d900660b0402883a900b60c14008835b04f6096402481b5085e1db41c88047083227d44fc85e317d50126157818300d20122028c0330582076420c82b50eba396c02f81770d1210cc4de827f0b4d00ce0198595049a0b040ec8301051202dc02d8e9b00360c3c00e8051095a3a7413d88cb0c763b5c348405183b20b041878033060216541268289003602dc02d8e9b003a014410784af08be1b2c02783fb0916122416a867a80a33a74249863b0fcd00ce747801b061e011c5f4841900661cdc379404d860a0c0420c85c30b4e011c1de8d708087176c19b40418f9a09ca01ec69f02022df201bc1a10256172a018ca1f017228b440b898a8057151c29f8094804f170c2d3802580322fa2005c0a3008e211c00c8a2d131621040b68a1e800f001c012801f06ba06c472f80a1000615c404a841f0b0a346a003c025003e0d740d986210ae2385c005800707e2010401183fa804b15c41be8025093a007c581841c80471a940114025804e007e35785710cde007c5548285085a211c78d857106fa385c3578095003e151c2e1866f15520a14216841d000e099401b8275088600944a3822b00e200544d7401f8d5e00ac1c5801e805b006402a401f800615c41be80371c2e0e0478d801f0032015423186d0803f15c435780950ec6385c00485ab0006161c337801f000e00dc1c08f1b00323b3c5ca8beb16f22d745f68bb117be2f5c5e1811d00a100ae2b88e1700160014015858707ca3d4c07f809480570a142b88e170016001c1be8031005602542a480310ae20df470b8007001600ac04a8585085a19bc206802d0e221b14026849f0a8e00dc78d8ecf07e609d401e8003045500f62b8837d1c2e001c005803100560254216866f081a00b428482810b8500b62b88e17000e02542a383b11d2a00dc78d841d008625e41fd8265010e006413a8079007a27841b6893913ba00b44ed403d84b61832015ce8300560b5c36083b0806315c41be803d146e0e9a015c33f093a2442013c0370ae23372012c02508d606a2012cc930352088c70c845d08ca31646458c8d029200dc632400f801e397c6818025001e00c41688f1b0042386c742845d004e00ac3858725066a133476c88148057132c7038472804f008478d803105a2003c01280371c361ccc1b180271e3a14fc737802b00ae10843158f47074e0fec0dc82931a35015e3a3841d1875009e0188e950be6056c03e40259606003e0078c531a06009401882d1004e3b7c2f9854a804f009401882d1001e006c754801d08323c6c010805700b23c7474280b30a7a11747a1807f09ee09bc01383e1023237fc189407f803610641518d1503fa2aa409140599abe003a02bc025001e054c02b86b50399015e007803105a2006c00c802502a6106478d8f1d054614f468a803983fa1c8c5f54025801e314c01882d1001e006c01080251e3a340c29f8e6f0c0617cc27f80b4804f2f9c4158038804b0084135800f806e3c6c0128027004201fc02c80571ef2003c61e830909a5003e02b805b001e3c6c1268f1d0a7a08847878741083a1d1c0b88be280ff00c403f4027806e00940188f1b1d3a009c7ba807d14d6016402b8f791d0a124c0648c3d024d009e74e8e851e36009401b824d02fa00540c484e10062117424981e1187a0b840c180dd013500967428025093a340c75480311e36020419883ef00320b0408140259d0a11746818e1b1e36020478e855b1d0a110c75481611d2a235c20e87470c16009c012802b864200ac5034027866a1e8a012cd2d19d6389c6f040218082009401b8bab004231441198bea80430a1401b80250082008404e8027175618ac68180990e8e094c30a4027850a00dc01280410042386c0188f1d0a7a340c2ad8097019a31546078b8d1756009c2758c4c813b008478e853d1d0a124c1ca809d082e151204ec0211e3a14f47428493072a003c681803113ee0e2204bc09d004a311a010c09d004a00842328423188d008604e80250042311a020c0ad0351008601280371756108c2368037088600941428021013a02b40208229012d00860128b71050a009405e8423088611b423c8b8d18aa031431884290f621d1401040bd804a313204ec48308ba0902012c09d017a0df41bf853d000a0e542418e85084600941ef8c38817b027401b828508ca030405e8d2f1a6e0f7c1df8d28817b02f4232803701822e9a05ec45d08ca02fc06080c71e3a14f44b9855b08da027401b80bd07be0fb406180ce817b030401b80bc819f0d7c66684eb1a31031e04e80371a6234ac1ef83bf1a49030606380bf006202b478e853d050a0274221845d08da119406080cd87ce0f945088973054606ec29886cc81930d4c0dd40c788ca0a1404e844308ba11b405680bf01820f7c06380c907be3c742ad80cd077e2e14603802709d503361ef83bf186d0326627863118160a3440c87f70ed61ed45c440c781e2310a060cc39188200dc61d80c1170d030e0c18e6908e503063058148817f027405f83bf07ae2da41ef8b66817f))) (q (q (ReplayFast.packedGroup 6 0x45c002857f007f0ad44d78b7902ce2d72011cbeb000600fc011800f16b9008e1e78022807f003c5ae83d717cd00ee001805c8053000c01d402397c614b402140078c760b2c02680f28007000c05088d6800701d418180a311ae027c001800707be39542c9400791ae018c0038589014617e403a800300523b447c580230b6a098401f82968053028c00180288047008c13440a391ae005c717409f813e02860038e2e8117022c05740759842006c03a404b87fa38bc05140298032397c02188d71cbe03042fc80290142012c04f81b907b6001c1fc40a181420302014c0c11cbe17e4014835d01420d5c0d880bf05d61c440fd8214817f390c05f40c18032397c02140bf92ea12b205ec4c301b20f7c0fc40b78cd63e245738c40816704bc073847e811f168c04787c30e0a076a054c5a10e3202a43f788031ea102a639e875107ea069c09940738172015e02b804700e5029e05d8d5c80e700a402140579d2a013419c80a70032288c5158085135e276403981c300520d145168a210f861c742d283a1028e1f243e287cb01c602dc04783870ee21e2c39c87e90e02089c18d80ab1aca081c02b407387fa028c0398628814f3a5451589af009a0ce404b8029068a0c3c5168a2101661c740a384d5017606aa026c04d061e029a026c0a7012e0132053ce9d0032025c377825f0085025e04b832f0d5a0d5a04bc6610cb6025a02cc1c300b1027616280a681231f9400c408383860704041407f813a2da2022c5a30d3900de2048080803f28ac31a8a0e80370034005c019061e006c005400d80fe024431583fd003e003403f8091001e01bc02285f70c490036303800d006e08b2048c07f001e02a40488f0707be3bd2048c06f1d2a0242054c06f031e003c798407f80de003c0c7801701a901a641880a880a3100c200807e80870144021400b80a2002a01ac051006900ce028803280bf014402f403980a200e2011c069004502ee028892c816f014406540b580a21bf2059c069047102c602883ae80c301a403040ad80a2211a054c0510d910296028881e814701443a3409d80a20f2204dc0691021026602887d0812f01a41b7409580a225a2043c05112b902160288946810701444a8408180a225aa03fc05112c901be028808080d301442704055810a0a7408a404b999e03f4256403b80a23dba01bc003151100a603988d6801b38bc20a80a100760bdc7888a23001a014401489cf125e1c5c034402980a2257c001800d00760094717806f009600dc0148b5c801b00ec17b80031c5e00343ee8a8d0d0a01541a3400d94f600ec717805100060bdc3ee8a23151a27041e4802900aa0b7419d8b61001a0cba01dc03b1c5e3c4400b88d6807700ec182802517b100ee543807f13a20284028892f0392009401d898280ff02844cb80b900fa070c012803b931e1f2c39c803a80fb01444af407980e2272a001c00311ad0176028841c808b3bd40228f0680a7017422b84f8806f27f44d182ff159500b63708024800314a43e38e750f921d2c01b802d025e0294000402d8152068c2e4402b86ce19d2009cda51ad2183c6d34011802600440168165002700b474e802b00261072015c07d00a6160c2a686ab0056152413e8285010207e2009c01300f101f602986ab1d2a0aea03cc0530b120a1404f407388323a5404080031d2a1064496801916b90156310841909c2190201aca9100aa00d42508a2480ab01ac4cc8a911d2a397c17b830f060a015400c83af129e36d451a84090156043409640559d2a2a4402380730bca0152034c4ef0541019e37b87010c39016e74a8a2e809b0aa40f1402f809200ba025c4f300b5004e001801900262f8c396841917d602041e78b5c80772a947944035891e1784529402d8d56014c15d85850b060bba00fc0290c55005e3578013002e00b42168f6f003e00d43578013002e00b42168f8500560d4c01d804b04ce098a025c26707c2011c30480b11e5609b201dc01f006a011c19940358d5e004c00b802d085a170c1868301080d00b639b80ba802f000c00c800717ba004c0038003005a006400b8be6805b006420c83c10db9005e00c839a80273e14357802b13c6001c0018013002e09c402580190c0e2e545f58bdd17da2f6c16686d90eca1f7c2f483bb0b9e2f840338bc2802f1abc4f18003033a00640038621002e00ac13e804c80271abc4f18003033a188420c80171f0a00ac009856f022e00d40f8855d032e00b4397808080270e7c4f18621033201d44f180070006006419980690d5e0f7401d8013027e0b6c6d88be517d62fb45ae87f516f101d620c86bc80d308244f14063800605aa02fcba912aa01d449a405b89be1f5c0d180fb0f8d0166276816f06f2149202bc7f3047501560408c9080a30044581401d803a1b82021c747083a2f8a01dc59f0086004a01cc9571322293452f80d314c100ce023884c805f1a7c017400b8032011c187830d144602e4023800b128d00c601d898a8037000c3c140118022301475881ad003500960238a22803b17743d0852d03fd0046019801d1e6a0c1400889d8803b007420c84c1085a3a2439b8e8e803b00cc62982f7004a00e4180824d040e014402a801d083200c202ac207010610646938a2c80a300cc629802505ee00e400d801d095e083c235804d97ba0e6c5f340398032) (ReplayFast.packedGroup 6 0x3c04681e51082283a000c04100ae28c405180410022021400e80171d221f2c3f4800f0e3a3b0c507800b135e007c4c587c70fc21f243c381c9150a2884009807b1e66210419c81b317d6287c26d8171069e04345148e6100020b7a009c041001626bc00f898b0022021400e80171d221f2c3f487390f921ee43a581c900262894443888b0e3a003c00c89d90c3613f4015808b0b3202ac38285ef0bda16740d3808900da12540598a268017010400f898b0022021400e80171d221f2c3f481c90026289438e800f02c2073c005802f14623ccc05184fd0056165432785d1092a0be45e88a26803f01ac048801300822894042801d002202e400f8a2914461684790864f05ae0244014401f8172007c02089af01222fac0088085003a005c74887cb0fd21f143de800f0fca27642d1806703da0e9403180d6803f00440208085003a07240078e951462007c19c80a309b5007e7a28e95017200440208085003a005c74887cb0fd20c344ec80a30139005e00b804100223a5400f400b803a003c02080910032002c0508ac90061005e0208017002100c6420823e803f13bc518401789e226ba009c0410062276400880850392007401980130172053c00f80171315004e0198013008226bc008801d0e3a003c0d28ecb03ae262c17b8948806701040088035003a021474887c70fc2004c4d783391d2a0d0c5188613144100c60208085002626bc221801d002200c419c834915920d0c51880491d722882018c0410066283c00989af00222b2474a8841017228c431e8031143d00d627480108067004c02080331d2a26ba019c03308861d3a019c0130022007438e800f00821df43e587e9135e02147618e95014500be0268349135d004e017801300e500be0b084430022007400784ed0082146451885e10075008e0208084803f006401740138026004434984ed02c2008c17b801d00823bdc1ae80850176287c3e98789003d00be00e800f00820044042808f13b1008e00980110386007400784ed1f5e1f243fe81610082008c05d89d900de168c0178019190100be0b0806f005e002c647402f8b2a1a74382800b0289008e0b0844300821f9401183010079008e00e800f00222654043807100c900862f0804a80270044349801d09da0584221802f004219ac28c80130d2a0e0c6f84013888605840108519005e165400e80110386003c2768faf0f921ff401189e913f202540388059133e0c3400940218022070c00e800f09da3ebc3e487fd0066050c327816108861adc19c8257004100ce00881c3003a003c7d787c90ffa0bf4010c04104160082017c01d0022070c00784ed1f5e1f243fe867902c2110c38e8041184a1a5c17b864f0caa00bc02185d50672029c510402f808228c2011c67905f60112010c67905b21a4c00e80410d4601144ec401d8082029200bc2f71e8900460208a2a801f1024001807c801300140038443008e00ba003c1dd06ba0c3c00c8311093a00d474e801b005a008c01f803918ea01da002c0070a5a3a740088e5f002e01d40048007003a12ac002801b001d0016004837d06fe008409b804f0a7a00144118820803b3a5472f80090202025c00e4017802e025c72f800900b6007609c80970012001c18781dd006a006424c817f081d005e72f801b000e0044004805b1d2a005c0208aa90d3e02940168085006600945d485a118bd004672f801b012200b2007c0d9005a0f7c00e80248013003c74a806f001214240128285002202f2007c5091d2a01bc01640098a123a5403782d7092600b407c80a0800f2004004809f1d2a01440808037001e305400382f300de2da2003c00f00aa017c1db800703f1017e74a8f1f1f5620d202ac00f1d2a0144080803700de014e0298c14801f002474a800f00fd002601b8373000630541be837f035200842a08009022a04dc21f40519562126c01b8051004a027c5f1405186e6017c02a802100a1017e1b981a900a3000c60a40379d2a02b40288037080202c45b44037815a00dc0288e9516d201e404040519d2a01ba027cf6306fe008476f85f30012106a01dc03b1bc9012e3358f891be1010e55f8e9f0d6d01060238beb014601040238e9500de2d72020ce95017500e6011859e805b008c19940159d2a0054014c0a317d5005600a8e95008e397c00c830f060200e2003c043005200440038385008200b40254041809e001c281809702ea0fac02083288097012c5f140419d2a3c9c0aa40078022013c28180970dd63a54021802909aa193c0038041065219cc02582b716d201fc05289af00be02d42d080831dd101061f5817100820ffc5f140079eb6001c1f586e1009601fa027c09700a22344287847108ea14fc027804300521bac0378061135e0ffc5b48c1507aa2142030c6eb023d014602180510cca0d62028c04300521b941ac865f013605cc030400380060142034c00300d102be0018a88806b000c01a40ad80062a42049c003012502960018a2c8067000c01940278006009a01cc0030071028e00181128143000c056409f8006029204cc003013101d60018a0c80c7000c2e1405d80062aaa021c6eb1d3900fe00887e300861bac01f82b503fa2762021c00317d600443f1872316ba0f54159403f822e3a5437583dd0086090c01f40438dd60e3c74a80430e9a087430283288087)) (q (ReplayFast.packedGroup 3 0x2fac01280270b420c040348aa9048e3142002c00900060ff400080070172008c002805d152a397c17b800b13f20b1454680a9093e267a005c001000a397c02e80070172008c3f28301133e29e40b68a8c801300040048007000a110c33580410092028c6cf40098002397c0038005088619ac0118093058a002c00a89f9061a0022005c4f50002001c04980030a5a001422180208007000400380051e7a1354755800317c63a7472f85530036003c0058053035202dc4e2805c801f000c0008e9d1cbe006c1b58e6c8017000c5f180471449000e0078003015d0006020801d0022021400f898b000202e40a789d9002e) (ReplayFast.packedGroup 2 0x8003000a3a7472f800d0a5a00b2002c0930012000400380b900460014541800b001e26640e9816d14ce2104538400f8fca002e0008007017200240028a830b420024000800700c602645f440058002127c00285e10002001c05c80231cbe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23981 : (runProg 6 (evenMask 217) (s23981,get4 s23981 0) p23981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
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
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h4 h26 h38 h68 h86 h88 h90 h96 h100 h102 h103 h108 h118 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u111 := (R u127 (R u103 (R u79 Z2447 79) 103) 127)
  have good : Claims4 f s23981 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u86 86),Z5295,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u38 Z2042 38),(R (R Z6826 u4 4) u68 68),(R u38 Z2042 38),(R u38 Z2042 38)⟩,(R u127 (R u103 Z2849 103) 127)⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4244,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1088,(R (R Z5530 u26 26) u90 90),Z1088,Z1088⟩,⟨(R Z2214 u44 44),(R Z6947 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3049 127)⟩,⟨⟨(R Z508 u90 90),Z4658,(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R u96 Z1425 96),(R (R (R Z6023 u4 4) u68 68) u118 118),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2378,(R Z7200 u118 118),Z2378,Z2378⟩,(R u63 Z3238 63)⟩,⟨⟨Z708,Z4900,Z708,Z708⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z6738 u4 4) u68 68),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2610 49),(R Z7530 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3980,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,(R (R (R Z5328 u26 26) u86 86) u90 90),Z969,Z969⟩,⟨Z2084,(R (R Z6848 u4 4) u68 68),Z2084,Z2084⟩,Z2891⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R Z4302 u86 86),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1167,(R (R Z5580 u26 26) u90 90),Z1167,Z1167⟩,⟨(R u108 Z2284 108),Z6989,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3099⟩,⟨⟨(R u79 Z555 79),Z4724,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1480,(R Z6227 u118 118),Z1480,Z1480⟩,⟨Z2454,(R Z7255 u118 118),Z2454,Z2454⟩,Z3318⟩,⟨⟨(R u15 Z731 15),(R Z5015 u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1843 u4 4) u44 44),(R (R Z6756 u4 4) u68 68),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨Z2664,(R Z7586 u118 118),Z2664,Z2664⟩,Z3661⟩⟩,⟨⟨⟨(R Z113 u4 4),(R Z4060 u86 86),(R Z113 u4 4),(R Z113 u4 4)⟩,⟨(R Z996 u4 4),(R (R Z5375 u86 86) u100 100),(R Z996 u4 4),(R Z996 u4 4)⟩,⟨Z2135,(R (R Z6868 u4 4) u68 68),Z2135,Z2135⟩,(R u113 Z2947 113)⟩,⟨⟨(R u1 Z408 1),(R (R Z4396 u26 26) u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1195,(R Z5778 u100 100),Z1195,Z1195⟩,⟨Z2330,(R Z7025 u118 118),Z2330,Z2330⟩,(R u127 Z3152 127)⟩,⟨⟨(R Z612 u68 68),Z4781,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1520,Z6591,Z1520,Z1520⟩,⟨(R u113 Z2527 113),Z7358,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3417⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5105 u26 26) u90 90) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1933 38),(R (R Z6778 u4 4) u68 68),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2697 u100 100),Z7755,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4168,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1070 u86 86),(R Z5417 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 Z2166 108),Z6901,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3002⟩,⟨⟨Z460,Z4448,Z460,Z460⟩,⟨Z1369,Z5867,Z1369,Z1369⟩,⟨Z2354,Z7131,Z2354,Z2354⟩,Z3201⟩,⟨⟨Z671,(R (R Z4819 u26 26) u90 90),Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6720 u4 4) u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2545 49),(R Z7484 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5206 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u103 Z2006 103),(R (R (R Z6798 u4 4) u68 68) u88 88),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u38 Z2767 38),Z7819,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,Z5307,Z922,Z922⟩,⟨(R u38 Z2046 38),(R (R Z6833 u4 4) u68 68),(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z2860⟩,⟨⟨(R u15 Z302 15),(R (R (R Z4258 u26 26) u86 86) u90 90),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1092,(R (R (R Z5548 u26 26) u90 90) u100 100),Z1092,Z1092⟩,⟨(R u108 Z2223 108),(R Z6952 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3057 127)⟩,⟨⟨(R u15 Z513 15),Z4676,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1429,Z6087,Z1429,Z1429⟩,⟨Z2386,(R Z7208 u88 88),Z2386,Z2386⟩,(R u63 Z3247 63)⟩,⟨⟨Z714,(R Z4937 u86 86),Z714,Z714⟩,⟨Z1774,(R (R Z6744 u4 4) u68 68),Z1774,Z1774⟩,⟨(R u113 Z2624 113),(R (R Z7544 u88 88) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3996 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z974,(R (R (R Z5335 u26 26) u86 86) u90 90),Z974,Z974⟩,⟨Z2107,(R (R Z6853 u4 4) u68 68),Z2107,Z2107⟩,(R (R Z2910 u88 88) u128 128)⟩,⟨⟨(R Z375 u4 4),Z4320,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5584 u26 26) u90 90),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u108 Z2291 108),Z6997,(R u108 Z2291 108),(R u108 Z2291 108)⟩,(R u108 Z3107 108)⟩,⟨⟨Z565,Z4751,Z565,Z565⟩,⟨Z1490,Z6495,Z1490,Z1490⟩,⟨Z2478,Z7271,Z2478,Z2478⟩,Z3325⟩,⟨⟨(R u15 Z736 15),(R (R Z5059 u26 26) u90 90),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u38 Z1880 38),(R (R Z6761 u4 4) u68 68),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2669,(R Z7687 u118 118),Z2669,Z2669⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4076,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1011,(R (R Z5379 u86 86) u100 100),Z1011,Z1011⟩,⟨Z2143,(R (R Z6873 u4 4) u68 68),Z2143,Z2143⟩,(R u113 Z2956 113)⟩,⟨⟨(R u1 Z426 1),(R (R Z4409 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1235,(R Z5783 u100 100),Z1235,Z1235⟩,⟨Z2341,(R Z7036 u118 118),Z2341,Z2341⟩,(R u127 Z3163 127)⟩,⟨⟨(R u15 Z622 15),(R Z4786 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u96 Z1542 96),(R Z6623 u118 118),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2531 113),Z7394,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3433⟩,⟨⟨(R u15 Z767 15),(R (R Z5114 u26 26) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1937 38),(R (R Z6782 u4 4) u68 68),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u49 Z2701 49),(R Z7764 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3760⟩⟩,⟨⟨⟨Z247,Z4188,Z247,Z247⟩,⟨Z1075,(R (R Z5427 u26 26) u90 90),Z1075,Z1075⟩,⟨(R u108 Z2175 108),Z6906,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R Z3013 u90 90)⟩,⟨⟨(R Z482 u26 26),(R Z4476 u100 100),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1376,(R (R Z5959 u4 4) u68 68),Z1376,Z1376⟩,⟨(R u38 Z2359 38),Z7136,(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3213⟩,⟨⟨Z689,(R (R Z4825 u26 26) u90 90),Z689,Z689⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6724 u4 4) u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),(R Z7508 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5219,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u103 Z2013 103),(R (R (R Z6803 u4 4) u68 68) u88 88),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2775,Z7837,Z2775,Z2775⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z948,(R Z5314 u86 86),Z948,Z948⟩,⟨Z2050,(R (R Z6839 u4 4) u68 68),Z2050,Z2050⟩,Z2874⟩,⟨⟨(R u79 Z328 79),(R Z4268 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1096,(R (R Z5569 u26 26) u90 90),Z1096,Z1096⟩,⟨(R Z2241 u111 111),(R (R Z6957 u88 88) u118 118),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3068⟩,⟨⟨(R u15 Z530 15),Z4692,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u96 Z1439 96),Z6135,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2395 u102 102),(R Z7225 u118 118),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128)⟩,⟨⟨Z719,(R Z4951 u86 86),Z719,Z719⟩,⟨(R u103 Z1808 103),(R (R Z6748 u4 4) u68 68),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2635 113),(R Z7554 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4028,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z981,(R (R (R Z5339 u26 26) u86 86) u90 90),Z981,Z981⟩,⟨Z2112,(R (R Z6859 u4 4) u68 68),Z2112,Z2112⟩,(R u49 Z2920 49)⟩,⟨⟨(R Z379 u4 4),Z4352,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R Z1181 u95 95),(R Z5768 u100 100),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2295,Z7009,Z2295,Z2295⟩,(R Z3119 u128 128)⟩,⟨⟨(R Z588 u44 44),Z4761,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1495 u95 95),Z6535,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u108 Z2498 108),Z7279,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3345⟩,⟨⟨(R u79 Z743 79),(R Z5075 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1922 u102 102),(R (R (R Z6765 u4 4) u68 68) u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2680,Z7740,Z2680,Z2680⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4124,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z5400 u86 86),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2153,(R (R (R Z6881 u4 4) u68 68) u118 118),Z2153,Z2153⟩,Z2966⟩,⟨⟨(R u65 Z441 65),(R (R Z4413 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1283 u90 90),Z5847,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2345 u111 111),(R Z7084 u88 88),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3175⟩,⟨⟨(R u79 Z647 79),(R Z4795 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6695 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),(R Z7408 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3439⟩,⟨⟨(R u79 Z788 79),(R Z5155 u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1941 38),(R (R Z6789 u4 4) u68 68),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2719 49),Z7791,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u38 Z262 38),(R (R Z4198 u26 26) u90 90),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1080,(R (R Z5514 u26 26) u90 90),Z1080,Z1080⟩,⟨Z2179,(R Z6915 u118 118),Z2179,Z2179⟩,(R Z3017 u90 90)⟩,⟨⟨Z486,Z4512,Z486,Z486⟩,⟨(R Z1390 u95 95),(R (R Z5991 u4 4) u68 68),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u38 Z2363 38),Z7162,(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R Z3226 u128 128)⟩,⟨⟨Z694,(R Z4864 u100 100),Z694,Z694⟩,⟨Z1712,(R (R (R Z6729 u4 4) u68 68) u118 118),Z1712,Z1712⟩,⟨(R u113 Z2570 113),(R Z7519 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3510⟩,⟨⟨(R Z885 u26 26),(R (R Z5228 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u103 Z2022 103),(R (R Z6810 u4 4) u68 68),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u63 Z2815 63),(R Z7851 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z964,(R Z5324 u86 86),Z964,Z964⟩,⟨(R u103 Z2066 103),(R (R Z6844 u4 4) u68 68),(R u103 Z2066 103),(R u103 Z2066 103)⟩,Z2882⟩,⟨⟨(R u79 Z340 79),(R Z4292 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1130,(R (R Z5575 u26 26) u90 90),Z1130,Z1130⟩,⟨(R u108 Z2274 108),Z6981,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R Z3094 u44 44)⟩,⟨⟨(R u79 Z544 79),Z4710,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1470,Z6199,Z1470,Z1470⟩,⟨(R Z2400 u102 102),Z7241,(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z726 15),(R (R Z4972 u26 26) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1821,(R (R Z6752 u4 4) u68 68),Z1821,Z1821⟩,⟨Z2656,(R (R Z7562 u88 88) u118 118),Z2656,Z2656⟩,Z3642⟩⟩,⟨⟨⟨Z88,Z4040,Z88,Z88⟩,⟨(R Z991 u4 4),(R Z5351 u86 86),(R Z991 u4 4),(R Z991 u4 4)⟩,⟨Z2130,(R (R Z6863 u4 4) u68 68),Z2130,Z2130⟩,(R u49 Z2932 49)⟩,⟨⟨(R Z401 u68 68),(R (R Z4374 u26 26) u90 90),(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1188,(R Z5773 u100 100),Z1188,Z1188⟩,⟨Z2326,Z7015,Z2326,Z2326⟩,(R u63 Z3127 63)⟩,⟨⟨(R u108 Z601 108),(R Z4768 u86 86),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1500,Z6559,Z1500,Z1500⟩,⟨(R u49 Z2518 49),(R Z7290 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3395⟩,⟨⟨(R u79 Z751 79),(R Z5085 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1929 38),(R (R Z6771 u4 4) u68 68),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2688,Z7747,Z2688,Z2688⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4140,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1046,(R Z5413 u86 86),Z1046,Z1046⟩,⟨(R Z2157 u44 44),(R Z6887 u88 88),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R Z2990 u26 26)⟩,⟨⟨(R u65 Z450 65),(R (R Z4418 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1341,Z5855,Z1341,Z1341⟩,⟨(R u38 Z2350 38),(R Z7091 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3195⟩,⟨⟨(R u79 Z658 79),(R (R Z4799 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z6715 u4 4) u68 68),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u113 Z2540 113),Z7433,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3456⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R (R Z5194 u26 26) u86 86) u90 90),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u38 Z1946 38),(R (R (R Z6794 u4 4) u68 68) u88 88),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u113 Z2744 113),Z7807,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3774⟩⟩,⟨⟨⟨Z284,Z4232,Z284,Z284⟩,⟨Z1084,(R (R Z5520 u26 26) u90 90),Z1084,Z1084⟩,⟨Z2189,Z6934,Z2189,Z2189⟩,(R u63 Z3025 63)⟩,⟨⟨Z500,(R Z4576 u100 100),Z500,Z500⟩,⟨Z1402,(R (R Z6007 u4 4) u68 68),Z1402,Z1402⟩,⟨Z2367,Z7173,Z2367,Z2367⟩,(R u63 Z3233 63)⟩,⟨⟨Z702,Z4894,Z702,Z702⟩,⟨Z1736,(R (R (R Z6734 u4 4) u68 68) u88 88),Z1736,Z1736⟩,⟨(R u113 Z2577 113),(R Z7525 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3528⟩,⟨⟨(R Z889 u26 26),(R (R Z5234 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z6819 u4 4) u68 68),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,(R u127 (R u103 Z2840 103) 127),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z914 u90 90),Z5296,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u38 Z2043 38),(R (R (R Z6827 u4 4) u68 68) u118 118),(R u38 Z2043 38),(R u38 Z2043 38)⟩,(R u127 Z2850 127)⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4252,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1089,(R (R (R Z5544 u26 26) u90 90) u100 100),Z1089,Z1089⟩,⟨(R u108 Z2217 108),(R Z6948 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3050 127)⟩,⟨⟨(R Z510 u90 90),Z4660,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u96 Z1426 96),(R (R Z6025 u4 4) u68 68),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2380,(R Z7203 u88 88),Z2380,Z2380⟩,(R u63 Z3239 63)⟩,⟨⟨Z711,(R Z4911 u100 100),Z711,Z711⟩,⟨(R Z1762 u100 100),(R (R Z6739 u4 4) u68 68),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2621 113),(R Z7539 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3984,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z970,(R (R (R (R Z5330 u26 26) u86 86) u90 90) u100 100),Z970,Z970⟩,⟨Z2086,(R (R Z6849 u4 4) u68 68),Z2086,Z2086⟩,(R (R Z2906 u118 118) u128 128)⟩,⟨⟨Z353,(R Z4304 u86 86),Z353,Z353⟩,⟨Z1168,(R (R Z5581 u26 26) u90 90),Z1168,Z1168⟩,⟨(R u108 Z2287 108),(R Z6990 u118 118),(R u108 Z2287 108),(R u108 Z2287 108)⟩,(R u108 Z3100 108)⟩,⟨⟨(R u79 Z556 79),(R Z4735 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1481,Z6311,Z1481,Z1481⟩,⟨(R Z2475 u44 44),Z7256,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3320⟩,⟨⟨(R u15 Z732 15),(R Z5017 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1844 u4 4) u44 44),(R (R Z6757 u4 4) u68 68),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨Z2665,Z7629,Z2665,Z2665⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4064,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z998,(R (R Z5376 u86 86) u100 100),Z998,Z998⟩,⟨Z2136,(R (R Z6870 u4 4) u68 68),Z2136,Z2136⟩,(R u113 Z2952 113)⟩,⟨⟨(R u1 Z414 1),(R (R Z4400 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1198,(R Z5779 u100 100),Z1198,Z1198⟩,⟨Z2338,Z7031,Z2338,Z2338⟩,(R u127 Z3153 127)⟩,⟨⟨Z618,Z4783,Z618,Z618⟩,⟨(R u96 Z1529 96),(R Z6595 u118 118),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2528 113),(R Z7360 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3418⟩,⟨⟨(R u15 Z762 15),(R (R Z5111 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1934 38),(R (R (R Z6779 u4 4) u68 68) u88 88),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2698 u100 100),(R Z7757 u118 118),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4172,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1071 u86 86),(R (R Z5418 u26 26) u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2167,Z6902,Z2167,Z2167⟩,Z3005⟩,⟨⟨Z470,Z4456,Z470,Z470⟩,⟨Z1370,Z5870,Z1370,Z1370⟩,⟨(R u38 Z2356 38),Z7133,(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3203⟩,⟨⟨Z676,(R (R Z4822 u26 26) u90 90),Z676,Z676⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6721 u4 4) u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),Z7485,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5207 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u103 Z2007 103),(R (R (R Z6799 u4 4) u68 68) u88 88),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2768,(R Z7821 u118 118),Z2768,Z2768⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z5309,Z935,Z935⟩,⟨Z2047,(R (R Z6835 u4 4) u68 68),Z2047,Z2047⟩,Z2870⟩,⟨⟨(R u15 Z305 15),(R (R (R Z4259 u26 26) u86 86) u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1093,(R (R (R Z5549 u26 26) u90 90) u100 100),Z1093,Z1093⟩,⟨(R u108 Z2224 108),(R Z6953 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u15 Z517 15),Z4680,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1430,Z6091,Z1430,Z1430⟩,⟨Z2387,(R Z7211 u88 88),Z2387,Z2387⟩,(R u127 Z3253 127)⟩,⟨⟨Z715,(R (R (R Z4938 u26 26) u86 86) u90 90),Z715,Z715⟩,⟨Z1785,(R (R Z6745 u4 4) u68 68),Z1785,Z1785⟩,⟨(R u113 Z2632 113),(R Z7548 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4000,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z975,(R (R (R Z5336 u26 26) u86 86) u90 90),Z975,Z975⟩,⟨Z2108,(R (R (R Z6854 u4 4) u68 68) u118 118),Z2108,Z2108⟩,(R (R (R Z2911 u88 88) u118 118) u128 128)⟩,⟨⟨(R Z376 u4 4),Z4324,(R Z376 u4 4),(R Z376 u4 4)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5585 u26 26) u90 90),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6998,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,(R u108 Z3111 108)⟩,⟨⟨Z568,(R Z4752 u86 86),Z568,Z568⟩,⟨Z1491,Z6499,Z1491,Z1491⟩,⟨(R Z2479 u44 44),Z7272,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3335⟩,⟨⟨(R u15 Z737 15),(R Z5063 u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1897 u39 39),(R (R (R Z6762 u4 4) u68 68) u118 118),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨Z2670,(R Z7716 u118 118),Z2670,Z2670⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4084 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1017 u68 68) u88 88),(R (R Z5380 u86 86) u100 100),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2144,(R (R Z6878 u4 4) u68 68),Z2144,Z2144⟩,(R u113 Z2958 113)⟩,⟨⟨(R u65 Z434 65),(R (R Z4410 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1259 u26 26),(R Z5784 u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2342 u111 111),Z7043,(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u15 Z634 15),(R Z4787 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6663,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2532 113),(R Z7400 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3434⟩,⟨⟨(R u79 Z785 79),(R Z5150 u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z1938 38),(R (R Z6783 u4 4) u68 68),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u49 Z2705 49),Z7765,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u38 Z256 38),(R Z4190 u86 86),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1077,(R (R Z5428 u26 26) u90 90),Z1077,Z1077⟩,⟨(R u108 Z2176 108),Z6907,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R Z3014 u90 90)⟩,⟨⟨(R Z483 u26 26),Z4492,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1382,(R (R Z5963 u4 4) u68 68),Z1382,Z1382⟩,⟨Z2360,Z7154,Z2360,Z2360⟩,Z3222⟩,⟨⟨Z690,(R Z4861 u100 100),Z690,Z690⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6725 u4 4) u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),(R Z7512 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5222 u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u103 Z2015 103),(R (R (R (R Z6804 u4 4) u68 68) u88 88) u118 118),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2806,(R Z7838 u118 118),Z2806,Z2806⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z949,(R Z5315 u86 86),Z949,Z949⟩,⟨(R Z2055 u39 39),(R (R Z6840 u4 4) u68 68),(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z2875⟩,⟨⟨(R u79 Z331 79),(R (R Z4274 u86 86) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1100,(R (R Z5570 u26 26) u90 90),Z1100,Z1100⟩,⟨(R u108 Z2269 108),(R Z6958 u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3071⟩,⟨⟨(R u15 Z531 15),Z4696,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1444 u90 90),Z6155,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R Z2396 u102 102),(R Z7236 u118 118),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u63 Z3265 63)⟩,⟨⟨Z720,(R (R Z4952 u26 26) u90 90),Z720,Z720⟩,⟨(R u103 Z1809 103),(R (R Z6749 u4 4) u68 68),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2636 113),(R (R Z7555 u88 88) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4032,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z983,(R (R Z5342 u86 86) u100 100),Z983,Z983⟩,⟨Z2113,(R (R Z6860 u4 4) u68 68),Z2113,Z2113⟩,(R u49 Z2921 49)⟩,⟨⟨Z383,Z4356,Z383,Z383⟩,⟨Z1183,(R Z5770 u100 100),Z1183,Z1183⟩,⟨Z2300,Z7010,Z2300,Z2300⟩,Z3124⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4762,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R Z1496 u95 95),Z6539,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R Z2504 u111 111) u128 128),Z7287,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3392⟩,⟨⟨(R u79 Z744 79),(R (R Z5078 u86 86) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1925 38),(R (R Z6767 u4 4) u68 68),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2682,Z7741,Z2682,Z2682⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4132,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z5402 u86 86),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2154,(R (R Z6882 u4 4) u68 68),Z2154,Z2154⟩,Z2976⟩,⟨⟨(R u65 Z446 65),(R (R Z4414 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1285 u90 90),Z5850,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2347 u111 111),(R Z7085 u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3177⟩,⟨⟨(R u79 Z648 79),(R Z4796 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 Z1644 96),(R Z6703 u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2537 113),(R (R Z7409 u88 88) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3451⟩,⟨⟨(R u79 Z789 79),Z5186,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1942 38),(R (R Z6790 u4 4) u68 68),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2738 113),Z7793,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u38 Z263 38),(R (R Z4200 u26 26) u90 90),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1081,(R (R Z5516 u26 26) u90 90),Z1081,Z1081⟩,⟨Z2180,Z6917,Z2180,Z2180⟩,Z3018⟩,⟨⟨Z492,(R Z4568 u100 100),Z492,Z492⟩,⟨(R Z1392 u95 95),(R (R Z5995 u4 4) u68 68),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2364,Z7167,Z2364,Z2364⟩,(R (R Z3227 u118 118) u128 128)⟩,⟨⟨Z695,(R Z4865 u100 100),Z695,Z695⟩,⟨(R u38 Z1723 38),(R (R Z6730 u4 4) u68 68),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2571 113),(R (R Z7520 u88 88) u118 118),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3512⟩,⟨⟨(R Z886 u26 26),(R (R Z5231 u26 26) u90 90),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R Z6812 u4 4) u68 68),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,(R u63 Z2824 63),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z965,(R Z5325 u86 86),Z965,Z965⟩,⟨Z2076,(R (R Z6845 u4 4) u68 68),Z2076,Z2076⟩,Z2883⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z4296 u86 86),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1141,(R (R Z5577 u26 26) u90 90),Z1141,Z1141⟩,⟨(R u108 Z2275 108),Z6982,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R Z3095 u44 44)⟩,⟨⟨(R u79 Z545 79),Z4712,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1471,Z6203,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7246 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z727 15),(R (R Z4976 u26 26) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1824,(R (R Z6753 u4 4) u68 68),Z1824,Z1824⟩,⟨Z2658,(R Z7563 u88 88),Z2658,Z2658⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4052,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z993 u4 4),(R (R Z5353 u86 86) u100 100),(R Z993 u4 4),(R Z993 u4 4)⟩,⟨Z2131,(R (R Z6865 u4 4) u68 68),Z2131,Z2131⟩,(R u113 Z2940 113)⟩,⟨⟨(R Z403 u88 88),(R (R Z4376 u26 26) u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1189,(R Z5774 u100 100),Z1189,Z1189⟩,⟨Z2327,Z7018,Z2327,Z2327⟩,(R u63 Z3128 63)⟩,⟨⟨(R u108 Z604 108),Z4769,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1508,(R Z6563 u118 118),Z1508,Z1508⟩,⟨(R u49 Z2524 49),(R Z7292 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3397⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z5086 u86 86),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u38 Z1930 38),(R (R Z6775 u4 4) u68 68),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2691,Z7750,Z2691,Z2691⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4144,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1048,(R Z5414 u86 86),Z1048,Z1048⟩,⟨(R u108 Z2163 108),Z6891,(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z2992⟩,⟨⟨(R u65 Z452 65),(R (R Z4420 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1343,Z5860,Z1343,Z1343⟩,⟨Z2351,(R Z7092 u88 88),Z2351,Z2351⟩,Z3196⟩,⟨⟨(R u79 Z659 79),Z4810,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R Z6716 u4 4) u68 68),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨Z2541,Z7441,Z2541,Z2541⟩,Z3458⟩,⟨⟨(R u79 Z793 79),(R (R Z5198 u86 86) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1948 38),(R (R (R Z6795 u4 4) u68 68) u88 88),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u113 Z2745 113),(R Z7813 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3793⟩⟩,⟨⟨⟨(R Z294 u86 86),Z4236,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1085,(R (R (R Z5522 u26 26) u90 90) u100 100),Z1085,Z1085⟩,⟨Z2203,Z6935,Z2203,Z2203⟩,(R u63 Z3035 63)⟩,⟨⟨Z503,(R Z4580 u100 100),Z503,Z503⟩,⟨Z1403,(R (R Z6013 u4 4) u68 68),Z1403,Z1403⟩,⟨(R u38 Z2368 38),Z7177,(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u63 Z3234 63)⟩,⟨⟨Z704,Z4895,Z704,Z704⟩,⟨Z1758,(R (R Z6735 u4 4) u68 68),Z1758,Z1758⟩,⟨(R Z2593 u118 118),(R Z7527 u88 88),(R Z2593 u118 118),(R Z2593 u118 118)⟩,Z3536⟩,⟨⟨Z906,(R Z5270 u100 100),Z906,Z906⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z6820 u4 4) u68 68),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u127 Z2841 127),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z5303,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u38 Z2044 38),(R (R Z6828 u4 4) u68 68),(R u38 Z2044 38),(R u38 Z2044 38)⟩,(R u127 (R u103 Z2852 103) 127)⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4256 u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1090,(R (R (R Z5546 u26 26) u90 90) u100 100),Z1090,Z1090⟩,⟨(R u108 Z2218 108),(R Z6949 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u127 Z3051 127)⟩,⟨⟨(R Z511 u90 90),Z4664,(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R u96 Z1427 96),(R (R Z6027 u4 4) u68 68),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2381,(R Z7204 u88 88),Z2381,Z2381⟩,(R u63 Z3241 63)⟩,⟨⟨Z712,(R Z4921 u86 86),Z712,Z712⟩,⟨(R Z1763 u102 102),(R (R Z6740 u4 4) u68 68),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2622 113),(R Z7540 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3988 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z971,(R (R (R Z5333 u26 26) u86 86) u90 90),Z971,Z971⟩,⟨Z2104,(R (R Z6850 u4 4) u68 68),Z2104,Z2104⟩,(R (R (R Z2907 u88 88) u118 118) u128 128)⟩,⟨⟨Z356,(R (R Z4314 u26 26) u90 90),Z356,Z356⟩,⟨Z1171,(R (R Z5582 u26 26) u90 90),Z1171,Z1171⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6993,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,(R u108 Z3105 108)⟩,⟨⟨(R u79 Z557 79),(R (R Z4737 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1482,(R Z6391 u88 88),Z1482,Z1482⟩,⟨(R Z2476 u44 44),Z7266,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3323⟩,⟨⟨(R u15 Z734 15),(R Z5018 u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1871,(R (R Z6758 u4 4) u68 68),Z1871,Z1871⟩,⟨Z2666,Z7682,Z2666,Z2666⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4068 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1000,(R (R Z5377 u86 86) u100 100),Z1000,Z1000⟩,⟨Z2141,(R (R Z6871 u4 4) u68 68),Z2141,Z2141⟩,(R u113 Z2953 113)⟩,⟨⟨(R u1 Z415 1),(R (R Z4404 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1201,(R Z5780 u100 100),Z1201,Z1201⟩,⟨Z2339,(R Z7032 u118 118),Z2339,Z2339⟩,(R u127 Z3154 127)⟩,⟨⟨(R u15 Z620 15),(R Z4784 u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u96 Z1530 96),Z6615,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2529 113),Z7361,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3420⟩,⟨⟨(R u15 Z763 15),(R (R Z5112 u26 26) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1935 38),(R (R Z6780 u4 4) u68 68),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R Z2699 u100 100),Z7758,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4176,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z5421 u26 26) u90 90) u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 Z2173 108),(R Z6903 u88 88),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3008⟩,⟨⟨Z472,Z4460,Z472,Z472⟩,⟨Z1371,(R (R Z5955 u4 4) u68 68),Z1371,Z1371⟩,⟨(R u38 Z2357 38),Z7134,(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3209⟩,⟨⟨Z682,(R (R Z4823 u26 26) u90 90),Z682,Z682⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6722 u4 4) u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),(R Z7502 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3491⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5208 u26 26) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u103 Z2009 103),(R (R (R Z6800 u4 4) u68 68) u88 88),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u38 Z2769 38),(R Z7828 u118 118),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,Z5311,Z936,Z936⟩,⟨Z2048,(R (R Z6836 u4 4) u68 68),Z2048,Z2048⟩,Z2871⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4260 u26 26) u86 86) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1094,(R (R (R Z5550 u26 26) u90 90) u100 100),Z1094,Z1094⟩,⟨(R u108 Z2225 108),(R Z6955 u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u15 Z518 15),Z4684,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u96 Z1437 96),(R Z6095 u118 118),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨Z2390,(R Z7212 u88 88),Z2390,Z2390⟩,(R u127 Z3254 127)⟩,⟨⟨Z716,(R (R Z4942 u86 86) u100 100),Z716,Z716⟩,⟨(R Z1786 u39 39),(R (R (R Z6746 u4 4) u68 68) u118 118),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2633 113),(R (R Z7550 u88 88) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4004,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z977,(R (R (R Z5337 u26 26) u86 86) u90 90),Z977,Z977⟩,⟨Z2109,(R (R Z6855 u4 4) u68 68),Z2109,Z2109⟩,Z2912⟩,⟨⟨Z377,(R Z4332 u100 100),Z377,Z377⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5586 u26 26) u90 90),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z6999 u118 118),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,(R u108 Z3113 108)⟩,⟨⟨(R Z586 u4 4),(R (R Z4754 u26 26) u90 90),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1493,Z6503,Z1493,Z1493⟩,⟨(R u108 Z2491 108),Z7274,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3341⟩,⟨⟨(R u15 Z741 15),(R Z5073 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u103 Z1911 103),(R (R Z6763 u4 4) u68 68),(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨Z2671,Z7737,Z2671,Z2671⟩,Z3699⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4112,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R (R Z1019 u68 68) u88 88),(R (R Z5381 u86 86) u100 100),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2145,(R (R (R Z6879 u4 4) u68 68) u118 118),Z2145,Z2145⟩,Z2961⟩,⟨⟨(R u65 Z437 65),(R (R Z4411 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1260 u26 26),(R Z5787 u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2343 u111 111),Z7046,(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z645 79),(R (R Z4789 u86 86) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6667 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),(R Z7401 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3436⟩,⟨⟨(R u79 Z786 79),(R Z5151 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1939 38),(R (R Z6784 u4 4) u68 68),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u49 Z2706 49),Z7767,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3762⟩⟩,⟨⟨⟨Z258,(R Z4192 u86 86),Z258,Z258⟩,⟨Z1078,(R (R Z5429 u26 26) u90 90),Z1078,Z1078⟩,⟨(R u108 Z2177 108),Z6913,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R Z3015 u90 90)⟩,⟨⟨(R Z484 u26 26),Z4496,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1388 u95 95),(R (R Z5967 u4 4) u68 68),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2361,(R Z7156 u118 118),Z2361,Z2361⟩,(R (R Z3224 u118 118) u128 128)⟩,⟨⟨Z691,(R Z4862 u100 100),Z691,Z691⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6727 u4 4) u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),(R Z7515 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5223 u26 26) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u103 Z2016 103),(R (R (R Z6805 u4 4) u68 68) u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u63 Z2808 63),Z7839,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z950,(R (R Z5317 u86 86) u100 100),Z950,Z950⟩,⟨(R u103 Z2064 103),(R (R Z6841 u4 4) u68 68),(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z2878⟩,⟨⟨(R u79 Z334 79),(R (R Z4276 u86 86) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1101,(R (R Z5571 u26 26) u90 90),Z1101,Z1101⟩,⟨(R u108 Z2271 108),(R Z6969 u118 118),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3086⟩,⟨⟨(R u79 Z539 79),Z4700,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1447,Z6159,Z1447,Z1447⟩,⟨(R Z2398 u102 102),Z7238,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3266 63)⟩,⟨⟨Z722,(R (R Z4966 u26 26) u90 90),Z722,Z722⟩,⟨(R Z1815 u100 100),(R (R (R Z6750 u4 4) u68 68) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2647,(R Z7556 u88 88),Z2647,Z2647⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4034,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z985,(R Z5345 u86 86),Z985,Z985⟩,⟨Z2115,(R (R (R Z6861 u4 4) u68 68) u118 118),Z2115,Z2115⟩,(R u49 Z2926 49)⟩,⟨⟨Z394,Z4360,Z394,Z394⟩,⟨Z1185,(R Z5771 u100 100),Z1185,Z1185⟩,⟨Z2318,Z7012,Z2318,Z2318⟩,(R u63 Z3125 63)⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4766,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R Z1497 u95 95),Z6547,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2511 49),(R Z7288 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3393⟩,⟨⟨(R u79 Z747 79),(R Z5083 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1927 38),(R (R Z6768 u4 4) u68 68),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2684,Z7744,Z2684,Z2684⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4134 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1023,(R Z5408 u86 86),Z1023,Z1023⟩,⟨Z2155,(R (R (R Z6883 u4 4) u68 68) u118 118),Z2155,Z2155⟩,Z2977⟩,⟨⟨(R u65 Z447 65),(R (R Z4415 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1286 u90 90),Z5851,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2348,(R Z7088 u88 88),Z2348,Z2348⟩,Z3188⟩,⟨⟨(R u79 Z656 79),(R Z4797 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R (R Z6713 u4 4) u68 68),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u113 Z2538 113),(R Z7421 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3452⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z5191,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u38 Z1943 38),(R (R (R Z6791 u4 4) u68 68) u118 118),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2739 113),(R Z7801 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4204,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1082,(R (R Z5518 u26 26) u90 90),Z1082,Z1082⟩,⟨Z2181,Z6931,Z2181,Z2181⟩,(R u63 Z3023 63)⟩,⟨⟨Z496,(R Z4572 u100 100),Z496,Z496⟩,⟨(R Z1393 u95 95),(R (R Z5999 u4 4) u68 68),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u38 Z2365 38),Z7169,(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R (R Z3229 u118 118) u128 128)⟩,⟨⟨Z696,Z4883,Z696,Z696⟩,⟨(R u38 Z1729 38),(R (R Z6731 u4 4) u68 68),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2575 113),(R Z7523 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3517⟩,⟨⟨Z887,(R (R Z5232 u26 26) u90 90),Z887,Z887⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R Z6814 u4 4) u68 68),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u127 Z2834 127),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z966,(R Z5326 u86 86),Z966,Z966⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R (R Z6846 u4 4) u68 68) u118 118),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,Z2884⟩,⟨⟨(R u79 Z343 79),(R Z4298 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1153,(R (R Z5578 u26 26) u90 90),Z1153,Z1153⟩,⟨(R u108 Z2280 108),Z6984,(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R Z3096 u44 44)⟩,⟨⟨(R u79 Z550 79),Z4716,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1478,Z6219,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7249,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z728 15),(R (R Z4977 u26 26) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1830,(R (R Z6754 u4 4) u68 68),Z1830,Z1830⟩,⟨Z2660,(R (R Z7564 u88 88) u118 118),Z2660,Z2660⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4056,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z994 u4 4),(R Z5360 u86 86),(R Z994 u4 4),(R Z994 u4 4)⟩,⟨Z2133,(R (R Z6866 u4 4) u68 68),Z2133,Z2133⟩,(R u113 Z2943 113)⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R (R (R Z4384 u26 26) u90 90) u100 100),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1192,(R Z5776 u100 100),Z1192,Z1192⟩,⟨Z2328,(R Z7020 u118 118),Z2328,Z2328⟩,(R u63 Z3140 63)⟩,⟨⟨(R u108 Z607 108),(R (R Z4770 u26 26) u90 90),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1509,Z6571,Z1509,Z1509⟩,⟨(R u113 Z2525 113),(R Z7293 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3399⟩,⟨⟨Z758,(R Z5087 u86 86),Z758,Z758⟩,⟨(R u38 Z1931 38),(R (R Z6776 u4 4) u68 68),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2694 u100 100),(R Z7752 u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4152 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1063,(R Z5415 u86 86),Z1063,Z1063⟩,⟨(R u108 Z2164 108),Z6894,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z2994⟩,⟨⟨Z455,Z4424,Z455,Z455⟩,⟨Z1364,Z5861,Z1364,Z1364⟩,⟨Z2352,(R Z7094 u88 88),Z2352,Z2352⟩,Z3198⟩,⟨⟨(R u79 Z660 79),(R (R Z4813 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R (R Z6717 u4 4) u68 68) u88 88),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨(R u49 Z2543 49),(R Z7442 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3460⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z5204 u86 86),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u38 Z1950 38),(R (R (R Z6796 u4 4) u68 68) u88 88),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u38 Z2756 38),Z7814,(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3794⟩⟩,⟨⟨⟨(R Z295 u102 102),Z4240,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1086,(R (R Z5525 u26 26) u90 90),Z1086,Z1086⟩,⟨Z2204,Z6936,Z2204,Z2204⟩,(R u63 Z3037 63)⟩,⟨⟨(R Z506 u90 90),(R Z4588 u100 100),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1404,(R (R Z6015 u4 4) u68 68),Z1404,Z1404⟩,⟨Z2375,(R Z7188 u88 88),Z2375,Z2375⟩,(R u63 Z3235 63)⟩,⟨⟨Z705,Z4896,Z705,Z705⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z6736 u4 4) u68 68),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2597 49),(R Z7528 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3547⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z5273 u100 100),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z2030,(R (R Z6821 u4 4) u68 68),Z2030,Z2030⟩,(R u127 (R u103 Z2846 103) 127),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,Z5306,Z917,Z917⟩,⟨(R u38 Z2045 38),(R (R Z6831 u4 4) u68 68),(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z2859⟩,⟨⟨Z300,(R (R (R Z4257 u26 26) u86 86) u90 90),Z300,Z300⟩,⟨Z1091,(R (R (R Z5547 u26 26) u90 90) u100 100),Z1091,Z1091⟩,⟨(R u108 Z2219 108),(R Z6951 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 Z3056 127)⟩,⟨⟨Z512,Z4672,Z512,Z512⟩,⟨Z1428,Z6035,Z1428,Z1428⟩,⟨Z2384,(R Z7205 u88 88),Z2384,Z2384⟩,(R u63 Z3242 63)⟩,⟨⟨Z713,(R (R Z4923 u26 26) u90 90),Z713,Z713⟩,⟨Z1765,(R (R Z6741 u4 4) u68 68),Z1765,Z1765⟩,⟨(R u113 Z2623 113),(R Z7542 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3992,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z972,(R (R (R Z5334 u26 26) u86 86) u90 90),Z972,Z972⟩,⟨Z2105,(R (R Z6852 u4 4) u68 68),Z2105,Z2105⟩,(R (R (R Z2909 u88 88) u118 118) u128 128)⟩,⟨⟨Z369,(R (R Z4316 u26 26) u90 90),Z369,Z369⟩,⟨Z1174,(R (R Z5583 u26 26) u90 90),Z1174,Z1174⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6994,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,Z3106⟩,⟨⟨Z562,Z4746,Z562,Z562⟩,⟨Z1483,(R (R Z6395 u88 88) u118 118),Z1483,Z1483⟩,⟨(R Z2477 u44 44),Z7268,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3324⟩,⟨⟨(R u15 Z735 15),Z5044,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1879 38),(R (R Z6760 u4 4) u68 68),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2667,(R Z7683 u118 118),Z2667,Z2667⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4072,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1005,(R (R Z5378 u86 86) u100 100),Z1005,Z1005⟩,⟨Z2142,(R (R (R Z6872 u4 4) u68 68) u118 118),Z2142,Z2142⟩,(R u113 Z2955 113)⟩,⟨⟨(R u1 Z424 1),(R (R Z4408 u26 26) u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1203 u32 32),(R Z5781 u100 100),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2340,(R Z7034 u118 118),Z2340,Z2340⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4785 u26 26) u86 86) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1536,Z6619,Z1536,Z1536⟩,⟨(R u113 Z2530 113),(R Z7381 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3432⟩,⟨⟨(R u15 Z765 15),(R (R Z5113 u26 26) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1936 38),(R (R Z6781 u4 4) u68 68),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2700,Z7763,Z2700,Z2700⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4180,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1074 u86 86),(R (R Z5424 u26 26) u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 Z2174 108),Z6905,(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z3012⟩,⟨⟨(R Z480 u26 26),Z4468,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1375,(R (R Z5957 u4 4) u68 68),Z1375,Z1375⟩,⟨Z2358,(R Z7135 u118 118),Z2358,Z2358⟩,Z3210⟩,⟨⟨Z688,(R (R Z4824 u26 26) u90 90),Z688,Z688⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6723 u4 4) u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),(R Z7503 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3493⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5212 u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u103 Z2010 103),(R (R (R Z6802 u4 4) u68 68) u88 88),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u38 Z2773 38),(R Z7832 u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z940,(R (R (R Z5313 u26 26) u86 86) u90 90),Z940,Z940⟩,⟨Z2049,(R (R (R Z6837 u4 4) u68 68) u118 118),Z2049,Z2049⟩,Z2872⟩,⟨⟨(R u15 Z317 15),(R Z4264 u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1095,(R (R Z5568 u26 26) u90 90),Z1095,Z1095⟩,⟨Z2229,(R Z6956 u88 88),Z2229,Z2229⟩,(R u127 Z3063 127)⟩,⟨⟨(R u15 Z519 15),Z4688,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u96 Z1438 96),Z6131,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2393,(R (R Z7213 u88 88) u118 118),Z2393,Z2393⟩,(R u127 Z3257 127)⟩,⟨⟨Z717,(R Z4950 u86 86),Z717,Z717⟩,⟨(R Z1791 u39 39),(R (R Z6747 u4 4) u68 68),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2634 113),(R Z7553 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4012 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z979,(R (R (R Z5338 u26 26) u86 86) u90 90),Z979,Z979⟩,⟨Z2110,(R (R Z6857 u4 4) u68 68),Z2110,Z2110⟩,(R u49 Z2914 49)⟩,⟨⟨(R Z378 u4 4),Z4348,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5698,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z7000,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,(R u108 Z3117 108)⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z4758 u100 100),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R Z1494 u95 95),Z6523,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u108 Z2493 108),Z7277,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3342⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5074 u26 26) u86 86) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u103 Z1912 103),(R (R Z6764 u4 4) u68 68),(R u103 Z1912 103),(R u103 Z1912 103)⟩,⟨Z2678,(R Z7739 u118 118),Z2678,Z2678⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4120,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1020 u68 68),(R Z5398 u86 86),(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z2146,(R (R Z6880 u4 4) u68 68),Z2146,Z2146⟩,Z2965⟩,⟨⟨(R u65 Z440 65),(R (R Z4412 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1282 u90 90),Z5843,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2344 u111 111),(R Z7080 u118 118),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z646 79),(R Z4792 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6691,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),(R Z7407 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3437⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z5153 u100 100),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u38 Z1940 38),(R (R Z6785 u4 4) u68 68),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2707 49),(R Z7768 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3763⟩⟩,⟨⟨⟨Z261,Z4196,Z261,Z261⟩,⟨Z1079,(R Z5470 u100 100),Z1079,Z1079⟩,⟨(R u108 Z2178 108),Z6914,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R Z3016 u90 90)⟩,⟨⟨(R Z485 u26 26),Z4500,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1389 u95 95),(R (R Z5983 u4 4) u68 68),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u38 Z2362 38),Z7159,(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R (R Z3225 u118 118) u128 128)⟩,⟨⟨Z693,(R Z4863 u100 100),Z693,Z693⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6728 u4 4) u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2569 113),(R Z7518 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3500⟩,⟨⟨Z864,(R (R (R Z5225 u26 26) u90 90) u100 100),Z864,Z864⟩,⟨(R u103 Z2019 103),(R (R Z6808 u4 4) u68 68),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u63 Z2811 63),Z7850,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z963,(R Z5323 u86 86),Z963,Z963⟩,⟨(R u103 Z2065 103),(R (R Z6842 u4 4) u68 68),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z2880⟩,⟨⟨(R u103 (R u79 Z335 79) 103),(R Z4288 u86 86),(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨Z1129,(R (R Z5573 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u108 Z2272 108),(R Z6980 u118 118),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R Z3092 u44 44)⟩,⟨⟨(R u79 Z543 79),Z4708,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1452,(R Z6163 u118 118),Z1452,Z1452⟩,⟨(R Z2399 u102 102),Z7240,(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 Z3267 63)⟩,⟨⟨Z723,(R (R (R Z4969 u26 26) u90 90) u100 100),Z723,Z723⟩,⟨Z1819,(R (R Z6751 u4 4) u68 68),Z1819,Z1819⟩,⟨Z2653,(R Z7561 u88 88),Z2653,Z2653⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4036,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z988,(R Z5350 u86 86),Z988,Z988⟩,⟨Z2121,(R (R Z6862 u4 4) u68 68),Z2121,Z2121⟩,(R u49 Z2929 49)⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z4372 u26 26) u90 90),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1186,(R Z5772 u100 100),Z1186,Z1186⟩,⟨Z2319,(R Z7014 u118 118),Z2319,Z2319⟩,(R u63 Z3126 63)⟩,⟨⟨(R u108 Z595 108),Z4767,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1499 u95 95),Z6555,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2515 49),Z7289,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3394⟩,⟨⟨(R u79 Z748 79),(R Z5084 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1928 38),(R (R Z6769 u4 4) u68 68),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2686,(R Z7746 u118 118),Z2686,Z2686⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4136 u26 26) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1025,(R Z5411 u86 86),Z1025,Z1025⟩,⟨Z2156,Z6884,Z2156,Z2156⟩,(R Z2989 u26 26)⟩,⟨⟨(R u65 Z449 65),(R (R Z4416 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1287,Z5854,Z1287,Z1287⟩,⟨Z2349,(R Z7089 u88 88),Z2349,Z2349⟩,Z3194⟩,⟨⟨(R u79 Z657 79),(R Z4798 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R Z6714 u4 4) u68 68),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨(R u113 Z2539 113),(R Z7432 u118 118),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3455⟩,⟨⟨(R u79 Z791 79),(R Z5193 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1944 38),(R (R (R Z6793 u4 4) u68 68) u88 88),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2743 113),(R Z7806 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3773⟩⟩,⟨⟨⟨Z275,(R Z4214 u100 100),Z275,Z275⟩,⟨Z1083,(R (R Z5519 u26 26) u90 90),Z1083,Z1083⟩,⟨Z2187,(R Z6932 u88 88),Z2187,Z2187⟩,(R u63 Z3024 63)⟩,⟨⟨Z498,(R Z4574 u100 100),Z498,Z498⟩,⟨Z1394,(R (R Z6003 u4 4) u68 68),Z1394,Z1394⟩,⟨(R u38 Z2366 38),Z7171,(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u63 Z3232 63)⟩,⟨⟨Z697,Z4893,Z697,Z697⟩,⟨(R u38 Z1730 38),(R (R Z6733 u4 4) u68 68),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2576 113),(R Z7524 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3519⟩,⟨⟨(R Z888 u26 26),(R (R Z5233 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R (R Z6816 u4 4) u68 68) u118 118),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R u127 Z2837 127),Z3849⟩⟩⟩,⟨⟨⟨⟨Z35,Z3976,Z35,Z35⟩,⟨Z967,(R (R (R Z5327 u26 26) u86 86) u90 90),Z967,Z967⟩,⟨Z2083,(R (R Z6847 u4 4) u68 68),Z2083,Z2083⟩,Z2885⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R Z4300 u86 86),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1154,(R (R Z5579 u26 26) u90 90),Z1154,Z1154⟩,⟨(R u108 Z2281 108),Z6985,(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R Z3097 u44 44)⟩,⟨⟨(R u79 Z551 79),Z4720,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1479,Z6223,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7253,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3317⟩,⟨⟨(R u15 Z730 15),(R (R Z4978 u26 26) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1840 u4 4) u44 44),(R (R Z6755 u4 4) u68 68),(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨Z2663,(R (R Z7566 u88 88) u118 118),Z2663,Z2663⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4058 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z995 u4 4),(R Z5361 u86 86),(R Z995 u4 4),(R Z995 u4 4)⟩,⟨Z2134,(R (R (R Z6867 u4 4) u68 68) u118 118),Z2134,Z2134⟩,(R u113 Z2946 113)⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R (R Z4394 u26 26) u90 90),(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1194,(R Z5777 u100 100),Z1194,Z1194⟩,⟨Z2329,Z7021,Z2329,Z2329⟩,(R u127 Z3151 127)⟩,⟨⟨(R u108 Z610 108),(R Z4774 u100 100),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1510,Z6579,Z1510,Z1510⟩,⟨(R u113 Z2526 113),Z7296,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3412⟩,⟨⟨(R u15 Z759 15),(R (R Z5088 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1932 38),(R (R (R Z6777 u4 4) u68 68) u118 118),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2696 u100 100),Z7753,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4164,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1064,(R Z5416 u86 86),Z1064,Z1064⟩,⟨(R u108 Z2165 108),Z6898,(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z2997⟩,⟨⟨Z459,(R Z4432 u100 100),Z459,Z459⟩,⟨Z1366,Z5866,Z1366,Z1366⟩,⟨(R u38 Z2353 38),Z7130,(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3200⟩,⟨⟨Z669,(R (R (R Z4816 u26 26) u90 90) u100 100),Z669,Z669⟩,⟨Z1659,(R (R Z6719 u4 4) u68 68),Z1659,Z1659⟩,⟨(R u49 Z2544 49),(R Z7472 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5205 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u103 Z2004 103),(R (R (R Z6797 u4 4) u68 68) u88 88),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2762,(R Z7817 u118 118),Z2762,Z2762⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z296 u86 86) u102 102),Z4242,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1087,(R (R Z5529 u26 26) u90 90),Z1087,Z1087⟩,⟨(R Z2212 u44 44),(R Z6944 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3045 127)⟩,⟨⟨Z507,Z4656,Z507,Z507⟩,⟨Z1414,(R (R Z6019 u4 4) u68 68),Z1414,Z1414⟩,⟨Z2377,Z7191,Z2377,Z2377⟩,(R u63 Z3237 63)⟩,⟨⟨Z706,Z4897,Z706,Z706⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z6737 u4 4) u68 68),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2607 49),(R (R Z7529 u88 88) u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3553⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R Z5274 u100 100),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u38 Z2041 38),(R (R Z6822 u4 4) u68 68),(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R u127 Z2847 127),Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23981 ok23981)
