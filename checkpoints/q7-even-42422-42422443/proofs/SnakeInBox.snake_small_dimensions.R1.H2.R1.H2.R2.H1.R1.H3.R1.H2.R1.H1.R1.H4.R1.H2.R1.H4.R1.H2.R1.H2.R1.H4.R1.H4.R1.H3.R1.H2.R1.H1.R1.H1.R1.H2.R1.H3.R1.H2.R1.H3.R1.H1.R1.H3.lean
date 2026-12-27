import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s24060 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 7600815248872875294748) (lf 155655) (lf 155655)) (node (lf 4094074931) (lf 14966882372) (lf 4094074931) (lf 4094074931)) (node (lf 123709890977949) (lf 1062939679261065252) (lf 123709890977949) (lf 123709890977949)) (lf 17248821441)) (node (node (lf 5301985295) (lf 7896071247040891846696) (lf 5301985295) (lf 5301985295)) (node (lf 68723839311925) (lf 1098976173398679602) (lf 68723839311925) (lf 68723839311925)) (node (lf 6912794663) (lf 1062952873400696880) (lf 6912794663) (lf 6912794663)) (lf 3195205)) (node (node (lf 121506840682637) (lf 119859653066816) (lf 121506840682637) (lf 121506840682637)) (node (lf 6241738821) (lf 107763280150566) (lf 6241738821) (lf 6241738821)) (node (lf 13577380161132188991536) (lf 990902975675990090) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3375485)) (node (node (lf 8486322024707362447522) (lf 1008923970718318644) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 134704470319301) (lf 134156257230956) (lf 134704470319301) (lf 134704470319301)) (lf 140754200477880) (lf 864791194952532022))) (node (node (node (lf 106501) (lf 136349911810076) (lf 106501) (lf 106501)) (node (lf 101717107957911) (lf 15839256684) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843297) (lf 8707709969688055742500) (lf 1843297) (lf 1843297)) (lf 3326229)) (node (node (lf 10805715085) (lf 8265123222106065813544) (lf 10805715085) (lf 10805715085)) (node (lf 1564855) (lf 1062957277017636932) (lf 1564855) (lf 1564855)) (node (lf 7315742763) (lf 1098979476094484530) (lf 7315742763) (lf 7315742763)) (lf 3162451)) (node (node (lf 1826977) (lf 119861129461846) (lf 1826977) (lf 1826977)) (node (lf 12322920488879339913230) (lf 13556596784) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16846315731) (lf 927831143100301328)) (node (node (lf 10994736874783047434250) (lf 9150566950839874437184) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9076798001593970114710) (lf 882782497342357516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727329366109) (lf 1117024659922944112))) (node (node (node (lf 13356032135) (lf 8043735265026314502172) (lf 13356032135) (lf 13356032135)) (node (lf 136351858475176) (lf 860278799299035172) (lf 136351858475176) (lf 136351858475176)) (node (lf 1925351) (lf 6936741474914936373286) (lf 1925351) (lf 1925351)) (lf 3162411)) (node (node (lf 12282159251) (lf 131953073193006) (lf 12282159251) (lf 12282159251)) (node (lf 614467) (lf 1098993770618060882) (lf 614467) (lf 614467)) (node (lf 8389533805) (lf 990899682509815876) (lf 8389533805) (lf 8389533805)) (lf 3514795)) (node (node (lf 15101075617) (lf 864786790262145070) (lf 15101075617) (lf 15101075617)) (node (lf 50033618231379) (lf 13154844740) (lf 50033618231379) (lf 50033618231379)) (lf 136905641320661) (lf 1008898681950724136)) (node (node (lf 131403384971431) (lf 9150666041026793046100) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510733439179) (lf 7453331359479384997900) (lf 121510733439179) (lf 121510733439179)) (lf 1007711) (lf 95667175669776))) (node (node (node (lf 13624500363) (lf 116559507521576) (lf 13624500363) (lf 13624500363)) (node (lf 102816351084699) (lf 1062954526560845862) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564549) (lf 9002920928561263624234) (lf 7852564549) (lf 7852564549)) (lf 3424567)) (node (node (lf 12550643867) (lf 116560447045686) (lf 12550643867) (lf 12550643867)) (node (lf 13893165191) (lf 129751768203276) (lf 13893165191) (lf 13893165191)) (node (lf 16175194319) (lf 8707773033276978577468) (lf 16175194319) (lf 16175194319)) (lf 3441009)) (node (node (lf 92370051022980) (lf 1008901982364893230) (lf 92370051022980) (lf 92370051022980)) (node (lf 1744981) (lf 111063828348996) (lf 1744981) (lf 1744981)) (lf 16577880279) (lf 14631067738)) (node (node (lf 62125695639569) (lf 12819136548) (lf 62125695639569) (lf 62125695639569)) (node (lf 68725718605909) (lf 9003001976861882023948) (lf 68725718605909) (lf 68725718605909)) (lf 1958079) (lf 864770297587728400)))) (node (node (node (node (lf 1106053) (lf 756690507627036700) (lf 1106053) (lf 1106053)) (node (lf 7852171315) (lf 13557555274) (lf 7852171315) (lf 7852171315)) (node (lf 1008927827197329564) (lf 8117369123332002562084) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3219847)) (node (node (lf 13892722831) (lf 7822347321140702724136) (lf 13892722831) (lf 13892722831)) (node (lf 105565801365660) (lf 122608701341764) (lf 105565801365660) (lf 105565801365660)) (node (lf 16577781927) (lf 1062957271447273520) (lf 16577781927) (lf 16577781927)) (lf 3162439)) (node (node (lf 990879889489084556) (lf 12885917760) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 6241738765) (lf 134151559610406) (lf 6241738765) (lf 6241738765)) (node (lf 1990771) (lf 1062970465587101788) (lf 1990771) (lf 1990771)) (lf 3539325)) (node (node (lf 1384489) (lf 1080987063388209204) (lf 1384489) (lf 1384489)) (node (lf 134154714497220) (lf 7453223273088327909388) (lf 134154714497220) (lf 134154714497220)) (lf 8389615723) (lf 963875884313002048))) (node (node (node (lf 4630814725) (lf 837755296490618908) (lf 4630814725) (lf 4630814725)) (node (lf 135801968418983) (lf 16375513183) (lf 135801968418983) (lf 135801968418983)) (node (lf 1153045214564941984) (lf 882795693897973796) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3359007)) (node (node (lf 679955) (lf 9150593959243499175976) (lf 679955) (lf 679955)) (node (lf 1441222253865320508) (lf 945864786217418822) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 16846266603) (lf 9002857882564526833714) (lf 16846266603) (lf 16846266603)) (lf 3342675)) (node (node (lf 1826971) (lf 14362312790) (lf 1826971) (lf 1826971)) (node (lf 16040714439) (lf 15838576688) (lf 16040714439) (lf 16040714439)) (lf 2007157) (lf 1008895936393117712)) (node (node (lf 129205167055019) (lf 8265096221399022469198) (lf 129205167055019) (lf 129205167055019)) (node (lf 794711) (lf 76972793659404) (lf 794711) (lf 794711)) (lf 114852675792889672658419804) (lf 6420169578360718196752))) (node (node (node (lf 2885804043) (lf 954848891231698972) (lf 2885804043) (lf 2885804043)) (node (lf 67624059232307) (lf 122607895871524) (lf 67624059232307) (lf 67624059232307)) (node (lf 1925283) (lf 6936777503711955402790) (lf 1925283) (lf 1925283)) (lf 3359023)) (node (node (lf 14429905047) (lf 12482723892) (lf 14429905047) (lf 14429905047)) (node (lf 1663171) (lf 129749620686943) (lf 1663171) (lf 1663171)) (node (lf 131957302051044) (lf 1062960575082758218) (lf 131957302051044) (lf 131957302051044)) (lf 3260771)) (node (node (lf 417827) (lf 95665833541678) (lf 417827) (lf 417827)) (node (lf 102158438020455122562727954) (lf 14765457500) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 136355885498580) (lf 13087653934)) (node (node (lf 1071961176664260774) (lf 9150593984532266614870) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510733373595) (lf 9002857861673805905932) (lf 121510733373595) (lf 121510733373595)) (lf 2105591) (lf 105562780467216))) (node (node (node (lf 9887580933094851559428) (lf 131952670539816) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9224227824150620029098) (lf 945860936517435434) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15906676933) (lf 1098971775352242218) (lf 15906676933) (lf 15906676933)) (lf 3359035)) (node (node (lf 14698111115) (lf 136351656640566) (lf 14698111115) (lf 14698111115)) (node (lf 1630405) (lf 11006246948) (lf 1630405) (lf 1630405)) (node (lf 16040911055) (lf 9003074060844199149628) (lf 16040911055) (lf 16040911055)) (lf 3539313)) (node (node (lf 1368103) (lf 963875879145439284) (lf 1368103) (lf 1368103)) (node (lf 6241820755) (lf 134153572876356) (lf 6241820755) (lf 6241820755)) (lf 16577650871) (lf 15033983072)) (node (node (lf 11216124835161333628944) (lf 12819185706) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 68725718605853) (lf 747687701318516772) (lf 68725718605853) (lf 68725718605853)) (lf 8658067553) (lf 864770301614358544)))) (node (node (node (node (lf 1138823) (lf 102265050841116) (lf 1138823) (lf 1138823)) (node (lf 7852171301) (lf 14966997074) (lf 7852171301) (lf 7852171301)) (node (lf 794719) (lf 846777896021753892) (lf 794719) (lf 794719)) (lf 3178765)) (node (node (lf 7600842263877932630150) (lf 8265096200508301541416) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685099164) (lf 129757338861676) (lf 12685099164) (lf 12685099164)) (node (lf 66528037642281) (lf 1062960569982206000) (lf 66528037642281) (lf 66528037642281)) (lf 3342663)) (node (node (lf 990895282853224588) (lf 131955220676686) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 7315431437) (lf 111062083518506) (lf 7315431437) (lf 7315431437)) (lf 7718199347) (lf 3441023)) (node (node (lf 57727649128485) (lf 9150449853951027707962) (lf 57727649128485) (lf 57727649128485)) (node (lf 7986667591) (lf 9002749775282748817420) (lf 7986667591) (lf 7986667591)) (lf 16846315739) (lf 105564056027200))) (node (node (node (lf 107763146522757) (lf 981870486713958428) (lf 107763146522757) (lf 107763146522757)) (node (lf 9076653868811560468630) (lf 860280996711710732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876647) (lf 8707773020082839044132) (lf 876647) (lf 876647)) (lf 3195173)) (node (node (lf 14161240211) (lf 11677368366) (lf 14161240211) (lf 14161240211)) (node (lf 141300197728441) (lf 990902975072010314) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943787) (lf 1098976173398753330) (lf 16040943787) (lf 16040943787)) (lf 3490139)) (node (node (lf 1564815) (lf 14630748250) (lf 1564815) (lf 1564815)) (node (lf 1974479) (lf 108863597101106) (lf 1974479) (lf 1974479)) (lf 68727597867061) (lf 89620667072540)) (node (node (lf 1053937981793255562) (lf 1117005965608026190) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 991317) (lf 8117369110137863028748) (lf 991317) (lf 991317)) (lf 114852565098911132447113276) (lf 92368640737296))) (node (node (node (lf 9597722763) (lf 981870488995971100) (lf 9597722763) (lf 9597722763)) (node (lf 94905178124558541550665754) (lf 105014367158308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 9003074048749571244070) (lf 1876069) (lf 1876069)) (lf 3244337)) (node (node (lf 1946378251) (lf 14362001460) (lf 1946378251) (lf 1946378251)) (node (lf 15369674949) (lf 91268860657676) (lf 15369674949) (lf 15369674949)) (node (lf 1957999) (lf 1099008063799459948) (lf 1957999) (lf 1957999)) (lf 3211625)) (node (node (lf 1466531) (lf 8265069182209072152622) (lf 1466531) (lf 1466531)) (node (lf 120410819158163) (lf 107764756545596) (lf 120410819158163) (lf 120410819158163)) (lf 2023543) (lf 12886237248)) (node (node (lf 35737416622121) (lf 1008926171620704346) (lf 35737416622121) (lf 35737416622121)) (node (lf 9224371956933029675162) (lf 9002893890470824935436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056439) (lf 119856431841296))) (node (node (node (lf 702640716170477700) (lf 8264925063722461151272) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1548349) (lf 103360468844592) (lf 1548349) (lf 1548349)) (node (lf 15369543845) (lf 1062947375842476080) (lf 15369543845) (lf 15369543845)) (lf 3375425)) (node (node (lf 4093878285) (lf 116560715481146) (lf 4093878285) (lf 4093878285)) (node (lf 7181295691) (lf 107763145932836) (lf 7181295691) (lf 7181295691)) (node (lf 1974385) (lf 8117513256112264724548) (lf 1974385) (lf 1974385)) (lf 3309941)) (node (node (lf 88859811084653856798556166) (lf 963883575726948404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7852433477) (lf 129755928952906) (lf 7852433477) (lf 7852433477)) (lf 8121131113) (lf 16107724912)) (node (node (lf 92487031301390908245950482) (lf 1826864) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8389402717) (lf 7453232293481722200100) (lf 8389402717) (lf 8389402717)) (lf 8657969249) (lf 9150548910053085855760)))) (node (node (node (node (lf 1335435) (lf 117658213859356) (lf 1335435) (lf 1335435)) (node (lf 11437512784544503578662) (lf 1564776) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843423) (lf 7231970443788607258660) (lf 1843423) (lf 1843423)) (lf 3457297)) (node (node (lf 1225005488064806924) (lf 8265105207707556298792) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 516151) (lf 945863686705791044) (lf 516151) (lf 516151)) (node (lf 13282196222757368004648) (lf 1098999263142838320) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3440975)) (node (node (lf 1319067) (lf 123159530176596) (lf 1319067) (lf 1319067)) (node (lf 1695823) (lf 1507376) (lf 1695823) (lf 1695823)) (lf 16443662547) (lf 10939924496)) (node (node (lf 12349415590) (lf 8855392024062220468288) (lf 12349415590) (lf 12349415590)) (node (lf 1108007568553951430) (lf 8707628891700623392780) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16846119099) (lf 981901277938794580))) (node (node (node (lf 11208351879) (lf 837755300919853084) (lf 11208351879) (lf 11208351879)) (node (lf 136902151184553) (lf 909832137485139980) (lf 136902151184553) (lf 136902151184553)) (node (lf 1925349) (lf 9003001990056021557284) (lf 1925349) (lf 1925349)) (lf 3326245)) (node (node (lf 696349) (lf 116559910174766) (lf 696349) (lf 696349)) (node (lf 1153027620231151776) (lf 1004423677276291154) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9224444023324234301610) (lf 103366441893948) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408225)) (node (node (lf 12953329821) (lf 136355548954736) (lf 12953329821) (lf 12953329821)) (node (lf 1843345) (lf 11946229810) (lf 1843345) (lf 1843345)) (lf 112434676557187077582389332) (lf 11274838056)) (node (node (lf 26941189349415) (lf 981901275321548884) (lf 26941189349415) (lf 26941189349415)) (node (lf 51133398278219) (lf 990893082487259148) (lf 51133398278219) (lf 51133398278219)) (lf 1056879) (lf 8264898028930557345808))) (node (node (node (lf 11476787339) (lf 100066832859176) (lf 11476787339) (lf 11476787339)) (node (lf 138001394393267) (lf 860285396503117862) (lf 138001394393267) (lf 138001394393267)) (node (lf 7047258149) (lf 882798992432857130) (lf 7047258149) (lf 7047258149)) (lf 3195187)) (node (node (lf 3959644171) (lf 16643981364) (lf 3959644171) (lf 3959644171)) (node (lf 47834057990151) (lf 103363488743436) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584210991) (lf 8707746011679214305340) (lf 7584210991) (lf 7584210991)) (lf 3244397)) (node (node (lf 10773348921001831055364) (lf 8855401021365870575662) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8043744303020015894674) (lf 120958896275516) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712130803) (lf 14228414548)) (node (node (lf 62126769446959) (lf 1826879) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332555817045) (lf 9002920912068589207564) (lf 53332555817045) (lf 53332555817045)) (lf 2023663) (lf 9664692240))) (node (node (node (lf 85771571798148) (lf 92367298658344) (lf 85771571798148) (lf 85771571798148)) (node (lf 33539064504349) (lf 860290894866645042) (lf 33539064504349) (lf 33539064504349)) (node (lf 7986815079) (lf 134152767569968) (lf 7986815079) (lf 7986815079)) (lf 3506497)) (node (node (lf 103914386186381) (lf 12483264570) (lf 103914386186381) (lf 103914386186381)) (node (lf 981897982089117834) (lf 11006705700) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132323242088) (lf 9003002007648207601732) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3424633)) (node (node (lf 100616656707719) (lf 981901273039798324) (lf 100616656707719) (lf 100616656707719)) (node (lf 7852499029) (lf 129757136912476) (lf 7852499029) (lf 7852499029)) (lf 140754200477940) (lf 16644595832)) (node (node (lf 1089971177395601554) (lf 1827000) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6241820701) (lf 101166076002340) (lf 6241820701) (lf 6241820701)) (lf 17249018081) (lf 1116971880747565072))))) (node (node (node (node (node (lf 286727) (lf 7822176177757792567324) (lf 286727) (lf 286727)) (node (lf 64325524299827) (lf 13289119814) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510733455517) (lf 1098968476816900132) (lf 121510733455517) (lf 121510733455517)) (lf 1157561459784024256)) (node (node (lf 9731956875) (lf 8043645199630836695080) (lf 9731956875) (lf 9731956875)) (node (lf 68723839311901) (lf 1099000916571226162) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 1098981670956531760) (lf 16040911047) (lf 16040911047)) (lf 3260741)) (node (node (lf 121508719763613) (lf 123158187999296) (lf 121508719763613) (lf 121508719763613)) (node (lf 7315480645) (lf 111061815083046) (lf 7315480645) (lf 7315480645)) (node (lf 16175194349) (lf 8707854105766852788298) (lf 16175194349) (lf 16175194349)) (lf 3391869)) (node (node (lf 8486285992611741450374) (lf 117656066375732) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 134705007206597) (lf 738667307924226060) (lf 134705007206597) (lf 134705007206597)) (lf 140754200461496) (lf 1008906383028650038))) (node (node (node (lf 2483134469) (lf 10469998620) (lf 2483134469) (lf 2483134469)) (node (lf 135802102669491) (lf 15838576735) (lf 135802102669491) (lf 135802102669491)) (node (lf 1585337444088922204) (lf 9002857874867945439268) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3391773)) (node (node (lf 87970662170764) (lf 8855419032465845207080) (lf 87970662170764) (lf 87970662170764)) (node (lf 1564847) (lf 1062957271447494724) (lf 1564847) (lf 1564847)) (node (lf 8255266859) (lf 7453331380370105925682) (lf 8255266859) (lf 8255266859)) (lf 3195219)) (node (node (lf 1269911) (lf 123159664394326) (lf 1269911) (lf 1269911)) (node (lf 13893198023) (lf 14093533232) (lf 13893198023) (lf 13893198023)) (lf 16846315699) (lf 954852740864573456)) (node (node (lf 10994736881380117200906) (lf 9150593972437638709312) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6510272597) (lf 891789696731316236) (lf 6510272597) (lf 6510272597)) (lf 68727329366077) (lf 136350381604984))) (node (node (node (lf 891803995751956615) (lf 8265096193911231774748) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 136352328261800) (lf 860280998322323492) (lf 136352328261800) (lf 136352328261800)) (node (lf 1990887) (lf 801731996492890150) (lf 1990887) (lf 1990887)) (lf 3195179)) (node (node (lf 14429642899) (lf 136351119769646) (lf 14429642899) (lf 14429642899)) (node (lf 680003) (lf 1099000918718709842) (lf 680003) (lf 680003)) (node (lf 13429788193594314408036) (lf 107764488405060) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3539297)) (node (node (lf 303139) (lf 954858784151732270) (lf 303139) (lf 303139)) (node (lf 102158438020456222141603906) (lf 13289062470) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 136905641205973) (lf 1080956280485314600)) (node (node (lf 131403384971407) (lf 8265123247394833252438) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003542139091) (lf 8117414146134136815628) (lf 138003542139091) (lf 138003542139091)) (lf 909407) (lf 9664102416))) (node (node (node (lf 7453250302387237781643) (lf 117659019165736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 138001260109995) (lf 1098983323579875366) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564517) (lf 8707809052178392956970) (lf 7852564517) (lf 7852564517)) (lf 3473719)) (node (node (lf 14698127515) (lf 119858981978166) (lf 14698127515) (lf 14698127515)) (node (lf 15503909063) (lf 134149814779916) (lf 15503909063) (lf 15503909063)) (node (lf 16175194287) (lf 9002920938456868274236) (lf 16175194287) (lf 16175194287)) (lf 3457393)) (node (node (lf 125355601207458) (lf 1080959576402952238) (lf 125355601207458) (lf 125355601207458)) (node (lf 5704933445) (lf 120959433146436) (lf 5704933445) (lf 5704933445)) (lf 16577880247) (lf 15033172003)) (node (node (lf 62126769446929) (lf 11006631972) (lf 62126769446929) (lf 62126769446929)) (node (lf 51133398294557) (lf 1062926485121990668) (lf 51133398294557) (lf 51133398294557)) (lf 9445859000902036996286) (lf 954842291477315600)))) (node (node (node (node (lf 1138821) (lf 95667980976156) (lf 1138821) (lf 1138821)) (node (lf 4094074917) (lf 14966931530) (lf 4094074917) (lf 4094074917)) (node (lf 123160135155868) (lf 801730900605157412) (lf 123160135155868) (lf 123160135155868)) (lf 3285391)) (node (node (lf 11745222795) (lf 8265069178910537269288) (lf 11745222795) (lf 11745222795)) (node (lf 12886450362) (lf 122609103994954) (lf 12886450362) (lf 12886450362)) (node (lf 15503777959) (lf 1098986069003108400) (lf 15503777959) (lf 15503777959)) (lf 3211591)) (node (node (lf 990895282853224602) (lf 116562057658446) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 7315480589) (lf 12349423658) (lf 7315480589) (lf 7315480589)) (node (lf 7852679251) (lf 1098999263142936668) (lf 7852679251) (lf 7852679251)) (lf 3359103)) (node (node (lf 26940786663461) (lf 123153624596532) (lf 26940786663461) (lf 26940786663461)) (node (lf 134155184283844) (lf 8117306059743079727116) (lf 134155184283844) (lf 134155184283844)) (lf 8389615707) (lf 1008911880586788928))) (node (node (node (lf 11074117765) (lf 864776894657495068) (lf 11074117765) (lf 11074117765)) (node (lf 9076653869361651925158) (lf 16376389748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843877) (lf 8707745998485074772004) (lf 843877) (lf 843877)) (lf 3490079)) (node (node (lf 12013723795) (lf 1008898683830009896) (lf 12013723795) (lf 12013723795)) (node (lf 11806492703664705601584) (lf 108864469794886) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15906726091) (lf 990889781536456754) (lf 15906726091) (lf 15906726091)) (lf 3277145)) (node (node (lf 1237135) (lf 123159932829786) (lf 1237135) (lf 1237135)) (node (lf 16040714383) (lf 16375513136) (lf 16040714383) (lf 16040714383)) (lf 68727597867123) (lf 1080953530431176720)) (node (node (lf 129204361715851) (lf 954876379022393422) (lf 129204361715851) (lf 129204361715851)) (node (lf 991319) (lf 1062926485121531916) (lf 991319) (lf 991319)) (lf 114852675792889672658419772) (lf 702640710196887568))) (node (node (node (lf 5033287691) (lf 8043744272225569259548) (lf 5033287691) (lf 5033287691)) (node (lf 32439015923739) (lf 860290893927120932) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990851) (lf 7231970444888118886438) (lf 1990851) (lf 1990851)) (lf 3506479)) (node (node (lf 963870385950048390) (lf 12885426228) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1728707) (lf 134153237332072) (lf 1728707) (lf 1728707)) (node (lf 16108069098) (lf 1062970470687408220) (lf 16108069098) (lf 16108069098)) (lf 3309923)) (node (node (lf 1351843) (lf 8265006131814288850990) (lf 1351843) (lf 1351843)) (node (lf 120410953392339) (lf 1507432) (lf 120410953392339) (lf 120410953392339)) (lf 1117027414004498644) (lf 1335348)) (node (node (lf 1071961176664260750) (lf 1008923972597448790) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003407855819) (lf 7453367388276404027404) (lf 138003407855819) (lf 138003407855819)) (lf 2105583) (lf 113259361976336))) (node (node (node (lf 86321394720907) (lf 136350717116456) (lf 86321394720907) (lf 86321394720907)) (node (lf 9224227824150620029082) (lf 1062954526829281322) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906676901) (lf 101167015542832) (lf 15906676901) (lf 15906676901)) (lf 3440955)) (node (node (lf 14698373275) (lf 12214829110) (lf 14698373275) (lf 14698373275)) (node (lf 1622212) (lf 97867541135396) (lf 1622212) (lf 1622212)) (node (lf 16040911023) (lf 8117477227315245695044) (lf 16040911023) (lf 16040911023)) (lf 3539315)) (node (node (lf 30239724216359) (lf 1008911876090232884) (lf 30239724216359) (lf 30239724216359)) (node (lf 5704933445) (lf 13288407110) (lf 5704933445) (lf 5704933445)) (lf 9150697582724241866934) (lf 16107044899)) (node (node (lf 1466419) (lf 14966669354) (lf 1466419) (lf 1466419)) (node (lf 6510321749) (lf 828753601907441700) (lf 6510321749) (lf 6510321749)) (lf 8658067521) (lf 8265069165716397735952)))) (node (node (node (node (lf 1204359) (lf 105563585773596) (lf 1204359) (lf 1204359)) (node (lf 11363716799950764785700) (lf 14765514844) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 778331) (lf 882806693040783396) (lf 778331) (lf 778331)) (lf 3293453)) (node (node (lf 1187857) (lf 8855392010868080934952) (lf 1187857) (lf 1187857)) (node (lf 12886450332) (lf 134155385372788) (lf 12886450332) (lf 12886450332)) (node (lf 13282196226605860044900) (lf 1098989367538040880) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3391821)) (node (node (lf 221199) (lf 13825441870) (lf 221199) (lf 221199)) (node (lf 7315628045) (lf 11409358890) (lf 7315628045) (lf 7315628045)) (lf 111830139851395719213236274) (lf 3473791)) (node (node (lf 101716168335525) (lf 864793391358541882) (lf 101716168335525) (lf 101716168335525)) (node (lf 135804116164807) (lf 6936723446222775697420) (lf 135804116164807) (lf 135804116164807)) (lf 16846315707) (lf 954876381639639118))) (node (node (node (lf 2617368583) (lf 1080949679992504348) (lf 2617368583) (lf 2617368583)) (node (lf 106115288719529) (lf 860285394758287372) (lf 106115288719529) (lf 106115288719529)) (node (lf 942183) (lf 9002920925262728740900) (lf 942183) (lf 942183)) (lf 3227941)) (node (node (lf 14161436819) (lf 102266258800686) (lf 14161436819) (lf 14161436819)) (node (lf 869299194305118368) (lf 1062960575552520266) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16846250187) (lf 9003074055346641010738) (lf 16846250187) (lf 16846250187)) (lf 3539291)) (node (node (lf 1826959) (lf 131956428636256) (lf 1826959) (lf 1826959)) (node (lf 1695889) (lf 111062620389426) (lf 1695889) (lf 1695889)) (lf 66528305913909) (lf 864780749122306076)) (node (node (lf 1053944578863022218) (lf 8265105231896812109908) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 991329) (lf 846777894411141132) (lf 991329) (lf 991329)) (lf 114852675792886373586534460) (lf 7822176171160722800656))) (node (node (node (lf 10403029131) (lf 1008892086760243228) (lf 10403029131) (lf 10403029131)) (node (lf 94905178124558541550600218) (lf 1098983323445657636) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315726437) (lf 846770192460939306) (lf 7315726437) (lf 7315726437)) (lf 3309873)) (node (node (lf 3959660571) (lf 14630469684) (lf 3959660571) (lf 3959660571)) (node (lf 14295801989) (lf 93467883945996) (lf 14295801989) (lf 14295801989)) (node (lf 7584211051) (lf 7453367414664683094076) (lf 7584211051) (lf 7584211051)) (lf 3260777)) (node (node (lf 1351717) (lf 927837189072076846) (lf 1351717) (lf 1351717)) (node (lf 133605361377491) (lf 108864268189756) (lf 133605361377491) (lf 133605361377491)) (lf 8121147479) (lf 12885450816)) (node (node (lf 26941189333009) (lf 9150666047623862812768) (lf 26941189333009) (lf 26941189333009)) (node (lf 9224371956933029609626) (lf 8117477196528920117260) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2056431) (lf 123154966773776))) (node (node (node (lf 79174300680324) (lf 927833887449972776) (lf 79174300680324) (lf 79174300680324)) (node (lf 35738222026805) (lf 107764957872176) (lf 35738222026805) (lf 35738222026805)) (node (lf 1099008066820014244) (lf 107764488110128) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3408193)) (node (node (lf 6241361933) (lf 123157785346106) (lf 6241361933) (lf 6241361933)) (node (lf 7181393995) (lf 108862657576996) (lf 7181393995) (lf 7181393995)) (node (lf 62129856946281) (lf 9002956971651933814852) (lf 62129856946281) (lf 62129856946281)) (lf 3252619)) (node (node (lf 100617059377319) (lf 981897974504865844) (lf 100617059377319) (lf 100617059377319)) (node (lf 696389) (lf 14093713490) (lf 696389) (lf 696389)) (lf 13872528070710259515496) (lf 16643981347)) (node (node (lf 92487031319405306755432466) (lf 12819251250) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510321693) (lf 6567806592340562624548) (lf 6510321693) (lf 6510321693)) (lf 8657969217) (lf 8265123208911926280208)))) (node (node (node (node (lf 1335443) (lf 119857237147676) (lf 1335443) (lf 1335443)) (node (lf 1396180759832092722) (lf 852063) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 1827035) (lf 7453331372673524531236) (lf 1827035) (lf 1827035)) (lf 3490065)) (node (node (lf 149536802742286) (lf 8855401018067335692328) (lf 149536802742286) (lf 149536802742286)) (node (lf 516143) (lf 1004418178778546244) (lf 516143) (lf 516143)) (node (lf 13282196226605860028456) (lf 129749620686896) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3457359)) (node (node (lf 1319063) (lf 131955623329876) (lf 1319063) (lf 1319063)) (node (lf 12322920488879339946054) (lf 12616958000) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 16443662515) (lf 13087408144)) (node (node (lf 12349415588) (lf 954868682440998976) (lf 12349415588) (lf 12349415588)) (node (lf 999917328870719638) (lf 801717702841729036) (lf 999917328870719638) (lf 999917328870719638)) (lf 1130536563082215610) (lf 116559172304980))) (node (node (node (lf 13355835527) (lf 8855301932278463594524) (lf 13355835527) (lf 13355835527)) (node (lf 105565532897448) (lf 1062954524816015372) (lf 105565532897448) (lf 105565532897448)) (node (lf 1990885) (lf 1062939679261524004) (lf 1990885) (lf 1990885)) (lf 3162407)) (node (node (lf 696373) (lf 117659421818926) (lf 696373) (lf 696373)) (node (lf 1153027620231119008) (lf 115461539561554) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1941613) (lf 1062952878501363772) (lf 1941613) (lf 1941613)) (lf 3440993)) (node (node (lf 15100813469) (lf 16107143280) (lf 15100813469) (lf 15100813469)) (node (lf 1974417) (lf 129754318340146) (lf 1974417) (lf 1974417)) (lf 112434528969722038816768052) (lf 13087604776)) (node (node (lf 25841409253391) (lf 8855446078252865290324) (lf 25841409253391) (lf 25841409253391)) (node (lf 104576584825608357357961290) (lf 101164465848332) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1056863) (lf 8855193839290336739344))) (node (node (node (lf 13624270987) (lf 102265856147496) (lf 13624270987) (lf 13624270987)) (node (lf 103916399583387) (lf 105015709843494) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852630117) (lf 8707746001783609655338) (lf 7852630117) (lf 7852630117)) (lf 3227955)) (node (node (lf 6107389979) (lf 1015860) (lf 6107389979) (lf 6107389979)) (node (lf 12027736550504854511682) (lf 107761535320076) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449731119) (lf 9002893916859104002108) (lf 7449731119) (lf 7449731119)) (lf 3285391)) (node (node (lf 88255274414891845003001860) (lf 9150548926545760272430) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8929188018558074372242) (lf 12617318460) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16712130791) (lf 14228676692)) (node (node (lf 62125695688721) (lf 12818939916) (lf 62125695688721) (lf 62125695688721)) (node (lf 6510321755) (lf 8707809035685718540300) (lf 6510321755) (lf 6510321755)) (lf 2023647) (lf 783705503489703952))) (node (node (node (lf 1171471) (lf 8264961092519480180776) (lf 1171471) (lf 1171471)) (node (lf 68723570860085) (lf 882810542271004722) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047274567) (lf 882808885621522480) (lf 7047274567) (lf 7047274567)) (lf 3522881)) (node (node (lf 121506572230797) (lf 113262583201856) (lf 121506572230797) (lf 121506572230797)) (node (lf 1053955576127045770) (lf 129753378816036) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577312605488510992432) (lf 1062957271447568452) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3449251)) (node (node (lf 100617059360903) (lf 1008922871206674484) (lf 100617059360903) (lf 100617059360903)) (node (lf 7852433477) (lf 134155183489116) (lf 7852433477) (lf 7852433477)) (lf 1153058410315284664) (lf 1335420)) (node (node (lf 1089973376418857106) (lf 12819333180) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725718556701) (lf 846766893926055972) (lf 68725718556701) (lf 68725718556701)) (lf 17249018049) (lf 92369446043676))))) (node (node (node (node (node (lf 286739) (lf 8264898035527627112476) (lf 286739) (lf 286739)) (node (lf 3557187621) (lf 13288333382) (lf 3557187621) (lf 3557187621)) (node (lf 123709890928797) (lf 828760198977306660) (lf 123709890928797) (lf 123709890928797)) (lf 3162371)) (node (node (lf 9731956871) (lf 8265006128515753967656) (lf 9731956871) (lf 9731956871)) (node (lf 68723570810909) (lf 122608164470844) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911015) (lf 909834881834975280) (lf 16040911015) (lf 16040911015)) (lf 3293509)) (node (node (lf 121508719730829) (lf 131954281152576) (lf 121508719730829) (lf 121508719730829)) (node (lf 5033730061) (lf 11140923430) (lf 5033730061) (lf 5033730061)) (node (lf 17248952557) (lf 9003074068540780544074) (lf 17248952557) (lf 17248952557)) (lf 3416479)) (node (node (lf 8486322021408760414342) (lf 1008926169741606964) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 120960574963908) (lf 6936714439023520940044) (lf 120960574963908) (lf 120960574963908)) (lf 2056315) (lf 1080963977066709046))) (node (node (node (lf 303109) (lf 7084333436405832597532) (lf 303109) (lf 303109)) (node (lf 101717107859607) (lf 15839518828) (lf 101717107859607) (lf 101717107859607)) (node (lf 17248821469) (lf 7453367401470543560740) (lf 17248821469) (lf 17248821469)) (lf 3490077)) (node (node (lf 1204243) (lf 981877086065737768) (lf 1204243) (lf 1204243)) (node (lf 1581121) (lf 1098986074036666436) (lf 1581121) (lf 1581121)) (node (lf 7181262891) (lf 8117414167024857743410) (lf 7181262891) (lf 7181262891)) (lf 3277139)) (node (node (lf 1269903) (lf 131955757547606) (lf 1269903) (lf 1269903)) (node (lf 16040714443) (lf 14764703792) (lf 16040714443) (lf 16040714443)) (lf 16309182643) (lf 963859940119330832)) (node (node (lf 90068884532267569981440010) (lf 1080969472007602240) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 712789) (lf 909804095509233676) (lf 712789) (lf 712789)) (lf 68727329235005) (lf 6198808649475800924176))) (node (node (node (lf 1138699) (lf 8855392004271011168284) (lf 1138699) (lf 1138699)) (node (lf 1531963) (lf 105014366699556) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 846767993437683750) (lf 1892515) (lf 1892515)) (lf 3244331)) (node (node (lf 12282159239) (lf 11677958190) (lf 12282159239) (lf 12282159239)) (node (lf 1614019) (lf 1062970465587028060) (lf 1614019) (lf 1614019)) (node (lf 131957302051044) (lf 1062957276547874884) (lf 131957302051044) (lf 131957302051044)) (lf 3162467)) (node (node (lf 319523) (lf 1008901980485484590) (lf 319523) (lf 319523)) (node (lf 102157552558725185994768402) (lf 13557497930) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1117027414004498644) (lf 92369916493864)) (node (node (lf 131403384938639) (lf 9150566962934502342742) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510733439131) (lf 846753702739410956) (lf 121510733439131) (lf 121510733439131)) (lf 115457138689183988937637950) (lf 100065222246416))) (node (node (node (lf 1155085) (lf 119858042454056) (lf 1155085) (lf 1155085)) (node (lf 138001260044443) (lf 122607895920682) (lf 138001260044443) (lf 138001260044443)) (node (lf 6778560549) (lf 8707854088174666743850) (lf 6778560549) (lf 6778560549)) (lf 3506487)) (node (node (lf 12550627475) (lf 123157516910646) (lf 12550627475) (lf 12550627475)) (node (lf 14430036103) (lf 91270471270436) (lf 14430036103) (lf 14430036103)) (node (lf 16040943823) (lf 8707854098070271393852) (lf 16040943823) (lf 16040943823)) (lf 3482023)) (node (node (lf 1026913085091496068) (lf 102262903357492) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7852433491) (lf 13154189380) (lf 7852433491) (lf 7852433491)) (lf 16577781975) (lf 15033720928)) (node (node (lf 11215908654132681310224) (lf 14966620196) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8389369947) (lf 1098955282677825548) (lf 8389369947) (lf 8389369947)) (lf 8658067577) (lf 1080943082922737680)))) (node (node (node (node (lf 1204357) (lf 10469408796) (lf 1204357) (lf 1204357)) (node (lf 64325524299813) (lf 14094426194) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510666338460) (lf 8707664933691781955620) (lf 121510666338460) (lf 121510666338460)) (lf 3326211)) (node (node (lf 11745222791) (lf 927833890537193512) (lf 11745222791) (lf 11745222791)) (node (lf 105565801365660) (lf 122609640865874) (lf 105565801365660) (lf 105565801365660)) (node (lf 66528037642343) (lf 909835981346619440) (lf 66528037642343) (lf 66528037642343)) (lf 3260743)) (node (node (lf 8117414157133615939724) (lf 117661569302606) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7315628101) (lf 107763548586026) (lf 7315628101) (lf 7315628101)) (node (lf 7852679219) (lf 9003074078436385194076) (lf 7852679219) (lf 7852679219)) (lf 3383707)) (node (node (lf 57727112241189) (lf 8265096208204882935862) (lf 57727112241189) (lf 57727112241189)) (node (lf 1761367) (lf 738667311682322444) (lf 1761367) (lf 1761367)) (lf 8389615675) (lf 1080969474624847936))) (node (node (node (lf 13221601413) (lf 927827290380206108) (lf 13221601413) (lf 13221601413)) (node (lf 9076653869361651925142) (lf 860277698176778252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876645) (lf 8117477209723059650596) (lf 876645) (lf 876645)) (lf 3522847)) (node (node (lf 14161207443) (lf 9150666016837537234984) (lf 14161207443) (lf 14161207443)) (node (lf 1441222253865320496) (lf 1062958370959122502) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 15906726059) (lf 8707854092572713254962) (lf 15906726059) (lf 15906726059)) (lf 3391835)) (node (node (lf 1564823) (lf 131956025983066) (lf 1564823) (lf 1564823)) (node (lf 8781650092016033906830) (lf 103366038880306) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 68727329415221) (lf 89619862355984)) (node (node (lf 837765199679471754) (lf 8265123242996786741326) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8120967253) (lf 1098955282677366796) (lf 8120967253) (lf 8120967253)) (lf 114852675792889672658288700) (lf 7084252365015470014480))) (node (node (node (lf 2885902347) (lf 8265105201110486532124) (lf 2885902347) (lf 2885902347)) (node (lf 67623924949019) (lf 882810541331480612) (lf 67623924949019) (lf 67623924949019)) (node (lf 1990819) (lf 7453331373773036159014) (lf 1990819) (lf 1990819)) (lf 3178801)) (node (node (lf 1269787) (lf 13825065012) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1099008064269221996) (lf 1613893) (lf 1613893)) (node (lf 15906717924) (lf 129754720993384) (lf 15906717924) (lf 15906717924)) (lf 3342691)) (node (node (lf 1368227) (lf 9150449847353957941294) (lf 1368227) (lf 1368227)) (node (lf 133605092925651) (lf 15839199340) (lf 133605092925651) (lf 133605092925651)) (lf 134706416615636) (lf 12215148598)) (node (node (lf 1071961176664227982) (lf 1117010363654537302) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003407790235) (lf 8117450174931155845132) (lf 138003407790235) (lf 138003407790235)) (lf 2105567) (lf 116557896908816))) (node (node (node (lf 86321394720901) (lf 11275305000) (lf 86321394720901) (lf 86321394720901)) (node (lf 9224227824150619963546) (lf 1098983323848310826) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443547845) (lf 846774590507466800) (lf 16443547845) (lf 16443547845)) (lf 3522875)) (node (node (lf 8043618171440365453450) (lf 105565599039546) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663051) (lf 12349374500) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 8707773037675025088580) (lf 16040714415) (lf 16040714415)) (lf 3178869)) (node (node (lf 56628540203047) (lf 1080969471201902644) (lf 56628540203047) (lf 56628540203047)) (node (lf 7852433491) (lf 120959835799626) (lf 7852433491) (lf 7852433491)) (lf 2039929) (lf 16107462768)) (node (node (lf 32439284441139) (lf 1564720) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725987057749) (lf 6936723459416915230756) (lf 68725987057749) (lf 68725987057749)) (lf 8658034801) (lf 954842294161932304)))) (node (node (node (node (lf 1335431) (lf 113260167282716) (lf 1335431) (lf 1335431)) (node (lf 1499191) (lf 14967079004) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 101166076461092) (lf 778327) (lf 778327)) (lf 3375377)) (node (node (lf 26939175854093) (lf 9150539916047970631720) (lf 26939175854093) (lf 26939175854093)) (node (lf 532543) (lf 882810542942093372) (lf 532543) (lf 532543)) (node (lf 108807751488355205487820840) (lf 1098993765584617520) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3359055)) (node (node (lf 778267) (lf 117661971955796) (lf 778267) (lf 778267)) (node (lf 1495254456089526284) (lf 129753781469226) (lf 1495254456089526284) (lf 1495254456089526284)) (lf 16577896691) (lf 3506559)) (node (node (lf 101166412513444) (lf 8855419042361449857082) (lf 101166412513444) (lf 101166412513444)) (node (lf 118211661586583) (lf 9002758782482003574796) (lf 118211661586583) (lf 118211661586583)) (lf 16846250203) (lf 1008919577168183374))) (node (node (node (lf 4765048839) (lf 85770228891676) (lf 4765048839) (lf 4765048839)) (node (lf 136902151184567) (lf 122607895674892) (lf 136902151184567) (lf 136902151184567)) (node (lf 106994141370981130044981282) (lf 990882084955062308) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260709)) (node (node (lf 945853788618670227) (lf 105564793733166) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1153027620231151800) (lf 1062960569982378058) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16846250155) (lf 882808893406216252) (lf 16846250155) (lf 16846250155)) (lf 3318163)) (node (node (lf 8191210140627507527822) (lf 136354475212896) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15101190289) (lf 115460666966066) (lf 15101190289) (lf 15101190289)) (lf 68727329300533) (lf 89620667662364)) (node (node (lf 8633913991695749628042) (lf 963886876812034132) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1549304248956272724) (lf 882806691430170636) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 1056891) (lf 7895963147455695224848))) (node (node (node (lf 11476770955) (lf 95668786282536) (lf 11476770955) (lf 11476770955)) (node (lf 103916399648939) (lf 105014500917286) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852597349) (lf 882798990016774186) (lf 7852597349) (lf 7852597349)) (lf 3326257)) (node (node (lf 6107144219) (lf 15033172020) (lf 6107144219) (lf 6107144219)) (node (lf 1026937276495052932) (lf 9395634188) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584211047) (lf 8117450201319434911804) (lf 7584211047) (lf 7584211047)) (lf 3342697)) (node (node (lf 10773132748219717271556) (lf 8043744282121173909550) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 120410953375891) (lf 111063291478076) (lf 120410953375891) (lf 120410953375891)) (lf 8121147447) (lf 13087801408)) (node (node (lf 62125695688745) (lf 1117015861212676192) (lf 62125695688745) (lf 62125695688745)) (node (lf 9224371956382669815962) (lf 909804097522712588) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056415) (lf 131951059927056))) (node (node (node (lf 85771571798154) (lf 954855485616848936) (lf 85771571798154) (lf 85771571798154)) (node (lf 35738222026781) (lf 134153237332016) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 12348882992) (lf 1892455) (lf 1892455)) (lf 3440961)) (node (node (lf 6241624093) (lf 131953878499386) (lf 6241624093) (lf 6241624093)) (node (lf 129207314768011) (lf 111061680865316) (lf 129207314768011) (lf 129207314768011)) (node (lf 62129856913457) (lf 990899677141106756) (lf 62129856913457) (lf 62129856913457)) (lf 3375481)) (node (node (lf 96218610196615) (lf 113258019799092) (lf 96218610196615) (lf 96218610196615)) (node (lf 958549) (lf 134154512400466) (lf 958549) (lf 958549)) (lf 136905775554745) (lf 16644333688)) (node (node (lf 837769598262853778) (lf 14966734898) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725987057693) (lf 8707628904894762926116) (lf 68725987057693) (lf 68725987057693)) (lf 8657838145) (lf 9150593946049359642640)))) (node (node (node (node (lf 7158066364012550996100) (lf 123155772080156) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1396180759832092710) (lf 1826920) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 1827031) (lf 8117414159328276348964) (lf 1827031) (lf 1827031)) (lf 3522833)) (node (node (lf 149536802742284) (lf 9150548923247225389096) (lf 149536802742284) (lf 149536802742284)) (node (lf 1581247) (lf 990899682979577924) (lf 1581247) (lf 1581247)) (node (lf 1925227) (lf 1099008059235991600) (lf 1925227) (lf 1925227)) (lf 3490127)) (node (node (lf 1319055) (lf 136353669906516) (lf 1319055) (lf 1319055)) (node (lf 12322848423038629232654) (lf 13153894448) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 16577880275) (lf 837759150552727568)) (node (node (lf 10994520702000933650442) (lf 8265105220901695832128) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1108007568553951382) (lf 101164465389580) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 68727732084845) (lf 1080987066810892384))) (node (node (node (lf 11208417415) (lf 864776898684125212) (lf 11208417415) (lf 11208417415)) (node (lf 1116998273120780456) (lf 1062972117002059788) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1876163) (lf 1098968476817358884) (lf 1876163) (lf 1876163)) (lf 3211559)) (node (node (lf 5704687645) (lf 119858445107246) (lf 5704687645) (lf 5704687645)) (node (lf 565315) (lf 1062964968028889170) (lf 565315) (lf 565315)) (node (lf 68727060930667) (lf 1098981675520393276) (lf 68727060930667) (lf 68727060930667)) (lf 3473761)) (node (node (lf 12953329809) (lf 16644014200) (lf 12953329809) (lf 12953329809)) (node (lf 131956429406352) (lf 134152364916786) (lf 131956429406352) (lf 131956429406352)) (lf 112434676543674628493180980) (lf 1008898681950502947)) (node (node (lf 91277957943850287122137102) (lf 9150593983432754987092) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 104576584825608357357961242) (lf 1062950676525318156) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1007735) (lf 9150341744470226436112))) (node (node (node (lf 11476885643) (lf 105564391079976) (lf 11476885643) (lf 11476885643)) (node (lf 138001394393259) (lf 860290894061338662) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315693637) (lf 909820590197129258) (lf 7315693637) (lf 7315693637)) (lf 3375413)) (node (node (lf 10537361555) (lf 105565330604086) (lf 10537361555) (lf 10537361555)) (node (lf 12027736550504384708614) (lf 111060070252556) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194347) (lf 8117477222917199183932) (lf 16175194347) (lf 16175194347)) (lf 3375473)) (node (node (lf 10773348927598900822020) (lf 8855446057362144362542) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8929206032956583854226) (lf 129754989428796) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16712130775) (lf 14362632278)) (node (node (lf 35737416572945) (lf 9396019212) (lf 35737416572945) (lf 35737416572945)) (node (lf 68725987057755) (lf 990868890815528972) (lf 68725987057755) (lf 68725987057755)) (lf 2023615) (lf 8264925050528321617936))) (node (node (node (lf 3154255887) (lf 7822257249148155150376) (lf 3154255887) (lf 3154255887)) (node (lf 68723570860061) (lf 1004410480989077554) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 909830483788398640) (lf 7047274535) (lf 7047274535)) (lf 3547567)) (node (node (lf 121508719730843) (lf 116561118134336) (lf 121508719730843) (lf 121508719730843)) (node (lf 1053962173196812426) (lf 134151425392676) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132323242032) (lf 1098986069003403332) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3187075)) (node (node (lf 127005875364007) (lf 1080980466318344244) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510330785989) (lf 15838576744) (lf 121510330785989) (lf 121510330785989)) (lf 1153058410315284664) (lf 123156241842228)) (node (node (lf 8929061901273685835922) (lf 14966816828) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8389369885) (lf 882795691481890852) (lf 8389369885) (lf 8389369885)) (lf 17248952545) (lf 756690502795198492))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8855193845887406506012) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64324987412517) (lf 14966898758) (lf 64324987412517) (lf 64324987412517)) (node (lf 123160135155924) (lf 6936777502612443775012) (lf 123160135155924) (lf 123160135155924)) (lf 3187075)) (node (node (lf 11745239183) (lf 864783495753891880) (lf 11745239183) (lf 11745239183)) (node (lf 106115557187741) (lf 107764958822468) (lf 106115557187741) (lf 106115557187741)) (node (lf 16577781959) (lf 990899676335603760) (lf 16577781959) (lf 16577781959)) (lf 3342661)) (node (node (lf 846764701413228684) (lf 136352327729216) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 7315628107) (lf 129753513033766) (lf 7315628107) (lf 7315628107)) (node (lf 140753663541484) (lf 9003002015344788996178) (lf 140753663541484) (lf 140753663541484)) (lf 3506557)) (node (node (lf 8486322024707295297670) (lf 119855089664052) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 134155184283858) (lf 7231862344203410636812) (lf 134155184283858) (lf 134155184283858)) (lf 8389615731) (lf 100066497888310))) (node (node (node (lf 565253) (lf 783712105391308828) (lf 565253) (lf 565253)) (node (lf 135802102669479) (lf 16376127604) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101304993) (lf 8117450188125295378468) (lf 15101304993) (lf 15101304993)) (lf 3522845)) (node (node (lf 417811) (lf 8855446054063609479208) (lf 417811) (lf 417811)) (node (lf 1441187619047702576) (lf 1099000917779185732) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040960235) (lf 846774593460338738) (lf 16040960235) (lf 16040960235)) (lf 3293523)) (node (node (lf 1564827) (lf 136353804124246) (lf 1564827) (lf 1564827)) (node (lf 13893197967) (lf 852016) (lf 13893197967) (lf 13893197967)) (lf 9224480056519836713138) (lf 981874338628845584)) (node (node (lf 102816082649227) (lf 1116998269026631744) (lf 102816082649227) (lf 102816082649227)) (node (lf 8120967255) (lf 990868890009862156) (lf 8120967255) (lf 8120967255)) (lf 68726792364093) (lf 85771570872336))) (node (node (node (lf 2885787659) (lf 9150539909450900865052) (lf 2885787659) (lf 2885787659)) (node (lf 33539064487979) (lf 860285396368900132) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990891) (lf 1098969576328527910) (lf 1990891) (lf 1990891)) (lf 3326251)) (node (node (lf 14429642887) (lf 12214255668) (lf 14429642887) (lf 14429642887)) (node (lf 1630403) (lf 1099000919389798492) (lf 1630403) (lf 1630403)) (node (lf 131957302051044) (lf 990902981044699210) (lf 131957302051044) (lf 131957302051044)) (lf 3195235)) (node (node (lf 352291) (lf 1080959575597154350) (lf 352291) (lf 352291)) (node (lf 102158438002440724053245970) (lf 14094368850) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 136355885498596) (lf 11678277678)) (node (node (lf 855780147877691534) (lf 981902374833176662) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138003542139083) (lf 8707709956493916209164) (lf 138003542139083) (lf 138003542139083)) (lf 2105595) (lf 102264245534736))) (node (node (node (lf 1946296333) (lf 123156577386536) (lf 1946296333) (lf 1946296333)) (node (lf 7010609527555859234970) (lf 882810541734133802) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443613413) (lf 1062942977796407338) (lf 16443613413) (lf 16443613413)) (lf 3522871)) (node (node (lf 12550627467) (lf 131953610063926) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489704943750) (lf 93469494558756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943791) (lf 9003002003250161090620) (lf 16040943791) (lf 16040943791)) (lf 3506545)) (node (node (lf 125355399856260) (lf 954868679756480564) (lf 125355399856260) (lf 125355399856260)) (node (lf 696403) (lf 129755526299716) (lf 696403) (lf 696403)) (lf 16577781943) (lf 15033172035)) (node (node (lf 11216124835161333678120) (lf 14966636582) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6241869853) (lf 9003074034455920082956) (lf 6241869853) (lf 6241869853)) (lf 8658067569) (lf 8265006115321614434320)))) (node (node (node (node (lf 1335429) (lf 100066027552796) (lf 1335429) (lf 1335429)) (node (lf 7852236853) (lf 14093639762) (lf 7852236853) (lf 7852236853)) (node (lf 123160135106716) (lf 9002812838871671652388) (lf 123160135106716) (lf 123160135106716)) (lf 3457287)) (node (node (lf 13892968591) (lf 8043735271623384268840) (lf 13892968591) (lf 13892968591)) (node (lf 105565801365660) (lf 12819300456) (lf 105565801365660) (lf 105565801365660)) (node (lf 66528037642341) (lf 990902974870536240) (lf 66528037642341) (lf 66528037642341)) (lf 3293511)) (node (node (lf 990895282651873420) (lf 123159127523406) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 6241689613) (lf 108863060230186) (lf 6241689613) (lf 6241689613)) (lf 8255332403) (lf 3408255)) (node (node (lf 57727649128487) (lf 8265123229802647207990) (lf 57727649128487) (lf 57727649128487)) (node (lf 5839151175) (lf 8707601870102859120652) (lf 5839151175) (lf 5839151175)) (lf 8255135803) (lf 1080969471201927232))) (node (node (node (lf 13221798021) (lf 954848888547082268) (lf 13221798021) (lf 13221798021)) (node (lf 9076653869361651826838) (lf 860278797688422412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942181) (lf 909817291662245924) (lf 942181) (lf 942181)) (lf 3178789)) (node (node (lf 12013756563) (lf 1080956277868068904) (lf 12013756563) (lf 12013756563)) (node (lf 106115557171361) (lf 1062972120894373958) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040943819) (lf 9003001997752602951730) (lf 16040943819) (lf 16040943819)) (lf 3440987)) (node (node (lf 1826967) (lf 136354072559706) (lf 1826967) (lf 1826967)) (node (lf 1843407) (lf 107764085456946) (lf 1843407) (lf 1843407)) (lf 68727597867093) (lf 10940022812)) (node (node (lf 1053944579064422562) (lf 9150566958536455831630) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 794709) (lf 6936777489418304241676) (lf 794709) (lf 794709)) (lf 114852675792889672121417788) (lf 7822122127965194256400))) (node (node (node (lf 5033517067) (lf 8265123215508996046876) (lf 5033517067) (lf 5033517067)) (node (lf 94905178124558541550665770) (lf 891817740586237988) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8929278100447367282850) (lf 9002893904764476096550) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211569)) (node (node (lf 1946378259) (lf 14227767348) (lf 1946378259) (lf 1946378259)) (node (lf 11953940565910645915652) (lf 90169349013516) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16108069092) (lf 134152767570024) (lf 16108069092) (lf 16108069092)) (lf 3178857)) (node (node (lf 1400995) (lf 864786794288775214) (lf 1400995) (lf 1400995)) (node (lf 118211795902611) (lf 16376070260) (lf 118211795902611) (lf 118211795902611)) (lf 136355885383892) (lf 12483584058)) (node (node (lf 8781505959233624260750) (lf 9150593986731289870426) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191345281055680184474) (lf 8707745985290935238668) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105535) (lf 117657408552976))) (node (node (node (lf 702640716170477700) (lf 7822203205952626606120) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9224227823600260169882) (lf 105015977410608) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547813) (lf 882803388063301680) (lf 16443547813) (lf 16443547813)) (lf 3350935)) (node (node (lf 1286173) (lf 113262180548666) (lf 1286173) (lf 1286173)) (node (lf 6107553867) (lf 103365099356196) (lf 6107553867) (lf 6107553867)) (node (lf 8855513644349823500462) (lf 9002920942854914785348) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277173)) (node (node (lf 88859811120685952419553314) (lf 954876376337989684) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 761941) (lf 13556842570) (lf 761941) (lf 761941)) (lf 8121147509) (lf 16107044931)) (node (node (lf 63225610018867) (lf 778288) (lf 63225610018867) (lf 63225610018867)) (node (lf 53332555767837) (lf 7231871364596804927524) (lf 53332555767837) (lf 53332555767837)) (lf 8658034753) (lf 8265105194513416765456)))) (node (node (node (node (lf 1204363) (lf 116558702215196) (lf 1204363) (lf 1204363)) (node (lf 1396149973036711974) (lf 852031) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 778319) (lf 1098979475154960420) (lf 778319) (lf 778319)) (lf 3408145)) (node (node (lf 149534722342924) (lf 954855488301465640) (lf 149534722342924) (lf 149534722342924)) (node (lf 516155) (lf 909834889686761540) (lf 516155) (lf 516155)) (node (lf 13282160193960349040680) (lf 1062970465587003440) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3408207)) (node (node (lf 1288081174635429902) (lf 119860995244116) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 1495254456089477132) (lf 11945787440) (lf 1495254456089477132) (lf 1495254456089477132)) (lf 16846332147) (lf 3539327)) (node (node (lf 11342758052) (lf 9150512907644345892928) (lf 11342758052) (lf 11342758052)) (node (lf 135804116066455) (lf 765688909446594572) (lf 135804116066455) (lf 135804116066455)) (lf 16846250171) (lf 113260637421646))) (node (node (node (lf 1179981587828293639) (lf 7084387479601361141788) (lf 1179981587828293639) (lf 1179981587828293639)) (node (lf 136901614297257) (lf 882810539720867852) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892581) (lf 8707854084876131860516) (lf 1892581) (lf 1892581)) (lf 3309861)) (node (node (lf 434205) (lf 113261375242286) (lf 434205) (lf 434205)) (node (lf 9445602264933595545760) (lf 1098989372571549770) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15772246187) (lf 909830491170488380) (lf 15772246187) (lf 15772246187)) (lf 3375457)) (node (node (lf 10805813393) (lf 15033401440) (lf 10805813393) (lf 10805813393)) (node (lf 1974497) (lf 120958225186866) (lf 1974497) (lf 1974497)) (lf 68727329169461) (lf 11275624488)) (node (node (lf 1433647) (lf 8265123246295321624660) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 909828289194442764) (lf 1794139) (lf 1794139)) (lf 1056887) (lf 8043537100045640073232))) (node (node (node (lf 13624254603) (lf 11274715176) (lf 13624254603) (lf 13624254603)) (node (lf 103916399648923) (lf 122606686961702) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047258181) (lf 8707709972986590625834) (lf 7047258181) (lf 7047258181)) (lf 3162419)) (node (node (lf 3959644179) (lf 16107044916) (lf 3959644179) (lf 3959644179)) (node (lf 1630279) (lf 12349177868) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 882808888037507132) (lf 7584211023) (lf 7584211023)) (lf 3178861)) (node (node (lf 10773348927599102173218) (lf 8265105211006091182126) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8929206034056162730178) (lf 115461338054716) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 7986667575) (lf 13825761358)) (node (node (lf 35737416622097) (lf 1117024657305698416) (lf 35737416622097) (lf 35737416622097)) (node (lf 1810525) (lf 8707773006888699510796) (lf 1810525) (lf 1810525)) (lf 2056383) (lf 136349106503696))) (node (node (node (lf 85771370446980) (lf 1008898681950601256) (lf 85771370446980) (lf 85771370446980)) (node (lf 68723839311931) (lf 122607895986226) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449944167) (lf 129754720993328) (lf 7449944167) (lf 7449944167)) (lf 3473729)) (node (node (lf 10478164998020038606860) (lf 136351925076026) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1053962173398212802) (lf 120957285662756) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129722695729) (lf 8707854102468317904964) (lf 62129722695729) (lf 62129722695729)) (lf 3408249)) (node (node (lf 127005338443943) (lf 963886874261880884) (lf 127005338443943) (lf 127005338443943)) (node (lf 6241820741) (lf 14764802140) (lf 6241820741) (lf 6241820741)) (lf 141303956283577) (lf 16643981379)) (node (node (lf 1089973376620322978) (lf 1564856) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8389369941) (lf 801730896981262372) (lf 8389369941) (lf 8389369941)) (lf 17249018097) (lf 1080943083728535568)))) (node (node (node (node (lf 1089541) (lf 131951865233436) (lf 1089541) (lf 1089541)) (node (lf 101717107957927) (lf 15838576703) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 846766896878944292) (lf 1827023) (lf 1827023)) (lf 3293461)) (node (node (lf 9731956877) (lf 963862687556223016) (lf 9731956877) (lf 9731956877)) (node (lf 1564859) (lf 107764958167108) (lf 1564859) (lf 1564859)) (node (lf 7315742795) (lf 846777896961278002) (lf 7315742795) (lf 7315742795)) (lf 3539279)) (node (node (lf 1564833) (lf 14228095060) (lf 1564833) (lf 1564833)) (node (lf 12322920488879339945998) (lf 13288128560) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16577880243) (lf 864780748316999696)) (node (node (lf 10994736881380318601250) (lf 9150548936441364922432) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1108007568553853078) (lf 846753699786522636) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 70926889558125) (lf 123156242071648))) (node (node (node (lf 13355901063) (lf 8265069172313467502620) (lf 13355901063) (lf 13355901063)) (node (lf 136352328261814) (lf 1098983321835044876) (lf 136352328261814) (lf 136352328261814)) (node (lf 1876131) (lf 9003074047650059616292) (lf 1876131) (lf 1876131)) (lf 3309863)) (node (node (lf 10182981059645553131524) (lf 123156980039726) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 581699) (lf 1062972121699680338) (lf 581699) (lf 581699)) (node (lf 8389501035) (lf 909834889216999492) (lf 8389501035) (lf 8389501035)) (lf 3490145)) (node (node (lf 15100813457) (lf 837765192095268910) (lf 15100813457) (lf 15100813457)) (node (lf 1728595) (lf 12617973820) (lf 1728595) (lf 1728595)) (lf 112434676557187076642734132) (lf 1008898686447255592)) (node (node (lf 96218744414351) (lf 1008922873085821012) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357895706) (lf 7231970430594467725324) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1007727) (lf 756683910557270032))) (node (node (node (lf 13624369291) (lf 113260972589096) (lf 13624369291) (lf 13624369291)) (node (lf 138001394393243) (lf 105014501376038) (lf 138001394393243) (lf 138001394393243)) (node (lf 7315693605) (lf 8707773023381373927466) (lf 7315693605) (lf 7315693605)) (lf 3359031)) (node (node (lf 10537361547) (lf 113261912113206) (lf 10537361547) (lf 10537361547)) (node (lf 14430101703) (lf 9396092940) (lf 14430101703) (lf 14430101703)) (node (lf 16175194343) (lf 909830485801779260) (lf 16175194343) (lf 16175194343)) (lf 3408241)) (node (node (lf 125905424130181) (lf 9150593962542034059310) (lf 125905424130181) (lf 125905424130181)) (node (lf 8929206034056095482002) (lf 134153036005436) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16712130743) (lf 14362894422)) (node (node (lf 62126769446953) (lf 14966423564) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332555816989) (lf 8707854071681992327180) (lf 53332555816989) (lf 53332555816989)) (lf 1958111) (lf 783705508321542160))) (node (node (node (lf 5301739535) (lf 7822284270745919422504) (lf 5301739535) (lf 5301739535)) (node (lf 35738221977629) (lf 891817741525762098) (lf 35738221977629) (lf 35738221977629)) (node (lf 7449927751) (lf 990895278289027120) (lf 7449927751) (lf 7449927751)) (lf 3178821)) (node (node (lf 103914654638221) (lf 117660629778496) (lf 103914654638221) (lf 103914654638221)) (node (lf 8634058124478159274122) (lf 11140464678) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323209264) (lf 9003074065242245660740) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3219847)) (node (node (lf 6715398561535624495238) (lf 116556554731572) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 134705007206611) (lf 16375513192) (lf 134705007206611) (lf 134705007206611)) (lf 136905708437688) (lf 10939760692)) (node (node (lf 33538661834789) (lf 13154115652) (lf 33538661834789) (lf 33538661834789)) (node (lf 123709890978005) (lf 909817289648767012) (lf 123709890978005) (lf 123709890978005)) (lf 17248952513) (lf 7084306414808068325404))))))
set_option maxRecDepth 524288 in
private def p24060 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x187633e861c822f1b0408b46258d82189234ec6c10d3919be36086b08c371b0430d40078cde001a32ac66f0ca918e633786388c271ad430946a78d6a1a9a01bc6e5006d1b8e37286e28d371b9434d46ef8e0a1c0a356c7050d591a4e38286928d8f1c34363460d8e1a183234ac70d0d2919a638686688cbf1c3432f46db8db61bba355c6db0d55194637986508c9f1bfc327462d8dfa18b2302c6fd0c091a8637e86a08b8b1c4c2e246eb8e2e1712366c70f0b891b2e38a85c48d931c442e246c78e161712289c6eb0a2510d636484348d8b1b1c21a462d8d8a10d2315c6cd086918a63658434822f18ac08b460f8c5a045a306c629022d00de3078036800f183400346058c0a001a128c29704a1094e14b8252877b104c1de431d882e0c7218dc41706350c8620b832086930b0c1a44daf858a36ba15dc1410575343e1628d0e9b330b146cc4d6b891635aa6c4c14b1b1135961648d649acf0b246b34d6f8a4a35ba6abc2c91aad350622f8d409a9f04ec6a74d53852e354a6afc2c91abd160e15f85829a5f0a7c697468f88e21a3a0e4c2a30391073e15181ce82c3052c0b041638296058a196c41f065906b60a781ac8363053c0d841af829e06ba16ac2c505a90bfe16482fe85f30b2417c42f785920bda115c2a1045508be150822e84630a84118426f853e09ba134c29f04d1099e14f8266830b05340c24181829a06020c3c14d030d06ce0a781b283eb05440fa41f982a207e21afc2cb06bd0d66165835882ff05340bf43a1883a0e821cfc41d073d0e7620e839c845b0a84116454f853e153a0fec15103f907de0a881f683f705440fd41b5829e06d2173c2c705cd0bee16482fa85fb0b2417e435d85960d721ccc41d07310e6e20e839a856b0a7415a42b3853a0aca214c41908510f5620d83d487a3106c1e843cf88360f3a1e9c41b07a5346e1648d1a9b530b1c6d44d6988d635a21abc2cb06ad2f7e0a78bde9a6b107469a4d4b82a2352a69ec2a11a7936de68f82ea9b6b009c16746fb8886151a330c6fb0cc136ce27185068de314ec16786850de136c609c82b89b5f11a416a4dad80820baa6d5c5e3038a04d26d4c04109160b9a6d3c08d01160072167c2bd059d369663f80f1174d0d6e165835a9b470db467840e981d2020c09a46278cfa189a6d0c4df09ba113a37cc6fb0df12f66181831117b1360e2388d829b3f0d9c6794d0799f20dac683435b8a4a0d6a6cecac306d62a9a64acc8b06d632521adc0b306b5366e175832305cd09ae14f826a8c8f19bc3234d99805e0b521abc41b083a0d5a6cbc489090a178a0f8c14903e13656165835a9b2701f40de426d853e09b25efc4b700c206ca0e6c2a303992f5e14e81390565184602384a100d218440d14bd388ae12620cec147008e06725e7c1c9179b13ac273844e8347051c02381a286530bac19482e68577180415d4bcb97962f3c5e6830317bd2f3e5e58bd306022f3a5e9c30717972f5c5e9830d1795184632086109b232c1c594818f16f9363e2f385ac9b1b0c241828cf682cf052c0b346858d6a1a126c5c46f0a8d187e35a861e9b1300ac0b041678056059a6c3c4670a8d361634386218cde18826c1c02f02c9360622084430b35347e2458d1e856f0a743008141056d35fe3008141057135f62f3858b09820f942d784fd0dbf1c0c38286de9af717ac1544d79882217c42114d77827a0ae26bac6410c5d35ce163841f083a0b9a027c04f0341195e37e86569ae3130449b4d6f81660d7a10dc299043535b6163803b011e0b9a6b5c21f1a3d35a601581649acf015c17c4d6581c6037c17c4d63883a133c00e80dd0269358633886498e1a1922311c6b900f31c14311407580ea002c03c4183829a060a6afc05705f5347e0a68d1e9abb0a742fd82350575356e14e82ba9ab303541df4d5780ae0bf26aac411055a108c33c86bf8d821afa6a9c58f01b609426a8c29f0b2e13742f14d4f883210142144d4d88360a7c2cc85e29a97149405981f88223021c09e80a2821f043c08c81109a9308241bd80a7017d351e22c815a8b07120401a82dc8aff160c2e4857e9a8b181c33f4d43832205626a0c1430046057236cc6f30db134fe07c81349a7b15a4064822c9a7710fc21d825503f534e61b680a9017d34de231821102b934d62b480c9073934ce08e811b039a17641174d31859212dc03082fa9a5f165c1344d2d872e15aa0e5c2a3039534ae20f84ed06591b46643830719091a3e2378cfc8d131ad434746078c0e1a220b2c14b02c9190637e86408d4b0c1c643460b8c161a92304c6090da11a2e304868a97470ba45d14d298ae22eb232cc4711a4d18f631e86ff0cb1071e15181c68c771bf431d46458de61912693c14b02cd349623e84989a471af430cc6e50c31133e06180c70039132e26784390995031606280c100390ae614e82b89a4301f40eb809a9a3f01040c2454f850e04e415c42ab852a0aaa2a4c54f08761522086c11b0246043268ecd1d19820c146634d1d86120c3c65f4d1b81be038c17e4d199a3233241888cbe9a330c2c1828cc49a2f0c446694d15843e08fa0acc14302b12ebe5d78b85040e2f22689c5cf0b8e03841354ca197f6081c6364c9f993e3284101820d1809328660b81ff1941327e6088c9f040e32f2688c039007a04d2687c02d05a900860108025159d) (q (ReplayFast.packedGroup 6 0x27844f48a1913e6050c2528459073e05646ca862f141a14443164ecd8bae049c1c0838307a13b2e15082a31d93122c02081869d8f0a841518ec585ee0be4761c4410022061a6abc4ab1aad38066f9815c94c711ec16d4a618782355a52fc57106ea14ea52ec46d0706343a52cc29f054202cc29281fc94ab0a7c1518ec294830a7c1518e00945f091c47c40f18bc2173c0788a611056297452c8a5514be141c27b88d6928f25b40eb894690570a7c14e828a81e30a7c14e828b105629044b28a2f053e047c093829d14ba041c078882914b30a7c150820f0402298c52c8a5b8a3607da4b2c46b02cd20d613a89649057054c0cb8a5a905320ac414827710693b0e02a81ac9d83057475fc53b0db618d275ec2a1053a08ea52dc2a1053a08ec52d4e5d89b2397275dc2970b1a1b1a75cc65f0ce13ade2f981e31bc13ad60a7814d03913ace2fb85068a3f148c28f45af8b1a16ba758c02502a93abe03380f69d5b12b42624e1981023862755c5c90bb2141a754c4051d4f17e46df4ea59ba20ab2751c56704613a862f483dd08453a7e2ab821c9d3b04f4748c2391d213a6e0e68df50b96153a74cc27d11e93a5e1fa80f69d2b18e43154e9388ca0b3a6c9cd930b653a462fd8d5a9d1f2c645a5819115d93a362c68dde939b0ecc1d489cc9d17133c1cf4e8980aa01da743c5550ae53a166b889329d070fa41f189be9d0300ac0cd4e7f8aaa087273ecccd0ae233424d9c3ab076226ca73dc58b1bbd33ae5e5870319d60c4468140b1816202b409a4e79898221b273bc4c1127939d61f883f307b62142739c34b073139c61f883f307d621224cac58d0b162652737c009002201da6c7c58b07c2363a736c2810df939ae14f80e1026939a6070826c9ccf015425681b0979f0ff426085e7179e38126a3c5e700ce351a720c0671c0a348e69180989bef0d2c1ce42bb9cc224e415d89069b3713b472042bb857613041438d7f0bce236449a83f11af2366c35c858b0dde16cc29b84cb123a24bc2018ce485770aec6fb83d707e224d4732c601085138e625a81b29bef130446c8e390996325c49a84050a92399448e42bb8982236415d83f107ee24d4731891c85770a742f38e670c020aec47b8e4f0b1a08cc2d788e90e0207b43348d531bee24ba733c8f7126a16346cd4e658a6e3272731c6011a9d398646c80b71041397e2c585ae9cbb076c27e4e5b840e2caa729c3ed1ca5396634d86bc9caf07b46a94e5581920e7a729cd8f1b2635e2728c1db1185393e0f0886a9c9b105414b855703da392e10d8e498cce1baa6efc5e91bbd391e0e6817502f60902722cda70399390e1d489c49c83023c0e64e3f8a36361a71ec6b7084538ee307869e9c6b08cc6ad85c90b9638d2313c62701ed38e62f48d79179f366c35e85bf179d38de30486c49c6b05cc0e6812b045d38ce1a58d349b3f023c6cf4e318c121a026d7c02d1b5d385e14f8e168a9710e4223854a9c5f11bc0b14dd78bd613046eb4e2d88d6349a715c2ab01ee189433c4df39be60b3a714c06d1ac5037e06e80df0039389e35686969c4b03740854e23974e2e841808ba49c431a5418f4e1f860a322270ec5610bc5386e1778e1989b60c7a70bc59304d6147e28f85e29c2b04e4709c5ff0571384624c8e0f8c1218c2706ce0d061e0c246424e0d990e0c146474e0b8b2e09b26a3c4c100fa13646a34e0981a609d407b4e0780fa075c04c4e0587ea17a42114e038ba609b2129c0d30b1a094a700c4ad035d37fe1558dfd8b5e37ee37786729bf31a743654df7880210a26cdc5f11b3635e26fac1c7039a139c0d94df38c721a1a6f8c6490c2937be2c782ef077d37b604083209bd716641ea4de987aa0f4c6f3c34b081d379626b8dc89bc7075c03e8de18556374404c4dd789b207646e98dc109f91c2626085e707fa03542c582ef0b5e375c1df46278c4e1c226efcd9b0845377623581629bb7038c1e94dd98b160efa6ebc66f0e0d3756075859907a514062ec839e89f714042dc84fa9ba717cc1554dd18c3619e26e7c087039537362fa82aa9b9717d46ac82aa9b9301fc18f4dc78bea0aa26e2c05700ed370e07b86230845370633d86e89b7f04ec2144dbd88461afc3734dbb8c3a1aca6dcc6950c2936ae27181ca9b3f13b40e54c9586ea325227fc09b1a8613fa6cdc5af1b271bbc35c4d8d853a0aea6bdc2a91ab319e435f8422973b31dc63983111739355609c8d5a9a93019c26085e71a8f026427e8d438c3a1ba2378c4610de134de16f839e9a67022c0e34bcf8dc613f238bc4e303911c56059852503f51c4e1518daa8e230b246cd470f88ce1312386c2a3179d1c2e1ba8d9e8e0b0a546aa40e9883603a2381c30b1b191bfe14d8d928dfb0a546bd404f894a013a379c4131ab11b9608f8d328d83009469b46b58286351a358c0271a9119f622c8d4282ab050c0aa42ad852a0ab20cfc147033d06960a381a48343051c0d044238822108a16dc2bf05b50b7615f82dc843b0a6410e416f828a05ba0b8c14502e106f614d81bc84330a6410c42178532085a127c297049d056e0a1815a82af050c0ab415d828605720f9c14903e50aa614a82a8854f0a54153434785860d1a1a1c2c306850d161618344877f104c1df431f882e0c7a1ddc4130775183e33e860e8cf719f433d466d8cfa19b2333c67d0ccd) (ReplayFast.packedGroup 6 0xfa41de827d0d5e1acc330866d0c1e39fc01982529aaf106420e841b07563842692c38114d92b3621b8ec29597107420d841f05f20bdc00b844706bd2b0620d841f00c212dc17f4abb8a3607ea55bcdfb0b552aae2378166954b09541454a9f883a106c5344a9d85d20e1254cc25505112a1e28d8ed094f737ec2d64a7988ce361c22384cc94eb106420e898187660eac4c04a6f8a36362a536c51906ad29a61658d6e82b708440ad4a5f8836107c52cc4ab05ed294e20c841b080d210642483dd1081292e2cc80eb04d9291e2f5858b1bfd290e7068e229477143c2c681f28feb17dc2c047f18fea1fc2252c45514bd05c635384a4806b00d40b84a338aaa392a516c20904222baa509c5710769280e25684cc93b712ac17d49498a7224fe26084928cb712dc17e46459c1e056231ec40701c6103a31dcd3503f1068e25081a28c3f087c0c2442f843e07e2216c05f00c209b2215c02315b505be00b807682ab00a42328e00828b00a474940bf93b602940a280bf105605bc102815482df11940148361145a29e20aac46500520d8470040bf828a276c0528a37105629ec078816f150e029c1028025152a02fc0ae842d085e117c5508ee114ce091c75881f302d6196c322819e817f2a5453d80a7040a00941b082a1053a18bc31b86350c621a8430f86db0c1202fc07a8a9d1d7a0554552823f08c6143476e41558312029c1b080f106fe2a642888347075605546928a9e82df03c45098025040a029c078893f02dd06d6231850d02b607c432b862e82df06d4317815b085e10ac0f8863d02dd06d631d8657036924fe52a8ee4828b20ac0a24349860628ea0a2c9db014a051453c8a950052119410283490c6e1a141b982ce893b119c2a6434981e2056c0c58a6e828b276c052811f024e0514519810703fe0a7c14e816d9192232c13a880c828b276c52180a514f607fc078829f0546051453382471dc624fa0a2c0a7004a07fc5018ee106922a5c550849d0872111c160845f02ba18bc31c865701e20514151854d154a14342d1862b03e205b44a44a4589561332521c37308ca00a4516c20b1c01286613b88ca93b702945238a2d1056292c10080f1053e0a8c52a8a43048e291449f40498bde0ab2019c145009200cc00341b582de10cc0f840a5814a276c14f82a1053a07d40fb80170a360a2c14f8447054606d45218a5301e2292c1078a19148b06e45224a19853e0a8c14e893f128209dc4a449db853e0a840fb843b02ce276a052c1eb014a11942318a18949f003400b8072947f004403946b5802e01c21dbc3d5081502961db80a5149e00a452c8aab15762b2c10886b502b50ede52c81eb01e22a640128ee9076e1ad40ad8a13831629ca35ac50b06da02a431786350d421b6c1a383ab0a7512961d58346876f07ac50c4349853e0a8c50940a59dce00a4078818d014a1ad431b86851db60a7c150834914b628fa1a4c02901e2063435a86370d0a0d241db829f05420a8c02a81b5088e07da1dbca5914d20dac1674349805203c40c686b514b20a7c150834914b62b021a4c0f108fa0a7c15080a906d607dc284851b06910296773802901e211f452c829f05420a8c10881f503ee029400b8509088e146c0da8a3f14da2b041b583490cfa29d21a4c2bd01e2051431786a10c5a0d2425084a5076e2b346ab8ab69dcf07ac7738ee984222862773ca5915320b0c51b80f108fa06340f58145053e0a8415181f503ee286405280170a12111c012836d036a1ad4533862f0d4218b41a484a1094a0edc5508d57152d3b965338ee3837229ca770c29f054612b45094edf88f6125a76ec56d0a753b6e1bd82ce9be700a46f981589d8f00a47634ed98f863b5e45881d711953b4e0048d269d8711042664a51853e0a841518a4d835e3b0c0d6415582aa116422b8a4c82ab2a7c2328a5081e3055476980f09dab21540eb885c8a8b119c2a24ed39d960baa768c5810a8d3b3e2628ecd888e151a527c18905420a74527819113d93b1e6f9815a94ff0a7c15082a3144307dc0fa84430026061a50cc29f05422a9452d8a7a942701540da4a03853e0a8c4f4c4b700c206d24f0c3ab093105560788ecb053e0a841518155086e114421c843b08e211b42348181030e06240088013036a07f45138a21140628644f089e913e6128415f847b0ae2050c2868a0d9c6e1262504ce0f092d27de250862c8da7003416a415582aa3af44fb415581e205542ee8ecb025a0e7c1b0829f0b9e047c150818914fe286423d86d3144e0e041c18ecd141a10a41c780a9141215b42a0858103ee064c4f989e10a2211641a384990c121a8a504c0a9071e284c23d8aab13e614441a386a30d160b6c18c8ec714120ee44e28e118766270a555c29f0542296a369c47b08aa15c424c86cf0da61a8436d847513e62964506838f0152142c1a3447588aa082423a4aa98c161a32547c4591c221ad253fc0f11d96280a3fac3ab07661fba3f8c7f107521fd2527c23b151d11d62868a5e82ab3b2c14f82a10546366416a80090016003400f817f030e0624220844308ea06d476782fb05fa0c641db85dd025a0e7c6ca829f054207f45278d95053e0a840fe89f313c208140aa862f141a181c1c782da949f2aac5278a7f15521164053851106ce05641a486a70c6d3b3e50482c1053e0a840fe812d0bba))) (q (ReplayFast.packedGroup 6 0x313c7848f1f03be30ca784ccd71e1221a418181d119be23042768d5f06222f12784c1df1cf138362e58db11c1a3c1e40f80b711ad38362e582b9027a1304628c86d03c21f62627c905189713044844c13918a09dc4594bef810e071a5f5c53111952efe458828111892e461238b7c8ed70a0446b4247848e2efc27b85cb08722fbc236846f1822304c5f581951d32235c3b581c10362018402a8b909867235c60cc28112752fae23785cb182221a40c78beb1e163a643b588d697eb075c4604bef89ee172c2ec857b127624e478c84f71783235c2988cbc977f091c5a64b93838213ba5c2cbef085b10b4140827311f110b6476827b1211091e5c9842d048d12fe5e08303177d10b627b8439097e10b42368f1917092e46188830317111dae2e985cb04da39a408c881f057209fc482442d8ed610e4239893b18a2168c2168c3306162e4478881968ed710e42e5876b08da3a645c2cc1906220c0c5c28f0518351dae2e585d91d32313a25fc4f70ed61dbc0c4843908a211c423781931e32235c49d84bf18962fd4216845109ee1dbc3b5893b097e312c78d8bf49897336c625852d0a6211f47064bf586062d525e3cbc719b1091e5c98f23048e20440cb4a2f80aa01ca408c43b087210dc2e98f09043e07e400980e5030e070413642479e46065c610843b0872172c7838bf51c4630341238bef145e0a0414288ed1b622042795c80b03b2204a788c5d3005a3c445f84f23887211c4237815f16ba3c8c21681c316ce2dc41828ae09e5314dc299893c9e4f0ccc2774f25823204940514f0d99fe34141828be6838710ec21c85d30bbe2fc402a81b100ee01cc0e180e101423c32791c5cb17de083c5c04f1b887210dc1928bdf1a6713bc69982fa9e1b09ac7358f038442313605581f897e309b473480e700ed2fbe46d88c904ee09f44658db110192f1e5e3830519c12e4e5c98c4d09ee21a40c78aef1e0611b421c85cb11ae2fc447a8f1b17dd2fc613c82731e1a207a5f7cbef060610b45f84f039276168c57e4c518b961764627cc230af215c449c4c4d97262bea216c5d3064a10b417d4b95826e041a5c9c5cb08de11c462884f717263c7c49d8e99031e168c78d8c4f062236245ca4b9398a213dc238843910d2063c7818c4b06060c446268f0517253c0e2378f1b1e06235c5af8b2d84122cb2782c3251abd31462e5846f16ba3c7c0c78f051d323c6c628820f11ad3c165ae8f1f1e0a3642790c02706f614343784f058b9611bc78f81df0922176478d8f050af2241a78fc5cb10da215c140828510ba36c43fd4f1d8a6e235a78dc43b0872174c7858f0904da087c05781f89e33172c787ce991e1e24ea785c439086e3c2a78bc137014507c605381f09e2b21b43fd828310b93c4e0ee89049e23070471b4f0f91ae0a0414289050a9e207a74cc93b11ea3a6413b8f0d9b622412785c1c1030600440d84f098ba609a413581c100ba06c2783c1c1035d3c1615c8db11d32078409e87a70f8e09f43ec4e99903e3a6449d4f03887610dc10f861f002607f2723c08d1c8d06d610381b49cf70f7473d4dff9e021c624e4c3b113910f7e1ef8dfe9d07008c0ac4db588ae36d270dc3df1d0537be0408e1a81b7036c6f7442b8bfe356a0a3c0290855013e0a3804e8d83050c3604dd180fe1bf46e880969e03074c39b4eff8ea2074439b4efd85163bee14980e104dd37160168dc49df3011c77bc4a10341118623082ce9deb0f0417e4e558ad23952776c4031dd93bce2aa821a9de3015402881ca9ddf108c72c83209ddb0d2c7764d938be213046c98e0480e3005c00680a1020201c2776c0e307a100ee01d81349dd7075c1538d610dfd3ba609b8085026932c6102821119613b9e28f81fa99bb107c044813499a7334c186830319b9334e66a830719a53b9605d884693930ebc1d289c89dc713942274d2383b601f46918d788e0b17d43824ee180fe135c1904e658282399276ec05f07920bf271ec055036537fe06a80f68da7078c3e941f18a1a07c21dec3bd0da6271e4d98a14877b3b441de8419083a0484094841b07ae271c1c7810910960fcc1f389c29097106420e841b10960f6c42649c78da6349450843bd8da63b446928a1114ba28541de838f1416106420e841b0772270c1f889c6958f37fc1674ac383c2026a55cc51b085d2a9e3638e3c94db146c2a348419082210a369ced106b30b5c175435786ae0dcc1ba8aa686af0d9c1ab836114da0dcc54d435786b20d8421d835708da294c55c435986c2107420d8edd15861b4c1ac4ac394220db44d98a2a95732b0c563836d15712b0e1bc836915853b761b08edd14da0dbc1ba8ac69dbb0dbc1b38ab88cb300bc32c453b86da14ea76dc47d08f63b4620e841f140e36a44f34ec391a623541ef880c9d630cec03a4e3b888e10ec2664e3780aa06c252bc191031a295a4e2c38f1389388e10f81f69c2311c40b349498dda25224fbc14708a627da707c1f904dd383671b84949c030dfc53644bd897a124a6ffce3117a5282650481589b33219c1d488628cfb008c33e4d6f88e2366251dc4ad036526ce20c841b0706101a359c57115251abe71d831e8cdb36a417543bd8836107c6b342bd8832106c2054253883210741d989b283e703bc20540338a1a188423082bd04121ac4053853d0a76035451d81f303e2) (q (ReplayFast.packedGroup 6 0x124e24989391ed224e446b8afb15e611b457883b312663d641888ace95e711cc57e82d10a66246a249c869055e10dc11a88e7092623040c0816b15c91dbe2a183af1235124e47388d70ada21a43b7843b08a22bec57c818f15ca3c2c68f81c515ce2bcc347847b15d6124c0f789f70d9d3bae123815f1e6a3dc40cb8f75127205a44828271087210dc268823f02e613bc4608eeb1e8a1f527bac8d70b9617642bc85431ee702ec48d4f7184863cd4482886903ba1f545e085431edf0ce47b6c91b1ed70ebc4994f6986723d0a7b3c85703be232a7b2c7d303c2219a7b1ce551ec33d841d983ab12453d8649a83a9124d3d7e0ed8f189ebb21847adc1e10f99190e32786429eb301d40828e649ea73d4c0ea81e10f813d5e42b868983aa22c231fc4c11045160e31f86890b053d5611281849ea71ec40ed88549e6b057c79a4f5186160c7a7a0c05301f201da79acafb09ee2be2793ccc3120d3ae673f8eb90551330e0ec88c2982b096c02e8df49777096c0d941e99e8624e20afc15f03d211bc60a893911ae3d045bf415f82be07a45a5432b8656330a54cc1d911891ad646e81df10b10cae1888bba82bf0cac0f482471532057c35a468f8bc2177c0fc81f704ae02ac09a415f8d1e057c0c982af1e4e3c6a35ac68f0466057c237847116fe2d9421d8f331ea61ad41048b38808b011417d4f338982236a54cc247065607a4347815f032611bc2388439086e2d9479a8a990ada312c0ec8f531e663d4254cc5cb0bb22a6279acf3516fd3d4e1888ade9ea313bc19a8f4b876622fa798c3b3120534ee02a81c6953315e454c4be5826e3c6a54cc5d9120e07644618f3315311a3e23781611b12003469d82af1e9636247988f1b0d1e14c4628468f88de1a3c1888be49e973cc421d82af1e36393c11a81f9167208245bf4e4f9c9e1f5a69dc161001a00246c485d91e2208ec7928f1b023604dc1448f4b046234ec5f78f479e8e07640ef88549e8f21740ea88b49e63215c0ef81d503c2232c45881110f8507a619581e908de13dc2ec85cb0af624e42b88b4e95c70eac49241e9865613dc237824708a2235c7a881890326057c79882a5047208cc49c8ae3012607a432a86d51e822c2423e849695c713dc46b846f08e23d1c27b8f4115c53d1e47388d708763d0435a8b3d016e07b440f828711e934ce1928d311a653cc619584f7048e11bc7a88905178224e40af8193087210dc2ec8f531e622a647a34f5384e213dc238846f178224e42f782a90cf21a7426887d503ae2304276891100fe0d641904f5189ee11bc2388d89182a24e42b88ae395c60c445b4432b86562df235ac1f703f20a1c35a4f3597823cd27a7c7c303c6232a7a6c7cd03c623f27a5c4370ba63c2c30f826e9e373c6c7a4c12b01453d1e2778f45866a3d0e1d9893286570cac7a14f31887a10e421b85df1e6613bc0448f309e87305449c88d708de2e047a0c53112750cae1958b4c9e7f04f46ad4f3b89da0cf267fc90717d7078c3eb48f98766219a195c247087210dc5f582af19fe23e408880a3065613ba47cc8f904720abc79d4f3d9ca21f5a79dc46f170215c479cc2a504e20aea79bc8b103b61f0a15dc93d05761f5a67fc24711f22fac11c82af054a33fc47c815f03263c9e21c84371e4e10e45f78e3d00aa0a1c03b4d05919e247c298891c99ff09c47968cff1e6e34143ec4f3788de11c467f8f3711b624f4299838b123d3cde15d85310a5e0e2c4674beb848e23e40c9846f087210dc2ec8beb182a3cdc7938a9997de021c051823f023604dc54c82309e6f2e0479acf3703c61f0c79a87d69e6f232c4838f358a623c8a5f5c24711f2057c0c98439086e30545f58f331e4d3cc6145829300d63cc2799c43d0872177c5f780871c7a015403b8f3181fe39ac062823e97d709c47918293020a03fc67f8beb1a0b1f0c29887d697d7078c5f582ba99ff11bc238843919fe34341808f051a093cbe79781db03b21f22797c8b503c61f02796c10500e93c8e4848d0383c61f625c8c8fb12020f941778d0291f311bc21b8d8902c2002447c82af1e46060c6c88b909e4730542378d8911f204447968f2318a13cb60f084910fad3c8e42b886b1e3f14c45c04c1588de2f062e585d90af12e4621c843709de21540ed87b10112028a47cc5cb0bb215e41214247848e2e4447c8bc11829333e0648173045d2f062e585d908de15ec78f893b12722f042d18cce978311bc5e04f1f8b960ad42e98cb9098235dc48481d911b62e14462827f104639a40e08198971b02ec40b48f991f211bc2368b8d185130be0f087a6971b10e46178b8c9e3710e421b85e11e4a028c66e808709dd30be7828303185d2e361888b8c9e1f2084619c3b3103923e66198f1b11f23c7c49d48f998663c6c78788f9047235fc78f8f0891f330cc78d8f0f187a168c47c4bbf977e309c1838c24977f0c0c1868c2c91f311cc48481d9118a078c3ec80870ba6065c0e08bbf01463c9409b826d104609d447c4bbf805a2efa787c5cb1e1e172c6bb8f1f8b4630f278dcc33183d35de4368c5103be35dc4844f119e221f240ef87b09e330ecc3e94f1183c2078c42e4c3396b63c645ad8c3302be13045df82391afe3c2649e8e0d876624da5dfc8db0b962e1448481d903c609fc5df87d91046021c09b81c3014530ce23884391c1a) (ReplayFast.packedGroup 6 0xc5448283391266189c5f2881e8c4f17d41f984230d8619ec6e383df850624ea18ac0ad0576057c18a819103be0f7a21ec54311f90f7e7a3808709a2028c19c81371206204c2f883f308461af43718c4b09f10c5615d80ad062a0ce443343159e3621742f981370ff60fcc21186c30cf61fec42e85f1062a0aa218bcf4710d10c5613f8f6685b3081459d41c381aa189c72f40ad85760ce405689330576070c49d85e91e0e172c09e82b9087a10e421b85e109a2153c035806d01f223d446b82d90b1a13bc66e80c5099e2bcc47340d182a628b41028b3c817b0ecc41040ad815a07540e1815f0316064415d843709a20c5c05e880b118a0c5445f40bd8b9604f415c82711e7e019421c85d309a213b46af80d10c7e236c49b85f107e6108c35c807907be03dc49880cd017a08441ea8625123e0dfc5bf463f887213b46af84370ba618fc207840b1e6a0f547be837f160e2c241088f328c7f10e46af82710c4a18fc4878709125518fe1fa8b7681a32074411863f0be20342312cf3507a50c5e2e5813d057209c42a7806b01f20b6445988c51f2e22fa16cc13d0b963cfc0438f7d1d35070e0af80ad02a63a3c05682bb062e24140e888c11f260aec18b80ad120a0744460808705b204fc0af818b00ca17842e985df1276070c40f82830dfa19d433c86610c4a0ff470480f711ea0334135813503d6088410b88e683870c5c056890503a2230427682bb010e0b6409f843d087217842ef806b00da357c0e1840501f6246c09a84cf0c0b0e9449241c380da172c30281c31d3118165ae8b55060e2d6218bc2d902be02b40c582bb03be3d1c18b8f91102609c47a384ed11f604fc21b8909051e1304384890101d63df458343178b9635dc15d815f015a064416c81df027e062c18b881303be3d1c27688fb0872181413e88ed1e0a13045838b711e160bbc52589008c0b13045ae43178bce3d1c2768087087a10e42f085df09a201ac0368e531abe1ad426084f90dc2198474f88ff099e04d407d80e317210b660af80ad03160aec16c8905126624ec0e885f511820c5c13882a90cf21afc7c88e05103d0c5e2fa893b087a0c5c40f828307ea35ea18bc1d11182021c2fa893b0bbe172c09b806b00da394c47383f108461aec36186610cf63a7c6e389251d32133c73542d98322077c48182d912110c562f88e050d7a1b8c7b942d98be2134426080d187e2033e6de84f8815b0aec0af88690b963d4c79f83391e8e13b442f886710ba17cc39c806502a6050c22885d309a221b405687fb1e2a0fd470286b70d72009434a807902b20f7c74b862f10ca044c06680cf01a23bbc18f860505da0b641ea83d31bce218a056cf4709da217c42e80870be6019421e843b087217842e985df026e01ac0368d5f09820fc421186b90d260c5c18a82cd05de219423980e307aa04d41e980ad06fe133c6ca4f5385763e3c4348f531f113e6601281589ea7172c09e82b904e2153c082885b10da3d4c7cbc4c11f2b16341f88dde9f1f21a415d8f471f1e3e4e1498f91810e10f47c84f8f9f1e21a442e85f31e8e0aec0af843d0b963e4c3fd827f055219cc3778d7709820ff410885b29f27021c7c8c13700d601b4729823a9f1f3d9c4344f73898213e2729c5e10bbe031473581351bea03740bd801c8577057c15d8f0711ae172c7b989331ca60ebc48d85431ded3dce7b989391f1b353c7bdc3b112353dce7548f729ca724cc5e08ef685770aec7298f7a9f030f5c7324f7b985e078405b87c29ca70aec0f081911e2210ec2e5854f0272356c7c08e530fa63dec11a8f8c9f07081459c4f7b8f863dec3e34e53875e1f342a18e529f030aec7888c5103c2172c09c8d5b0a9e10ec7c08f831c9e0ec46a787cc9f071f0c3e382351d521f140fb87cd03da14dc59e4f818fa62f04729c3b31c9d0aee4348f8305763c4442b886918a2172c2a7885b0b1a36c41388e5310ce3e047c6cd4f0a913e062a18f809ca714a472988610a863e2e1d9886a85773c442e582bb1ab604e47c4c8571f0f02dc3fd42bb90d20aec7c14f858e1221927c1cc2f016e215a7bfc0c910c50aee7888f7f10ae0abc13885cb057602ec6a788609f0302ec43042bb854a219c5e083b305753dfe78984ed1e22172c26885d91afe0ae46d8811b0f62217c43488670ff6314403f85f107ea0ea4777886305ae0e7a7bec5d30bbe172c2ec8f550e253dee3e281f703da2ce27a9ce6510cd30be61787fa9e273d4c43487d503a62302788cf1110d23c4c3ea4f79820a0a4a7bbc03d03093dd61ff8e649e8b015c03948ad8e2a08c244dc8ad0756226a4e9c37f073927067a289c1075e274a618c0eb04dd2efe5df8c3118560c0461b4f718082060a572cae5031e2be27aac03d1ea93da601680769a77022c69d4afd945a2bf275cc5ef1d713d161d983b1137530560928c15038d3cd607580e305212fce12b81fa848f0ecc46c415f82be3cd41238bf29def0ecc49c4eeb8b9617642c04bf383363a3c4344af39c9a2492249c2550461091e79a815f048e3bac15782a5092606241198239032e239c49c81691cfe19947b488e7053210ec21b85e10bbe1f5457988c1030e01f401e8039026a03344f1811695e7239c14c88d70ba606dc27681c50382079c488868f0c9a105c03f8641022e033413788f503da03646068ef717e5)))) (q (q (ReplayFast.packedGroup 6 0xcdc27084e30ba6172c268889d11f223744198e150a9e09c440885e9008e1f2c3e087c707e2163421186b70d721a543778e191bde16b417687d10a6e189420187cc808f17a40e988b7116601fc1f8858d0846377c35b86bd0d2a18640234833808a138c44e88f9016e20ca47cc04509c6227419b84e10ba6172c42a885f10ce23e470a854f04e2216c436858d0bd20fc421186b70d721a543778e191bde16b417688650a6e1894201886091f301142718f871139218e436885b10b2219c431858d0bd2393246ec7d303a622fa44ec7c310ae074c458484590d61f5c0e988c290671e9c0e9880a90231f640e988c48f8b34ec6fa46af8d5e215a3b7c7c50ede20ca3e2c0b7017225f23b7c0bb10891d4e3a98b8d10191d4e05b80b9119d1ce61d587b48def392477946af83c21f0a347c2350af519961d988428c2732c43098c3c8ca30ea444e464381a22bf2309c2090422302a2f7c8d50a6224da2c1c7d303b622fa01ac5830069143e05b8ee4894704641e840458996011224dc0c306b911e61d98cfe887b048c11844318bea35ea18bc6ef0ded0b860cb8173047e066a124cf2f0faa08665fa890482bf0c5c7a3890503a22302025cd3b1d3601da022c43f008a0ce402589330b9617640af876f0af1057e21f80450672012c0f440ad854a08fa025c04b0be60a9421f815f02a60114056819b032e0ce42e585d90432092415486790ce61afc37785790a52150c1708919126e35c41fb85b285c30ebc21182bb87e2247a124c5cb04e220445c2421980960a9421f815f02a60114056819b032e0ce47b08219047d06961d783b31239012e21f815f02a60114056819b0672172c2ec804b0472240c1d7843d0af1012e21f815f02a602b4022819702d20ce40498189087210dc2688f610432092449a88e50bda39fc1d882990aaa1994330891906661a7416884ef121e0bac0db841705ae07943648321063624dc6b8864d0b1a1624025849b0c820692124c43f015a057c0a98045032e0ce47b0821902d2024c0c48439086e0ecc1d78907123a04f41688f1b1b5a3c140c38e77036e126c5b881e50c86013a10cc439086e05cc72a82df09dd067e0578134833b34645de8bb506062eda0a3cb7d16de0c2c56f4095920601360ec88be808f3d4404b404582be02b412480450faa054c0cd804709da23040eb8905047224e41978f42808f11440af80ad0312092402287d502a6065c0b48439086e13bc48881c102e6239c02381b7009a3a0c31786310c82182477c8b131dbe2c3c1748311161901360af80ad049201142288153032e05a421c843709de06dc0b9809503121f5448881c111ce011c0268ad2812b062415285ee808f01fc0db84d1028e056431786330c621904328860903ce02545be849b092e011c21881a0812b0a6420b8b9917c6013c0cf4069819208ba022c069008a13b40a9843b086e066c0cb82331e6e061c00982e103f20bac23680d0808b10e421b84ef036e01a40c4815308a2066c0cb82330472070404a84f7043218bc32082bb172e12840224095887210dc27781b7038a05a4152843b08a213440a381590c5e18cc320865103ca0cf46bf81411e721a3c5708095143e288c24d8b3b033a013c12586af022e237c3328e7e857706dc0e08ef9162501a623c806884333a0c56f40459df2013c0d0804517a901a6034846d16fa2e045e0857119fd051e0118ae080d33cbc2768189036e054c0cb81c102e60aec0b48143087211440a3847302b218bc31b86410c261a1410c806918b62e64182830f059e317c63282f707820d8c63140698f92013c5708b6716e2011c0ce833d061e0bdc034824516f2100413a828f16b9086679784ed09a2126c0f187530dae01fc3208299082e3cbc0db8451009e0c7c34c86950d36198436e873919fe17b42aa84f90b8a086424684a30a1e18b239cc5430dc33d3c05d8f4c8daf23ec0f187ca8bdf079c32786311f310926056815f0bde092235acf3d0d273d7c7a545ef82a610dc0cd819704661a4c2f781868d2717842ef85cb0012004401c803d00de36c409c8d3e8bdf172c2768075067a3d646d8449b962a0704583447989823c8a124c0ad00ca06240af81530872172c0cd81970d2624143ea81d7118213b40e08173122209240268075067a357c23c846d161a0c0c5884479827611cc168891b0852100449d892d1e3a0bbc630404d89422304276891100fe241414a818908a2134402686410c5e1b5c0ab84c305023742026c417009e068402686ae84931f5448281d7118213b448884390b96092403a833d1abe317c1778dbf080224b2124c7d5120a075c46084ed0872357c35a419f863e125c24d86990d3e1a6c21884790bde198433d85c5033e086412482a88d27054c0cb84391e5e13b40e086e109ee1a4c6af8c5d0606316423682d1178231a47a68cff0a5e3c8a349c6e109ee062479784ed02a6065c0b9819b0872357c79781b708a22dbc02786410c5e0564014823f0d262d92370cf2f09da054c0cb81c10ba6172c3708075067a36fc79680fb18ae09b45c246e183123cbc2768153032e05cc0cd84391abe3cbc0db86b588a22dc402786410c5e0564014823f16ce1a4e2368bc0806b120401a43158d3a0c8215dc8dd03c61f12056c2bb015a0c5409e8f1a8c7f23e44354627815e2fca18ac0ad0576) (q (ReplayFast.packedGroup 6 0xb2c2f68e6507ae09c4263824d09da01142e980cd1a9e0ffc14883530d361b4c5e68b13069a0b5c77086990d2e198437c86ef1de607ac29386e50a5216cc27b8e868dcb02dc41146d3829e05340a88c1504dd03361d885ed1cca0f5c6bf82710a920334369891f1a0a13042d98317862e3a1a369c57109ee2e0234dc80d11b6171638488d286a7237c40788eb0e12238a18dc173019234d4292823083cf3b8418d82ef0fa103361d888e0808f033427384eb008a174c2e585d906a6240c58486d3010e011c46a85790a52150428c8919126e0e947368281124619cc1ce86ef0246046c6c780a312563c141ea40479ec20d4c49a85d9008a13ac27384c71612033448186d303ce23942aa80870be60a54276890f082e174c26883b112322c4c1a682d7073a048c08d80a31e0a0f5449582ef06361a6434f869b0cc219ec2e2821b0552163c0f58271008d079e0b981e68c1f1c6c0f184798ea21d54227435386a6033427384eb008a17643af83af076e1d6c22785cb0bb215e42a088fd119e24c448f43b789ce13ac02285cb0bb23d342bc85410e362f340f1875085970b2c163839886a73d8406684c709ce13ac02285d906a611e4043875b034a1d7c227834d073a066c08d83b686a703341a9823e876f059c05143539ec2131c0b984e709d601142ec81e7819208c469a81510596149422740cd8b96131c2ec81e7019a3d82126c2331c6a05cc37240cd898e195406685d90b96138c27380450ba62cec49a81a516260d341ce812302360ae479c811105d23c141ea8385020a102a066c56d008a131c59d85d90de6172c27384ed0ba62e341d9890f11ca03343e9813d0572044478283b112322c4c1a682e9073a0e140918105076d03362aa8299082e17b42e985cb09a201fc77086990d2e1a7c34d86610df21bbc30785c51de6033412681eb11e6153c135881d04e224dc2f780d50ae624ac27b835307a20f5c2d94b8d808a2cec2ec82d7171a2c4c5c8c3b112312e3616b80451676176458981a49677139c2758b0907661de63ba8779089d2c263b28769089d1bce1198cce8afb03ec03b44c789c6131c788833909c6131c788875b008a172c2ec86f30afa1dc44998bcd076627265c289388afb1bcc27184c71e221d6c02285cb0bb227242be81df0eaa240c5e683b3170a241a2bec5cb0bb2219c59d8f8b0a8208ec2be49c9898e1bcc2718f110eb601144e481df0eaa240c5e68b0916f30ea447f49c98de6011459d8b091b311bce27186f31ed922762718f6c8de71bcc26381df113a240a490c2e7007e08c2486c90d103224a438489208d5f272457e44c78d5e0ce4263475989c63bda263c4c70d5e1d6c2e580450bb21d643af8b8517991d7e16582c70ed20e641d4875e8eb7053c0a68bee8eb3172c09e82b91e7e011404382411ec217842ef80c91caa34d409a82c7069a30540a68bcc898f131c19c86ae898f1abc37984e31eda131c3ac80bb11a91d661d784c78b963cfc583823512320ea448a80450eb613ac2738759089e138c2e585d90af21464263891f0732347c2608d90960f2bf41d883af12692bf60d289188de7219c1d788608d5f138c27685cb160e35fc13886af1a9e39941eb83ff15fa2de43ea89111276207c496807f0b16019c17786f31b76025a5bcc1e118a230bc3e58b118e121f4257ec86910be21b47c287fa8d5f138c57e84e30d5e02ec46b46af81761aba583cb790b9617645888b07170b15042bc4b1587522492583c4e3162a2c1a5bcc4e309ce13ac0228b3b0e3607843b6877117991c6e38d8719089d2cee39b873b17992c5627183b316092c4e1a683989623138c58383af15f92c3e05d8856961b113c584c34d1a692c1e7b28932960b393c49c4afd9eba246a579c7d703ae230a027c04f0fa52b4e048813491bb237443348638ba613444318eed10c92a9e3e681d310c1126e1cf849b073128ce02c81b0945b036c7138dee943f02dc05e48038176200a4bec53711b11936298852f10e9062e0c8818b1609011e13588f2808b011c19d8044808f011c19b8044808f19343e1864d008e1f243e987d9126317d41f88d591cd919363268047008a138c76b464d808e011427084e30ba6013c32685e9016e0fc421186b70d861a5433d8e6d116a23ec4098def1c32240417680e307a6100c44ec3af11f9193646281d71211013e48181d7117d011e02280470caa013c3eb83371e31085e32f821688a3005c0098090809f013c14d8045008e172c26884511c2a153c09c82711ab63a44119889d0c9a24c419b89349263172c2a784e109a20cdc47cc9370bca243c47988e5082e163445bc1ed1465227614d8411113a232446d88d9118e16342f483f10aaa2a9a44ec3b311ee24f4474858d03da17a41f884230d761adc33082178cd2085c0dc824e88a3011c02284510caa20841d98337103919562e585d903cd11460228451016e193619b88d488a3172c2ec80b7076623640f3c2390b01013e15280470312011427881e70c9a195432086d509c6062421c84510a0623142718337117e22c427088b700fe13c42e985cb09a20fc42f484231dde1adc76f8695063e0bb4177804f117a02dc4058e150a9e18940d78105172e0c2c6334047808a138c0238833906622743e481d10f8122763d888339daa07740e988b4902303241184047808a) (ReplayFast.packedGroup 6 0x1f6a38dc94703c6076c4a046f98fca07643f043df8fbe07643fb43218bb20f7c19046f78dee257c1d4895a8def0ecc1d58956833f17842ef80ab033d1b8661a820519550cae1958ccc8daf17cc15446d389060b9a366c4c11cf51ab62608dde8cab0824606457d8a3607e20bcc3890811010e08d8f48802b0054008800902f2031402142cb85963a2a274c27304fe0a0441c43298652120c17544e5895e0bea23cc05300a204d2048c00900160242225c0af04ae07d21c2c0530af90c6e25881b0842f028c043815e834b0e141c585190a8d0336092826e812b02e443a4047985e207a022c0950676011c10b80cd0caa172c2ec8b850089011e04a833b034a011c10b8095019a195418ac337009d069604a833b008e085c0668655075e112a022c09509be137402286d708f1033604a833b012a011c066833711b9033604a81a5008e085c1d783150199086634e8678812b0c6c10b80950ee21db402285cb0bb2086427484e5170a113a10cc0950636086419c893312220ea44928047012a230404082170b96086419c893309a217642bc869b12760b5c2f483f11ddd086610b8095008e3c4c3ea8eeb0472086218dc6ad012a246c04a831a8d5b025448d8217008e3c4c3ea821903ce3daa2c7c27f0551085e2c78217012a0cdc49c458f842e172c3698d4f0d9913be221844709dd036e20b80db0b1e1ab236bc4df09ba011c022871b0dae075c3a346d789be137402380450e3636840eb8748889723f445c81d70f99069602284dd09be1c6c023844b03491b4e04a8f07066e085a366c217066e1b320d2c4df09ba011c022871b034a3682366c0951ef51ad61848e18842f1ad410b8095067624e235ac2170766025419d8932842f011c10b84c7898e17be5798906898f0ecc0274217808e172c58384c7108a085c6ad81390bdd085e49a80471186174c2e584d1046623a446c85ef1b62153c49e827111ee17a410b45ef91b2287c49a44c7960e011c1d988dd0bde172c6ad811b012a24cc02287650ed236842ec83ab098e248a2f7c047117e0a6c04a893309c2172c268823311aa17bc2a788f8898f0d341ce444b8e92074c39d41a59e021d1a066caa7117102560668339008e13c4225815f034a033402285d9012a131c09b83a9075e1b5c3078eeb178208dc34d848305ca061c0cb816701463c9409589d302111a6e1cc838105d5131e023844b012a06947958bc10a52181435a83f5050a364a225c0cd0672011c0d285cb019a3cfc11a8e9d027a0ae41388f570d36131c2a786cd075e112c26083f11cf6377c431858d03aa22ca263c047034a033474e86e1008e06940668e9d016e3d5a0d2c4c7019a011c0d2844309e2111c27785d9066a24d41d786d312391bce16f8398898f033402381a5088613c422384ef066a011c0d2844309e2111c27785d9098e1b4e1ef8f60898f0ecc5c841a5819a011c0d28f2707660ce404a41a5834a0ce406641a58b96033409e82b904e2069402380450ba6134458386d30a9e151c0fb84c7118624d4474893d11ee23642f882178b1a07b47268217124e1adc7768ea1125d131e2e5854f008e13442f683b3098d1b4e3698e608dcb02dc46c46d3876617be40e80b711a9131e45f88f311ca235449b85ef053607b42c6855515021bda0d2c5cb034a131c6a786d2898f01142788583008e131c3028f2b1e4e0a4c2a386b50a620a142608ce88da7011c2638f2707660252293c4b11c6d131e02385cb019a149c26383b30da51b863fd81d510151b3643681d51189069602381a51e4e0ec430746ad8d5a1b3236bc8bb03b223fa0d2c0cd008e172c29381a50da70ce434d46b59532242234dc86703aa22fa34bc1d91015183e45c81d911f9181646581d91161160e25384c88a4f08cc79f44c791860754435444b9172075443040cd89e2011c7978f130caa033422543df85be2c4a066c0cd008e172c79b8d4f016e0f7a225c0470d690c862748ee2819b011c2788f131e5e033419081e7075e160a1efc80b03b61e9a190c047019a0ec479e40cd9172076c3e64047808a138c023876d0ee22f340668321062a138c3ac83b7867224ca190c047019a138c7b7431b86723daa066c047008a131c06684e30eda1dc45e685cb0bb2272427183b712661f54276891100fe1db43b88bcd15c613b42718911082e172c26885d906360d341ce88e70732046c14c855505ae10a41ff893b125a0c842f2858b1bf10ede271876d0ee22f343ac83158a822f02066c4e3008e1f5448d80cd008e138c302804709c6131c1db81e7120a1764022876d0ee22f3446b84ed122201fc2e584d10af2146449d83991cda0b5c18a8678876f138c02383b112710d4e1ef881e819b2274023c04706720334023835306c2131c0f384e709d60114307844b076d0d4e0238339098e011c06681e70dc10936142881283cf050474840cd808e0ce40668cff008a13ac273860f09da1b5c02383b107563d342e58d4f19fe17b426885d91e9e09343e487cf0f4e2c4c1a6827f05ae0e74154811b0cf210a434e83ff03cd09360f180b71025033627180471afe05042e58f3904e2399427683b10756093406687cb0f9a353c1ff87d916221e9a126c9151a9e0ffc48640cd89c6011c6bf81410b963ce41d884ed019a23344858d4f016e2052066c0470b96138c6bf84cb0bb2))) (q (q (ReplayFast.packedGroup 6 0x366c6984993850a264a4d1c34f0711194632889a294e70ae42e3826c94cf121c2ae82e694ab103c2058a3787820e2202cc4ad00b125261008c0a858f0b1c1718b0c8113022404182fa927f0ecc3dc41af9de201da0b8c36702e1016651d81af00b20732459c4651d8d20462fc86c58aba1602346c0870399181e2ae839c8a7f32c45f94539808a141a284c569102112f62cb826e85b70c4416d8b2e88b72a0417543c786fe28da18cc0611b3e0be216ec05b064e0be2002c3c7170900061c7847b057e15c41b2850b08b6001400082dd0d1a181c34586db0d9e1b1425e853885b70b6c1748b3085b70b6c1b0831906fa142459c8b350152116e285847b08b60e3c2b883470d461a8430489488a130b6c18c838316790c661898b3685b735bc185831311662cdc59982e916722cc423d853f08da191c005800d146e2cd4054838f0a9a1424223834705f61a8c18c868b05b514fe575845f0c862cf46a085710c6a18c436d8609127e14fa459cb37166622cc323800d06ce2cd451bc51914130f041ae48b386ea2cf241bc205041632a2414c173039909f6673837b19a903de069827d01ed070e1f481c28fc310e4634478f905213a413c883688fb11f450646a5883a387233acacd1b6507f628f81fc8ccf13044754663899a11ac0cd465d87163bd41c44231819215a469e823102e6090a323c3830c5711b416a451385220ae2279c137021503562f580d507d238aa262c07f1d6d11de18186a4868b17fc15a4251886e110c2a6400784f6001a127c1e102d601f426c86ff1be2026a109c2350abe16020abc45902ad073e73b89388343112421f84c4822b053c0e740d99b42141a06bc1151542035c52a8a37053e2f7c1858a9681af29cc06b80d901eb0a8c14f88b3053a03d445a411594e60a7c151829d01b2290406b8c13116903d613988b081b320ac54a40d781e206e4533403781e603d45cf400783da15542c685e50a6219d465d865d0dea1c0437e82130ae616b42d5802502860dbc22983d7199e19ac6a98251049e044c08a80d701b2128477987e10cc6199c2798477141206341d983ab0342001c346868b0c1600dc36241a18ece39943c74007800e1aa43158037868a144a003c647000e068401b84db05b51e3e19b878e941300945044ccf83da19847794ccd8bfe141a65dc65f1de532de071813b0802042a65ac55d073132c62a18541089d32ae2ae85fb0b0131a6223854c957b03ac2cc826a95472af41b58aa298cf157469b42c98592119c63342f586962b94739839b0ba2159409184cf089e0bd41ea42a99bfa0aa2630c0eb1bd516462c88595089d284e5318c611425319e255844e98cb105c20984150822270c16f89ac98c717dc5f94a13882a10445094c5f8cce0872554caa918bd3186355868c94c7105c20a8a6298bf104c20a80a906893176150855f0bc5196e2a885d9043a05a40e6406180c2196a2bdc55d0af5316e007801900e53166688818698af1f0c033880c97632e2c1038bb098a335d40ae4c4b8aca0e7a61ec25d1c7130ee28f81f692fb118c760452f8a5e25f261acd3112e20bea4edc5210a3a178a1d0c5610bc614841d0497393b634c44b8c08b0395145628b85150bc525be237854c8683107420d841f12e225cc1a0896e985f136c0b586fe981b156c2ac844e97eb135c27e48ad8ad222b25f9c55d0af12f96752809a91bb078c46e4be387020b525eac55d073d1c6e24385e28df31c6c37c4bcb8bf210a20e7c14d039d2e667a788d6972f1f3447e81e312352e4e47e88cf04e623c24afc95f190e0dec64c4b918f86235c0f088569433232450c88da971b0a042f58a7b1cd92e1625982f68ceb19d4330821a96eb2c941838b209677174c2e38506915b032472a8d35150222b2589c5c70ba215e21dfc2ef09ae179c26083e50b1613e4373866f0d3a0efc588c113063d2bfe31e8b95081d26962f885e9134905561bd815495e7076c6a349478962251a22ec46508b92b962b08b12954f136c6f64a9988be3a0a034c56900d12a062458f70943f12bc7824171815205c2194c2c50651272627682c91392139248ac9190752245247cc37311f1274e25782f6939300645e649a391520eac44c499d82460f424afc37906ee322a4adc0870145255e2428180836b06d44d148eb8be236f427e418b831623aa4a7c37d1add19461d986509183230446e40cf8be2033a4a3c4851725250642e870510cd249e6e988c19b82230213ac81704ea23c20c5c18b15c9117622e84571875243622c845f08ca33ea385c70b06f60dac5ba453d8a1a14f247cc375191523ae59388eb15d105be006816e91d7063457f431b83820c6a471c02706f61bc23acc5250eb1237e72c8e1891bb17cc15641b587562672053c0a7036923062f984fc858b0b1c16282ea916f37dc205489d87ba1cea431c3f108450c96257832505ed1f8614b88b68e931f840f187488e072f2c675870306260c3c6764845880236fa41ec06707e6370a001c00305b920e608d842884f309e413d883c904b10046ed47f7996a32ec1818cb68fd301fc03e89508fcb066c11281968fc31d240eb896287bf0f7c3f447db8dde16a23d4ce5908451dc60ec87a88ed30b7c72a475f898233423acc0b306b91d560ed88248e9326940ed894e8e7717a4777472b8e56076438f46f98df2) (ReplayFast.packedGroup 6 0xa1c3a787570b1a17a42088115053605440a5814d09b6068432586cb087a1d74284874d0e8e1cc46a98736887b113421f8449088a154c2ab877904561d320d0c5e90d7e218a06ac43d122a008c138811501aa1c84394871f082e136c2fa8dcd1b9619e433883d70d3a386455382ed0e5a0fb41ee87230e4e038c2da83cf0e3a0d2c0d08eba81ab03543c8879f0eae045401182710bea378c6e686790d3a1ad46e540d581aa192439f8781029a054428487888e7f008c13889228c93008c13881150f1617ac15586790c36348206ac02304e20454599878b0f2a17ac15586710c921cc406a873e9667008c138875112470fc46e5443d822a10f438c81d70ea110f63b680230296053409c82870bfe10f46ad8d5304661d1a48ac3370ed91cd638c87570ea21dec08a81d7004609c42f58de3055619e4339869d0dde37bc70c876106160c242da87350e9d00fe48a83af074a248a01dc03f007516ae2f385310b5637ec6e94b1187e235e2581c0df021116e604c85b91c42185257acc230412301a53dc3991caa15840fc4a7187ca135c588471b87fe10a408d8df68ccf0fc4333448389061c6a162c2c51665291e1628cd081b30b1406c49c9858a391229fc2c50a7d26961628cb08b230b142c842f5858a0bd24bec2c51c51037e16280de92e30b146064321858a0c8200ac2c5002920de1628bcc906b0b146d0470d858a1c323d1c2c51ac5031616280c4899f0b14267401d858a0072227c2c5089d1c1e1f284d70982179c2c58b110e0e16a23cec4011cc90c66698831913a625c23cdc98111b11e4e012850d12f91e362ae87f48eff049c41a47358bd630a2274c2a509d11cce1388c0e8e63074c617472b8bf6337a37fc4e3105118662fa89a4887b37fc08a43e980aa30f213cc2c5036e04546d34033882600ca139c27304f10ade08a82b703ae076c3c642b78e560452133c6150c32192433b86ff0b72075c15641bd9b9a35840de424b86761db2011c02301ab052c0a6819680470adc3a881150e6e074401182b70ef61d3c12585eb14e20aac06a867884971e4c3a841bb860e2d8a08bcaf5160606345b740d5822a0a6c0a8814d029e31146298c6d0376092c08b402380461d1421e878702a2053c13380e10e6a04540b582b70f2207440a68c4504fe1dfa011c151029e099c07082b70046035439982810e61035615b802305061d42011c11501aa008c0b5873681ab10f43a64023829a052c5f681511892053c620826701c209a42c285b5048a0adc08a8eff0ea21d8439783e901aa29ec5238023040e118c62881a28efb1cbc05b874a845705440a6822a887b05440a6814f04d2099c2e8843c8e8f1d343a3877a8eeb0ecc3ce47478e961dd4003874e856f1d1c15b8747089a05440a5843f193e34ec2a342b7856e1df415a85fb048d1d1e1c88747047210fc22685470e9605440a58c0f106e14c43ba474787221c943d18d7f07661e7a392c2391a750e461c88736845708d411541158e8e05340a78bef02290e460a5814d031506861c88724822b1d1c08a81a1067a05340a787168f131e2c1d487888f3301fc5f2479384ee1d3a00dc44d087e34fa007c271089a006c21f800f05aa0d742a6870b0f321e4c3cd84d71af9209641284010b8e36fa08ac08f09da04520d0c7470eb605346cd814f0e2e3ad40e3844d087e27240d0807b09a21db43978719008a35243bd41a18b9610fc0078d4f05aa174c41281a118b61d5c3b0804505de2e926b8c3d7195132966738c1d040e329266cc14b029a354a5f0c26702322f84134483782a2052c41b8c228b6b03ac66c45b38276101408445b18b6616d42d84a95952a2fba677c26b04ce12d471b4ce58a06141428a4a7b8bd629ec1554ce19942320a4bec20712f90f8e1f183fb07de274201bc0371b4933660a8814f0b3209ba424c40f079d20be417828104fe2122417c97f050620ba5d2cba5190a0c446484c8f8bee15e25eccd1d177111de64b8477191d2f467868bd919de0c2c5e840db852e17b406d4cd399a6338466c830119c9036e26b80da9ab3021c4144b118d3a19bc1778b111bb11f6e3ed86b899e30dcc1b38cf09aa708e40ca4d47860a338a2d6c58b0bd616b26a0c55f181520d609485e28457157c115415d81c2099a0a1c14308be127c74a815c89d320d42744d3f8a8e3aa42a64d3b8bf60ad269bc3db145933a61438ce89a57084441b44ff8bda01fc26b81e1092213fa68cc2270309344609c8e9099ff0eac46c45138c0205042894be18b8e0ae25d8cbb117c133ee2ff8db299db048c08d810a99d7023c6954ce99a2636c266fc235056908b611a855f045a046c6ae40d9886e110c06c483585061e3a274c78f09d220d2610cc21042233a2607cc0f041a20da607c201041e303a66ac30519bd22de45b840e99a3119c5994ccf93b60d7265dcf3504be3602654c5fd1b7d31a6479800711c930a613b85ae982737a42054ab386220c145594c0b8bf216025f5c3c30b35225e1f883eb112d2e7e25384a90bc52b4e23c8ad288cb11946f94b33979a113c25681ca875b0eb45994b3591520ec44484b3387662252598c4391d992cbe61e82b10bc506ae0d584e71b9d2c3628480b31a692bae0618606921b14641ae445d921a117461584531851084e2fd82129543241c5f58938952f0dcc1ba8cda952b)) (q (ReplayFast.packedGroup 6 0x7c220fc37b0d623614230436b853a089c112836b00ba04a21e8c55f0d1d0556108815480770bec17c84b307a100a6014803a883b00a4241441b8052339220cc02918750ef60148ad2874300a45cf436d8052333a1b5c029165d07f601481fc86c700a41d0435780523b9a1a0c02908f10bc601489da858700a428a425380523162117c02918b907ce0148ee8834300a428f418d805239aa058c029016105e60148e1682cb00a438941498052365a09ac0291aa104ce01485e2825300a409a412196da2d841878adc81e70a0c218400188aa0002019c6310c123b7a014c02901e6294c50a402982ca04cc4f283610a52048450080291d261a0c36d867f0cae1a1c4ec8389067e0b0c28681290066355a090c13313ca0d8409080f3142a0df450880250a1602a40bc8347071e3b4450e8edb0ae205245474179824203cc50a841908361aa431081f31a7105961b080f3142a28ac1c18a01026627945158121116604cc50e8149077904ce4fc8121083210740b28189143a3b6c0bc802708ae04cc1b08981158d04ce0798a15031a38040b2819313ce05e44f881330bbe0734090841b14220dac1a08979128606e44f58ac105de282a0c6c179143a0684515837b031a28ac09082c30a1a094c47141a182f22874166812114560e2419f85711e420b0a0c6c50b08ae009c09082cf11c619fc35083ab034105e632c8a0082cb28746c18a0108ae11d41ab82cf1c62360c20e841f02ca19b44f34165824229d450e8edb05e22f4a094c12114021bc45154121824208bc09481650b9a176c2bc89e70326090410f818c825327c41b6836306da04a40b2851101e6285420c841d083627d4534817886db1964117412982d204cc2ef81cd045e196409480f3142a04144ef836d13d62b04505830514010db60b28511037222e41c4833f05850d8e0b28511083a106c1b18a8314d236721b1c51106da0dec22642c3883a106c4fa8a69142108be4f28165042228aa0b2c16513ca063450e8edb077a146c3168a6f12de11d42b68361140227c422b818f158d063628889f482cb05940798a150a220e0c236854d0a3627d20b2ca01059a0ef450e818d06ae1192094c12913fa082c4f2412f86c61192094c51113ea1754094822f04da04bc51581210a3611bc0b2422f825e08bc51589df1582282c0798a15060a26cc5004165957607dc0068165046e362a117c02b0242177c0998d271b1210e40c981cd1c6d04be10789fc824304bc5498121041e2a12090c41b0a2229dc20f8a1d045e18745248167146a048453282c3152229645458659060a2a22161c12f1526115476d841b083a144453b8a69151a142c16189f70d9e0c445448d8303121acc24c41218b9a048412a8d5b05151876097821115250af600b81b2845f10e40798a15045e11ac23882bd020a106c20f82f7033908be0978a9304222922097c51114ee04bc2ed841b083e146c1de8169045e07e400b861d087211b423382ff15122a441818a8a8c3b17342ed8a868a2308144f2861d08de058c0798a151c02287476d81890c5a11d45008a1106ae115c28882cf0cfe1a04350860913c20682316c0f3138d18761048a2a857b03cc15e8a148a7b00240c14475804e28021dcc8d311aa0f7446d42f388c6081c29e42f1831e27c20a4c16914ae2792079c0f314160c04500814905d2281a0a4c61d01e6282c18485df0266107420d89df13e205241de8d2502d228440e683b9071e399c4aa81b913d505261608a1d1db617342ed841b083e28ac2bc84550ae219245088a9f13ea052428684750dda18b417882f3135d192620e841b0772271230ec0f314160c1c51240f38836107c52f80f305ed17c623484cc8b6b22ac29888a88b1b0cec2abc009147d151e73a881c889b2a6c54f8a7c81e7110420d841f1596359c17c80111ae60f5c09081290212113455f8a3d155e0e3c079884a889b0c4c4ef444987e21c1221ec2110ca90eb61088b8e87230fc421842b7966a0eb41d788948457075c0ee8870834302a41b58346832b29ec061839a82a3352c63040d587e20f944c2400f801e1d2a00cc3131911003e00783310031006e2f384c11cb9006638c80190036035200cc1510032045415b81db03a61e143a187a1046636343ba4151822a06540d082150032006c62d815100ce1cbc01182870e8d068610a801900360adc11f81a082a305440a58b831736081c5d640198036006415b80d582a2052c0b540198456006c007811502a2052c0a6839103a60cbc06a80188723336439b41a182a2052c63c8bf9040e31aa0cac1db0ed9006e00783310722113421f8547087a006c0118271089a052c21f8449029a11140ca8239051609140d0877b16121b343b6443d887e11342a38023029605340ca82390525006608a87850f0600643c3429b898223020b5cae91cb62c5a06ac16b18862fa41038c46801f045406a800f0e320a6c03e81db0be21a7c34a861d0d6e1b7404c84230626397214dc71901aa0a6c3cb8de5001e04542f8843d0dce3974183830b1a4510f608a879700fa076c30d80990be21afc21183091bc90a6e38c800f01aa04540ed801989b2199a007c7350eca045406a871903b60a6c00c80230892180439782fb1a9e2094007429b8ef6035408a8af30e3106863a785b50ec103563be877b01aa245438c87650046) (ReplayFast.packedGroup 6 0x205a546c9bf075226d2545c9f1183d040e08180fd02512a0e19d8a8302bd2a2607f80f9025121f649283a912651bee21b86fa8edb320c1048c6c8e6f045439b81d50ed902ae055887c8e6b31ec641841f18d90da639a837906d12a1e2af8578950b0ebc46a4a83808a1a3253dc0e314f529f625889a4945734745ec8a2b06022eda123c24711a929ee2018760940318fc5008b0494ef06442324a7593ee299636782f694133bd42238a0894bf15f428d884b815e02ac42581f694b3233c1d288d094af1b3c17e4a539a862fd250cc20b143100665298ba10032321a529ca53061a0c3c5d54a53992e0c445d34a19840a31b24fbca191749177e5fd846518f50f1e2ef81e10edd0dee1bd89f685ff0f1c1e0837f002e1f8417f4a37946e0e2a277c4ef0a9929461e0860689df13bc16146cf895e1b3a523ca4712bd0d561aa8606949301146e7815e948f0f0464a4a3f841e300a51ec22f0e7d1f9e3f38bfa896312d425886b4946b08bc11d49e58542157c1d045018aee27921b1c50106c528ae68e8bb486f70dec1bb8d0a944b17e42bc45638542158a50cca191c3e2eaa50ecabd19d2102a50cc3031431165627282fb05f2165435a4a1986162e8250acd9f17be33aa508c925074a246a505c061157a27a2503cf610f2e2c1a500c1e903c23c624fecc750ae231e24fcc837039927de67e837919e927d620f8bf693e3082c1028ca693d7322c64983051759279e4f389eb184e0c245c349eb86020c145c549e7971230941878c2c93cb15d41d089a493c323544efc3a911a112663ad8498858b1d6c16249db8eb6291a4e4c4871a591b7626f86dc8e9f06fc3a7441f804e107a133c1d704cd255675a89c88e1b1d6c38645238a4625520d3c08b034d1d6e3ad800e90870f041be843905fa005c21d835c829305a40a443f99ce20fe442149d987120e2c201835e938f08341018c0887a70f541e9837d081d0da61b4837719e52716008818293670eac4e5452587aa0df4292499387f2214c1fb8842911f0c0c663487d815e04a2437c87d111e22244378d371121039e00b80e71c1d259e5a0831116990fe61fc83fd137d0aa614082a8905f0c2409042a98bd60aa22f2c5eb156e1bf22b9c5e50a6215ca393c727105e259a139c273132526be7648196930b133c1ce498193022b741818ae093030c441828b708e6b341c39a8da2847b0a7411e47db8bd21f6c211497d959a0602352c6a5026503662fb80d891c7236c47188ca92f310b450c4971945a23b2126c27f049a24220cfc19f03e925be271895692ab09640fb494380be0be2491c06b00da007215dc2bb123124561f889088a230a4c288828a91c70a0c406427f850209fc41148df956e0aaa454c02d07090b060b48181029303c40a441358882111c2b5813482870b040a145db8bb60a2a15dc3eb057520165f983810c0d09a61f8880481cb09b407281a104d1218e233882b10c5227e0fc8efc912b227c1d488aa90c71f8c35a43c587160e2407e83c5081520161fe880486c70d8c625844e8f2f030c3cb485184de0a42425c29f02510f661ec8850909302c41c441bd810206f229ec16302c210dc29e44bf897e0c2c68b482587e61c123f3c21119051f8e25484cc8197157406547af87260e223d5c569047d0b6e5cd82db18e11e8602e8bba8f3f04e42154797869e0e6a2cbc26f0b26165a3cac05706590bc616182f107111cc609a8730825b1774096839e8f2325c42bc478b80d625f23c4c2a1047d1e1e2cc8c308f0b119c20d854c8f07119c7674781868201da3bec2c31b0d1dee32c82ea8dbb137436e46ab80221aaa098c11f0262028a3bcc00b0872349a1e8c5fb07a11dd6119819a8ecb11e40bf4761826e04223aec14904a500ee01d87028e9f294408e874e8eaf028404f81288e9f28cc22082528ac7158c099474d854607240e580390e7d1d2e01c81848e8f305c1048c0486d70abc1b5469580da1a523a1c23b1dd51a860b0816300121a8239fc149030906566a581948d671acc686473586f6341a398c593089d1a963528565089d1cb622381b28e530974145472792ce25fc1c8897a8e470bac390c3311b511c7e555857e8b2f165c227471d8586362a38cc02b145d1c4e26786ae8de302c46ca46ed816204141c3456786e60dd41b78cf88ac7159c2b1844e89d706dc08a84eb09ce1b764d28bc08d9f12cc09946cb91b20ecc4bd46b58aea15dc09946b386f60de467b405980b20722358c4ad089d1aae00b80ca8d5332f42b88cb8835b015467781ac8d4310dc0c2469f89123462204c84908111a560c280df018a04a2347c125023a042a33fc4e31de219fa343c10101f604a2340c331099519fe19d86548cdb084465e4655805a01ca325c02d145d1926161844e8c5b0cec26546218292061a30ec34100e518163fa857f08ce25c22f1c4670999169e2d085a71905177e2ef80b901761eaa2efc7e3016e1eba2edc13701c204222eac60511ad118e05580ca83a31f740e887e682b7118c012815a8b9b133c1cd43b58d560ed21d6c3ad17cd06860d081f88a4b16441e9451f91be3812060c0c10169145677d82688a2304dc0c6450d9a562bd20d3c1a701ce380c0e5449988d20b12241c2550e2911e601e8039025102ce0598525085d11d6130812888af3a8c060835e889b11b45f141f18412))))) (q (q (q (ReplayFast.packedGroup 6 0xe840e4800d083a0e5c04881a117ce290c4f58b9b16122cb2103c20705d50f1619b8b0700b20bac0228337040f17fc71d8d8704660a74103824716da190a103ce3b1b0e11ac26683890952081a02cce3b078a119c2a68059078a003c75e83eb959a14021e2c4cb1bba0cdc02c8c630bee2a1c43a8d98878736ac3a581c8856f238448e891f119e001c478423d80fa02043e540a7814e322a103c3a10726107202cc243001e01646c38b31047a1e0a060cf5b1235016626582eb0a060cc41e18a9104820ac41578ddd04e212ec71d8acd078a01640608075149e153c0fd82068183140c1988ddd056e2b34175818b1ad636b40c18973018101665668e3b05620abc6ee829d1e5a103c31e854f0052016445682e6878b0a741e2802905ce15a45608e33074204cc2a7859a8787132c14e85050a061df470a80751bba00c412082eb0a060cc46bf8acd0786103c1f5882f12e635ac060864c87d735fc6ee8a8117d50f0e6ee82eb1c2a35fc560872313b10d56560838b07860e22103c64311b623247ca88d4814f31bc0538bfc824322cc4fa40c18182048410340c187d61d6202cc29100b203f47aa84791c4600c408181850d3e09e40998355018125fe4c183a9131521060eb86f6840f2bdc5bd8207166d20262ec81ca8ac705240c345478e46065a139c10704e5106e5798876847b145c23385050a06106c2b1823c84d309a4420880887cf0f9c2a347599486279c0c8875892f72ebc1848bcc8787102c1e1841c90830fcc455464d8a1a193446c43eb87d625ec1fb898a87d70fac1f8897e8e9f0b8c2c846b181be02d21f3c3f307cd1a566988abe8acb1d6c4fc45218aca2f4a1aac4a90a41030e0618354888b04943a740d9888a03620a7c14f0d61092e125800e8b5704dc34a45258b2214921f0c2810b550f6642083d907c130364848d031275076e46287d903b624ea031c1230256018a0fbc8db101a0fd446a40af83f202bc0fb435f82160374071835e8f9b019c3e64c0980c22af450a4c07872e04a2602c1fd02652fde02281c904912fb63e9893303c6240a5f5c18b056d05962b5816497d3090c0b1420384062fda034c17300d11cd664a8b930e692f9e55386ca97cb09e45f1c837039519b6336820b041e305a477c5c911dd20e62e4883897bb0bac19782e697b302ac0fa43e787fa0f9a5e9c2e307312f366518ce3040e306a5e4c5bf124d2f1660e821119cd0396254829f1a5e03945dec2a104460e823aac1e30ea92d8e68f8ceb16c52eee291844b0eb92ed61748e54961b34a45d4466584460964099450f816e19942874955853e07d2417c955161a2ed23a4c2b10c050f7e3a483de8b272f84136859303f10f9e1f389d082a305440fb4121824220bc1808ada90f3062c10f8642838b14c4383419f944210640e2819e90eb36dc0c5464d90ee21d443c864d07da2dea5dcc44305cd2ede0c88af6935f08cc4d749d983161942424c84913b12cd659a8571178a335466b4bb59ada07325d6c19115e12cd659a8cda975717e43c840619b3e01846754457888629a422b4ba79e4a2e520ffcce103fe2fdc1018c02974b065c11b8ec89743087c5104b9f840228645fb437786ee336a5cdc20f13d52e0e5c1846517412e3e0b981969717061c11b8182883f2c7458b841f165509ce13989fa9713049408e810684a7065c11b8252970f065c1214b7188162c925b6ce3f1a960e223c7c4eb09d309e40e54273853a0a7c0b640db8aaa036a0b6c16d0f1e13a41394b63950205fc4ab803906590b1e68f82c71b511cce38283b30e650c9e76e8326966b351c5e44b338a121c5469a45218a422faa031c063099d292e0fb850c83ff07fc1068b3c8c3f004c30f46a58b921a92429cd350d5d1d6667a8bdd060a34021f0c85307c2213a352c5d10bb21a9238ac75914961c524e3c9c719490276033809c965f0e246a5850c938f271c61c81ff195d23be2e885d90bba1a92425c84b03f109de48988fb04ee23ba07dc16901e2040407d8479057912ce2598d5e9613040c20742bd820203ec1de41fd896a098c15e81fc87ab16441ea4a3b802228ea582c7d300ce207257ac5290b0a2b72193c32702512bce44282811155237e2f588de8b43320c64085a118fd1e56028879495c32d041818b4492cf259c56b4add87e21f6a569c11d02112aee55d8ad3061e0c446654ad3977a0c345dc4acb9026019c3e44abf9cd2292c5c2447588c611d2447cacb157e0c344474acb998a332c1808cc8958f06640b14ac187120e544e54abf99820c1c65f4abb998a33041898bb4956f1ce43de465d9caa1972557c34d07112a9e1d888d882c7058c19c8163066e36347888b1881db004c0764a9f9cf221a254dc30119212a4e05581f895230cdc26549d595261f4a4e5c38907160e4c45b441d826610742b5468395220baa076c01101da11e21dac6830ae20ed24d9c9b313a919767bb839e82c7272c583863f1d1e360c0b08d891c5e058c005843908d619740ce4a9387661f5a548c33305cd272e4e58857139621b44338d990d8a17ec498885c90fb0ea443e84c11251272e2bf8e2f1d1d02be057826c8cdb19b460849a1815607ea4cbc1f91a962baa1ecc3e307da0f624c8c36f19e125361d289ca8e67265c4a689a1145a264212bc22104ae04a2286c7330a190a0e48f88fd0506) (q (ReplayFast.packedGroup 6 0x57619d85d50e5a184c27b83fa818b25b421889888107020c4b280c481bb0d7c1c340c582ce020c015819302960374062813d1d2208cc6bf82b90b8e172c34686591a4e10e421d8e3704ee2f840ae8f09048e09ec178c8f3076623da0aec09f05e21e0403b812300ae1aac6098cd2818b03740b380830056064c0a5809f0142196469384390876057471b8e3d00aa1a342e9804516361c9c070818d04d60314626415d88762fbc0ae8b1b0e4e0bc603583690715057621d82f10e4e25e40ae8f0303190bc619d85d5087610e405b82f100d60c041b4c687099e2122180c4f31a36334a178c3ef102503760b3808303260bc409e8e91046604f415c85cb0d1a171c6bf802b029635bc6938439087638dc13b8be106d20c0427980dd01c60d7421e430197c235fc180895f056d0c0657e83cd06010da631e840f0eae01ac389430186760dec35984f70edd0bc60b380830056064c04f8d6f070a349c21c843b05e20cd46af842709e632dc06e80e106ba0da45c98300884f1c9c6694301884e2c6a178c02b1a4e10ec21c848709e6346c06e80e301c20d743e282f106d22e4c18044878e4e2d641fcca9707f10e16041816703260ce401583850eae349c21d8d6f0142027c0a5840f080e03bc03584cf018a1bc44258abd0f8a1cd4178c33b0c1e02ec2ea416785e2020c708838b0106028417881670876384401581930296121c7488e65160d121e050809f05261444077806b099e0314378884b06d2107c213c33b090d0bc60418167087600ac0828f79052204f4119809f109601dc02a87870672102a041c62d0105088e2d285a71939021664b85a31931020e32c80830716088c0418085174e010c79289f7146e0b7409484270815088e0418389010a2e9c111813d1d2235fc2058a5506961a5c3cd42238326020c042833b008a1a343c18a3706660be43bc82f6810b0cec265808483e72ca4061c30b1641021604180850cb229ec78b82dd0b35021632c8083052604f47488233056204f4051808500860ce417582f113960ca2041c33b0996020c0618d1106722c1a061c3391e4a020c5ca81931ade1d8409b828b008633740f98f17044608dc0618d310b35030e7928761080e0bac02187870186352c0fc86071771088e175828b00860cec11f86cb0bae088c332851d0efd030e79287611e2e0bac20380c305ce1104044c0890b35020e0418789027a3a446bf8b068f13020c6b7819306761c9c54b8b1b090f011447e891b0d1a076445c408381063a7414940838c5a0ce46b78f2506660bac149813d04660ac40518083081e121c381851d8d9e0222243c03b0726121c28e856a8f071a5c2ea89f68eff01144fb472d867607a2370c1931b111a5e5e8820f097d017602e84b1036519262368577096219222ebc5091d460b9a2cdc9810b350bf62eb8b1c80bf0cb402f82fd0efd085610a84f70dc114be19d8a4887df1a5c40f430198fe31ec1808c7c87db14bc79488da879b0f341f783ed1045183e307891a887b0da415b41ad9c6e06b4223884a87f710f46598205187d0f3649b83fb103906f626c81bc85fb0f3417e426180ba098439689a08eb3251c099474984c22f62393c24d11c51b2e21287488d6327c44a48a8a87930f244a144bf897e2f1a34acbb716ed0d564b5898b1bae2512150c29d1e4a04443b242178676085a13bca93146602ba10acc37040a32b20fdc8a7098222aa0ebc38907160d5419b86b10816075c2ab8059042a0cc411f824305423aac13b80c9057a151c0158b8e83af0e2c19b86b10816016410a838906aa0cc411f82431d5609dc4d18aaf0192075c271823102e61bfc0e484831711075e11f82a108160f5c0eb810305ba27dc2f78ed917a214c470641d781de1b2c34a81fb03ad1b2e4fb85ef1db22cd41078bd084ef0cc413b46b180b208541c4833706963d821aac355071617fc326c0751e5a36c21aac0590bfe0a7419883550a723aac53a4457915a09021aac5ff146e14e44fb427785d629a43918457124108567558c8e83af085413b841f0bde19341d981d7117d0bc6178835484ef243c47d82770861075e0eb89708c9b24040eb88bc8baf2eb45b241bb96ce06ec5b0459b96ce2d841858ada869f005c1a78984832b39540ca454780ea040430e4273832609ca287c04510520922093c1270fad09ce68a816a824f394449c411f98d224d202cc059099502461458a4a80b301640078091023e0cc45668e3b0a1e1274631411f85d61b742fb8331159a143c5f984670a02218c1518127023e2e940b382728a1f0bac2a382e708d63b4a20eca1917f501be007801d0d6201ba0d0c95503410f167618120842b1f1c3e087cb0fa234dc3e94121919a22c44698a2d119102465488091160d029e5e287268123016419885030a0a0bac04880a70242065c2a38ecb0f5604ca090ce3b1b0e2b3423584cd1a4e0e2400482e707261e241d040a79c76361c1c5805905d62b340078e3b0952113c23581970082151c2eb85d106c2361c1988a910122062411f8d15042a03245c788b7057a03bc01083c502d6048405343c58c863b62103cb0515960e443ec412191660484601409180b217fc19883c51522140c17582071c76361c119829d11f202440cb86cb02d6388c1cbc54f0a1d024671d8d87159a11ac0c98167099a053c69384a90956) (ReplayFast.packedGroup 6 0xf0a125c4f104960d7c3c843a589960e5c12080450bfe0a74278824b05860fac24e43a3872e37744be818a872f132c2ff829d1bba0cec0c58227074217c402c436d94ae005c1b6438d86460baa1c4c3db0766390a1c3c00f001a004c5278b02870b38f41c24015847e005412143858f4204221bdc35f09950da61fe83f3126d0d7e23582ad01950d5639386a8859315fc58342ad867611a402c41d7887610dc30f842e8197066c0b1408f8676075a031c22f0195011e0f688ce8037006c4098823008e207439383908037018c40f8047103a208c047801a819f0b5c1cc408f855a20844118047019e2072031c2ad10420cec0478eb300ea38ec56682ad10420d5440c855d0bee0cec023881d0e5e0ebc3fa8579102e0164233814f05a62014164806286ab011c1d4881c86a7096414842ad808e30ca05ec1df0559011e05e8821066e207c19c832f0f4e205403f88230bce0d4c0a08e910ff6011c2608a5315850d4e19b881f10460cbc40a881306a60a6a1a4c5f30f31071614482a0817b02f419b881e817b0714409832f102a0d5426b834901790a6e26b829a86ab0cdc40f8353038b0cbc40a880d0762205c7ba8823038a206a1a9c81f1026078c05ec3390f4d023e05e808f0762205a1a4c07f0691023e04788228693237446086790c361a747a88098811f023c197881506721e9c05e8353103e17b402284d1098213f437386e914e219ec40d88dd06910d4e19b808e817b023c19b881f104202f440c8353074a205a1a9c08f065e20545e08529008a134441184c10e0e230440d83499eea204a05ec08f065e20544108bc10a52207c2e585d90ea61c6c41187071035023e40e80bd011e207a05ec81d186620841d788170e5e1b72047c04509a2199c411401b87e217a421186b90dde130400d8271069216c41a9882080371e9c1f885e908461af4371801b1016130427886bb0cc202f43338bf50b7e20543ed808f0a520d4c41085fb0e56203c32d857886a714c440640bd8842011c1a985fb01790d4e15a82391e1d0d2626084f107e217a406784230d721bbc1388ddf0b6216fc29488eb008e08e41a440cf8bd20fc42fd833b027a3a7440f87fb0982108c35d86bd0cc21b8c6ae82b9101e09c46ef85bd0b7e087427e818f019d0d262fd857b07522062196c4ab0e1d0bd614e8e9d0a920082136cab3069228e2130c33b04da09843de426d86760cdc49f426186760cdc3dc82610f6a003c2fb80d90a0e137429f83af0f650986130833b0bee141c00783370f721b741d187b284c30cec1c68ab684a734d41ce88091d9107ce1ff834b0e3610a42e884a283b339ec48441c1844e06020dec32d1812282a0d6c4790d3d06ae113875882df00b40d740c58266089c310404d9206013449940a78ea2076412540218c5a0082048c8d51196112446d4077844201da041c509019201de130812880830ecc74240218106065c010813d1d22010419c809105d2029c0598076814f0ce40d540918082020c0cb8339004204f44d7895b010e08cc74882b105120ba4123809101662f641c4870b072d02460b580451ec22c1c3d7813280830084119813d1d22020c0cb80411e4a044405184450122190c5d08a7305622eea048c339048d01061758021027a010415c85c71afe027c1198e910106065c01682470a1a2f6417a8bf080830084119813d1d22020c0cb82b100820ce45dd8643048d01061758083032e05d404f8021046604f4748802d1e821d5c19c8041032a118a020c14d01221e2c49180410d5d02460168f41051206bc0e0885080ef1c2c1c48afc80831bb40b7402186720084041825303e608dc5898bc10142027c0cb814d066601dc02082e91b521e2c3938ac1152e103c1fc80a680ef065c0a6833b05d600b403b809102ea373c3c582f50a1a2782048c091035a0384526409182d22fc451089790a1a17540de407785d600b40a68781035e1c9c7378077024603140c3805504da110c04841f384a6020c0f940c5818a0baa17ac74917b2065423c8474818b0cec0fb8b59018a102c207835505a20bd41d4843112d10a262e983e91b9d094e01080a1013e020c0cb814d0666094c020848b05ce1e2c14942538042028404f8083032e0534175802d1e821d5c23c87e5047e2c4c5e082531de206bc3d1801d020a02c41c3803e84a71f941298441088638dc6268efc84ef231448481d9127509ce1a9890480430ce40418021032e07cc7928b9500860ccc5e0872704e6373c698827705d212fa13bcb1317aa0bac4f0803f07a6143420580b3070d09ce0f9872706762e945ea89e1060230820f9c1971a2a06ae286824682bb06ac00e40218106065c0ae8d150042021c78b828904aa2f046e7402182ba020c0cb821f0a4634547928021027e17e43ae402182ba020c0cb8ba104aa34545d280b304e205a419d802104e6020c0cb815d1a2a02cc5d08ba504aa0084021827700862f5419d82931e2e29ec16e830103e60eb213bc39b007d008619d85d500860e6c122802101260a4c077830104ee2e02180c87d1d0909de1088ae715f61844567415d808605740b3c0870a2105760ae8f250106065c0b3813f04a61224512416782ce05ac1388169067609ce19981bd919622c446b88d5037a23320aec083032e08fc5c7833902b9059e19d86430ba905760ae8273048d))) (q (q (ReplayFast.packedGroup 6 0x286c4f18a0514c61a4431c867d13dd0ed65318a1a86e30ed46da422b94520dd41158a2905d2286c5098a04845727fc5148371004e08ac50d44098666243a0dcc4ab059206e2115c415082208aa1dacd4514c508ae1da846083a708ac44281d312950b2620b8411066e0cc448741ef83de161c72542bb9e66235a154c18d0bb909d60708287021507c62c582a8838f169c3c8417b9502062a04acd0f05d500ee041803b0676246c2f98861017a19e435f891f06722c4448c403b8106045445c803b03e1011e32c819a807700ec48f8045010e0ce448c83b3123a011c2958f1701e6006a023c91f0a5215ec467858505762e3201dc03b1632011c04a819302ea021c0c482a5065205ec05682930bbd02b61b18f16812b064c0c482a51b9e02542bd817b0e52177a04ac1730159011e58c803b02e605dc0b48339010e0cec23680470a3a20dc22786110352343c78b82750129011e58c803b02e605dc15280471b9e184411f40478a36145c01d8173054a0cec276894702f63bf428a8c6d11e2011c470403b832e021c0e3844d1b360ce423785651556349c32c85191e2e3c940058a95081200ea0f8c33900420b220bdc91f0502233a04ac9c10dae19e435f8095131a3ae44de4095876607c46bc4083917223f40418095027a021c74e80a30bf60ae41448d5d00970ae40258f4102c311e42ce4095827a021c74e80a30bf60ae41448d5d001201b42ce868d008a058404a408391fa1524043813d0146187417a82411b1205ec34681c7008a01dc041816b19fe25da0bdc13d010e028c17a822502f605f41a084a70ea518766c68afc81a303443a340a5843e148a038c0a500e10d76052835c86b702941ad44dd814a13721f5c0a507d50fa605283e8857b029415e43a5814a0e921b6c0a506d9008605280208c2702945dd4077814a01da12bc0a504ad020e0528082835702940d540c5814a0312308c0a50c910176052805c8c1f029453e4607814a2f622a3c0a50a8d17f60528c04864f029419345e1814a1a1a0fec0a503f9177605289a081db029407640ab814a02aa081c0a502050d8e05283628963029425845d9814a2a222ebc0a50d9d173e0528a648b2b02942ca45ab814a28f2280c0a50a01169e05287848b4b02943be45a1814a1c72253c0a5094d167e05287568b3b029439f457b814a1ad22b7c0a50ec911e60528478805302940144419814a10621dec0a507790e8605283a086af02941ab4341814a0d02161c0a5058503a605280e8826702940994129814a04a229dcdf706962672295caab03350f8e63f8c7b061a32021ecc3d91c360f8c4dc83f5136d03de1fa8e050c4603da0eec1dd03be1f6419d893a8693078c1a4451d906e373a24ac645092914362e8873089df0b4c01844c986f61332079c3f501e5130e2ae8df6844702942774037806e088a151c5050995063e052861c8317062c14f818f031237741888d90831f05840c581890546063c6c18b008547062c0c48d8316c90a7e0b0818b03120a7c0c78d8915a10a7e0c581891b122b7a0b0c1890316360c58e816100562b5414f831116510a7e0c581891bb905860c4816103150a767648d351b5109b6316805883730dec26441318f9a006a07ac99b09822662078c5090651035e2718f3a817f04e411d40a581e205a40528131032e3af2052c65913da17842e780d700ca02fc4b28507014a0a8c14e85d5155627cc1048a2681af0a8c14f80f513d2035c520826c81eb03d4098c0f102d22b1a07ac0d7026203d4518831100b229aa07ac0f1037203d441589fa893f01146664481871a34c2130c2610f7511fe1918d5e88bf00ac74443ad8326347a1adc2250ec90bce142801a83e30fcc423417190860df416a800b001a28220a1cb6f06162b7c5b7830316ca143452e8b7f075a117c2868b6f093e0ba40b886c10c661b640a182f30985050e1ba81430f260d6a0a1c59d0b3e0844360862f0cae00942b7852b02862dac50d8a1706b611fc24086eb18be07c2179c3ad0a1a0ba40b883750d8218d436d84c105e60d6e5b98b3906fa0d6a0b8c3ad08be05c4360450d96de0c1c5bb43ad875a2dbc1818b64875b0eb45b744dd95ca0e6469a85cd07361e5c2e485d100a6015408d84dd0eb91426575863a875b0c2c56f8e1115f105c631a86db0c6e08442858171075906b62ee81ac83fb171c0fe444d86761132221c1850886053421b8be302fd129e0a685aa88eb0a7c23a40e5894e0392257c4af1a6513f64d7819a858f053416344f3974a066a1b1c1370f1504b6096836289bb1d6c5f2419f94fe067a25cc271173d07f62e981fc894735fc50e4113822620f2243c01b00ce1ec2231c23f171e090a1aec021047502c62348a4480e329841e0844705ba0d7403880b0889b0dec75644458bfa14e221ec12515a5088e087801a810b16841118084884f0c3454d434f869e17442ec84b911dd0e261c48732884720ec3aa87ac87f705a40cc435b832a0d6a1fcc4c115b90fbe0168f4484df038413743db87b60f94455426f94be09ba1f5cc0702650fa6010819a879b157465a844d0af1025604a88030ff9025605b8094838317442e4814903810eb6285853a857b155c15e8074874b1a941cc43a3843e1a82019c45900663e621afc7e7041628fa125c3970482132c02285ff07460e941258441095a) (ReplayFast.packedGroup 6 0x23412c8030811b2c945e583e6806304ac1bf8383016a09e403a803080bb15d414382af007217ec12f80eb026613ac2068b2517960f6201ec05f055e062435080390bf6067c148816b0496062402f82af0bf6067c68f814d007a0494095808d010e1d2c04581611b020944201810900ba0074037c35100dd017601682ea807b15d468f814d02fe00240088013007a11e4165810300ba2f2c3c7803e82ff16740c284430882360412884030709017e01c818900be062c350817f06be296c187417f9a7606240c585fb004605fc2ba818108ce0e840d882c3159a113a0d8c46712de160a0c0c5fb0572046c0c4818b1a3e05fc5ea8023030212144ab84e7134a29620c0c5fb0572062c02f813d1afe06020bfc18b00be17ec15c813d1afe05fc5e081818a0e0cf40c48d1f142a1f0c46388b1049e235a0bfc1890316017c2fd81798af22f0458982c881db0834101405f8bf60ae408c81890316017c0c0817f0882004400981b10b25017e0c4818b0bf60ae408c8db11afe00e40d3805f030a004c2c9831b03422af41f38b7080bf062c2fd82b9023a36c46bf80390ab612140a48d4d039607f41f384a3164900e62fd81890072062c0a680ed008a08b45b18d1f0d423a3c02f82b90232047409e8f131b3e285425b81790382113c0eb81bc8383062c0c48d1f008a156c2fe81bc80bf347c02282af045e28540c0856f03821104092805e845f2d8c1178d9f049706042b78cbb058108be25b87a104ba0582116c0450bf608d4116872b045e35541a940ed866200e206cc18902c500e62fd80d9027a0ae41e882350312062c1508411007200f42ec8e6e81b3062c0c485fb04960f4411a80d9067a05047328d7f1e26347c00782eb08263d543a581850252040c0048013008a13a412d83c707fe03b2209c43708822eac1c1825081b3062406c8db30302062a1e8ce8f0312360c0c58e2f07a236da208c59d051205fa1e5c68911ad012e2e881c10d3e0024025424b8312092c6ee8e8e84970624125436d87960db2204c437087214fa0e9c6d1191107460e981d10f710f8e2268dce82b715c4012821102b62a3c31a84330db612921dec4af13ed0a7e1f888a083f30a7c05f81f8857b32d428c849a83f33acc19d800f17821b74175846d012903ee016862b0afd014675882e9057a0cdc198829f00a20cec2ab805901f61b4c3918ccd170d03ee19d855703f2090c170823f06ee065c06480fb08120f8c0708d1301fe0ef21f1c28b12f2131c1f14409967614e428385270a2a3bf44bc83e283f317fc67d854f09fa115a028c2e906760af402c8a4f0aae03bc198829f0e3200ac55586e11a4e01cc0478437087601441738409047e07e424f841e881303242ec8b32857b0cc4174829f06762b1c6d482bd0016014402a8eb11b560a7476483951a7a151c2ec80cb14de0e2c38a42bd867601cc7408162853f0a7c05f85f70676003c36e8506853f0a7c19d8a4e853f163417480bf0bee0cec0328eb106620cdc5338409191e094455582e70a0e2cec6d984f315020a7c20887431a6a0324456890d057a3752208c33b1c2a153c7968625121a264443744098bae11fa1dac33b001e0a2c2868efc86f31d543b843779a2a2e1a0c1c149030507be19d800f106906d60da83a90766267a071c0e303dd0dc607186c8865b038c306431781c61b1a187c4b908390c1623c818485930b04244818514761d3208acddd0a71029e053811484fb0a4c393827d06f20dda13ec2930e4e09f2115c0670035077e433893303be240a0c7c239160d02fe05f833b001e08ac0c78daf159a14040b1418f8676016405f822b1ad2140c233833b0aae1334254818e8457259405f85030336178c254857a831f17dc0cd85ab158d02fe05f833b00b215fa05fc33b149e155c03a85030bee00b4234867f0afe1f8c2bc8a87018a25940cb80bf00c6063a0dcc2370341038e50d81b906e6038c4f18a7713dd038e0718aab045506e60dc8a0505d227fa0dcc1b906e60dc450d41b993fe08ac23681b901c6343c1c08a0e83730d9c1da40e381c60cdc265846113ba0c4451140e38826104407181b9109e105c4d689dd0666145a0dcc0e313ba0c144ee830f00ce118418881b901c60b3420a8411065a0b2418b87ee865b105c2088408861f2774230841101c60c4420b883f082a21340dc82cd061e0c5e27684cb05be0f045568aa306e22b22187c0e30822105c198883e8373038c4ee81b9060b0cec19882c9882e104441f80670fd506e61158305065a1472071c1b90a3a1a0407141b981c61a0423089dd037231941888aad18ca1044209841513860f5c11585290b8216ec20389d106c20dfc69a8cb50b520dc44c78317139d06e6071833109da100c071833107ae104419183c11d0a1184166822b0a52170c2e085bb08222ab45518371137626fc27c86df0b51038e23082cd13ba105c2098411135a0c3c18880e30782100c4d481b91545038e20b8411082626b4071876105910c3e2098411082e26b4230830508060dcc4d4430588c22774182830f156113b623089dd060a0c442658ab483e707cc2e484ec8a570e6441c839a8a3b11844ee8311061e2b1228bc0670fe513b62e3853a85930b2419e446188c227fa1d2c3a5196a152a230c22b05d211841b08381140a283c1dacaa9076911864ee8d6f05d2)) (q (ReplayFast.packedGroup 6 0x3260818339019218046a78074819303ac17480c915220d8411f82431a6a06241bf8bbf08ca06ea081c0eb05d22a442cd40f3800a250c4e982dd07d5009e013802515e1032619c80eb05d20b8c19b832f152203243008e651b1a35fc1bf8f2d1a6a0eb407985a1008a0ef2079c60101ba15742e7859a819303240798ea9052503ce6c5834d01e60a4a064c46f029603ac17482e30a520cdc06e832f152203245e585f91d5215042ae89a507ae0dfc2e78d350a12204430783ad0e1a34bc0b680f70df20f7c05b842306f226545c640f798fa31ec1818c808193037419780c916620bda064ca6f08de052c07582e905c60b9454880f70e3200ac1a7801d00a60d042cb80c9072a08fc079816d0fed03de07582e901ee0dfc69a823f1522067207bc0eb05d22a4438140eb81d603dc29540eb9caa03741978a9107020dfc7328bcb01d503de1c182ea81e71014077ca9d0a5503ae11f8abb1ace223a06ec3ff03e503662ed810e81a7060c0c540c186821f9435540bf87b60a7c45240af826609641ab409b912e22ac1fb8890811b19b41aa88d8810736a41c9829c807b020c3a984e30bee36cc19d800f017e00f4109809b055a08e4046409b807a02fc2fb8db309c615fc21582c3023a276a01ec0bf09c60cec00785f71b66026c2bf87f50586150c4ed855f0aba35b401e808c813702fc04184e30bee36cc19d800f055a14042bc8a8716261e442ac808d095612b43938293058a1c5c05781250326006c19b80590a4a026c1b4840b138d02fe2fb8674816b064422c8494810702d419d800f0bee36cc30282ad0f22020c56689a4816b020c75484e30bee36cc05f84bb088210e422384ad13ca0b141e1811d087a3a441eb8403171209c404d80b50862076448040b59256240c0f889368137232c46a839111b5020e2fb8db3017e138c19d8083088210e422384ad13ca0b141e1811d1d22026c02c82d5171200340d083b4813717dc6d980830fc215fa041c33b001e17dc30282ad038d01f603e809b1b72386203cc40b16760f4a03bc6590195017625584c880ab098c0d9404b827209d201cc04b00aa00e42fd805d09e21cdc022807910ce36641d7855d10c204cc20480770e9e39ca03bc04b00aa00e403b885b10ae017403c886710da09ec366886480f3012c02a803902c608d442c885700ee216c0f685fb00ba13c40a08d7f085209c41eb807910ca395c33586690cc21c0410d85b710da2a7c2d7407988020a4203bc04b00aa00e442b85fb0a9e029a02ac05d09e201e45008163009604f403c805d008a020c05a8dcf010e1a3408882411c8e362402a807702fa129c00d863f018224d446a84910d6103061d986e4810701140258083016b01e431f805d00f2075404bc8bf0766230a041c68d1b9e021c1b5824080f3017403c81d509e2012c1528097016a020c06040b580ba01e40f0804b1afe09c430083391cca353c1ff87d900361f4419787090f95025e03c804b1afe3634300805d09e2011405d824117220f2c19a868d0222373c14481aa80f301e4587886080f30ce4436805d10d617b40258d7f04e2180427887b11a9e006c73283ff153e08ac0e1886480bb01e402e833710d101e602e804b10d20cec2ff804510ce01e40b183af10c2141c02c82e905a60f346cc407980ba219c7c5805d8096017403c8097050e3c1a053c0b70035025e025803900f224e46bf8f4280f3012c01c807900f709040b14079809617fc08a80450a0e0e5c747405d80ba006c03c804b008a1e7c01c8241072e333203cc04b00ba006c01c89391e86017e49c86011f19017602e805f066e012c01c82f1009600e4198807907661f5c03380f7127901e6069829701de2c143e9890f00fe025c196861480bf017402580390faa3c4c025804500f2072c0e68bdf03d236346bf836b16c6244403f805e80f3012c03d81e900bf23d40698d7f04e21f5403380970c2e01e47c08eae80bb0cec1db833b009600e477b404b82c6090c02f80a70086012c1748bd50676085c09f81df1506057c29781bf1e2e006c6cc805d01e62de2025c05f0676057c0538217027e058c541852f037e3c5c021804b016a0bac1998dad09160b9c34f88b6816b120438140a780be058c541833b02be14bc0df804b008a3bc40538e3d17be110421c844709623d5405a83391b5a1a0c34f84a7116e0a3c0b68cd2816b167c050802d05d222a40b78d0f1e822f5406e40a780be058c02280b50af62a0c19d815f0a5e06fc05080a702de0634112835c814f017c0b18045016a15ec19d815f0a5e06a454186e11de206dc0df804b014e11cc5d582eb066636b424582c7094e00ec207827c816b017c0b18a830a5e09942cf8225047502362fb8507078612b44d2879080bf3c445f485f71066029c02285071c762b341bd814f089e27941e1405d83ba2422025c44d0a5d00f63bd819a8063062c02f81890bf60364157824b006200f42e9859d02c200247a0811101ad00f601881890bf6017c06c82af007a092c02e8db3067a0a841448087009604ca02ec863162605e40b0825b0e9900c60188039066e132c15d8b28807b092c68f822f142900c60c4816303121a8402f80390bf60abc01e803102d500f6291844b02c100c60c485fb00be0abc01e824b050e1a8401c805d02c211e42e9825d0b3207140c281cb04a2) (ReplayFast.packedGroup 6 0x3bb41768651110a1ee40c182ab0cf21a741988dc9111505f60bb886d07e2106c07d8179110a17ac14a87b902fe06140c182ab0cf219c430d869d062e15440c088df031a21c470383091c3205f20c6c5290bee138c5898132830317ac1f88180830b21b40bb83f1017e05fc20d88850bd60a5443586fd0ce20c5c2aa855310f638cc44c417f82ee21b41f8841b10ee04d407d80bf02f222140bf85b50bca12ec59d8eed0ca105fe1f8817e83030c4c6f18180830700f40e8417f82fe060601e887082ff136c0bec331111505e644285eb0f721d0439e81fb114e078c43b841b0556249c33b85bf09a6135437183e111be13ec2968535141905de43683e501f604d4754817702f2220c06e886b075622020bccea910d605e40be87b701ba1ce20bec4c11d5221ac1a481e3118216fc1f0832f10e505e645180dd113505de6b8813482eb0d24197888c81f704d419c809b017e05d43a288ab07662254435834b1dda14842e380fb0b2105d619c815d87e2219a09ac269067209a41eb81351cca1ffc3d28337100e0d241978800826b09a41eb83fd0f7e019c7328f15110e1efc197888d098a0cdc4574113826a1ec400d8867007221b442b82850bd2044c720413590da215c433833b10d2006c01c8285179d04b6594819115f5047e018823a821f08043b6410b84e239a42164109921223b448a8e8c820f196407940ed81da328207dc43f081103be2e3850c81cb048c1ad40bd8be602f2036c33b00d9038e43c8e8e80c7018c09940df84a60e6a068c4ad01c902be0d08229015d03361f886ac817307341128128812717bc12483b30629015602a82488117049c34981e8810f142c1b2838f068d01be27184df09c22714272406d89c61384228405992722a84483801f1985013619d801f0099012e0378f6100b2012c01a893d010e01b470a82f311b1021e25d89351cf6236449783af123a021c4838e15014d021e1528e33047d01be0258935006a01146668907127a0e44022893d199a01b6483828111b1016601c8035003e01145838f6100da127c156805914060b4c1748a0709d101b611f81731a6a08c424181c8809700e4022804b047e05cc0e483b311aa01bc55280a70072012c11f801f006a1bfc08e8125008a05cc0e4806d020d01be1188f6080db1c640cb404b876600d42ff8039093e08cc00f88d51c760164784837b09922b3450182e90932047c3f18135032a033201ac03900aa08cc11c806d1e1207a40438035126a236405380390472007c46c823311d20114723875b0272022c02588f703da024c05c865500b2034406f801d02160ac420c8b3d0b422cc410a838507ba072c497812b00dd0346006802b03ea0fc410a40b98eb60424581810f09de064c60a40938eb6002c7788b028117100c49781cf0b162b7201ac0350766239201acf0903d2179c1b0801f053215541d987630ece235408f808b0d3200d432f86f50ae6123c24684f709ea3d841d5837101c616142c4858b0c5224ac353834b1dda0d0c2658b0500ea2f6a01ac01f0fa606dc01c81891cfe05a46cd890f075600d4770408b8cc23bcc0f58ce9014d021e7848087126a23a446c809301163d8446c8935003e132c0e783f1016e342400d833d08060b7c030408b8a5a14d43bb87730bce00e40c484f709ea022c2de83f1041e377a049cb111269022e14c86bb0d6e198418b821d0b1211f2043c531048d01b601c818f00ab007c5cc8bed00da022c043801f00aa2a845f68905181a0ebc5cb83a911fe15740498e730d9a2402049c2d705be23ec03f84d7122a1cea045c087003e01545508b9917da09c40458905181a25e41d781a7172e2de401c804501262f5463384c305ae23ec480807f09ae2272049c2370eb604ac26781cd03960b4c0bb81930c1e2cba045c01f17320a046064087803e1f245cc8bed00db24c460640558ada180c00f806d003e00e4022823f0a1e05cc11885690116072409984b500a901b62b68bed036a0e9c3e781e3124900ee57d846516cd007e01c80ef067204f401d80450d1a05d46e780871ab21d6c0888ef1003e01b449180fb048e02ac0d984391662349c01080d0803f03bc02280390222373c0db809303120a940f2864f0c62194c34283e30676006c22f816f035e007c01c818908ba02e40ac82cf185602dc15d40ef807600e40228d59047e011401c868d00760ce419d860302ea373c1f1875b066634c4077811b014206740cd847105d200bc7b08a0702ba04b2077c0451b9e00e4346803b067205d4043875b12b605e401c8189008a006c0b7845f017203ba0bcc3631ec103ee09e836308ea33a201dc03b0072011434681771b9e1d6c07d860f004103ee01c80fb12b61c7c0cd40fb826e046c01c8e9d010e14443938b3e807706dc01d80fb0172006a07dc039008a021c78b806d02f218ac01080fa82f3021c34681750eb602b40bb868282c314a42bf415f82a6066a0a7cd89155600820a5c3ed1a0904fe69884b7064d045618c8ec4820733b415440f380a20baa077caed08ca2d02075c07f0b723782064c0dd065e2a4407582e305d2032419c8bcb0bf23aa42a185410aba003c1bf80f3089e0e7428481231022183c25e8513051a05b403a84be819303ac06e832f01922e144a189d305ba0fac0948425072a03ba064c0eb05d22a440648ae11699)))) (q (q (ReplayFast.packedGroup 6 0x44422d40d99d3a04f46ae802305d6347c0c58e9d0c5a0cec067c039153e2ca2035c4c1061a1c14484402380d6008c1f48471005e349c1f440c7819e21b2035c62d004601ac6c180c6819f026c382829b1115031e0908039018b300464e815b193501ae03580bf867202b619d80418082073a035c0230afe0084035833b153d01ae0c582e900d602fc5ea811b00462f042bf8189029a0394063812b008602b40b740bf80d62ed40c4807a815f27344d94077951a0ebc4a6406b86720cec180402380ee11b417483390cb2008c01c819700d6343c021803680d7053419d8007008a00e4236852905d20ce4169838102963d842bd8239009a038c2c283f8806f02bc583402380ee11b419983390046343c021806b15fe00da035c33b0a9204b40888166804701dc32c82e9066618b41c1838100462c6c594833906763a1415d83b3039e150465a85770aea0ce45928ae9040a2c5c035829301b20a2c5528137013e095c12c826e80d70abc11a8e9d006203a40a880be80470ba419c8271018a028401182b90b9217ec34d8f608047196413880c50142027c1c0838305d20ce40118f610a8202443938103061d008e138802308da033c035872682970e6c26e8042825b15dc11140d981b20a4a090c12d16f903a62e785d705f61aac0744063800a0f2417c832505ba04a4008801700c5047e0cd886a8233115475f8156821303545cc40ed84723c22071c33b003e09da057cbd5007d017655d805d14550036716800d054602bc56340d58676007c2ea40d1823e00e2067c3a505a61732062c383006d02663f886f7036a0e243f48267013101c61bf807081630cf41e4859e811708e4655404f84320a9a004c00901c6280a004ce3b0232132c19d80cf029609b423487e303de00242ab8505018a065a004c08b1c762b3406884cb04da11a40f787e3099a02c40a58119019e12ec28283a1032e089c062800900260b542178337066203b402782390a9e15ac7848eed0c860354090404f86760ed428a804f1db225e4084897b086103b6595817704720ed4076809082971964136411984da046432c80cf05c2132c0678337023211a4271808b046617fc2d28a03159a38ec26682e9039619fc1d0804b025615ac595839b087a0df40a54119807a132a068c4cb0676003c6c385010939022e26580cf01160cdc2ff8233047209b432c833b00ea11a41748e3b0be2280c5668a79074215ac0ca80d105221e1c1f3840b13aa091c1158bb081a3033c045826d05d238ec2658acd047208cc2ff85f1074215ac0ca84a914f211a4501850306620cdc05886591c26034408c811d00360f4c0e583690816271c1e2408b89960cec03a8a910e4e0a4c0458ad8823f08e401a40e388d209b2067ca910996033c01c850501c6026c59240e38316038c07ec11f0481038e1138178819f140c28280cf048608ec4f284c8819f2b3431680390a0a3774007864d02ea062c56a80fd0816103c62b80cf06be140453c40cf83162b346ee82af019e3cd4071830481fb14146d8813901fa06b40bcc3a1099105d60ba826d007214142d282411bba17c45de817782d6091a0bac4f100d2044a0aec6951649045e03f8d5f0031022e1158206806b00d404540dd86e60dbc64340cf90c629e203fc477084e074a034c04900fe0a1c01c81390bee215c42d821300d221640f68b1680ff3854024406d80722c5c1048205165638bc5744069883207d4036860680bf27f40e7404991ae02dc02f80491421017e00d806912723aa402f893280d30124571405f962a012602481e900be246c03f86c51276012449980cf00d22412067c007089101fe49d804912663c1c2e385fb1dda241449683dd02b9017e7b580499e0e01243008d4f065e1e74488892d05de017c2ae85cf0426302c2bc8239057a38bc4348d1f022d017e024805f1e0d01267838007120a05d47548939009219e4337869d12760374496858b1a9e1724197833912221f54177807f07ca0eec18e833f019d05d6482893b12361dac783893b0bd6001c15586730dde05d41d889390bf221144968f1d0b5905d61fb893a80d308e411a803110d1001e0ba89250072001c0348233120a235c0bb8939127639b414085310ce61bbc1d8891b1c6624b41f285ac82eb05dc1d5893880d305d44998d8d02f205dc49c8007007201a45714179867209220bbc175126600e400382371a81001e46b8179000e05dc0ba8933047e3a9c0534179800e05d47328932800f24ec4738175126600e47838179120a079c6bf8939050e235c00388f482f324ec0ba89331e0e1004496858b080a246c1eb88d70a6e2e320bbc175126636340bb81790faa0a4c115807504e62eca0bcc175076d05de0ba893311ce235c0bc89391d5205da0bcc17512663634482893b050200e41fd8eb882ef2044508417582ee05d4482417782ee006c01c8d111ded05de210803903d20ea4492855d127617a41fa8e0502ee1b0c2c0867b0bf6235c2c7890482ef08e40ae890482eb05741f8893a82bb235c60c8430826b39c44c940fb9236130448f409b81f604d404d815d02ee0fdc3df8337115e05d4443417782ba04d404d80fb10fe1ecc19b889306920cbc444415d826a3e0404d413587ae04d4732815d10d904d61eb813501f621b41f88177017e05e444285eb083605f42c285bf1bb6) (q (ReplayFast.packedGroup 6 0x340a34067866e0cc4698806700ee035c6d58c35024a0a4c705816d16b5019e19882ed066e021c56f801b00ce049c06780bf0bea0fcc3d48e18810f0cc400d82ed066e00cc0438067024e046406780bf0a3e03b2043cba900e3011405080cd012500ce023802f001a0caa017c107033500ae175800d02a20242001c07100562d040198aed00062d1c4a78b49005e0c1c5a2402f80562d04017815115ad000e0178ad700662bb40158b4101ee2c2c25082e916860afc5a584530152000c5558b4e805f019401740038a1611ec1c780870d46182c3458003086900be0158b4100662bb401782e916862d2c07c894f0c8e2d1c0008b4e8067054c7478b4b01fe00ac5a082e900662d0a015c02b00e300ec5a6402b859a0414166807100560c0c0518b4480e304145a08071061a2d22038caed168201c40aa8b4e80e32d041818b4500e22d1c5768b411d1e04ba082c4bb12cd03fe27b8b1881f32b5c1898b4881130a4c044828a81d303a45f840df801a127a06ec00d088903360068ccc818b003428340b9801a2cea04ac135007101fe3838571077d01de0068cfa80af157406f402997ba00a417540358012015c03b844500ee07e402880351ec608fa03bc057007200d402b80e5006a01fc03a80770b96172402b80f901fe08fc05c8173051604ac249814e80ff01dc01a80570bf2015203bc03500ae01d40828dbf00a900d602b8075020a002401c8239093e399401a405780ae02ac079405780ee01d405581050716002403f8057071a1654598811680ef02ac03a810501ba09c4004804900fe287c04a87e10a9215dc2ba857b08fe3a9c48c858506da0e640668076812b002403a81050156037403f805701f203fc0ad8117087204dc04a8029003a03ec0158121018904de08280ff026d056e00480ab00ea04141c6807e815701d4082800900f30544011405380120cc419b82eb1ed2014c6e280790159008e5ba8b28803f007c055400f801e008a04cc01f0131034600f80d0806b007c01a4055803e0152049c01f0125055e00f8c0c82a3007c1f7414f803e2fda0a6c00f0749052e00f848681af007c06b413d803e098209bc01f070d04d600f850e8263007c11e412d803e076a093c01f1609046600f8aca8223003c2e6410f803e1fc2081c00f0db903de00f871881df007c32540e9803e28ba072c01f0491038e00f8b9681c3003c19040df801e0b2a06cc01f1e5901ce00f8072803b003c00e40d5803e1f62069c01f0f85033e00f87c08197007c3ef40c7803e1f7205fc01f0f9502d600f87ec8163007c3fc40ad803e0cf2007c01f001d02ae093853103b502860068eb2804b02845ad8453015a2d440128ad9163613dc0558aef032219f4318860905d23b7c5a940ab815a2d440128ad916b60c4c6b78b5905d20e0c1be80aa815b0284012831115b100965ad80ad15de2c6c0c8802501022d42012c0b116b200ec5ae8b5b163613dc0568aef032229745af83750ae2009410880b508660462058c03b16ba2d6c58d84f7015a2bbc0c880b116a20ba40198b52816300ec1868b5c815b02840418b5516b60c0c1838b5116b2253c1748a5d01572d5c5a9800116bd028e00f8f44814300ec5ae409f801a2cec069409182862df2046c00d1d55022607085b280eb007c03a4083803e00ac7a2408186e61192026c46d14d9010e0c983a28077132c006c00902c600ec1758331001a00246d48ac6801b00243c6800d1c76010c2a2804d01020d140464081952204d4207833b00ea00346b78567067600240988bc3068a0a0a026c0431c760b7c040846b1ade280c3f181ef0099020600480ca808738ec16f837b14061f8c0f7804305d20136004800d158e03cc2828b89026636ac041404380120dec021878d1522102c17481a480870b8c004833b001e0d2c1bd8a03099a12ac1ea8123024a037c563403b8012011a006c009001a00ec3908198807700240b1400d8012058c282800d07420024331400d80121e3428285030ba215a42b0839313921324256819b0332037c08e8d5b001a3bf2011c27112f203bc13540218442297a00fc03b0c5a0cec010801f01aa0aec63b401f8076008c19c833b0086038c0268007003e18641f88931066622d447d84d901020d64777406b8fb616fc3334043804218b463b833b0092008401d802306723a140358c72804300ec19c802100860242010c33b0092022401d833900720114071804d004215ec2608af4808700ec3168023008601fc4fb8f79013e02840a780f7061e0d7c12680ab0afa08842f04043866602243168023014615dc2ba85950bae173c175801100ae045c02186d3000a15ea051c3331a620cec024803b0c5a0ce4010835d015a062c10f80a303fe053c08782da815b031c42e40a380760a2c77e878706662e12021c62d0046010c52889f6811300ec19c833b009202fc04480911e12028c49a8449120d028e79883e105022f22044c03b06720cec02c83b3009900ee3168023067604f406c80b1019e02b4072802105ea2cc41b0803b029e022405140e58c5a2d34056c0ad0676001c19c862d0162033c27b84c101da2d2a056c3390c5a03640568b28816303940c580e9031203641208225066618b40118339067600e46c48b2905fa0c0c590830d01620572074c18b03123a3c6c481110a7903960c581890046) (ReplayFast.packedGroup 6 0x15746fb834b0a76018408686f3096501861a584c302460f3a015c1410c02356c11c8039001200ac594405f800227da02ec04911c2242c48e88f101b6245a02dc1cd007d0086095802080b301445944023801a0f5c01d8023001600041c6401980760064594400d80b60004197803b00b6003420281170872101402e81a4801b00ec006805b165201641d88046801b017402c80b1001a269c1a489b080bb17e4422813b08520cbc031803b1d52016402d80011652011c1b980bb12ea3214177898680b3016c6c68009165200ac731805b1b1a0024594854900b2014400c85331655016e02b8d8d0c0200e411c893d1a9e0ec448f405589822ca2002c00500a9016600280fa800f00140034049800a012202bc00502ad014e002814e80a3001415d404f800a2a7a025c005012901060028108807f00140724037800a0162016c00501c5007e0028602803b00144ac4015800a2572007c00512c5003600289d68003003c00a8001001a2b52000c30b002a000459181711641000600082e9163d000600e8b2700022caa00ec015001a007456a80c302e22c8a00ec00508da00541c1804909820ba458f8367067e0e3c0a689b4801b29740064015897601e456a831316490036002803700120034594804b01f5003601b80090cb20ba401a8041002a0cbc00f802d001a2f043ca805712fd0036168803700120ba401a8041002a0cbc016800d06fa02bc07087950221003600a832f006e196400f803f001900560028037006a01d4174802d015a35fc09d804f1d5210143478ced1c4a0d0400a801c809f001401b8035015a35fc0048b290082011c025c3751655011e0028049135603d41a480b480832ca459585a3004900fe01b80090156021201ec211165500de01e81530afe27f401b403d8cb22fe201bce8f023d006600281ce802f005c00c80338c02353c0534019800a006402480170076055c2608f1f00b23aa405340198032005c002803b165200bc02484c101aa0d2419789128033001401d8b29002e35fc6c6802b006a073c00c80d51cca10141158b0c8033001401d8b290982012200bc03b002e004400c8033000a2ca401580408067001401d801116523a14017870507ae0e2a017c005189d00ae0028235047200c454f401f806a0d7a00cc005009200ec00b80110cb22ca41748e8509820ea4494819502d5005e00c8039008e15fc00c80170076007c15a82b317ae172408d838b116e3d8200fc005000e01640ab84c11cf900660028018802f001400b801980762ca42bf805e802f00e4023801701b20e2a00bc57f002e017401d8a550339005e002800700760e2c201819d015a0c8c030801f0ebe04b2008c00501a20152007c03b1651003646c83b31315002e0568005801602e400285cb0bfe0062002c0b9011a002c0068133066e0ba4007800510ce13c400b811300d23e2a007c33709be0234002818b1eaa19747b08103006d003600680050072004400789f680230cc400840178072026c4a04011800a058c00284f10022359400b8139019a01bc272818b00b601a4435812904820eac7bf4017817200440028d3100720bb400c84d109c601bc00b818b0216215442f885d0262013c18f4011800a0034698803905da13c40178243047617dc2af85d705f6004402d8dab002e027c09e885f029600ac42e402f800a00e417680cd09c6029c00b4019800a090c2fb8018805709fc0754019946a090a00bc8b1119a01f4069400f83f20014005824300ea002c01a8e148017058c002c005001607e419b8b0680170014005802d011a014400c8075001e0df40808399018201ca007c0050032066c01a807500a2003c0468ced073e00140fc80df01ba0b8400b400f800a00bc0028075001e0014005833100a2041c002808d006a33b41cf8ca90d1e385401680b9032e028c0b48ddb000a00d401681f900ca02e407780e91b560262007c00b06fa003c2028005006a29740fc808d00a20e6400c835f0f3500660838004801f00140288052801703cc002c005000600f419b804b001e002c002800d06620064698871703262e7200cc00b0065003e0028077007a0b82005c0470cb2001401e8b8f00ee08fa002c00d00e22ca4007800b00e2001400c847b1746001423d82e90616323200cc005001e002c03884f115aa062422984970daa18e454c865906162ffa007c00f0cb2002a007c00b05d20cc40cb802b066e02e400780c502921394008818717163d8a007c00b05d20cc40cb8337011a17dc5838f61176a39cc08a400b80e200fc198802b066e0034175800b032e021c14e400b805601c401f8331066e003400584e505f603340508b31011e006411f800f10a5002e0158071007e0cc46988337011a003400580111a4e10dc21c846f0e220bdc64780671a6a021e007801880cf002c01f802b00e202e4693843b08de039c0478a47056d00fe0388033801a27da015c0711631005e0da8841021d003e19883c105fe023c2034005800a0144015400595be0cc400680051a62051a002c087062200141748b64800b021c1898b77010e050c1758331000a0cdc0338d65006605c401f840305a20be417b89d3002e11042238091047208dc2fb81b9113e003c5ad4091866e3d840468398807f0cc401f8647001616542a582fa807f2c1c631803e810f00345be406780ce))) (q (q (ReplayFast.packedGroup 5 0x2ca458e8303002e2c8404188f91652002c1978024803f1bec1948029003e1682005c00b00bd0036231800c805f06dc01f40239c8e0032000c00115d100860008afa802705cc00640018002004c02040018002003a009c0210322004a000c153033601040008012802b0c4456a40018082081402480090002005427b8b16804308140008b16802b000416c40139f060006000815300460084000c013002a054c0cd8031002600540a9819b005e35fc0088000805f004c0a9819b00821dd40cb82b1055e067c14380170ea5004e009802f004e08ea010c0270039004e010801502a6066c0cb8013006a00ca009c0a5043e146c236804d157215342bb857b002613ac2b1403382a6066c020803d0022022405d802c806311b411c8a6c804b01242608046802b0054010c0410416009200ec0fd001d005600e8031004200cc53681d7002900ce010801d0062146c013857d0a46265c00983290af5009e10f80148043007401d81530062117428d80270312065c0ac80a51c4618bc31b824504aa190434280330a920d841bb82af00b200840648011028a2e0c59481a318a900ce0a981971572004c059851b01e215ea018c15f005f054c011ce8f001d002e1c6800a80430abc01082b10df6146c3138153032e08cc05281650c25007600e8081031200e401e8040803b01041088b688033011402d40158316003e01d8039009d0036020800d017622e2006c00d001e00cc020400d802a22d404b800d10aa22fc04583a911750056152800f918a012401d84c100c100360c4800d0312003c01c8018801f15b40c48015001e1bdc3b4807a802b005400783b3018e13fc4a84015801e0ecc00a400f8ada062400783ab003a000c120817b1ca9003e0c4803b001e00e402a400f801e032c27f832f12a500360068855006208d40b1400d807200ec594800d009200bc0678855017a19e430d84c1013a209a006c049004600e4006803b00a9008e024803900762ca4260802f007225840118825104d008e4b080230e09018601f8b28809f013c594402f807600e40178b2880b30a1c03a4051816e01060248051065e233403088db00b2014402088cb1cca0ffc6bf82710b89018602c80510082232c73283ff0c02353c197802b11b2236c416807f1061016646780510082232c0158aa6808300ec152804100b1014612388db00a2235402480631af2018446586b90dde0194392823904e205842d8406580c2232c2fd88d50092018c01c806b0a522fcc4ef406380ca2352030c06303ee018c1eb82a5048e2a1446788d5075223441dc8eed00c21664145406587e2236a031c04901a6078c38288d480c3) (ReplayFast.packedGroup 3 0x1c0078009000300e403680010086062a004c163000f00240058007076624f2005c005001208e42fd800707521b144944009926e001e024803b0006004402a40058082001400380391c5e2cac10480091b12377400e802705b500260028162800f001401c8000800b00240178003000e001432c800c800b002401780410006001c11f804b023a04940098045004600dc00283b1005a005c064801f032d001e004800300ae00ec003800b0cb20052005c057000e002c0c9801589820082005c00500a6006408e812b179604fc0cb80f70b350026000865900060024594800b1556005458e400b8082000432c80030012)) (q (ReplayFast.packedGroup 1 0x1040028001001d00160018007000a002c0048041046639941eb832f00a2006c3ce8d4f0a9e02ec02e400b800e18040024009800e00ac00240078082) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24060 : (runProg 6 (evenMask 217) (s24060,get4 s24060 0) p24060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h10 h12 h22 h38 h44 h68 h76 h86 h88 h90 h100 h102 h104 h108 h116 h126
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u11 := (R u44 (R u12 (R u10 Z569 10) 12) 44)
  have u16 := (R u44 (R u12 (R u10 Z578 10) 12) 44)
  have u4 := (R u44 (R u12 (R u10 Z580 10) 12) 44)
  have u28 := (R u44 (R u12 (R u10 Z581 10) 12) 44)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24060 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z5065,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u10 Z1294 10),(R (R Z5992 u4 4) u68 68),(R u10 Z1294 10),(R u10 Z1294 10)⟩,⟨Z2378,(R Z7213 u88 88),Z2378,Z2378⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z320 15),Z5262,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1513,Z6447,Z1513,Z1513⟩,⟨(R u49 Z2610 49),(R Z7520 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3633⟩,⟨⟨Z712,(R (R Z5368 u22 22) u86 86),Z712,Z712⟩,⟨(R u38 Z1929 38),(R (R Z6769 u4 4) u68 68),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2885 u40 40),(R Z7812 u116 116),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3873⟩,⟨⟨Z965,(R Z5573 u90 90),Z965,Z965⟩,⟨Z2170,(R (R Z6883 u4 4) u68 68),Z2170,Z2170⟩,(R (R Z3122 u108 108) u116 116),Z4426⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z5086 u22 22) u86 86),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1370,(R (R Z6022 u4 4) u68 68),Z1370,Z1370⟩,⟨Z2454,Z7246,Z2454,Z2454⟩,Z3420⟩,⟨⟨(R u104 Z394 104),Z5303,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6562,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2707 49),(R Z7577 u28 28),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3697⟩,⟨⟨(R u79 Z746 79),(R (R Z5403 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2002 u40 40),(R (R (R Z6798 u4 4) u68 68) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u113 Z2955 113),Z4018⟩,⟨⟨(R Z1046 u22 22),Z5745,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2241,(R Z6949 u88 88),Z2241,Z2241⟩,Z3194,Z4722⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5173,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6170,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2530 113),Z7296,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3517⟩,⟨⟨(R u79 Z550 79),(R (R Z5324 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6670,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u38 Z2767 38),(R Z7648 u28 28),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3763⟩,⟨⟨(R u79 Z794 79),(R Z5420 u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2084,(R (R (R Z6819 u4 4) u28 28) u68 68),Z2084,Z2084⟩,Z2994,Z4239⟩,⟨⟨Z1168,Z5850,Z1168,Z1168⟩,⟨Z2326,Z6984,Z2326,Z2326⟩,(R u63 Z3239 63),(R (R Z4784 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5201 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1490,Z6286,Z1490,Z1490⟩,⟨(R u49 Z2549 49),Z7467,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3575⟩,⟨⟨(R u79 Z647 79),(R (R Z5345 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u100 Z1798 100),(R (R Z6729 u4 4) u68 68),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2840 127),Z7710,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3828⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z5505 u126 126),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z2136,(R (R Z6840 u4 4) u68 68),Z2136,Z2136⟩,(R u127 Z3056 127),(R (R Z4294 u22 22) u86 86)⟩,⟨⟨Z1201,(R (R Z5962 u4 4) u68 68),Z1201,Z1201⟩,⟨Z2354,Z7033,Z2354,Z2354⟩,(R u127 Z3261 127),(R Z4815 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5072 u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u10 Z1298 10),(R (R Z5998 u4 4) u68 68),(R u10 Z1298 10),(R u10 Z1298 10)⟩,⟨(R Z2396 u102 102),Z7223,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3320⟩,⟨⟨(R u79 Z335 79),Z5285,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6456 u28 28),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2635 113),(R Z7529 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3642⟩,⟨⟨(R Z719 u74 74),(R (R (R Z5372 u22 22) u86 86) u126 126),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u38 Z1933 38),(R (R Z6778 u4 4) u68 68),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2912,(R Z7849 u116 116),Z2912,Z2912⟩,Z3879⟩,⟨⟨Z970,(R Z5581 u90 90),Z970,Z970⟩,⟨(R (R Z2186 u74 74) u108 108),Z6909,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,(R u63 Z3126 63),Z4530⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5103 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1382,(R (R Z6027 u4 4) u68 68),Z1382,Z1382⟩,⟨(R Z2503 u108 108),(R Z7254 u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3460⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z5308,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R (R Z1629 u16 16) u28 28),Z6578,(R (R Z1629 u16 16) u28 28),(R (R Z1629 u16 16) u28 28)⟩,⟨(R u113 Z2731 113),Z7587,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3706⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5407 u22 22) u86 86) u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2009 104),(R (R (R Z6804 u4 4) u68 68) u88 88),(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z2965,Z4034⟩,⟨⟨Z1064,Z5819,Z1064,Z1064⟩,⟨(R u44 (R u12 Z2249 12) 44),(R (R Z6956 u88 88) u116 116),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,Z3198,Z4753⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5177 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1454,(R Z6188 u28 28),Z1454,Z1454⟩,⟨(R u113 Z2536 113),Z7321,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3536⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5328 u22 22) u86 86) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6703 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7665 u28 28),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3771⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5430 u90 90) u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2108,(R (R (R Z6825 u4 4) u28 28) u68 68),Z2108,Z2108⟩,(R (R Z3014 u90 90) u126 126),(R (R Z4256 u22 22) u86 86)⟩,⟨⟨(R Z1177 u88 88),Z5858,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2330,Z6991,Z2330,Z2330⟩,(R u127 Z3249 127),(R (R Z4788 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z5205 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1495,Z6326,Z1495,Z1495⟩,⟨(R u113 Z2573 113),(R Z7487 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3589⟩,⟨⟨(R u79 Z659 79),(R (R Z5350 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R (R Z6750 u4 4) u68 68) u88 88),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u127 Z2849 127),Z7732,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3832⟩,⟨⟨Z917,(R Z5536 u90 90),Z917,Z917⟩,⟨(R u10 Z2143 10),(R (R Z6847 u4 4) u68 68),(R u10 Z2143 10),(R u10 Z2143 10)⟩,(R u127 Z3063 127),(R (R Z4300 u22 22) u86 86)⟩,⟨⟨(R Z1208 u22 22),(R (R Z5970 u4 4) u68 68),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2358,(R Z7174 u88 88),Z2358,Z2358⟩,(R u63 Z3267 63),(R Z4858 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5076 u22 22) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u10 Z1308 10),(R (R Z6008 u4 4) u68 68),(R u10 Z1308 10),(R u10 Z1308 10)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7227 u28 28),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3372⟩,⟨⟨Z349,Z5294,Z349,Z349⟩,⟨(R (R (R Z1551 u86 86) u90 90) u126 126),(R Z6488 u28 28),(R (R (R Z1551 u86 86) u90 90) u126 126),(R (R (R Z1551 u86 86) u90 90) u126 126)⟩,⟨Z2665,(R Z7544 u88 88),Z2665,Z2665⟩,Z3651⟩,⟨⟨(R Z723 u74 74),(R (R Z5394 u22 22) u86 86),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u38 Z1943 38),(R (R Z6785 u4 4) u68 68),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u49 Z2932 49),Z3883⟩,⟨⟨Z983,Z5661,Z983,Z983⟩,⟨(R u44 Z2197 44),Z6916,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u127 Z3162 127),(R Z4550 u126 126)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z5110 u90 90),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1393,Z6042,Z1393,Z1393⟩,⟨(R u49 Z2514 49),Z7270,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3489⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5313 u22 22) u86 86) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1645,Z6615,Z1645,Z1645⟩,⟨(R u113 Z2739 113),(R Z7631 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3739⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5411 u22 22) u86 86) u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z6809 u4 4) u68 68),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,Z2978,(R Z4134 u90 90)⟩,⟨⟨(R Z1072 u86 86),(R Z5837 u126 126),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6967,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,Z3202,(R (R Z4768 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5186 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1470,(R Z6222 u116 116),Z1470,Z1470⟩,⟨Z2541,Z7397,Z2541,Z2541⟩,Z3547⟩,⟨⟨(R u15 Z620 15),(R (R (R Z5334 u22 22) u86 86) u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u100 Z1752 100),(R (R Z6715 u4 4) u68 68),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2806,(R Z7687 u28 28),Z2806,Z2806⟩,Z3794⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5484,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2116,(R (R Z6829 u4 4) u68 68),Z2116,Z2116⟩,Z3018,(R (R Z4270 u22 22) u86 86)⟩,⟨⟨Z1187,(R Z5865 u126 126),Z1187,Z1187⟩,⟨Z2344,Z7000,Z2344,Z2344⟩,(R u127 Z3253 127),(R (R Z4794 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z295 u102 102),Z5218,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1500,(R Z6359 u88 88),Z1500,Z1500⟩,⟨(R u113 Z2577 113),(R Z7499 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3614⟩,⟨⟨(R u10 Z688 10),(R (R Z5356 u22 22) u86 86),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u38 Z1874 38),(R (R Z6754 u4 4) u68 68),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2859,Z7755,Z2859,Z2859⟩,Z3848⟩,⟨⟨Z940,(R Z5560 u90 90),Z940,Z940⟩,⟨(R u44 Z2150 44),(R (R Z6861 u4 4) u68 68),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u44 Z3085 44),(R (R Z4304 u22 22) u86 86)⟩,⟨⟨Z1259,(R (R (R Z5976 u4 4) u68 68) u88 88),Z1259,Z1259⟩,⟨(R u38 Z2362 38),Z7180,(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u63 Z3272 63),Z4892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5082 u22 22) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1363 u28 28),(R (R (R Z6018 u4 4) u68 68) u116 116),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7238,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3395⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z5299,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6546,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2671 u36 36),(R Z7563 u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3683⟩,⟨⟨(R u79 Z742 79),(R (R Z5399 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1977,(R (R (R (R Z6794 u4 4) u28 28) u68 68) u88 88),Z1977,Z1977⟩,(R u113 Z2946 113),(R (R Z3986 u22 22) u86 86)⟩,⟨⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z5735,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R Z2236 u108 108),Z6944,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3166 127),Z4654⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5137 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1438,Z6070,Z1438,Z1438⟩,⟨(R u113 Z2526 113),Z7289,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3496⟩,⟨⟨(R u12 (R u10 Z472 10) 12),(R (R Z5320 u22 22) u86 86),(R u12 (R u10 Z472 10) 12),(R u12 (R u10 Z472 10) 12)⟩,⟨(R Z1656 u88 88),Z6660,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2750,(R (R Z7640 u28 28) u116 116),Z2750,Z2750⟩,Z3759⟩,⟨⟨(R u79 Z787 79),(R (R Z5415 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R (R Z6815 u4 4) u68 68) u116 116),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,Z2986,(R (R Z4191 u22 22) u86 86)⟩,⟨⟨Z1130,(R Z5846 u126 126),Z1130,Z1130⟩,⟨Z2300,(R Z6978 u28 28),Z2300,Z2300⟩,(R u63 Z3234 63),Z4780⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5195 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1480,Z6242,Z1480,Z1480⟩,⟨(R u49 Z2545 49),(R Z7450 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3555⟩,⟨⟨(R u15 Z632 15),(R (R (R Z5338 u22 22) u86 86) u90 90),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1783,(R (R Z6720 u4 4) u68 68),Z1783,Z1783⟩,⟨(R u63 Z2815 63),Z7695,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3813⟩,⟨⟨(R Z887 u22 22),Z5496,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2131,(R (R Z6835 u4 4) u68 68),Z2131,Z2131⟩,(R u127 Z3045 127),(R (R Z4286 u22 22) u86 86)⟩,⟨⟨Z1191,(R (R Z5874 u4 4) u68 68),Z1191,Z1191⟩,⟨Z2349,Z7015,Z2349,Z2349⟩,(R u127 Z3257 127),(R (R (R Z4798 u22 22) u86 86) u126 126)⟩⟩,⟨⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z5234 u90 90) u126 126),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1506,Z6406,Z1506,Z1506⟩,⟨(R u49 Z2596 49),(R (R Z7511 u28 28) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3618⟩,⟨⟨Z705,(R (R (R Z5362 u22 22) u86 86) u126 126),Z705,Z705⟩,⟨(R Z1919 u102 102),(R (R (R Z6761 u4 4) u68 68) u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2880 u40 40),Z7765,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3860⟩,⟨⟨Z951,(R Z5567 u90 90),Z951,Z951⟩,⟨(R u10 Z2155 10),(R (R Z6879 u4 4) u68 68),(R u10 Z2155 10),(R u10 Z2155 10)⟩,(R (R Z3118 u108 108) u116 116),(R (R Z4308 u22 22) u86 86)⟩,⟨⟨(R Z1285 u90 90),(R (R (R Z5984 u4 4) u28 28) u68 68),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u38 Z2366 38),(R (R Z7203 u28 28) u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u127 Z3296 127),(R Z4903 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5066,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1295,(R (R Z5994 u4 4) u68 68),Z1295,Z1295⟩,⟨Z2381,(R Z7214 u88 88),Z2381,Z2381⟩,(R Z3316 u126 126)⟩,⟨⟨(R u79 Z328 79),Z5263,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1516,Z6448,Z1516,Z1516⟩,⟨(R u113 Z2632 113),(R Z7521 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3637⟩,⟨⟨Z713,(R (R Z5369 u22 22) u86 86),Z713,Z713⟩,⟨(R u38 Z1930 38),(R (R Z6771 u4 4) u68 68),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u104 Z2888 104),Z7813,(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3874⟩,⟨⟨Z966,(R (R Z5576 u90 90) u126 126),Z966,Z966⟩,⟨Z2179,(R Z6903 u88 88),Z2179,Z2179⟩,(R (R Z3123 u108 108) u116 116),Z4454⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5087 u22 22) u86 86) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1371,(R (R Z6023 u4 4) u68 68),Z1371,Z1371⟩,⟨(R (R Z2478 u16 16) u40 40),Z7247,(R (R Z2478 u16 16) u40 40),(R (R Z2478 u16 16) u40 40)⟩,Z3452⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z5304,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6563,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2718 49),Z7580,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3699⟩,⟨⟨(R u79 Z747 79),(R (R Z5404 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2004 104),(R (R (R Z6800 u4 4) u68 68) u88 88),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u113 Z2956 113),Z4022⟩,⟨⟨(R Z1048 u22 22),Z5748,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2243 44),(R Z6950 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3195,(R Z4730 u126 126)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z5174,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R (R Z1446 u76 76) u90 90),Z6174,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2531 113),(R Z7307 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3519⟩,⟨⟨(R u79 Z551 79),(R (R Z5325 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6672,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2775 u22 22),(R (R Z7649 u28 28) u116 116),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3764⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5424 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2104,(R (R (R Z6820 u4 4) u28 28) u68 68),Z2104,Z2104⟩,Z3005,Z4242⟩,⟨⟨Z1171,Z5853,Z1171,Z1171⟩,⟨Z2327,Z6988,Z2327,Z2327⟩,(R u63 Z3244 63),(R (R (R Z4785 u22 22) u86 86) u90 90)⟩⟩,⟨⟨⟨Z244,(R (R Z5202 u22 22) u86 86),Z244,Z244⟩,⟨Z1491,Z6290,Z1491,Z1491⟩,⟨(R u49 Z2550 49),Z7477,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3577⟩,⟨⟨(R u79 Z648 79),(R (R Z5347 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 Z1799 100),(R (R Z6730 u4 4) u68 68),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2841 127),Z7711,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3829⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R Z5507 u126 126),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u44 Z2138 44),(R (R Z6844 u4 4) u68 68),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u127 Z3057 127),(R (R Z4297 u22 22) u86 86)⟩,⟨⟨Z1202,(R (R Z5963 u4 4) u68 68),Z1202,Z1202⟩,⟨Z2355,(R Z7034 u116 116),Z2355,Z2355⟩,(R u127 Z3263 127),(R Z4819 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5073 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u10 Z1305 10),(R (R Z6000 u4 4) u68 68),(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨(R (R Z2398 u102 102) u126 126),(R Z7224 u116 116),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,Z3324⟩,⟨⟨(R u79 Z340 79),Z5288,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u126 126),(R Z6464 u28 28),(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R (R Z1548 u86 86) u90 90) u126 126)⟩,⟨(R u113 Z2636 113),(R Z7530 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3644⟩,⟨⟨(R Z720 u74 74),(R (R Z5390 u22 22) u86 86),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u38 Z1934 38),(R (R (R Z6781 u4 4) u28 28) u68 68),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2920 49),(R Z7850 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3880⟩,⟨⟨Z971,(R (R Z5583 u90 90) u126 126),Z971,Z971⟩,⟨(R (R Z2188 u74 74) u108 108),Z6913,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,(R u63 Z3127 63),Z4538⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5104 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1389,(R (R Z6028 u4 4) u68 68),Z1389,Z1389⟩,⟨(R u49 Z2509 49),Z7255,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3465⟩,⟨⟨(R u65 Z446 65),(R Z5309 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1630 u16 16),(R Z6590 u116 116),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2732 113),(R Z7627 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3729⟩,⟨⟨(R u79 Z751 79),(R (R Z5408 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2013 104),(R (R (R Z6805 u4 4) u68 68) u88 88),(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z2966,Z4038⟩,⟨⟨Z1065,(R Z5822 u126 126),Z1065,Z1065⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z6957 u88 88),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,Z3199,(R Z4754 u90 90)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5178,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1464,Z6190,Z1464,Z1464⟩,⟨(R u113 Z2537 113),Z7343,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3542⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5329 u22 22) u86 86) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6706 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u126 126),(R Z7683 u28 28),(R (R (R Z2803 u86 86) u102 102) u126 126),(R (R (R Z2803 u86 86) u102 102) u126 126)⟩,Z3773⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5460,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2110,(R (R (R (R Z6826 u4 4) u28 28) u68 68) u116 116),Z2110,Z2110⟩,(R Z3015 u90 90),(R (R (R Z4258 u22 22) u86 86) u90 90)⟩,⟨⟨(R Z1179 u88 88),(R Z5859 u126 126),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2338,Z6993,Z2338,Z2338⟩,(R u127 Z3250 127),(R (R Z4791 u22 22) u86 86)⟩⟩,⟨⟨⟨Z275,(R (R Z5206 u22 22) u86 86),Z275,Z275⟩,⟨Z1496,Z6342,Z1496,Z1496⟩,⟨(R u113 Z2574 113),(R (R Z7489 u28 28) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3593⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5351 u22 22) u86 86) u126 126),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116),(R (R Z6751 u4 4) u68 68),(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116),(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116)⟩,⟨(R u127 Z2850 127),Z7744,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3841⟩,⟨⟨Z922,(R Z5538 u90 90),Z922,Z922⟩,⟨(R u10 Z2145 10),(R (R (R Z6853 u4 4) u68 68) u116 116),(R u10 Z2145 10),(R u10 Z2145 10)⟩,Z3068,(R (R Z4301 u22 22) u86 86)⟩,⟨⟨Z1235,(R (R Z5972 u4 4) u68 68),Z1235,Z1235⟩,⟨(R u38 Z2359 38),(R Z7176 u28 28),(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u63 Z3268 63),Z4879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5077 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1310 u28 28),(R (R Z6014 u4 4) u68 68),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7228 u28 28),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3378⟩,⟨⟨Z353,Z5295,Z353,Z353⟩,⟨(R (R (R Z1552 u86 86) u90 90) u126 126),(R Z6492 u28 28),(R (R (R Z1552 u86 86) u90 90) u126 126),(R (R (R Z1552 u86 86) u90 90) u126 126)⟩,⟨(R Z2668 u36 36),(R Z7545 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3672⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5396 u22 22) u86 86) u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1944 38),(R (R (R Z6790 u4 4) u68 68) u116 116),(R u38 Z1944 38),(R u38 Z1944 38)⟩,Z2935,Z3884⟩,⟨⟨Z998,(R Z5662 u126 126),Z998,Z998⟩,⟨Z2229,Z6921,Z2229,Z2229⟩,(R u127 Z3163 127),Z4622⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5112 u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1425,Z6050,Z1425,Z1425⟩,⟨(R u49 Z2515 49),Z7271,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3491⟩,⟨⟨(R u65 Z452 65),(R (R Z5315 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1653 u88 88),Z6622,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2743 113),Z7632,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3741⟩,⟨⟨(R u79 Z755 79),(R (R Z5412 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R Z6810 u4 4) u68 68),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,Z2981,Z4146⟩,⟨⟨(R Z1074 u86 86),Z5839,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z6971 u28 28),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,Z3203,Z4777⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5189 u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1471,Z6230,Z1471,Z1471⟩,⟨(R u49 Z2542 49),(R Z7400 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3550⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5335 u22 22) u86 86) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u100 Z1753 100),(R (R Z6716 u4 4) u68 68),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u63 Z2808 63),Z7689,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3797⟩,⟨⟨Z864,(R Z5487 u126 126),Z864,Z864⟩,⟨Z2121,(R (R Z6830 u4 4) u68 68),Z2121,Z2121⟩,(R u63 Z3024 63),(R (R Z4271 u22 22) u86 86)⟩,⟨⟨Z1188,Z5869,Z1188,Z1188⟩,⟨Z2345,Z7012,Z2345,Z2345⟩,(R u127 Z3254 127),(R (R Z4795 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z296 u86 86) u102 102),(R Z5227 u90 90),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1501,(R Z6362 u88 88),Z1501,Z1501⟩,⟨(R Z2593 u116 116),(R (R Z7502 u28 28) u88 88),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3615⟩,⟨⟨(R u10 Z689 10),(R (R Z5359 u22 22) u86 86),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u38 Z1879 38),(R (R Z6755 u4 4) u68 68),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2860,Z7758,Z2860,Z2860⟩,Z3854⟩,⟨⟨Z948,(R Z5561 u90 90),Z948,Z948⟩,⟨(R u44 (R u10 Z2151 10) 44),(R (R (R Z6871 u4 4) u68 68) u116 116),(R u44 (R u10 Z2151 10) 44),(R u44 (R u10 Z2151 10) 44)⟩,(R Z3093 u28 28),(R (R Z4305 u22 22) u86 86)⟩,⟨⟨Z1260,(R (R Z5978 u4 4) u68 68),Z1260,Z1260⟩,⟨(R u38 Z2363 38),Z7189,(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u63 Z3273 63),Z4894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5083 u22 22) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1364 u11 11) u28 28),(R (R (R Z6019 u4 4) u68 68) u116 116),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7240,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3397⟩,⟨⟨(R (R (R Z378 u4 4) u16 16) u40 40),Z5300,(R (R (R Z378 u4 4) u16 16) u40 40),(R (R (R Z378 u4 4) u16 16) u40 40)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6548,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2673 u36 36),(R (R Z7564 u88 88) u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3684⟩,⟨⟨(R u79 Z743 79),(R (R Z5400 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1998 u40 40),(R (R (R Z6795 u4 4) u68 68) u88 88),(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u113 Z2947 113),(R (R Z3988 u22 22) u86 86)⟩,⟨⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R Z5737 u126 126),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R Z2237 u108 108),(R Z6946 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R Z3175 u126 126),(R Z4670 u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5145,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6094,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2527 113),(R Z7290 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3498⟩,⟨⟨(R u12 (R u10 Z475 10) 12),(R (R Z5321 u22 22) u86 86),(R u12 (R u10 Z475 10) 12),(R u12 (R u10 Z475 10) 12)⟩,⟨(R Z1657 u88 88),(R Z6662 u116 116),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2753,(R Z7641 u28 28),Z2753,Z2753⟩,Z3760⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5416 u22 22) u86 86) u126 126),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z6816 u4 4) u68 68),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,Z2989,(R (R Z4192 u22 22) u86 86)⟩,⟨⟨Z1141,Z5847,Z1141,Z1141⟩,⟨Z2316,(R (R Z6979 u28 28) u116 116),Z2316,Z2316⟩,(R u63 Z3235 63),Z4781⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5196 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1481,(R Z6246 u28 28),Z1481,Z1481⟩,⟨(R u49 Z2546 49),Z7451,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3557⟩,⟨⟨(R u15 Z634 15),(R (R (R (R Z5339 u22 22) u86 86) u90 90) u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1786 u36 36),(R (R Z6721 u4 4) u68 68),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2826 63),Z7696,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3823⟩,⟨⟨Z888,Z5497,Z888,Z888⟩,⟨Z2133,(R (R (R Z6836 u4 4) u68 68) u116 116),Z2133,Z2133⟩,(R u127 Z3049 127),(R (R Z4288 u22 22) u86 86)⟩,⟨⟨Z1192,(R (R Z5954 u4 4) u68 68),Z1192,Z1192⟩,⟨(R u38 Z2350 38),Z7025,(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3258 127),(R Z4799 u90 90)⟩⟩,⟨⟨⟨Z300,Z5243,Z300,Z300⟩,⟨Z1507,Z6410,Z1507,Z1507⟩,⟨(R u49 Z2597 49),(R Z7512 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3619⟩,⟨⟨Z706,(R (R Z5365 u22 22) u86 86),Z706,Z706⟩,⟨(R Z1920 u102 102),(R (R Z6762 u4 4) u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2882 u40 40),(R Z7766 u116 116),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3861⟩,⟨⟨Z960,(R Z5568 u90 90),Z960,Z960⟩,⟨(R u10 Z2156 10),(R (R Z6880 u4 4) u68 68),(R u10 Z2156 10),(R u10 Z2156 10)⟩,(R Z3119 u116 116),(R (R (R Z4310 u22 22) u86 86) u126 126)⟩,⟨⟨(R Z1286 u90 90),(R (R Z5986 u4 4) u68 68),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2367,(R Z7204 u88 88),Z2367,Z2367⟩,(R u127 Z3297 127),(R (R Z5057 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5069,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u10 Z1296 10),(R (R Z5995 u4 4) u68 68),(R u10 Z1296 10),(R u10 Z1296 10)⟩,⟨Z2387,(R Z7215 u28 28),Z2387,Z2387⟩,Z3317⟩,⟨⟨(R u79 Z331 79),Z5264,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1519,(R Z6452 u28 28),Z1519,Z1519⟩,⟨(R u113 Z2633 113),(R Z7523 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3639⟩,⟨⟨Z717,(R (R Z5370 u22 22) u86 86),Z717,Z717⟩,⟨(R u38 Z1931 38),(R (R (R Z6776 u4 4) u68 68) u116 116),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u104 Z2899 104),Z7817,(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3875⟩,⟨⟨Z967,(R Z5577 u90 90),Z967,Z967⟩,⟨(R (R Z2184 u74 74) u108 108),Z6906,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,Z3124,Z4458⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z5091,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1375,(R (R Z6024 u4 4) u68 68),Z1375,Z1375⟩,⟨(R u104 Z2494 104),Z7249,(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3456⟩,⟨⟨Z406,(R Z5306 u126 126),Z406,Z406⟩,⟨Z1606,Z6566,Z1606,Z1606⟩,⟨(R u49 Z2719 49),Z7584,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3703⟩,⟨⟨(R u79 Z748 79),(R (R Z5405 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2006 104),(R (R (R Z6802 u4 4) u68 68) u88 88),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u113 Z2958 113),Z4026⟩,⟨⟨Z1049,(R Z5751 u126 126),Z1049,Z1049⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z6951 u88 88),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,Z3196,Z4751⟩⟩,⟨⟨⟨Z194,Z5175,Z194,Z194⟩,⟨Z1447,(R Z6178 u88 88),Z1447,Z1447⟩,⟨(R u113 Z2533 113),(R Z7309 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3521⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5326 u22 22) u86 86) u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6695,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z7650 u28 28),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,Z3765⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5427 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2105,(R (R (R Z6821 u4 4) u28 28) u68 68),Z2105,Z2105⟩,(R Z3012 u126 126),(R Z4250 u126 126)⟩,⟨⟨Z1174,Z5855,Z1174,Z1174⟩,⟨Z2328,(R Z6989 u116 116),Z2328,Z2328⟩,(R u63 Z3247 63),(R (R Z4786 u22 22) u86 86)⟩⟩,⟨⟨⟨Z247,(R (R Z5203 u22 22) u86 86),Z247,Z247⟩,⟨Z1493,(R Z6304 u28 28),Z1493,Z1493⟩,⟨(R u49 Z2551 49),Z7484,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3578⟩,⟨⟨(R u79 Z656 79),(R (R Z5348 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1800 100),(R (R Z6748 u4 4) u68 68),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2846 127),Z7728,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3830⟩,⟨⟨(R Z914 u90 90),(R (R Z5531 u90 90) u126 126),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u44 Z2139 44),(R (R (R Z6845 u4 4) u68 68) u116 116),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u127 Z3061 127),(R (R Z4298 u22 22) u86 86)⟩,⟨⟨(R Z1203 u22 22),(R (R Z5964 u4 4) u68 68),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u38 Z2356 38),(R Z7035 u116 116),(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u63 Z3265 63),(R Z4823 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5074 u22 22) u86 86) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1306,(R (R Z6006 u4 4) u68 68),Z1306,Z1306⟩,⟨(R (R Z2399 u102 102) u126 126),Z7225,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,Z3327⟩,⟨⟨(R u79 Z343 79),(R Z5291 u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z6472 u28 28),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨Z2652,(R Z7531 u88 88),Z2652,Z2652⟩,Z3647⟩,⟨⟨Z721,(R (R Z5391 u22 22) u86 86),Z721,Z721⟩,⟨(R u38 Z1941 38),(R (R Z6783 u4 4) u68 68),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2921 49),Z7851,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3881⟩,⟨⟨Z974,Z5634,Z974,Z974⟩,⟨Z2189,(R Z6914 u116 116),Z2189,Z2189⟩,(R u63 Z3128 63),Z4542⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5107 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1390,Z6034,Z1390,Z1390⟩,⟨(R u49 Z2510 49),Z7268,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3467⟩,⟨⟨(R u65 Z447 65),Z5310,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1631 u16 16) u28 28),Z6595,(R (R Z1631 u16 16) u28 28),(R (R Z1631 u16 16) u28 28)⟩,⟨(R u113 Z2733 113),Z7628,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3735⟩,⟨⟨(R u79 Z752 79),(R (R Z5409 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2029,(R (R Z6807 u4 4) u68 68),Z2029,Z2029⟩,Z2972,(R Z4046 u126 126)⟩,⟨⟨(R Z1070 u86 86),Z5828,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u44 Z2254 44),(R Z6958 u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3200,Z4757⟩⟩,⟨⟨⟨(R u1 Z211 1),Z5179,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1466,Z6194,Z1466,Z1466⟩,⟨(R u113 Z2538 113),Z7345,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3545⟩,⟨⟨Z618,(R (R (R Z5332 u22 22) u86 86) u90 90),Z618,Z618⟩,⟨Z1712,Z6710,Z1712,Z1712⟩,⟨(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R Z7685 u28 28) u116 116),(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z2804 u86 86) u102 102) u126 126)⟩,Z3774⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5462,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2112,(R (R (R Z6827 u4 4) u28 28) u68 68),Z2112,Z2112⟩,(R (R Z3016 u90 90) u126 126),(R (R Z4262 u22 22) u86 86)⟩,⟨⟨(R Z1180 u88 88),(R Z5862 u126 126),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2341,Z6997,Z2341,Z2341⟩,(R u127 Z3251 127),(R (R Z4792 u22 22) u86 86)⟩⟩,⟨⟨⟨Z284,(R (R (R Z5207 u22 22) u86 86) u126 126),Z284,Z284⟩,⟨Z1497,Z6346,Z1497,Z1497⟩,⟨(R u113 Z2575 113),(R Z7490 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3596⟩,⟨⟨Z669,(R (R Z5352 u22 22) u86 86),Z669,Z669⟩,⟨Z1871,(R (R (R Z6752 u4 4) u28 28) u68 68),Z1871,Z1871⟩,⟨(R u127 Z2852 127),Z7746,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3842⟩,⟨⟨Z935,(R Z5539 u90 90),Z935,Z935⟩,⟨(R u10 Z2146 10),(R (R Z6859 u4 4) u68 68),(R u10 Z2146 10),(R u10 Z2146 10)⟩,Z3071,(R (R Z4302 u22 22) u86 86)⟩,⟨⟨Z1236,(R (R (R Z5974 u4 4) u68 68) u88 88),Z1236,Z1236⟩,⟨Z2360,Z7177,Z2360,Z2360⟩,(R u63 Z3269 63),(R Z4888 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5080 u22 22) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1341,(R (R Z6016 u4 4) u68 68),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7235 u28 28) u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3392⟩,⟨⟨Z356,Z5296,Z356,Z356⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6494,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2669,(R Z7556 u88 88),Z2669,Z2669⟩,Z3680⟩,⟨⟨(R u15 Z734 15),(R (R Z5397 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R u38 Z1948 38) u40 40),(R (R Z6791 u4 4) u68 68),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,(R u113 Z2940 113),Z3885⟩,⟨⟨(R (R Z1018 u88 88) u116 116),Z5699,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2230,Z6931,Z2230,Z2230⟩,(R u127 Z3164 127),Z4634⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5114 u90 90) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1427,(R Z6056 u28 28),Z1427,Z1427⟩,⟨(R u49 Z2524 49),(R Z7287 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3493⟩,⟨⟨(R Z455 u74 74),(R (R Z5316 u22 22) u86 86),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1654 u88 88),Z6623,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2744 113),(R Z7633 u28 28),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3756⟩,⟨⟨(R u79 Z757 79),(R (R Z5413 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2065 104),(R (R Z6812 u4 4) u68 68),(R u104 Z2065 104),(R u104 Z2065 104)⟩,Z2983,(R Z4186 u126 126)⟩,⟨⟨Z1075,(R Z5842 u126 126),Z1075,Z1075⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6972 u28 28),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,(R u63 Z3232 63),Z4778⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5193 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1478,(R Z6238 u88 88),Z1478,Z1478⟩,⟨(R u49 Z2543 49),(R Z7401 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3551⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5336 u22 22) u86 86) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1763 u102 102),(R (R (R Z6717 u4 4) u68 68) u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u63 Z2811 63),Z7693,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3800⟩,⟨⟨(R Z885 u22 22),Z5494,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2122,(R (R Z6831 u4 4) u68 68),Z2122,Z2122⟩,(R u63 Z3025 63),(R (R Z4272 u22 22) u86 86)⟩,⟨⟨Z1189,(R Z5871 u126 126),Z1189,Z1189⟩,⟨Z2347,(R Z7013 u116 116),Z2347,Z2347⟩,(R u127 Z3255 127),(R (R Z4796 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z297 u86 86) u102 102),(R Z5228 u90 90),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1503,(R Z6398 u88 88),Z1503,Z1503⟩,⟨Z2594,(R (R (R Z7509 u28 28) u88 88) u116 116),Z2594,Z2594⟩,Z3616⟩,⟨⟨(R u10 Z690 10),(R (R Z5360 u22 22) u86 86),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1917,(R (R Z6756 u4 4) u68 68),Z1917,Z1917⟩,⟨Z2866,(R Z7763 u116 116),Z2866,Z2866⟩,Z3858⟩,⟨⟨Z949,(R (R Z5565 u90 90) u126 126),Z949,Z949⟩,⟨(R u44 (R u10 Z2152 10) 44),(R (R Z6873 u4 4) u68 68),(R u44 (R u10 Z2152 10) 44),(R u44 (R u10 Z2152 10) 44)⟩,Z3101,(R (R Z4306 u22 22) u86 86)⟩,⟨⟨(R Z1282 u90 90),(R (R Z5980 u4 4) u68 68),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2364,Z7200,Z2364,Z2364⟩,(R u63 Z3274 63),Z4899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5084 u22 22) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1366 u11 11) u28 28),(R (R (R Z6020 u4 4) u68 68) u116 116),(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7244,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3399⟩,⟨⟨(R (R (R Z379 u4 4) u16 16) u40 40),Z5301,(R (R (R Z379 u4 4) u16 16) u40 40),(R (R (R Z379 u4 4) u16 16) u40 40)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6554,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2700,(R Z7566 u88 88),Z2700,Z2700⟩,Z3686⟩,⟨⟨(R u79 Z744 79),(R (R Z5401 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1999 u40 40),(R (R (R Z6796 u4 4) u68 68) u88 88),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R u113 Z2952 113),Z4002⟩,⟨⟨(R Z1044 u22 22),Z5739,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2238 u108 108),(R (R Z6947 u28 28) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3182,Z4710⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5147 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1442 u90 90),Z6096,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2528 113),(R Z7291 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3500⟩,⟨⟨(R u10 Z478 10),(R (R Z5322 u22 22) u86 86),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6667,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2755,(R Z7642 u28 28),Z2755,Z2755⟩,Z3761⟩,⟨⟨(R u79 Z792 79),(R (R (R Z5417 u22 22) u86 86) u126 126),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z6817 u4 4) u68 68),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,Z2990,Z4237⟩,⟨⟨Z1154,Z5848,Z1154,Z1154⟩,⟨Z2318,(R Z6980 u28 28),Z2318,Z2318⟩,(R u63 Z3237 63),Z4782⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5197 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1482,Z6250,Z1482,Z1482⟩,⟨(R u49 Z2547 49),(R Z7465 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3563⟩,⟨⟨(R u79 Z645 79),(R (R Z5341 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1789 u36 36),(R (R Z6723 u4 4) u68 68),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2834 127),Z7708,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3826⟩,⟨⟨(R Z889 u22 22),Z5503,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2134,(R (R Z6837 u4 4) u68 68),Z2134,Z2134⟩,(R u127 Z3050 127),(R (R Z4290 u22 22) u86 86)⟩,⟨⟨Z1199,(R (R Z5955 u4 4) u68 68),Z1199,Z1199⟩,⟨Z2351,(R Z7031 u116 116),Z2351,Z2351⟩,(R u127 Z3259 127),Z4809⟩⟩,⟨⟨⟨(R u15 Z308 15),Z5251,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1510,Z6412,Z1510,Z1510⟩,⟨(R u49 Z2598 49),(R Z7514 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3620⟩,⟨⟨Z707,(R (R Z5366 u22 22) u86 86),Z707,Z707⟩,⟨(R Z1922 u102 102),(R (R Z6763 u4 4) u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2883 u40 40),(R Z7767 u116 116),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3866⟩,⟨⟨Z961,(R Z5569 u90 90),Z961,Z961⟩,⟨Z2167,(R (R (R Z6881 u4 4) u68 68) u116 116),Z2167,Z2167⟩,(R Z3120 u108 108),(R Z4406 u90 90)⟩,⟨⟨Z1287,(R (R Z5988 u4 4) u68 68),Z1287,Z1287⟩,⟨(R u38 Z2368 38),(R Z7205 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u127 Z3298 127),(R Z5059 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5070,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1297,(R (R Z5996 u4 4) u68 68),Z1297,Z1297⟩,⟨(R (R Z2395 u102 102) u126 126),Z7216,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,Z3318⟩,⟨⟨(R u79 Z334 79),(R Z5267 u126 126),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1529,(R Z6454 u28 28),Z1529,Z1529⟩,⟨(R u113 Z2634 113),(R Z7527 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3641⟩,⟨⟨(R Z718 u74 74),(R (R Z5371 u22 22) u86 86),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u38 Z1932 38),(R (R Z6777 u4 4) u68 68),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2907 u88 88) u116 116),Z7839,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3878⟩,⟨⟨Z969,(R (R Z5580 u90 90) u126 126),Z969,Z969⟩,⟨(R (R Z2185 u74 74) u108 108),Z6907,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,(R u63 Z3125 63),(R Z4466 u126 126)⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z5101 u126 126),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1376,(R (R Z6026 u4 4) u68 68),Z1376,Z1376⟩,⟨(R u104 Z2495 104),Z7253,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3458⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z5307,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,⟨(R (R Z1627 u16 16) u28 28),Z6568,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2727 113),(R Z7585 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3704⟩,⟨⟨(R u79 Z749 79),(R (R Z5406 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2007 104),(R (R (R (R Z6803 u4 4) u68 68) u88 88) u116 116),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z2961,Z4030⟩,⟨⟨Z1063,(R Z5752 u126 126),Z1063,Z1063⟩,⟨(R u44 Z2248 44),(R Z6955 u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3197,(R (R Z4752 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5176,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1452,Z6182,Z1452,Z1452⟩,⟨(R u113 Z2534 113),(R Z7319 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3525⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5327 u22 22) u86 86) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6700,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2801 u86 86) u126 126),(R Z7663 u28 28),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,Z3767⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5428 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2107,(R (R (R Z6823 u4 4) u28 28) u68 68),Z2107,Z2107⟩,(R (R Z3013 u90 90) u126 126),(R (R Z4254 u22 22) u86 86)⟩,⟨⟨(R Z1176 u88 88),(R Z5856 u126 126),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2329,Z6990,Z2329,Z2329⟩,(R u127 Z3248 127),(R (R Z4787 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u38 Z262 38),(R (R Z5204 u22 22) u86 86),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1494,Z6310,Z1494,Z1494⟩,⟨(R u113 Z2572 113),(R Z7486 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3579⟩,⟨⟨(R u79 Z658 79),(R (R Z5349 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1817,(R (R Z6749 u4 4) u68 68),Z1817,Z1817⟩,⟨(R u127 Z2847 127),Z7729,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3831⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5535 u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u44 (R u10 Z2140 10) 44),(R (R Z6846 u4 4) u68 68),(R u44 (R u10 Z2140 10) 44),(R u44 (R u10 Z2140 10) 44)⟩,(R u127 Z3062 127),(R (R Z4299 u22 22) u86 86)⟩,⟨⟨(R Z1204 u22 22),(R (R Z5968 u4 4) u68 68),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u38 Z2357 38),Z7036,(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u63 Z3266 63),Z4855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5075 u22 22) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u10 Z1307 10),(R (R Z6007 u4 4) u68 68),(R u10 Z1307 10),(R u10 Z1307 10)⟩,⟨(R (R Z2400 u102 102) u126 126),Z7226,(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,Z3345⟩,⟨⟨(R u79 Z346 79),Z5293,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1550 u86 86) u126 126),(R (R Z6482 u28 28) u116 116),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨Z2658,(R Z7542 u88 88),Z2658,Z2658⟩,Z3649⟩,⟨⟨(R Z722 u74 74),(R (R Z5393 u22 22) u86 86),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u38 Z1942 38),(R (R Z6784 u4 4) u68 68),(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u49 Z2930 49),Z3882⟩,⟨⟨Z977,Z5643,Z977,Z977⟩,⟨(R u44 Z2191 44),Z6915,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u63 Z3140 63),Z4543⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5108 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1392,Z6038,Z1392,Z1392⟩,⟨(R u49 Z2511 49),(R Z7269 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3488⟩,⟨⟨(R u65 Z449 65),(R Z5311 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1644,Z6596,Z1644,Z1644⟩,⟨(R u113 Z2738 113),Z7629,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3737⟩,⟨⟨(R u79 Z753 79),(R (R Z5410 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z6808 u4 4) u68 68),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,Z2977,(R (R Z4126 u22 22) u86 86)⟩,⟨⟨(R Z1071 u86 86),Z5830,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6960,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,Z3201,Z4761⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5183,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1469,Z6198,Z1469,Z1469⟩,⟨(R u113 Z2540 113),Z7361,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3546⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5333 u22 22) u86 86) u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1736 u36 36),(R (R Z6714 u4 4) u68 68),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R Z7686 u28 28) u116 116),(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩,Z3793⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5463 u126 126),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2113,(R (R (R Z6828 u4 4) u28 28) u68 68),Z2113,Z2113⟩,(R (R Z3017 u90 90) u126 126),(R (R Z4266 u22 22) u86 86)⟩,⟨⟨Z1181,Z5864,Z1181,Z1181⟩,⟨Z2343,Z6999,Z2343,Z2343⟩,(R u127 Z3252 127),(R (R Z4793 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z294 u86 86),Z5215,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1499,(R Z6358 u88 88),Z1499,Z1499⟩,⟨(R u113 Z2576 113),(R Z7491 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3613⟩,⟨⟨Z671,(R (R Z5355 u22 22) u86 86),Z671,Z671⟩,⟨(R u38 Z1873 38),(R (R Z6753 u4 4) u68 68),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2855,Z7747,Z2855,Z2855⟩,Z3847⟩,⟨⟨Z939,(R Z5559 u90 90),Z939,Z939⟩,⟨(R u44 (R u10 Z2149 10) 44),(R (R (R Z6860 u4 4) u68 68) u116 116),(R u44 (R u10 Z2149 10) 44),(R u44 (R u10 Z2149 10) 44)⟩,(R u44 Z3074 44),(R (R Z4303 u22 22) u86 86)⟩,⟨⟨Z1239,(R (R (R Z5975 u4 4) u68 68) u88 88),Z1239,Z1239⟩,⟨Z2361,Z7178,Z2361,Z2361⟩,(R u63 Z3271 63),Z4890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5081 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1362 u11 11) u28 28),(R (R (R Z6017 u4 4) u68 68) u116 116),(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7237 u28 28),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3393⟩,⟨⟨(R (R (R Z375 u4 4) u16 16) u40 40),(R Z5297 u126 126),(R (R (R Z375 u4 4) u16 16) u40 40),(R (R (R Z375 u4 4) u16 16) u40 40)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6538,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2670 u36 36),(R Z7562 u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3682⟩,⟨⟨(R (R u15 (R Z741 u11 11) 15) u16 16),(R (R Z5398 u22 22) u86 86),(R (R u15 (R Z741 u11 11) 15) u16 16),(R (R u15 (R Z741 u11 11) 15) u16 16)⟩,⟨(R (R u38 Z1950 38) u40 40),(R (R (R Z6793 u4 4) u68 68) u88 88),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,(R u113 Z2943 113),Z3886⟩,⟨⟨(R (R (R Z1019 u68 68) u88 88) u116 116),Z5730,(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z2235,(R Z6943 u116 116),Z2235,Z2235⟩,(R u127 Z3165 127),(R Z4646 u126 126)⟩⟩,⟨⟨⟨(R (R Z113 u4 4) u11 11),Z5127,(R (R Z113 u4 4) u11 11),(R (R Z113 u4 4) u11 11)⟩,⟨Z1429,Z6062,Z1429,Z1429⟩,⟨(R u113 Z2525 113),Z7288,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3495⟩,⟨⟨(R u12 (R u10 Z471 10) 12),(R (R Z5319 u22 22) u86 86),(R u12 (R u10 Z471 10) 12),(R u12 (R u10 Z471 10) 12)⟩,⟨Z1655,Z6626,Z1655,Z1655⟩,⟨(R u113 Z2745 113),(R Z7635 u28 28),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3758⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5414 u22 22) u86 86) u126 126),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z6814 u4 4) u68 68),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,Z2984,(R (R Z4190 u22 22) u86 86)⟩,⟨⟨Z1129,Z5843,Z1129,Z1129⟩,⟨Z2295,(R Z6974 u28 28),Z2295,Z2295⟩,(R u63 Z3233 63),Z4779⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z5194 u22 22) u86 86) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1479,(R Z6240 u88 88),Z1479,Z1479⟩,⟨(R u49 Z2544 49),Z7442,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3553⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5337 u22 22) u86 86) u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1765,(R (R (R Z6719 u4 4) u28 28) u68 68),Z1765,Z1765⟩,⟨(R u63 Z2814 63),(R Z7694 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3810⟩,⟨⟨(R Z886 u22 22),Z5495,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z2130,(R (R Z6833 u4 4) u68 68),Z2130,Z2130⟩,(R u63 Z3037 63),(R (R Z4282 u22 22) u86 86)⟩,⟨⟨Z1190,(R Z5872 u126 126),Z1190,Z1190⟩,⟨Z2348,Z7014,Z2348,Z2348⟩,(R u127 Z3256 127),(R (R Z4797 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z298 u86 86) u102 102),(R Z5231 u90 90),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1504,(R Z6404 u28 28),Z1504,Z1504⟩,⟨(R u49 Z2595 49),(R (R Z7510 u28 28) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3617⟩,⟨⟨(R Z695 u16 16),(R (R Z5361 u22 22) u86 86),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1918 u102 102),(R (R Z6760 u4 4) u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2872,Z7764,Z2872,Z2872⟩,Z3859⟩,⟨⟨Z950,(R Z5566 u90 90),Z950,Z950⟩,⟨(R u10 Z2154 10),(R (R (R Z6878 u4 4) u68 68) u116 116),(R u10 Z2154 10),(R u10 Z2154 10)⟩,Z3110,(R (R Z4307 u22 22) u86 86)⟩,⟨⟨(R Z1283 u90 90),(R (R (R Z5982 u4 4) u28 28) u68 68),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u38 Z2365 38),(R Z7202 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u127 Z3295 127),(R Z4902 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5085 u22 22) u86 86),Z35,Z35⟩,⟨Z1369,(R (R Z6021 u4 4) u68 68),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7245 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3418⟩,⟨⟨(R u104 Z383 104),(R Z5302 u126 126),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6558 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2706 49),(R Z7567 u28 28),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3688⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5402 u22 22) u86 86) u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2001 u40 40),(R (R (R Z6797 u4 4) u68 68) u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u113 Z2953 113),Z4006⟩,⟨⟨(R Z1045 u22 22),Z5741,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2240 u108 108),(R Z6948 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3188,(R Z4718 u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5168,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6098,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2529 113),Z7292,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3505⟩,⟨⟨(R u10 Z484 10),(R (R Z5323 u22 22) u86 86),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6668,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u38 Z2761 38),(R Z7644 u28 28),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3762⟩,⟨⟨(R u79 Z793 79),(R Z5419 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2083,(R (R (R Z6818 u4 4) u28 28) u68 68),Z2083,Z2083⟩,Z2991,Z4238⟩,⟨⟨Z1167,(R Z5849 u126 126),Z1167,Z1167⟩,⟨Z2319,Z6982,Z2319,Z2319⟩,(R u63 Z3238 63),(R Z4783 u126 126)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5200 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1483,(R Z6282 u116 116),Z1483,Z1483⟩,⟨(R u49 Z2548 49),Z7466,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3572⟩,⟨⟨(R u79 Z646 79),(R (R Z5344 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1796 100),(R (R (R Z6728 u4 4) u68 68) u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z2837 127),(R Z7709 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3827⟩,⟨⟨Z906,Z5504,Z906,Z906⟩,⟨Z2135,(R (R Z6838 u4 4) u68 68),Z2135,Z2135⟩,(R u127 Z3051 127),(R (R Z4292 u22 22) u86 86)⟩,⟨⟨Z1200,(R (R Z5956 u4 4) u68 68),Z1200,Z1200⟩,⟨Z2352,Z7032,Z2352,Z2352⟩,(R u127 Z3260 127),(R Z4812 u126 126)⟩⟩,⟨⟨⟨(R u15 Z309 15),Z5261,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1512,Z6414,Z1512,Z1512⟩,⟨(R u49 Z2606 49),(R Z7518 u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3632⟩,⟨⟨Z711,(R (R Z5367 u22 22) u86 86),Z711,Z711⟩,⟨Z1923,(R (R (R Z6765 u4 4) u68 68) u88 88),Z1923,Z1923⟩,⟨(R Z2884 u40 40),Z7768,(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3868⟩,⟨⟨Z964,(R (R Z5571 u90 90) u126 126),Z964,Z964⟩,⟨Z2168,(R (R (R Z6882 u4 4) u68 68) u116 116),Z2168,Z2168⟩,(R (R Z3121 u108 108) u116 116),(R (R Z4418 u90 90) u126 126)⟩,⟨⟨Z1293,(R (R Z5991 u4 4) u68 68),Z1293,Z1293⟩,⟨Z2375,(R Z7207 u88 88),Z2375,Z2375⟩,(R u127 Z3299 127),Z5062⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24060 ok24060)
