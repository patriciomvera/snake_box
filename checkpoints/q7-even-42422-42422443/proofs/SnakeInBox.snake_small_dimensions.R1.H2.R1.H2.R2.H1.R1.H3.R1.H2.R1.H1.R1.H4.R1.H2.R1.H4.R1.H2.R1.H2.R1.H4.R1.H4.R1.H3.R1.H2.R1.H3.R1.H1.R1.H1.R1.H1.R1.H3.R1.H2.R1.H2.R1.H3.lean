import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s36595 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293521) (lf 118761349382226) (lf 57349)) (node (lf 57727112241161) (lf 981902379597906006) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241755211) (lf 1117002666804314152) (lf 6241755211) (lf 6241755211)) (node (lf 16846250155) (lf 990866690986311688) (lf 16846250155) (lf 16846250155))) (node (node (lf 109960357789828) (lf 783715955024183312) (lf 909828286778523704) (lf 109960357789828)) (node (lf 134152768102578) (lf 9298023783451228373008) (lf 134152768102578) (lf 134152768102578)) (node (lf 8929206034056095482002) (lf 9150503893848021368884) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982748852) (lf 828743699054886924) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 83418980732527781374738436) (lf 927831143905607708) (lf 972886378143219782) (lf 83418980732527781374738436)) (node (lf 1126004372998078634) (lf 900825483422728216) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 136354006221000) (lf 9298086864632337252424) (lf 136354006221000) (lf 136354006221000)) (node (lf 139105067245789) (lf 1099008059235991564) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506572230805) (lf 864791194952532022) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 9150449837458353291292) (lf 1630279) (lf 1630279)) (node (lf 761889) (lf 1004423673115541524) (lf 761889) (lf 761889)) (node (lf 3326229) (lf 108862791794726) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335431) (lf 3440987) (lf 765703200144965670) (lf 1335431)) (node (lf 1433647) (lf 702640709391581200) (lf 1433647) (lf 1433647)) (node (lf 51132458639373) (lf 1135024762163740712) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449960495) (lf 115457848393736) (lf 7449960495) (lf 7449960495))) (node (node (lf 5167521805) (lf 963877532305375248) (lf 945863679390810172) (lf 5167521805)) (node (lf 135801968418983) (lf 9150512881256066826256) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327403610133) (lf 7600923349557583544374) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528440393833) (lf 14093533196) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3691175955) (lf 107214866432040) (lf 990910672257384536) (lf 3691175955)) (node (lf 68723839311925) (lf 963882476215304216) (lf 68723839311925) (lf 68723839311925)) (node (lf 138003542139083) (lf 9150548943038434689100) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105595) (lf 747678906030800916) (lf 2105595) (lf 2105595))) (node (node (lf 1319063) (lf 927843788759089210) (lf 1319063) (lf 1319063)) (node (lf 8486466154191170060422) (lf 963856087936303132) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892515) (lf 14497079384) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 129753781469226) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3309929) (lf 7969822195638356869162) (lf 13221568645)) (node (lf 12886327440) (lf 900799095143464976) (lf 12886327440) (lf 12886327440)) (node (lf 7449731143) (lf 981880382318870574) (lf 7449731143) (lf 7449731143)) (node (lf 7718199347) (lf 7231952413996934955016) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892968591) (lf 107214597963800) (lf 118754235842620) (lf 13892968591)) (node (lf 31339772715033) (lf 100059182333976) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311441748119) (lf 9298059835337991585850) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956054201) (lf 101162049536012) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 84628054144109948558278664) (lf 878301994572759086) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1581121) (lf 810733698323644444) (lf 1581121) (lf 1581121)) (node (lf 6241869853) (lf 122609640030271) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 891794094777925652) (lf 1056893) (lf 1056893))) (node (node (lf 4362346525) (lf 927848738507571264) (lf 4362346525) (lf 4362346525)) (node (lf 57729259970569) (lf 927840484519739432) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 1004413779926663224) (lf 15906676933) (lf 15906676933)) (node (lf 3522871) (lf 120958627840056) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355901063) (lf 3375485) (lf 972878680487854136) (lf 13355901063)) (node (lf 1482805) (lf 7896017190651223769104) (lf 1482805) (lf 1482805)) (node (lf 630801) (lf 7527136372163099492404) (lf 630801) (lf 630801)) (node (lf 68727329169461) (lf 8117450172732132589576) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5570453523) (lf 138551552344088) (lf 8117513256112264724548) (lf 5570453523)) (node (lf 136902151184565) (lf 918833285130780696) (lf 136902151184565) (lf 136902151184565)) (node (lf 5973401625) (lf 927847081992372288) (lf 5973401625) (lf 5973401625)) (node (lf 16846315739) (lf 107759119400972) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627467) (lf 819754099167117364) (lf 12550627467) (lf 12550627467)) (node (lf 1728707) (lf 7896017197248293535772) (lf 1728707) (lf 1728707)) (node (lf 68725718491165) (lf 108864469516300) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326211) (lf 8117477200926966628372) (lf 3326211) (lf 3326211))) (node (node (lf 1400995) (lf 112163272949836) (lf 1400995) (lf 1400995)) (node (lf 50033081294923) (lf 981886979388424232) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196222757368004680) (lf 990902981514461258) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3260741) (lf 118760409858116) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548869) (lf 3293523) (lf 134154512400466) (lf 548869)) (node (lf 3959808043) (lf 1135043458626453624) (lf 3959808043) (lf 3959808043)) (node (lf 59928551710789) (lf 981896874993221672) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389501005) (lf 7231790284410349322248) (lf 8389501005) (lf 8389501005))) (node (node (lf 2885787659) (lf 819744752043212816) (lf 8117513249515194957880) (lf 2885787659)) (node (lf 1499191) (lf 8043681215233716191248) (lf 1499191) (lf 1499191)) (node (lf 48933972369429) (lf 9298086853637220974644) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986667575) (lf 972858889278226444) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840616371656237060) (lf 981874339434151964) (lf 8117513259410799607882) (lf 83418980840616371656237060)) (node (lf 35738222026805) (lf 963875879145439256) (lf 35738222026805) (lf 35738222026805)) (node (lf 67626206978131) (lf 1135017065582329928) (lf 67626206978131) (lf 67626206978131)) (node (lf 139104664527069) (lf 101165002326036) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990879889489084564) (lf 927848737836482614) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217821732469624815622) (lf 900805693018800156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876647) (lf 14966669354) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 11140923430) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3408225) (lf 8707691956389057855526) (lf 1597579)) (node (lf 11745452199) (lf 7084252365015470014480) (lf 11745452199) (lf 11745452199)) (node (lf 130305886871749) (lf 7379508373079091216430) (lf 130305886871749) (lf 130305886871749)) (node (lf 1958095) (lf 129751499767816) (lf 1958095) (lf 1958095))) (node (node (lf 3154255887) (lf 1116999919636250640) (lf 1098986069003108412) (lf 3154255887)) (node (lf 9076653869361651925158) (lf 1116971880478834704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 918834385179476022) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 15838576652) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642899) (lf 113260637044776) (lf 14429642899) (lf 14429642899)) (node (lf 4094074909) (lf 113255335444504) (lf 4094074909) (lf 4094074909)) (node (lf 120410684874907) (lf 981897974504915022) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105535) (lf 765693304540315668) (lf 2105535) (lf 2105535))) (node (node (lf 1269911) (lf 963872585778118714) (lf 1269911) (lf 1269911)) (node (lf 57729259987013) (lf 9298140883638609985564) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 1826920) (lf 1990851) (lf 1990851)) (node (lf 3408175) (lf 107764085456946) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 7969885246033140170794) (lf 4764803079)) (node (lf 92487031301390908245950482) (lf 963849490866176016) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 113813078204559) (lf 7379517383576880857140) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 828737105206640648) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973577) (lf 109964249595928) (lf 134148204068924) (lf 1140973577)) (node (lf 35737953542169) (lf 112155286634520) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116164807) (lf 9298086856935755857978) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315055288) (lf 108856349261836) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 84628054252200188107194376) (lf 900827139535339566) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11806492703664705601568) (lf 918820090991149084) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 68725718605901) (lf 1004413776705437704) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056833) (lf 1062930883168141332) (lf 1056833) (lf 1056833))) (node (node (lf 270361) (lf 1135012670153392192) (lf 270361) (lf 270361)) (node (lf 57730333745161) (lf 1116991671687872552) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274567) (lf 1004418178778546244) (lf 7047274567) (lf 7047274567)) (node (lf 3473723) (lf 13153894460) (lf 3473723) (lf 3473723)))) (node (node (node (lf 22541666164743) (lf 3506557) (lf 7305793459875714990136) (lf 22541666164743)) (node (lf 33538661834773) (lf 7379517363785671557136) (lf 33538661834773) (lf 33538661834773)) (node (lf 50033618231379) (lf 9150449850652492824628) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028083) (lf 891787499989942280) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161191059) (lf 878297595318222876) (lf 972885278631592004) (lf 14161191059)) (node (lf 136352328261812) (lf 1116991671687872536) (lf 136352328261812) (lf 136352328261812)) (node (lf 8120901717) (lf 981890277923520576) (lf 8120901717) (lf 8120901717)) (node (lf 16846119099) (lf 945866977925742604) (lf 16846119099) (lf 16846119099))) (node (node (lf 1286173) (lf 927848737702264884) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 7527091322972686172188) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139103053652125) (lf 122610311200780) (lf 139103053652125) (lf 139103053652125)) (node (lf 3326217) (lf 945837292588253204) (lf 3326217) (lf 3326217))) (node (node (lf 88859811084653856798556166) (lf 1135019269370642508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233316286277107722) (lf 918839882200645672) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13282196222757233557544) (lf 1004421478253002834) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3211591) (lf 134153572876356) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 134154915053656) (lf 77978150488493595035746308)) (node (lf 1053944579064422562) (lf 864770297587499024) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59928551710733) (lf 981897974504865832) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127639757) (lf 91268592222216) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11476787339) (lf 878307490117713936) (lf 8707836081472738623544) (lf 11476787339)) (node (lf 93696104730989123407757334) (lf 918813494458548240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135158341) (lf 1135006070466052148) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 11140382732) (lf 16712130743) (lf 16712130743))) (node (node (lf 85771907383428) (lf 1135014318951071772) (lf 8707854105766852788298) (lf 85771907383428)) (node (lf 4094124085) (lf 927851479636181016) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694859) (lf 7896134317226884448332) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606910172) (lf 111060607123476) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 270363) (lf 981891933365026870) (lf 270363) (lf 270363)) (node (lf 127008023060679) (lf 7896125283639350624284) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892581) (lf 516156) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 11408998442) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3514795) (lf 9002893904764476096550) (lf 1089541)) (node (lf 16040452263) (lf 8043483056850111528976) (lf 16040452263) (lf 16040452263)) (node (lf 120960038027460) (lf 819750795330633774) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040911055) (lf 747672308961034248) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301985295) (lf 107212852920344) (lf 1098987168514752572) (lf 5301985295)) (node (lf 1515577) (lf 85764591550488) (lf 1515577) (lf 1515577)) (node (lf 48934106587207) (lf 963870381587464246) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950812216) (lf 1062942977795899404) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 963870385950048390) (lf 117660831105064) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 532543) (lf 117653516222488) (lf 532543) (lf 532543)) (node (lf 8191345281055680184474) (lf 1135024762163740756) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056383) (lf 7748434233061047418900) (lf 2056383) (lf 2056383))) (node (node (lf 1237135) (lf 1116994973108994106) (lf 1237135) (lf 1237135)) (node (lf 4899528713) (lf 918829986595848232) (lf 4899528713) (lf 4899528713)) (node (lf 1876069) (lf 1004413778718703654) (lf 1876069) (lf 1876069)) (node (lf 3522863) (lf 129754318340146) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4765048839) (lf 3342709) (lf 9002839868166017318962) (lf 4765048839)) (node (lf 133602945179827) (lf 7527055287578597376016) (lf 133602945179827) (lf 133602945179827)) (node (lf 1071978770998018190) (lf 7084387492795500675124) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315699) (lf 945830694041911304) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035172900632860393480) (lf 113262784528408) (lf 891820485338775620) (lf 10035172900632860393480)) (node (lf 66524279119897) (lf 119852807553048) (lf 66524279119897) (lf 66524279119897)) (node (lf 9076798002144061571222) (lf 900825484228100160) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615675) (lf 120952453562380) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107389979) (lf 95668451049518) (lf 6107389979) (lf 6107389979)) (node (lf 1153027620231119008) (lf 1134992876326158364) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8389369941) (lf 122605478772748) (lf 8389369941) (lf 8389369941)) (node (lf 2105593) (lf 7969876226739257507860) (lf 2105593) (lf 2105593))) (node (node (lf 10805813393) (lf 109964249694280) (lf 10805813393) (lf 10805813393)) (node (lf 119310502109321) (lf 918834384642424872) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 1004413780866187334) (lf 16040911015) (lf 16040911015)) (node (lf 3408193) (lf 14496235580) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40134926082057) (lf 3408255) (lf 8117450199120411656248) (lf 40134926082057)) (node (lf 64325524332597) (lf 7084387473004291375120) (lf 64325524332597) (lf 64325524332597)) (node (lf 102158438020455122562727954) (lf 7896107282434980642868) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028021) (lf 9002920909869565952008) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161240211) (lf 837759151358033948) (lf 8707854102468317904964) (lf 14161240211)) (node (lf 67624059232299) (lf 100061195714584) (lf 67624059232299) (lf 67624059232299)) (node (lf 5973286937) (lf 7600977402648716738632) (lf 5973286937) (lf 5973286937)) (node (lf 68727329366077) (lf 1062960569982205964) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537050976269) (lf 981883685752750132) (lf 33537050976269) (lf 33537050976269)) (node (lf 112713432342661) (lf 7527109337371195686940) (lf 112713432342661) (lf 112713432342661)) (node (lf 1135028616763637916) (lf 1004393986301149204) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3375377) (lf 8707854076080038838292) (lf 3375377) (lf 3375377))) (node (node (lf 127005875298439) (lf 981897981551394894) (lf 127005875298439) (lf 127005875298439)) (node (lf 120410282221707) (lf 981890277923356712) (lf 120410282221707) (lf 120410282221707)) (node (lf 7181262891) (lf 1062972122102333528) (lf 7181262891) (lf 7181262891)) (node (lf 3342663) (lf 13288407110) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3539287) (lf 15838576744) (lf 1335429)) (node (lf 4093992973) (lf 79170474541072) (lf 4093992973) (lf 4093992973)) (node (lf 7315628109) (lf 119852807913512) (lf 7315628109) (lf 7315628109)) (node (lf 139104127590605) (lf 9127297032) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624500363) (lf 927831143100301328) (lf 9003002001051137835064) (lf 13624500363)) (node (lf 101717107859607) (lf 9298077826646756917264) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327672078421) (lf 9298276004821570879540) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577781943) (lf 491532) (lf 16577781943) (lf 16577781943))) (node (node (lf 98966516703364) (lf 107214463729704) (lf 9002984000946279481426) (lf 98966516703364)) (node (lf 8389107771) (lf 1117002666804314136) (lf 8389107771) (lf 8389107771)) (node (lf 12765696388745191309338) (lf 963882476215369804) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1007735) (lf 9932963860) (lf 1007735) (lf 1007735))) (node (node (lf 188431) (lf 878307492936286266) (lf 188431) (lf 188431)) (node (lf 127008023044231) (lf 927827290783072284) (lf 127008023044231) (lf 127008023044231)) (node (lf 1876131) (lf 14966882372) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 115460130095146) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3178857) (lf 7748434245155675324458) (lf 1409392645)) (node (lf 12953444497) (lf 810727101253877776) (lf 12953444497) (lf 12953444497)) (node (lf 129757137707204) (lf 7600977388355065577518) (lf 129757137707204) (lf 129757137707204)) (node (lf 2105581) (lf 765686707470549000) (lf 2105581) (lf 2105581))) (node (node (lf 11745222795) (lf 107214061027352) (lf 972892974139195452) (lf 11745222795)) (node (lf 66524279136309) (lf 85767544340504) (lf 66524279136309) (lf 66524279136309)) (node (lf 12618104419557713788950) (lf 864793388674187322) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 136905775325369) (lf 909828284765110284) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 48929945329673) (lf 138549404860456) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581247) (lf 1117010363385823256) (lf 1581247) (lf 1581247)) (node (lf 1810525) (lf 9298276023513268551766) (lf 1810525) (lf 1810525)) (node (lf 1958111) (lf 7748461254658811691028) (lf 1958111) (lf 1958111))) (node (node (lf 8191210140627507527822) (lf 900827140743299136) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5973286981) (lf 837768490630152232) (lf 5973286981) (lf 5973286981)) (node (lf 7852630117) (lf 1004413779524010034) (lf 7852630117) (lf 7852630117)) (node (lf 3359031) (lf 108863999754296) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 882806686598266936) (lf 13355786375)) (node (lf 8929061901273753084066) (lf 7379508356586416799760) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 647241) (lf 837768492375031860) (lf 647241) (lf 647241)) (node (lf 68727597867093) (lf 1098953083654209544) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1204243) (lf 117660831105048) (lf 8117477227315245695044) (lf 1204243)) (node (lf 66524279021593) (lf 95663149137944) (lf 66524279021593) (lf 66524279021593)) (node (lf 5973401685) (lf 7600977398250670227520) (lf 5973401685) (lf 5973401685)) (node (lf 16980599027) (lf 909834881834975244) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550643867) (lf 981891932828155950) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 7084360458003596869660) (lf 680003) (lf 680003)) (node (lf 8389369885) (lf 105015708942348) (lf 8389369885) (lf 8389369885)) (node (lf 3187075) (lf 7748524305053594992660) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 1117002671837872200) (lf 319523) (lf 319523)) (node (lf 972888033719779464) (lf 864793387331960872) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1108016365720617126) (lf 1098987168514752575) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3547567) (lf 16375513148) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110510650499205) (lf 734172510832263184) (lf 7969885253729721565240) (lf 110510650499205)) (node (lf 134702591025331) (lf 7527136352371890192400) (lf 134702591025331) (lf 134702591025331)) (node (lf 1089990970954113218) (lf 7600977391653600460852) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9298276040563618513076) (lf 8707854069482969071624) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 29139004497941) (lf 918820090991108124) (lf 9003074065242245660740) (lf 29139004497941)) (node (lf 138001260109995) (lf 900822184887795736) (lf 138001260109995) (lf 138001260109995)) (node (lf 136354006221000) (lf 9298077857433082495048) (lf 136354006221000) (lf 136354006221000)) (node (lf 114852675792889672658288700) (lf 1062968266563715084) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127537679366701088780) (lf 1135006073083625524) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 918844288368394372) (lf 7527136358968959959068) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1827031) (lf 1004411578487455764) (lf 1827031) (lf 1827031)) (node (lf 3490065) (lf 97867675353126) (lf 3490065) (lf 3490065))) (node (node (lf 1035927981061849222) (lf 117660831105108) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058123378647646346) (lf 927851479636181032) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726059) (lf 9126903816) (lf 15906726059) (lf 15906726059)) (node (lf 3490127) (lf 120959835799626) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 90117) (lf 3162451) (lf 120960372670546) (lf 90117)) (node (lf 57728185999369) (lf 1135024766928781398) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315497035) (lf 1135017065582231592) (lf 7315497035) (lf 7315497035)) (node (lf 15772246187) (lf 1062924286097981448) (lf 15772246187) (lf 15772246187))) (node (node (lf 109960827576454) (lf 878297594512916496) (lf 8707773031077955321912) (lf 109960827576454)) (node (lf 1098979476296319124) (lf 7527172381168909221904) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51133264076883) (lf 9298077846437966217268) (lf 51133264076883) (lf 51133264076883)) (node (lf 2023543) (lf 81367887151116) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840616371656237074) (lf 927848736091652124) (lf 9003002008747719229510) (lf 83418980840616371656237074)) (node (lf 1126004372998078618) (lf 918839882200645656) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16644776136) (lf 963880277192114248) (lf 16644776136) (lf 16644776136)) (node (lf 139105067180253) (lf 91269397528596) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506840682645) (lf 900827140072210486) (lf 121506840682645) (lf 121506840682645)) (node (lf 47834058006599) (lf 9298023790048298139676) (lf 47834058006599) (lf 47834058006599)) (node (lf 1585337443753328672) (lf 1099000914557960212) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3375385) (lf 111061815083046) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597575) (lf 3490139) (lf 7969759143044550311974) (lf 1597575)) (node (lf 11142112669538808283150) (lf 6641530507245635469328) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928551661581) (lf 1117012562409111592) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449731119) (lf 118756383326216) (lf 7449731119) (lf 7449731119))) (node (node (lf 5167620109) (lf 981874338628845584) (lf 972885277557686332) (lf 5167620109)) (node (lf 135801968418967) (lf 9298086833846011674640) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327672045637) (lf 9150449851752004452406) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440295513) (lf 14496235532) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5838659603) (lf 105564055535656) (lf 9003002018643323879512) (lf 5838659603)) (node (lf 4362575901) (lf 981896874993221656) (lf 4362575901) (lf 4362575901)) (node (lf 121510733373595) (lf 9298140910026889052236) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105591) (lf 7231871355800711905300) (lf 2105591) (lf 2105591))) (node (node (lf 1319055) (lf 927848738104918074) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 981870486714220572) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990891) (lf 14967046232) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 134151828045866) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3342697) (lf 8117396148228301717546) (lf 13221666949)) (node (lf 1466419) (lf 918813493921382416) (lf 1466419) (lf 1466419)) (node (lf 5302181903) (lf 1116988373153251374) (lf 5302181903) (lf 5302181903)) (node (lf 16577896691) (lf 7305739390291907379208) (lf 16577896691) (lf 16577896691))) (node (node (lf 7600842263877932630150) (lf 102265520603160) (lf 1098997064119550012) (lf 7600842263877932630150)) (node (lf 66524279136297) (lf 102258474024984) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804250415303) (lf 7600977394952135344186) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315284696) (lf 1062950674377408524) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 84628054252200188107210772) (lf 837765199141748782) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11806208975238779568160) (lf 837755296490520604) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 51133398294605) (lf 1004384089891045384) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658067521) (lf 909808493555843092) (lf 8658067521) (lf 8658067521))) (node (node (lf 270365) (lf 107215269298240) (lf 270365) (lf 270365)) (node (lf 7047159881) (lf 98961684070440) (lf 7047159881) (lf 7047159881)) (node (lf 16443547845) (lf 122609640030268) (lf 16443547845) (lf 16443547845)) (node (lf 3359035) (lf 12348883000) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3391869) (lf 990893079265771576) (lf 13356032135)) (node (lf 33538930286643) (lf 9150395787665754980368) (lf 33538930286643) (lf 33538930286643)) (node (lf 598033) (lf 7600923348458071916596) (lf 598033) (lf 598033)) (node (lf 112434676557187077582389332) (lf 882780300735184904) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10134659219) (lf 89620666974236) (lf 945863680867319876) (lf 10134659219)) (node (lf 105565532897460) (lf 927840484519739416) (lf 105565532897460) (lf 105565532897460)) (node (lf 48934106505241) (lf 9150512907644345892928) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846315707) (lf 1062957271447273484) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111115) (lf 878301994975412276) (lf 14698111115) (lf 14698111115)) (node (lf 1613893) (lf 8043591149838238384156) (lf 1613893) (lf 1613893)) (node (lf 139103053766861) (lf 111063492804620) (lf 139103053766861) (lf 139103053766861)) (node (lf 3178761) (lf 9002920916466635718676) (lf 3178761) (lf 3178761))) (node (node (lf 1466531) (lf 963882483530252364) (lf 1466531) (lf 1466531)) (node (lf 58829979639883) (lf 1116994970222805032) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282128667113555558440) (lf 1004423676739420234) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3293509) (lf 120959433146436) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 90119) (lf 3342675) (lf 120960775323736) (lf 90119)) (node (lf 129205167055019) (lf 702640708586242064) (lf 129205167055019) (lf 129205167055019)) (node (lf 42336231399437) (lf 1117004865827602472) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788191944845590604) (lf 7748299118475156291592) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5033271307) (lf 878301992559493136) (lf 9002956965054864048184) (lf 5033271307)) (node (lf 31339772796967) (lf 9150485859658302554128) (lf 31339772796967) (lf 31339772796967)) (node (lf 51132995625029) (lf 963869282075836468) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130803) (lf 990873288056143884) (lf 16712130803) (lf 16712130803))) (node (node (lf 99516339626131) (lf 981891931620196380) (lf 9002956974950468698186) (lf 99516339626131)) (node (lf 4362575931) (lf 1116998268757737496) (lf 4362575931) (lf 4362575931)) (node (lf 51133398278171) (lf 8043744296414825070664) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445872513900345131228) (lf 9932603412) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 120957017759898) (lf 107214598209590) (lf 120957017759898) (lf 120957017759898)) (node (lf 118211393167559) (lf 9298059818845317169180) (lf 118211393167559) (lf 118211393167559)) (node (lf 942187) (lf 14966734898) (lf 942187) (lf 942187)) (node (lf 3522841) (lf 129753513033766) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335443) (lf 3440993) (lf 91266444918822) (lf 1335443)) (node (lf 11745452175) (lf 7379400270195359711248) (lf 11745452175) (lf 11745452175)) (node (lf 130306960629963) (lf 7527082325669036064814) (lf 130306960629963) (lf 130306960629963)) (node (lf 1958063) (lf 134149546344456) (lf 1958063) (lf 1958063))) (node (node (lf 5301739535) (lf 1134996725959720976) (lf 972886377069330492) (lf 5301739535)) (node (lf 9076653869361651925142) (lf 1134986279256752144) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632900) (lf 9150503894947532996662) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528305946681) (lf 16375513100) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12282159239) (lf 113262784528424) (lf 12282159239) (lf 12282159239)) (node (lf 8389107765) (lf 963883575726948376) (lf 8389107765) (lf 8389107765)) (node (lf 138003407855771) (lf 1117005965339295822) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056439) (lf 6789203541226405904404) (lf 2056439) (lf 2056439))) (node (node (lf 1269903) (lf 963877535123947578) (lf 1269903) (lf 1269903)) (node (lf 40136939708425) (lf 9298275991627431346204) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 15838576703) (lf 1990819) (lf 1990819)) (node (lf 3440943) (lf 118759201898546) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2617368583) (lf 3178869) (lf 7969903260431649685546) (lf 2617368583)) (node (lf 92487031319405306755432466) (lf 981863889644093456) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1071978770998051014) (lf 7527091336166825705524) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880275) (lf 8707691939896383438856) (lf 16577880275) (lf 16577880275))) (node (node (lf 18143082815497) (lf 112161125400600) (lf 7748524331441874059332) (lf 18143082815497)) (node (lf 66524816023605) (lf 113254932480024) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804116066455) (lf 9298276008120105762874) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410180837560) (lf 111055640952844) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1269787) (lf 918829992434565166) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705568800) (lf 927827290380107804) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 51133398229021) (lf 1004418174752014344) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249050873) (lf 1098959680723976212) (lf 17249050873) (lf 17249050873))) (node (node (lf 4362346513) (lf 1135014321366990912) (lf 4362346513) (lf 4362346513)) (node (lf 119310502125765) (lf 1135006070465789992) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274535) (lf 1004421477313478724) (lf 7047274535) (lf 7047274535)) (node (lf 3506491) (lf 13288128572) (lf 3506491) (lf 3506491)))) (node (node (node (lf 22541666230281) (lf 3539325) (lf 7453367412465659838520) (lf 22541666230281)) (node (lf 64325524299827) (lf 7527091316375616405520) (lf 64325524299827) (lf 64325524299827)) (node (lf 50033618214931) (lf 9298023803242437673012) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905641320629) (lf 8707754990291166740488) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12013723795) (lf 878300893853155356) (lf 8707836088069808390212) (lf 12013723795)) (node (lf 1531963) (lf 864791188308672536) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 1116998268757901376) (lf 5973385241) (lf 5973385241)) (node (lf 9298289549712696230074) (lf 972888576092618764) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15944730714125) (lf 107214463991860) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681115941660810297348) (lf 819740899725983772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 138553297944780) (lf 12818645004) (lf 138553297944780) (lf 138553297944780)) (node (lf 3178765) (lf 9002956945263654748180) (lf 3178765) (lf 3178765))) (node (node (lf 88859811120682653817520134) (lf 113262784577614) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410416455883) (lf 927847081589604392) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742795) (lf 1004423677276291154) (lf 7315742795) (lf 7315742795)) (node (lf 3227975) (lf 111063962566726) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 14764802140) (lf 1106053)) (node (lf 1053937981793255562) (lf 900799095143333904) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6241755205) (lf 1117005965339246632) (lf 6241755205) (lf 6241755205)) (node (lf 16980484325) (lf 93467615510536) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624270987) (lf 900827137522073616) (lf 9002983986652628320312) (lf 13624270987)) (node (lf 101717107957927) (lf 7896125277042280857616) (lf 101717107957927) (lf 101717107957927)) (node (lf 46734814781461) (lf 9150548929844295155764) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 11408850956) (lf 16577880279) (lf 16577880279))) (node (node (lf 98966516703378) (lf 95668450738216) (lf 9003002010946742485066) (lf 98966516703378)) (node (lf 33539064504349) (lf 109956800512024) (lf 33539064504349) (lf 33539064504349)) (node (lf 50033349713947) (lf 8043708269816829296716) (lf 50033349713947) (lf 50033349713947)) (node (lf 1139548161054703836) (lf 115458653700116) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 270359) (lf 1135007172595253302) (lf 270359) (lf 270359)) (node (lf 118210990497927) (lf 8043699236229295472668) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925349) (lf 1564732) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 107763548586026) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3539297) (lf 909818391173873702) (lf 872488965)) (node (lf 96218744414351) (lf 9150287701274697891856) (lf 96218744414351) (lf 96218744414351)) (node (lf 129756131049668) (lf 864786791604420654) (lf 129756131049668) (lf 129756131049668)) (node (lf 16040911023) (lf 7231871349203642138632) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 10939072536) (lf 972888576092618812) (lf 9731956875)) (node (lf 35737953558581) (lf 837755296490422296) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426781003847) (lf 7379562422871689527354) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445145505848) (lf 97860561813516) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13745439023113) (lf 119857706909736) (lf 13745439023113) (lf 13745439023113)) (node (lf 516155) (lf 119852807913496) (lf 516155) (lf 516155)) (node (lf 9224371956933029675162) (lf 1117012562409111636) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023663) (lf 9002812830075578630164) (lf 2023663) (lf 2023663))) (node (node (lf 1564823) (lf 1116999922454822970) (lf 1564823) (lf 1564823)) (node (lf 57730333745223) (lf 95663149137960) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315726437) (lf 1004423674323501094) (lf 7315726437) (lf 7315726437)) (node (lf 3162419) (lf 134152364916786) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 1098976173398392882) (lf 9597689991)) (node (lf 133603213615283) (lf 7600842263873569800208) (lf 133603213615283) (lf 133603213615283)) (node (lf 8781650092016033906830) (lf 7379535397975390371892) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 990866690986704904) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956873) (lf 10939432984) (lf 9002902928456405270596) (lf 9731956873)) (node (lf 35737953443865) (lf 136347495235608) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798002144061472918) (lf 7896107289032050409536) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8255332443) (lf 6979813388) (lf 8255332443) (lf 8255332443))) (node (node (lf 85232590957988797898440714) (lf 107214061338670) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 565315) (lf 7527055294175667142684) (lf 565315) (lf 565315)) (node (lf 6241820701) (lf 1564684) (lf 6241820701) (lf 6241820701)) (node (lf 17249018049) (lf 8117450179329202356244) (lf 17249018049) (lf 17249018049))) (node (node (lf 12953329821) (lf 963880277192015907) (lf 12953329821) (lf 12953329821)) (node (lf 118760746303684) (lf 927841584031383592) (lf 118760746303684) (lf 118760746303684)) (node (lf 16577781959) (lf 1004418178912763974) (lf 16577781959) (lf 16577781959)) (node (lf 3440961) (lf 14764703804) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760605864921497911300) (lf 3506559) (lf 882806689014251576) (lf 79791760605864921497911300)) (node (lf 64325255864341) (lf 7527109330774125920272) (lf 64325255864341) (lf 64325255864341)) (node (lf 133605361377491) (lf 8043681235024925491252) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641205941) (lf 8117513223126915891208) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14161436819) (lf 878304192388087836) (lf 9003002007648207601732) (lf 14161436819)) (node (lf 94905178124558541550665770) (lf 963870381587218456) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8120901657) (lf 918844280784126024) (lf 8120901657) (lf 8120901657)) (node (lf 68727329235005) (lf 1098989367538040844) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51129237020685) (lf 981891933230809140) (lf 51129237020685) (lf 51129237020685)) (node (lf 125907571875973) (lf 9150422815860589019164) (lf 125907571875973) (lf 125907571875973)) (node (lf 1135028616763637916) (lf 1004400583371014164) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3408145) (lf 9003001981259928535060) (lf 3408145) (lf 3408145))) (node (node (lf 819750800901554310) (lf 1117005968225271886) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478226456770) (lf 1116998268757737512) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040960235) (lf 1099000919121363032) (lf 16040960235) (lf 16040960235)) (node (lf 3162443) (lf 129755660517446) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 16375513192) (lf 1597573)) (node (lf 7315365931) (lf 963849490866044944) (lf 7315365931) (lf 7315365931)) (node (lf 6241755149) (lf 136347495596072) (lf 6241755149) (lf 6241755149)) (node (lf 1135037413930598604) (lf 107761266884616) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 909820593553129611) (lf 927848735286345744) (lf 1062950674377801784) (lf 909820593553129611)) (node (lf 135802102669479) (lf 927820693713305616) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133264076821) (lf 837769591886659638) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577650871) (lf 13153894412) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 100066497314856) (lf 990907373722501202) (lf 1237015)) (node (lf 68723570860061) (lf 1135017065582231576) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733439179) (lf 981896874993287244) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007727) (lf 129752305074196) (lf 1007727) (lf 1007727))) (node (node (lf 516111) (lf 900827140340645946) (lf 516111) (lf 516111)) (node (lf 8486466157489772093634) (lf 7896134290838605381660) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925351) (lf 14966898758) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 118758665027626) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3211625) (lf 9002812842170206535722) (lf 4630618117)) (node (lf 1581231) (lf 819734300642836496) (lf 1581231) (lf 1581231)) (node (lf 1695823) (lf 918829987132964910) (lf 1695823) (lf 1695823)) (node (lf 17181819116) (lf 7231889363602151653384) (lf 17181819116) (lf 17181819116))) (node (node (lf 13892706443) (lf 98966985670680) (lf 990907372917112892) (lf 13892706443)) (node (lf 35737953558569) (lf 981870486713761816) (lf 35737953558569) (lf 35737953558569)) (node (lf 12618104419557713690646) (lf 9150449853951027707962) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 141303956283609) (lf 945857082320945164) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 48932092846101) (lf 138551552344104) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564859) (lf 1135024762163740696) (lf 1564859) (lf 1564859)) (node (lf 6241869909) (lf 122605479125012) (lf 6241869909) (lf 6241869909)) (node (lf 1958079) (lf 8117396136133673811988) (lf 1958079) (lf 1958079))) (node (node (lf 1318945) (lf 918839888039215168) (lf 1318945) (lf 1318945)) (node (lf 7047028805) (lf 864790088797028392) (lf 7047028805) (lf 7047028805)) (node (lf 7315693637) (lf 101159298105400) (lf 7315693637) (lf 7315693637)) (node (lf 3424567) (lf 111063023042616) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208351879) (lf 3506553) (lf 891813885987225656) (lf 11208351879)) (node (lf 8929043885775664726162) (lf 7527082309176361648144) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5302198289) (lf 9150422829054728552500) (lf 5302198289) (lf 5302198289)) (node (lf 68727597867061) (lf 7305793433487435923464) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3422724115) (lf 119859854393368) (lf 8707773037675025088580) (lf 3422724115)) (node (lf 106115288719541) (lf 819754091852234776) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106603545) (lf 918839882737614912) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980599019) (lf 945863679390810124) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698127515) (lf 1116988376039227438) (lf 14698127515) (lf 14698127515)) (node (lf 1614019) (lf 7527082315773431414812) (lf 1614019) (lf 1614019)) (node (lf 68725718556749) (lf 122607894986764) (lf 68725718556749) (lf 68725718556749)) (node (lf 3195139) (lf 9002902902068126203924) (lf 3195139) (lf 3195139))) (node (node (lf 352291) (lf 927853684363739212) (lf 352291) (lf 352291)) (node (lf 118760746303624) (lf 900822184887795752) (lf 118760746303624) (lf 118760746303624)) (node (lf 66527500754985) (lf 1099000917913403462) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178821) (lf 108864805060676) (lf 3178821) (lf 3178821)))) (node (node (node (lf 79174032212100) (lf 878287698908119056) (lf 891813888269008952) (lf 79174032212100)) (node (lf 134702322573461) (lf 7600923328666862616592) (lf 134702322573461) (lf 134702322573461)) (node (lf 981902380672499858) (lf 918833285667848244) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135043461982863540) (lf 9003001974662858768392) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 46731190542357) (lf 918823944650850332) (lf 7748542346939895201862) (lf 46731190542357)) (node (lf 138001260109979) (lf 918836583665713176) (lf 138001260109979) (lf 138001260109979)) (node (lf 14564376776) (lf 927851480038883400) (lf 14564376776) (lf 14564376776)) (node (lf 114852675792889672121417788) (lf 1062970465587003404) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280084) (lf 1135014320561684532) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8412634141899923931268) (lf 7600923335263932383260) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1827023) (lf 1004413777510744084) (lf 1827023) (lf 1827023)) (node (lf 3178773) (lf 101166210285606) (lf 3178773) (lf 3178773))) (node (node (lf 8486322024707295297670) (lf 119859854393428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 109956800512040) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943819) (lf 828737101985054728) (lf 16040943819) (lf 16040943819)) (node (lf 3178833) (lf 13556842570) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155653) (lf 3227987) (lf 14093713490) (lf 155653)) (node (lf 1333096278779019272) (lf 1117012567442522202) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 5167996941) (lf 927853678659469352) (lf 5167996941) (lf 5167996941)) (node (lf 9224444023324234301610) (lf 81372987424776) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 109960827576452) (lf 810737552788455440) (lf 9002920936257845018680) (lf 109960827576452)) (node (lf 134152566751380) (lf 7600959357463881646096) (lf 134152566751380) (lf 134152566751380)) (node (lf 48933972369477) (lf 927840484922605620) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147479) (lf 882786895388639244) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980840614172431630340) (lf 107212853379100) (lf 1062958370959196230) (lf 83418980840614172431630340)) (node (lf 1126004372998013082) (lf 927847081589604376) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1794139) (lf 981894675970031688) (lf 1794139) (lf 1794139)) (node (lf 141304224719085) (lf 93468420816916) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 87971467575444) (lf 918841538581725238) (lf 87971467575444) (lf 87971467575444)) (node (lf 98531217821735768226848834) (lf 7527172387765978988572) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 843877) (lf 12819152934) (lf 843877) (lf 843877)) (node (lf 3424537) (lf 118758396592166) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1204363) (lf 3318163) (lf 828753594928267302) (lf 1204363)) (node (lf 11142328850567594852366) (lf 6715317483540607893520) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59929625468941) (lf 1135026961187029032) (lf 59929625468941) (lf 59929625468941)) (node (lf 1958123) (lf 120955406614536) (lf 1958123) (lf 1958123))) (node (node (lf 81000833945388945089052676) (lf 981891930814890000) (lf 990899676335603772) (lf 81000833945388945089052676)) (node (lf 135801968320663) (lf 963849490866536464) (lf 135801968320663) (lf 135801968320663)) (node (lf 51132995510293) (lf 7527172402059630149686) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926621122665) (lf 14764703756) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838921751) (lf 109964249595944) (lf 1098999263142936668) (lf 5838921751)) (node (lf 8389140541) (lf 1117004865827602456) (lf 8389140541) (lf 8389140541)) (node (lf 138003542139035) (lf 9298276018015710412876) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105583) (lf 7748380189865518874644) (lf 2105583) (lf 2105583))) (node (node (lf 1564833) (lf 102265520816186) (lf 1564833) (lf 1564833)) (node (lf 1646665) (lf 1116978477548601372) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 14967079004) (lf 1925315) (lf 1925315)) (node (lf 3424553) (lf 101167015591986) (lf 3424553) (lf 3424553)))) (node (node (node (lf 107762072748165) (lf 3244397) (lf 828755796904312874) (lf 107762072748165)) (node (lf 32439284441139) (lf 927820693310341136) (lf 32439284441139) (lf 32439284441139)) (node (lf 12322920480632667160590) (lf 1135002771931168814) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16846332147) (lf 7453313342881852227592) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 107214866432024) (lf 1062970465587003452) (lf 1187857)) (node (lf 66524279136281) (lf 105557411561496) (lf 66524279136281) (lf 66524279136281)) (node (lf 119311441649815) (lf 918836584202731578) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315284664) (lf 1098979471933243404) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 84628054252196339615170568) (lf 878304193596047406) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11806492703664705601592) (lf 864776894657396764) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 68725718605909) (lf 9127321608) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056889) (lf 972858889278554132) (lf 1056889) (lf 1056889))) (node (node (lf 2214797329) (lf 981890282822516800) (lf 2214797329) (lf 2214797329)) (node (lf 5973286921) (lf 963869282075574312) (lf 5973286921) (lf 5973286921)) (node (lf 134156258156740) (lf 122610311200828) (lf 134156258156740) (lf 134156258156740)) (node (lf 3391803) (lf 129754720993336) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 101162049568824) (lf 7305658333200028598407)) (node (lf 31339638579221) (lf 9297969740255699828752) (lf 31339638579221) (lf 31339638579221)) (node (lf 1513252360850833424) (lf 864790090139303988) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 112434528969722038816768052) (lf 9002893888271801679880) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10403094675) (lf 107212853018652) (lf 9002956971651933814852) (lf 10403094675)) (node (lf 136351858475188) (lf 98961684070424) (lf 136351858475188) (lf 136351858475188)) (node (lf 66526426882073) (lf 9298086860234290741312) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846250203) (lf 1098986069003108364) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698373275) (lf 837768497676632116) (lf 14698373275) (lf 14698373275)) (node (lf 97926681115943860034904130) (lf 9150395794262824747036) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 121510733389981) (lf 122609103093772) (lf 121510733389981) (lf 121510733389981)) (node (lf 3227913) (lf 7969939277134040809492) (lf 3227913) (lf 3227913))) (node (node (lf 1368103) (lf 981896882039767116) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 1135009369000722472) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108807751456828358694338600) (lf 1098989367538040895) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342661) (lf 13154189380) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155655) (lf 3391829) (lf 14496366680) (lf 155655)) (node (lf 129204361715851) (lf 79167521751056) (lf 129204361715851) (lf 129204361715851)) (node (lf 59929625469003) (lf 1135019264605519912) (lf 59929625469003) (lf 59929625469003)) (node (lf 16980484331) (lf 8117233999950018412552) (lf 16980484331) (lf 16980484331))) (node (node (lf 2885804043) (lf 837759150552727568) (lf 8117540271112959230008) (lf 2885804043)) (node (lf 93696104730989123407855654) (lf 9298059812248247402512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327672045651) (lf 981883680853753908) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 1062930883167813644) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516339626117) (lf 1116999920441557020) (lf 8707836091368343273546) (lf 99516339626117)) (node (lf 35738222026781) (lf 1135012667535654936) (lf 35738222026781) (lf 35738222026781)) (node (lf 67626206978123) (lf 9150548940839411433544) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153060609606975724) (lf 107762072190996) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 120956816408724) (lf 963877534855512118) (lf 120956816408724) (lf 120956816408724)) (node (lf 127007486189767) (lf 7600977378459460927516) (lf 127007486189767) (lf 127007486189767)) (node (lf 876579) (lf 12819300408) (lf 876579) (lf 876579)) (node (lf 3326235) (lf 134151559610406) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597587) (lf 3473761) (lf 7453367402570055188518) (lf 1597587)) (node (lf 16040452267) (lf 7526974222785304559632) (lf 16040452267) (lf 16040452267)) (node (lf 130306960629957) (lf 810743596075876398) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943823) (lf 6272640657369000624136) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301723147) (lf 1135014318145765392) (lf 990900775847247932) (lf 5301723147)) (node (lf 9076653869361651826838) (lf 9150548910053085855760) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400518164) (lf 927841584434233398) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 70926621024345) (lf 828753594659684364) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14429642887) (lf 10939433000) (lf 14429642887) (lf 14429642887)) (node (lf 68723570810909) (lf 1117005965339246616) (lf 68723570810909) (lf 68723570810909)) (node (lf 138003407790235) (lf 981902372551442516) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056431) (lf 801722101559345172) (lf 2056431) (lf 2056431))) (node (node (lf 1564827) (lf 981886984287633466) (lf 1564827) (lf 1564827)) (node (lf 5973286983) (lf 810743593928343592) (lf 5973286983) (lf 5973286983)) (node (lf 1597603) (lf 15839518828) (lf 1597603) (lf 1597603)) (node (lf 3457327) (lf 120958225186866) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764852231) (lf 3277173) (lf 9003001993354556440618) (lf 4764852231)) (node (lf 102816619602099) (lf 1116971880478474256) (lf 102816619602099) (lf 102816619602099)) (node (lf 999912930287337614) (lf 819754093865517108) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880243) (lf 882780298319200264) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140957193) (lf 112163272884248) (lf 7969885260326791331908) (lf 1140957193)) (node (lf 31339638497305) (lf 5637472280) (lf 31339638497305) (lf 31339638497305)) (node (lf 9076798002144061571270) (lf 7527172407557188288576) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 115454224334860) (lf 2056315) (lf 2056315))) (node (node (lf 3959660571) (lf 918841538044854318) (lf 3959660571) (lf 3959660571)) (node (lf 12953526433) (lf 85767544438812) (lf 12953526433) (lf 12953526433)) (node (lf 68725718605853) (lf 1004423672310235144) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105597) (lf 7305793440084505690132) (lf 2105597) (lf 2105597))) (node (node (lf 270353) (lf 927851485340483656) (lf 270353) (lf 270353)) (node (lf 110514274869385) (lf 864791188308672552) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 1062972120760156228) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 13556596796) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852274697) (lf 3359103) (lf 7748515317645549535288) (lf 40133852274697)) (node (lf 64324987412501) (lf 819734302656217104) (lf 64324987412501) (lf 64324987412501)) (node (lf 102158438020456222141603906) (lf 7600959377255090946100) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104664576181) (lf 9002902895471056437256) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161207443) (lf 819744752848519196) (lf 9002983993249698086980) (lf 14161207443)) (node (lf 33539064487979) (lf 900819985864507416) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526426865689) (lf 1135012667535818816) (lf 66526426865689) (lf 66526426865689)) (node (lf 2072701) (lf 990902974870536204) (lf 2072701) (lf 2072701))) (node (node (lf 18143888187405) (lf 963869287243235380) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681115943859833552900) (lf 7084387479601361141788) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 121510666272924) (lf 129757338238988) (lf 121510666272924) (lf 121510666272924)) (node (lf 3244301) (lf 8117540251321749930004) (lf 3244301) (lf 3244301))) (node (node (lf 127005875364007) (lf 963883580894396494) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813212455051) (lf 105558753935400) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449960523) (lf 1099000918718709842) (lf 7449960523) (lf 7449960523)) (node (lf 3260743) (lf 118760544075846) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 129757136912476) (lf 1138821)) (node (lf 1053944578863022218) (lf 918813493921251344) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7315497029) (lf 1135020364117164072) (lf 7315497029) (lf 7315497029)) (node (lf 15906676941) (lf 97865662087176) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476885643) (lf 918823943845543952) (lf 990893080071340088) (lf 11476885643)) (node (lf 101717107957911) (lf 8043699229632225706000) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135158293) (lf 9150566944242804670516) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 11945787404) (lf 16577880247) (lf 16577880247))) (node (node (lf 98966046916740) (lf 107214061027368) (lf 1062960569982451786) (lf 98966046916740)) (node (lf 68723570860085) (lf 963880277192015896) (lf 68723570860085) (lf 68723570860085)) (node (lf 12765696388745191374922) (lf 9150512914241415659596) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1153060609204256988) (lf 118757188632596) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 221207) (lf 1135014320695902262) (lf 221207) (lf 221207)) (node (lf 127007083520135) (lf 9150503880653881835548) (lf 127007083520135) (lf 127007083520135)) (node (lf 1990885) (lf 1826876) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 108863060230186) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3162467) (lf 9002956955159259398182) (lf 1409359877)) (node (lf 131403384971407) (lf 9297861653864642740240) (lf 131403384971407) (lf 131403384971407)) (node (lf 129757137707210) (lf 7527172397661583638574) (lf 129757137707210) (lf 129757137707210)) (node (lf 16040714415) (lf 7305658325498614562824) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956871) (lf 13086556184) (lf 990902974870536252) (lf 9731956871)) (node (lf 31339772813353) (lf 864776894657298456) (lf 31339772813353) (lf 31339772813353)) (node (lf 47834326425623) (lf 7527136375461634375738) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775554777) (lf 101159096745996) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 48929945346057) (lf 119859854393384) (lf 48929945346057) (lf 48929945346057)) (node (lf 516151) (lf 136347495596056) (lf 516151) (lf 516151)) (node (lf 9224371956933029609626) (lf 1135026961187029076) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023647) (lf 828743699323617300) (lf 2023647) (lf 2023647))) (node (node (lf 1564815) (lf 1135009371618508858) (lf 1564815) (lf 1564815)) (node (lf 48933166964745) (lf 1116988373152940072) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852597349) (lf 860288695306485802) (lf 7852597349) (lf 7852597349)) (node (lf 3309875) (lf 12348522552) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10134560903) (lf 3375481) (lf 9002956961756329164850) (lf 10134560903)) (node (lf 133603213631667) (lf 783705505637187600) (lf 133603213631667) (lf 133603213631667)) (node (lf 647245) (lf 7527109350565335220276) (lf 647245) (lf 647245)) (node (lf 9224480056519836713138) (lf 74773770502152) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805715081) (lf 13086916632) (lf 7748542345840383574084) (lf 10805715081)) (node (lf 66524816023593) (lf 138546786926616) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076798001593970114710) (lf 9150485886046581620800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255266907) (lf 129749620326412) (lf 8255266907) (lf 8255266907))) (node (node (lf 10537361555) (lf 963877534318641198) (lf 10537361555) (lf 10537361555)) (node (lf 581699) (lf 783712102706954268) (lf 581699) (lf 581699)) (node (lf 8389369933) (lf 1826828) (lf 8389369933) (lf 8389369933)) (node (lf 2105537) (lf 882786897804951572) (lf 2105537) (lf 2105537))) (node (node (lf 12953329809) (lf 963880284506996808) (lf 12953329809) (lf 12953329809)) (node (lf 972888033719779464) (lf 1116992771199516712) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577781927) (lf 1004421477447696454) (lf 16577781927) (lf 16577781927)) (node (lf 3506497) (lf 852028) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79791760605869319544422404) (lf 3539327) (lf 8707746009480191049784) (lf 79791760605869319544422404)) (node (lf 64325524299797) (lf 9297996761853464100880) (lf 64325524299797) (lf 64325524299797)) (node (lf 120410953375891) (lf 9150485879449511854132) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664461493) (lf 9002956938666584981512) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7748434236364146507923) (lf 864780749122306076) (lf 1062957271447568452) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 1116992771199516696) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103972048106303450790821912) (lf 8043699260418551283784) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 114852675792889672658419804) (lf 990907372917112844) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569877) (lf 1116991674574110772) (lf 51131384569877) (lf 51131384569877)) (node (lf 125907840311429) (lf 9297996768450533867548) (lf 125907840311429) (lf 125907840311429)) (node (lf 138553297830044) (lf 122605479100436) (lf 138553297830044) (lf 138553297830044)) (node (lf 3440913) (lf 1098959680724336660) (lf 3440913) (lf 3440913))) (node (node (lf 1035927981531652258) (lf 1117005970372755534) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8043708269824413548682) (lf 1135012667535654952) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846266603) (lf 1062972122370768988) (lf 16846266603) (lf 16846266603)) (node (lf 3195211) (lf 115462277578826) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 134156257230956) (lf 1138823)) (node (lf 7315218445) (lf 1116971880478343184) (lf 7315218445) (lf 7315218445)) (node (lf 7315496973) (lf 138546787287080) (lf 7315496973) (lf 7315496973)) (node (lf 1957999) (lf 108860778528776) (lf 1957999) (lf 1957999))) (node (node (lf 1140957195) (lf 89619862028304) (lf 891820483057057852) (lf 1140957195)) (node (lf 135802102669463) (lf 7896134284241535614992) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327403610181) (lf 7379562420672666271798) (lf 64327403610181) (lf 64327403610181)) (node (lf 9150697582724241866934) (lf 13288128524) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691192343) (lf 107214597963816) (lf 9003002015344788996178) (lf 3691192343)) (node (lf 4362575925) (lf 927853678659469336) (lf 4362575925) (lf 4362575925)) (node (lf 138003542139091) (lf 1117004865827668044) (lf 138003542139091) (lf 138003542139091)) (node (lf 974959) (lf 134150351650836) (lf 974959) (lf 974959))) (node (node (lf 10551816850932691550222) (lf 918836589504331834) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 7896134315035445444742) (lf 8043708243428550230044) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990887) (lf 14966931530) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 120957688315946) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3228009) (lf 828755793951522858) (lf 4630683653)) (node (lf 1433745) (lf 837748699420753936) (lf 1433745) (lf 1433745)) (node (lf 5302214727) (lf 927837186387722286) (lf 5302214727) (lf 5302214727)) (node (lf 7852679251) (lf 7305676339897124077576) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222791) (lf 107214463729688) (lf 1098993765584617532) (lf 11745222791)) (node (lf 35737953558553) (lf 1134992876326060056) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441748167) (lf 9298023806540972556346) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956283577) (lf 972878680487821324) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 48932092846089) (lf 810743601377476654) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564855) (lf 1135026961187029016) (lf 1564855) (lf 1564855)) (node (lf 6241869901) (lf 1826879) (lf 6241869901) (lf 6241869901)) (node (lf 9445859000902036996286) (lf 9002839851673342902292) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 2214830105) (lf 918841539252813888) (lf 2214830105) (lf 2214830105)) (node (lf 4899512329) (lf 900818886352863272) (lf 4899512329) (lf 4899512329)) (node (lf 7852564549) (lf 105015708975160) (lf 7852564549) (lf 7852564549)) (node (lf 3473719) (lf 115461069619256) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 909828284765143096) (lf 13355835527)) (node (lf 8929061900174174208146) (lf 7600869285471334072336) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 647185) (lf 9297996781644673400884) (lf 647185) (lf 647185)) (node (lf 66528306045013) (lf 7748515291257270468616) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5570207763) (lf 136352529055768) (lf 9002920942854914785348) (lf 5570207763)) (node (lf 136901614297269) (lf 864790088797028376) (lf 136901614297269) (lf 136901614297269)) (node (lf 5973401673) (lf 9150503900445091135552) (lf 5973401673) (lf 5973401673)) (node (lf 16980599003) (lf 972885277557686284) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627475) (lf 1135002774548742190) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 7600869292068403839004) (lf 1630403) (lf 1630403)) (node (lf 51132995575837) (lf 14965768204) (lf 51132995575837) (lf 51132995575837)) (node (lf 3219847) (lf 7748542319452104507412) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 927853686511222860) (lf 417827) (lf 417827)) (node (lf 118760746287240) (lf 918836583665713192) (lf 118760746287240) (lf 118760746287240)) (node (lf 66527500738601) (lf 1004418179181199434) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195205) (lf 111063828348996) (lf 3195205) (lf 3195205)))) (node (node (node (lf 900799099506311300) (lf 89619861667856) (lf 9002902921859335503928) (lf 900799099506311300)) (node (lf 134702591025301) (lf 864770298930003984) (lf 134702591025301) (lf 134702591025301)) (node (lf 1089988771729391762) (lf 7896125296833490157620) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1117027414004498612) (lf 1062924286098735112) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 46732801155093) (lf 918820090991370268) (lf 9002920943954426413126) (lf 46732801155093)) (node (lf 138001260044443) (lf 102260219002904) (lf 138001260044443) (lf 138001260044443)) (node (lf 16644776150) (lf 8043708267617806041160) (lf 16644776150) (lf 16644776150)) (node (lf 114852675792886373586534460) (lf 1098999263142838284) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736280076) (lf 837769597188259894) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1026930679425286276) (lf 864776895999770652) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 761945) (lf 1004418175557320724) (lf 761945) (lf 761945)) (node (lf 3227925) (lf 11140562982) (lf 3227925) (lf 3227925))) (node (node (lf 31338833174537) (lf 136352529055828) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679437) (lf 963880277192015912) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 74770817318920) (lf 16040943787) (lf 16040943787)) (node (lf 3211601) (lf 129755928952906) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 286725) (lf 3277139) (lf 129756465823826) (lf 286725)) (node (lf 1400875) (lf 1135026965952036954) (lf 1400875) (lf 1400875)) (node (lf 51132458688581) (lf 112155823800360) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941613) (lf 6789068426640514777096) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 878300893047848976) (lf 7969939296925250109496) (lf 1138699)) (node (lf 134152768102548) (lf 900799095949033488) (lf 134152768102548) (lf 134152768102548)) (node (lf 64327403610195) (lf 9150512901047276126260) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147447) (lf 945837291111350284) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840616371454885892) (lf 963877533110681628) (lf 7969939306820854759498) (lf 83418980840616371454885892)) (node (lf 9224227823600260169882) (lf 105558753935384) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398278219) (lf 1117002666804412488) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224653533) (lf 97866467393556) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 990879889489084564) (lf 927841589735833654) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217785703672605851654) (lf 7600959364060951412764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942181) (lf 14966636582) (lf 942181) (lf 942181)) (node (lf 3473689) (lf 120957419880486) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1335435) (lf 3375457) (lf 7969822193439333613606) (lf 1335435)) (node (lf 11142328850567594819598) (lf 6862891436130552741904) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121509793849541) (lf 1135043453861691432) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958119) (lf 9127657480) (lf 1958119) (lf 1958119))) (node (node (lf 1171471) (lf 1116982327450206224) (lf 107759119401020) (lf 1171471)) (node (lf 7010591510958326464662) (lf 981863889644453904) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327672045589) (lf 7600977392753112088630) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077785) (lf 851980) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12282159251) (lf 112163272884264) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311901) (lf 1135019264605519896) (lf 68723839311901) (lf 68723839311901)) (node (lf 138003407855819) (lf 963883575726997582) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105567) (lf 9002758786880050085908) (lf 2105567) (lf 2105567))) (node (node (lf 1826977) (lf 107214866645050) (lf 1826977) (lf 1826977)) (node (lf 4899528773) (lf 1134992876326518812) (lf 4899528773) (lf 4899528773)) (node (lf 1925283) (lf 1564776) (lf 1925283) (lf 1925283)) (node (lf 3359023) (lf 11945869362) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 990885382684377130) (lf 2617319431)) (node (lf 92487031319406406334308386) (lf 79170474672144) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405532717255) (lf 7084369478396991160372) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662547) (lf 7969822176946659196936) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973581) (lf 107215269134360) (lf 1098999263142838332) (lf 1140973581)) (node (lf 35737953542185) (lf 109955994943512) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804250415255) (lf 9298077849736501100602) (lf 135804250415255) (lf 135804250415255)) (node (lf 1121531563521802424) (lf 107756703416332) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 84628054252200188107210760) (lf 864786796906020910) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 96718788228421268288241696) (lf 900805692213231644) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 51133398294557) (lf 14966390792) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034753) (lf 990873288056471572) (lf 8658034753) (lf 8658034753))) (node (node (lf 4362346521) (lf 981891934036115520) (lf 4362346521) (lf 4362346521)) (node (lf 7047028745) (lf 981883680853491752) (lf 7047028745) (lf 7047028745)) (node (lf 1892455) (lf 1004413780731969604) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 134152767569976) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122313) (lf 3441021) (lf 1098979471933276216) (lf 1122313)) (node (lf 64325255864371) (lf 7084369458605781860368) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728595) (lf 7896071253637961613364) (lf 1728595) (lf 1728595)) (node (lf 112434676543674628493180980) (lf 7969885227341442498568) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013707411) (lf 783715955829489692) (lf 8117540277710028996676) (lf 12013707411)) (node (lf 136352328261814) (lf 963869282075574296) (lf 136352328261814) (lf 136352328261814)) (node (lf 5973385289) (lf 963875879145603136) (lf 5973385289) (lf 5973385289)) (node (lf 16846250171) (lf 1098987168514752524) (lf 16846250171) (lf 16846250171))) (node (node (lf 8043618171440365453450) (lf 900827139937992756) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 97926090784102505085681668) (lf 9297969746852769595420) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 139103053766813) (lf 122610042732556) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293449) (lf 8117513229723985657876) (lf 3293449) (lf 3293449))) (node (node (lf 30239724216359) (lf 1117004870861127756) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291179273090748661770) (lf 900825483422728232) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196222757367775272) (lf 1099000918181838922) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3162439) (lf 129755526299716) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3424597) (lf 129756868477016) (lf 155659)) (node (lf 837765199679471754) (lf 810727101253746704) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132458688525) (lf 113255335444520) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906726093) (lf 9002677715489687502856) (lf 15906726093) (lf 15906726093))) (node (node (lf 5033517067) (lf 864780748316999696) (lf 972878681561825336) (lf 5033517067)) (node (lf 93696104730989123407855638) (lf 7600977371862391160848) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995624981) (lf 1116991671688134708) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 1098959680723648524) (lf 16712130775) (lf 16712130775))) (node (node (lf 810733704834072708) (lf 1134996726765027356) (lf 9002983996548232970314) (lf 810733704834072708)) (node (lf 68723839311931) (lf 918844280247222296) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398212635) (lf 927853679062138956) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606975708) (lf 108861583835156) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 120957017759892) (lf 981884785264377910) (lf 120957017759892) (lf 120957017759892)) (node (lf 113812943986823) (lf 918820091528314908) (lf 113812943986823) (lf 113812943986823)) (node (lf 106994141370981130044981282) (lf 14966784056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 101166478721066) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7748515307749944885286) (lf 7158066364012550996100)) (node (lf 11745419407) (lf 702640712344371216) (lf 11745419407) (lf 11745419407)) (node (lf 1062970472097464516) (lf 9150395804158429397038) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943791) (lf 6789149491433807593480) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301723143) (lf 89620666875928) (lf 108858631045180) (lf 5301723143)) (node (lf 9076653868811560468630) (lf 9298140877041540218896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 9298086854736732602422) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 93462515236876) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429905047) (lf 13086916648) (lf 14429905047) (lf 14429905047)) (node (lf 8389107741) (lf 1135020364117164056) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675210) (lf 1117010363385823316) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056415) (lf 7231925398996240449556) (lf 2056415) (lf 2056415))) (node (node (lf 1826971) (lf 981891933633462330) (lf 1826971) (lf 1826971)) (node (lf 7047028807) (lf 900815587817930792) (lf 7047028807) (lf 7047028807)) (node (lf 8929278100447367282850) (lf 16376389748) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506479) (lf 11946229810) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764917767) (lf 3309941) (lf 828760191998033970) (lf 4764917767)) (node (lf 100617462112403) (lf 1134986279256391696) (lf 100617462112403) (lf 100617462112403)) (node (lf 1071978770998050958) (lf 7896026217641687826484) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315731) (lf 891787497708158984) (lf 16846315731) (lf 16846315731))) (node (node (lf 2214731789) (lf 113260637044760) (lf 8117459212916736180292) (lf 2214731789)) (node (lf 66524279119913) (lf 117653515862040) (lf 66524279119913) (lf 66524279119913)) (node (lf 8191327264458147414166) (lf 7600959383852160712768) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615707) (lf 118753161871372) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107144219) (lf 927837191689322542) (lf 6107144219) (lf 6107144219)) (node (lf 17248559289) (lf 1116978477548240924) (lf 17248559289) (lf 17248559289)) (node (lf 6241820749) (lf 1099000913752653832) (lf 6241820749) (lf 6241820749)) (node (lf 17249050817) (lf 7748515297854340235284) (lf 17249050817) (lf 17249050817))) (node (node (lf 532513) (lf 927851487487967304) (lf 532513) (lf 532513)) (node (lf 119310502125705) (lf 900819985864507432) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911047) (lf 1099000917779185732) (lf 16040911047) (lf 16040911047)) (node (lf 3375425) (lf 14093533244) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40134926016521) (lf 3383707) (lf 7969876246530466807864) (lf 40134926016521)) (node (lf 33538930286613) (lf 9297978747454954586128) (lf 33538930286613) (lf 33538930286613)) (node (lf 102158438002440724053245970) (lf 900818887158333492) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028069) (lf 7748542312855034740744) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013756563) (lf 878301993364799516) (lf 990899677141106756) (lf 12013756563)) (node (lf 67624059232307) (lf 918834384642424856) (lf 67624059232307) (lf 67624059232307)) (node (lf 8120901705) (lf 9298276011418640646208) (lf 8120901705) (lf 8120901705)) (node (lf 68727329366109) (lf 111057654333452) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129505521677) (lf 963877534721294388) (lf 51129505521677) (lf 51129505521677)) (node (lf 125907840344261) (lf 7379535384781250838556) (lf 125907840344261) (lf 125907840344261)) (node (lf 138553297944732) (lf 14966489108) (lf 138553297944732) (lf 138553297944732)) (node (lf 3326221) (lf 9002983966861419020308) (lf 3326221) (lf 3326221))) (node (node (lf 127005338427527) (lf 963883583041880142) (lf 127005338427527) (lf 127005338427527)) (node (lf 129207314784459) (lf 963875879145439272) (lf 129207314784459) (lf 129207314784459)) (node (lf 8255266891) (lf 1004423677678944344) (lf 8255266891) (lf 8255266891)) (node (lf 3293511) (lf 120959567364166) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 134155183489116) (lf 1204357)) (node (lf 8633913991695749628042) (lf 927820693310210064) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5167947789) (lf 117653516222504) (lf 5167947789) (lf 5167947789)) (node (lf 16980484301) (lf 101164197019656) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624369291) (lf 918841536031588368) (lf 8707854095871248138296) (lf 13624369291)) (node (lf 135802102669491) (lf 9150503874056812068880) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133264076869) (lf 9298140896832749518900) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577781975) (lf 12348489740) (lf 16577781975) (lf 16577781975))) (node (node (lf 810733704834072708) (lf 98966985670696) (lf 8117540285406610391122) (lf 810733704834072708)) (node (lf 4094124061) (lf 981894675969933336) (lf 4094124061) (lf 4094124061)) (node (lf 12765696388745191374874) (lf 9298086866831360507980) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1056879) (lf 120956211920916) (lf 1056879) (lf 1056879))) (node (node (lf 221199) (lf 864793393975787578) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 9298077833243826683932) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876163) (lf 13154902084) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 111062083518506) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3260771) (lf 7231925411090868355114) (lf 4630585349)) (node (lf 8781505959233624260750) (lf 783705503087001616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062970472097464516) (lf 900815588623450158) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1958125) (lf 747672311913824264) (lf 1958125) (lf 1958125))) (node (node (lf 13892722831) (lf 95668450738200) (lf 111057654333500) (lf 13892722831)) (node (lf 31339772813337) (lf 918820090991050776) (lf 31339772813337) (lf 31339772813337)) (node (lf 12618104419557713788998) (lf 7600923351756606799930) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 136905775554745) (lf 882806686598234124) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 31337759285257) (lf 136350381572136) (lf 31337759285257) (lf 31337759285257)) (node (lf 516143) (lf 138546787287064) (lf 516143) (lf 516143)) (node (lf 9224371956382669815962) (lf 1135043453861691476) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 7231952420594004721684) (lf 2023615) (lf 2023615))) (node (node (lf 1826959) (lf 1135014320964337722) (lf 1826959) (lf 1826959)) (node (lf 57729259986953) (lf 819754091852234792) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 1004421475568648234) (lf 7047258181) (lf 7047258181)) (node (lf 3326259) (lf 107764488110136) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208302727) (lf 3424633) (lf 9003001997752602951730) (lf 11208302727)) (node (lf 6863008549520194945170) (lf 7084360451406527102992) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5302231057) (lf 7600896326860307644468) (lf 5302231057) (lf 5302231057)) (node (lf 2007157) (lf 1062924286098374664) (lf 2007157) (lf 2007157))) (node (node (lf 87970662170760) (lf 117658683621400) (lf 7969903274725300846660) (lf 87970662170760)) (node (lf 66524816023577) (lf 918829986595848216) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777753) (lf 9298059838636526469184) (lf 1777753) (lf 1777753)) (node (lf 8255135803) (lf 134148203708428) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361547) (lf 981880387217866798) (lf 10537361547) (lf 10537361547)) (node (lf 614467) (lf 6862999529118679597084) (lf 614467) (lf 614467)) (node (lf 6241755165) (lf 105014769303564) (lf 6241755165) (lf 6241755165)) (node (lf 3162371) (lf 9002893894868871446548) (lf 3162371) (lf 3162371))) (node (node (lf 105563922071696) (lf 981894683016511560) (lf 105563922071696) (lf 105563922071696)) (node (lf 110514207752328) (lf 1135007169977434152) (lf 110514207752328) (lf 110514207752328)) (node (lf 15503777959) (lf 1004423676470984774) (lf 15503777959) (lf 15503777959)) (node (lf 3522881) (lf 15838576700) (lf 3522881) (lf 3522881)))) (node (node (node (lf 110510650499207) (lf 107212047581200) (lf 9002893914660080746552) (lf 110510650499207)) (node (lf 101716973740181) (lf 7379562399781945344016) (lf 101716973740181) (lf 101716973740181)) (node (lf 133605092909203) (lf 9298059832039456702516) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982863588) (lf 972852293282758664) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1220629) (lf 900827138327379996) (lf 1098986069003403332) (lf 1220629)) (node (lf 102816351084699) (lf 864793387331960856) (lf 102816351084699) (lf 102816351084699)) (node (lf 136903762043081) (lf 9150503904843137646664) (lf 136903762043081) (lf 136903762043081)) (node (lf 114852675792889672658419772) (lf 1098993765584617484) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569869) (lf 1116999922052169780) (lf 51131384569869) (lf 51131384569869)) (node (lf 1026932878649893058) (lf 7379562406379015110684) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1827035) (lf 1004410478975811604) (lf 1827035) (lf 1827035)) (node (lf 3457297) (lf 93469628776486) (lf 3457297) (lf 3457297))) (node (node (lf 1035923583015338118) (lf 1135020368882270286) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634004080183119200394) (lf 918844280247222312) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726091) (lf 666607512983797768) (lf 15906726091) (lf 15906726091)) (node (lf 3244363) (lf 118760812511306) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 6789167522324991524902) (lf 1204359)) (node (lf 7315365901) (lf 1134986279256260624) (lf 7315365901) (lf 7315365901)) (node (lf 59929625468997) (lf 1117010363385823272) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449960527) (lf 111059801817096) (lf 7449960527) (lf 7449960527))) (node (node (lf 1946296333) (lf 107212048072720) (lf 909834881834975292) (lf 1946296333)) (node (lf 100617327796375) (lf 8043708236831480463376) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972254741) (lf 7527136373262611120182) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 13556596748) (lf 2039929) (lf 2039929))) (node (node (lf 5838675991) (lf 102265520603176) (lf 1098993765584797778) (lf 5838675991)) (node (lf 35738221977629) (lf 112155823800344) (lf 35738221977629) (lf 35738221977629)) (node (lf 121510733439131) (lf 1135019264605585484) (lf 121510733439131) (lf 121510733439131)) (node (lf 14093889000144529899582) (lf 6789149498030877360148) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1319067) (lf 918841538850160698) (lf 1319067) (lf 1319067)) (node (lf 8486430125394151096454) (lf 9298086840443081441308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892547) (lf 14966997074) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 11409358890) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000343173) (lf 3260777) (lf 7231952432688632627242) (lf 10000343173)) (node (lf 1581201) (lf 864770297587630096) (lf 1581201) (lf 1581201)) (node (lf 7449731147) (lf 963865983540953134) (lf 7449731147) (lf 7449731147)) (node (lf 7852679219) (lf 828737102253850632) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706439) (lf 100066497314840) (lf 990910671452045372) (lf 13892706439)) (node (lf 66524816023607) (lf 98959536488472) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804250415315) (lf 7527172404258653405242) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641107641) (lf 990893079265738764) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 84626873552489231146975240) (lf 819750800632234030) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564847) (lf 1135043453861691416) (lf 1564847) (lf 1564847)) (node (lf 8389369947) (lf 122609103093823) (lf 8389369947) (lf 8389369947)) (node (lf 8658067577) (lf 882786895388966932) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214830097) (lf 927847087293972544) (lf 2214830097) (lf 2214830097)) (node (lf 57730333745221) (lf 918833285130780712) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443613413) (lf 882810542673657912) (lf 16443613413) (lf 16443613413)) (node (lf 3506487) (lf 118759604551736) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208417415) (lf 3219847) (lf 945857082320977976) (lf 11208417415)) (node (lf 8929061901273685835922) (lf 810727103401459728) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 630857) (lf 7379562419573154644020) (lf 630857) (lf 630857)) (node (lf 66528305913909) (lf 7969876220142187741192) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5570256915) (lf 138549404860440) (lf 7969939303522319876164) (lf 5570256915)) (node (lf 136902151184567) (lf 900818886352863256) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901719) (lf 9298077853035035983936) (lf 8120901719) (lf 8120901719)) (node (lf 16980598971) (lf 990899676335603724) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111123) (lf 1135014320159031342) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 810733700471226396) (lf 1663171) (lf 1663171)) (node (lf 68725718556701) (lf 122608700391436) (lf 68725718556701) (lf 68725718556701)) (node (lf 3285391) (lf 7969903248337021779988) (lf 3285391) (lf 3285391))) (node (node (lf 1368227) (lf 112161125466188) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 102260219002920) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 1004421477716131914) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227973) (lf 115461874925636) (lf 3227973) (lf 3227973)))) (node (node (node (lf 900799099506311300) (lf 107212047712272) (lf 7969903268128231079992) (lf 900799099506311300)) (node (lf 101167217918100) (lf 9150449830861283524624) (lf 101167217918100) (lf 101167217918100)) (node (lf 1089990970752647314) (lf 8043699249423435006004) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135041812513980596) (lf 9932275724) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46732801187861) (lf 918841536836894748) (lf 9002956972751445442630) (lf 46732801187861)) (node (lf 855786745484361882) (lf 1135009369000722456) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136354006221000) (lf 9150512912042392404040) (lf 136354006221000) (lf 136354006221000)) (node (lf 139105067245805) (lf 129749620686860) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736230924) (lf 878304194132918326) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1026932878448541828) (lf 8043645193033766928412) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1056861) (lf 1004421474092253204) (lf 1056861) (lf 1056861)) (node (lf 3293461) (lf 107763280150566) (lf 3293461) (lf 3293461))) (node (node (lf 57728185999399) (lf 138551552344148) (lf 57728185999399) (lf 57728185999399)) (node (lf 5167996997) (lf 981894675969933352) (lf 5167996997) (lf 5167996997)) (node (lf 16846250187) (lf 972852292208394248) (lf 16846250187) (lf 16846250187)) (node (lf 3244369) (lf 134153975529546) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p36595 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c9a928c22b0122084a927c77f109d49362ea86c49077170441d524b8c1a184c2d7524982c6044a923c0630bae0e8a922c1e30dbe1b6412f5243817a02e4017436b86a60daa920c59f0046466a91fc7490b0548e63a484eb0aa603ec911919f247147a6914863aa05f40bc24384a1093a3d3a817d02f092a12447a8502f9eca12a486f4c9d993a40bc56382bd179d40be16991e89e4b1b742b3870e993b2c0464e82c117cd11f61b0847c9e473c8c79284a9205d3c8e24a84911e4548f6191923b8aa6484291cc1c1061a05340bd5237892a438291ac4a9092a438a919c745245e11a440e881f10de219441388132382064c25c52318e8a13a42a99223038620cc0bd87958fb21e52908c1cf242148be0a886d7245b11a428b522b8dbe0c028f7d1ef1fbe3c342478fe286fb01041be52298c4e18942d7522782aa00ba912c82b10af216442b52238386154c2c15221a442488c56282bf1581488e16b82c51799488616c82c305aa2baa90fc057243b00fc03d521b8452084290cc7b30fb5485e7ab90ed09124392905cf7321e6124c88e51f586a600f408291cb06d511f6329847c9947328c9055035a3ea2e041858b72a06315e434b839109a53c9e7939035092640c290acf4b217a124c854447d81e611f2909cecd1d06124c76352118e92160c8ca9142a41f0d7c30185aea41b167c01181f886070cec181437f884e0dfa651cca305a60af45ea4ca397e60b04651520b95ea2b4c15d8b0aa41303a423f52078036008c03d5205a3ee47ea901c03f0222480600f807aa3ff12242498da307a236628fec57909f947ee02b81f8a3f315dc2bc8478a3ef17542e8873c8493077412451f5862e0c8c65d51f386c203a423e51f18dbe0c0a8f7d1ef1e26122c78b51ef894a124c801518d8e9a46328f6c74f06a147ae1b0847ca3d32bb415d8b00a3cf172402485e500ea47964208767904a1d9a897c7370e6a44ba8f1c92b11a20b4c4e051e1807e0202779c2ad02560202773cee7087a3bca869d0d3087a43728efc0a9044d0c1619d8304a3bb0cec36f8304a3b705640c551d98c06026410a51d78b6e1792317c6330c5e16ba27ac4b109e90d9e1a98366a3ab2a0c04f8b8487570eac87483b721990eae1e083ab22011036206813d02723a02206cebd026e3a22204d1d5081a3b7c2048efa881b475420684071dc5103620691d59de23bb420f8ed8a3a7106c20b840521b1474639587210d91473e207840b21e11f8e41287e28eff20943bf51cd86a610840b99173230a472e3f287818f9a1e0273dce731cf6124473051c98b36167437551c78b26165437551498bae45228e2c0ff02f5470e398872d0e5607b415781b1046d07be398872d03de08da8e0c4e90b0546fe3a7871086931d0419881cf064a0d228dec743068d46ee1a984150b760da28dcd19d0e961cf28dbc35d0af615e41d151b58272128408251b3846e024c06083f68f6721743d951b1816e035a8d7c0f309010a3e19a828ea35b13642708b1ea3230cc48c851ab806e0da28d4c35d00ba03041d141f783be018c11881f6a34f0a4c8a451a589b2138459b51a382b6055c1fa51a18f9e1e9e43787a6834b06940da80d6a33f20a43c8c8650f21467636d86d90b5d466e0ef81f6a293077c8a451998dba159c3885197829e1462227c57b0182113a8cac7d5105f20c44175193866a0aec8c8c1cf0695463e19d86e7231b189439e518b8aee0cec374873ca313010c1bd51878ca603cc12d418f8c8616bc346867c831b06340cf818ea30b09b425480db020d460e16982c1193d46062e6805107111b2e36f873c8d8f1b2c39186c6a2ff20444378782a2fb1d643ed517b8dde129c333484590a621128bcc6f10ccd1d7e3af884d0ccd45de34d812f05551fce3f9885d0fb545d6014801506f945ce2de803d09520db28b8c6510dd209728b7c49501ba041a8b6c69b025e13428b5c1c3033a160c3cb886f104d216e08f8685028e1acc08cc7891062216a089c6dd0a65021608c80170225020e04280130105000e2018002a2cf0d7c8b35169a2ae043a8b3c60301320fda8afc6e70601455e07280e303711e868af87a0889f18d4227513d8af618d4229471584363e721bcc35b06f11c4e38987210e2900260f1827b2279000e004800322ad45962bd844e8fdf20943f7516390ba1fca3f3c35b06fd1d663ac87e6800f001c00085cb03d145863f3915f90ba20e28a9c35b22a5045e0128116a2bb1fa43fa48078ebe201a8adc009000245662e48386907710b41bf475d8eba20ea3f4c75d0fd1455e2f583e6a2ab0d6c1be51538b860dfa8a8c85d0f41453e416877790921dda096c129025a00ba8a6c12b024e00ba8a5c6dd02b614ca8a4c06303f1451e2bb83eb089d066e0cd81970da20bd437d91458f8621bc430514386620d228a0c27701ce096a340c09f01a119ee34085950cf544fe27584e909b22ce265cc311197144f6073864904b544ee0d081a90315348659284e11a4144e60ab815b07f144de393872506ba0d7c22951358b6a1aa433151338e521c9c897c181030606e2896c1a30356062a895c4a30916422a131c263225a44bc7ec4263a25609c41318fb2a2631ca43908159060544be1338fa6a25b3ed4895cfc704d63e92894c485092e3d9a893d127225200cc73f51299c0a449e01a80391bf1) (ReplayFast.packedGroup 6 0x1dce30b863a82ff027c197817f0ab23b420bfc539047630bc054832f013e06fc231845d08c21d0463a8c87190218a46fe80670d021dc43b98777103a1e44416918d02fe160c22583cd1d8e127c6474dfd865e027c5e4926f1bf94b8e8a483daa5c300fc08a52df8b26168c33e52dd902a20aa96dc38f08a14b6636d8214a5af1c44396863aa5ab207c41452d3a28605f4968c7930fa94b3e326869ca563053495852cd82aa055c01752b186364ac2574c2d315d14b2e08e8146a593056c0c552c79e4a0624962c64723e54b0e0ac91dca4c349840a452c18b8619f295fc7230e561c4295ec6930e794aee37183032573193439e52b78c46089295ac1d323b5473e29c853f239e062a943c327250d4ace0a692b18da20bd2957c5f904214ab62e19154a5571d0c954d1430df64a9e42387d0a54b082417a52a3902a12ea93dc6dd02b649ea950c6d707c2146294fd14d05594a5e94b8518a53b1ba429b529b8aea14d294cc12509754a5e40e878ea52b1bec3cac79510d54a4e0a886d705e94a461ef83eb192a1b3c28a86f9090e323a919d23315d146f61c591bca31b0f7c1f5918d19294a3e02b919aa51b1b4430385390aca10ac37d8c95191e112c434838b0f9a48bc649528b8b820dda944c11f028d4a1e3a19142a50b056c29a52838bae0e82940c1ab01ad49fe3678518a4fb1f34434527b87d614d293cc4eb15d149de1f5844ea4eb1b4437d819b10c21e9c112527387d649c60b286e90a6949be0358ae8a4db18ac31d47798ef21f52935c749228549a68cf817ca4cf02dc8a3525f829a05f292ac553191d48ce22a8c87016e18a411f845118d20e2c92f9210a45b1d5c3ed52218f121f5290dc14f0d9e48b290bc623044d145e3678516906b211c41a52058b061bec8f3c847105146f68de8c92a3bf1e7441351cf82b632528e6c091013245928e0c05300aa06e28dec4d9191d46d60ce879ea36718a422851ab8b7a49528cbc6290c75464e1c584d2a31b1b3c8cb51858e8215642c1517b81e6194c12e51598d0a48ca779c33d1de5328e1db91e690eb077c902487386be46ca42dc4e510b521c6817921690df00d48da486d8e8a4702432c5b922f51a060df868090c710448e7485f8db6463242ec1df24350dfe1af837e90b30cdc8ef4853a442328a426c331237921261a991aa906300f48e6482586aa4562411c74923251f6601e918486970cc41a54225866e08921c2c35507090e261aa838885230cd414841eb83b207aa0f4c1d903d1089e19b822684470cdc11143e786ae0f9a146c33505190bce19982f284970774125424783ba091a1a3c331068d0d16198834486870cc41a1436986a60da21b2c35306c90db61a9836c88df0d64237438786aa0e1a236c35908d91e5e3ec87968faf1f643eb47c18fb21f023d8c7d90f611e2e3ec878a833b20c40ce479390621e4a3fcc8310ff11f3641888228ef320c43bc478990621e220a9c7cd02a500463e680108edf1f343b747698f9a1da23dbc7cd0f6d200641288009013209440447ad90921eb2407c859101d205642c8814908f2194431481f90ca207a406c86510191f1643287c48f3b21bc3ce476190de1d8240ec86f1039204643788108f8721bc3e147b990de1ee241bc8471099206e423881a8fff214c3ff47f790a61fda3b6c8530ed91ff642f87fc8f3721743cd475790ba1d5a401c85d10051c7e43a871e906b21c438f479f90e61c7a3cec86d0e3d163e41b858e8f3720d42c7419d8f3a06723cbc79f03391e363cd819c8ec31e5c0ce41538f1a054a008c76100211d6e3ad80108eaf1d5c008525180861f9a17ac33305e90f961ab83e487d30d5c1f4447186b211c2894c49f225149260f0925090770d6c41d52478aee492291fc1cf247d48ae19d922a86fb0d6c1be41138aee044a8f6c33923d947ee0ef91faa41f078490751f1867647c2904c3612411469e2eb91a683df1d248c840bd817a07ba8d1c35f234546be32991aea2e70d4c8b9517183c645c28c0c355230146261ad9188a2bf0cec8af514b8ace452a11bc33f046d114e2bd8452841f0784107421383c2084a108c1e104210dee1ad837a8a5f15dc297437786b60dda1fdc35f07f50fd61af83f487e70d7c1f9514183c64502226c57b0899112e2bd844a88a315ec22842a9867a0aa2156c33d05590abe19e82ae88f30d8423c430786760c1a180c33b06010bfe19d82fe83f3077c0fc41f583be07d20fdc1df03f508560f0821484af078c12b425b83c6096a240c361090111ee1b0847a83e7077c0f943a186ba0e8226ac57909a9134e2bc84d289a315e426842a7867a0a9a155c33d0555097e0f1825e84b3078c12c425d83c6097210bc1e1042d0e8e1ae83a2873f0d741cf439b86ba0e6a1cec35d07390fde1af83f687f30d7c1fc447f86c211fa266c5790999133e2bc84ce86a30ce41a851478c52451a29bc5770a6d14ce2bb85328a6315dc29845358aee14d289cc35f227148361ae9246a3f30d848fc51d983c247622d6c5ad241945b62bc916ca30f078c8c35177867a45da932c04322a5498e0a1926190561e1642c878483ef175c0fb47998f32067292fc4e1192549762a89210a4b7472c1b547a590b21e9292cc06b1c2d205e41888168f7721643dd525782b2061292ac66506d6494e3f1884e9e4f036c8fa4f239e46)) (q (ReplayFast.packedGroup 6 0x19ea046c7470695012e28d83f480230764046804b00214e460748110a71f164c2d18676a2f3125431e9178a71b16542d1861aa717124433253898a0e0fa29b1c3bb06d1456e024915aa2bb01cc8f285e290331e5c40c9320a2b710f41c34003887a000c8ae915a907b1fdc41e4d859b0a4cf40d29362a70f17242f15385a2ba0f9a9c1c64723d54e0632385aea6ff080c01b87e50fba1da43ae8075058a475a9bec59b0c354dee6d385b71b2d4de6143828106760cf49bbc0e704bd4dd608c8142a6e716fc3848676a6874d0c5db4f2789523c9a9b8c013003e0452988c6030132085a690cd2126222c829b7c5f107cd348625784df1a414db600987e68fdb201c3f64aad955a138450e536b816206729b4c7e7002607ca9b3c5d700c607ea9b2c5c10fcd4d8e19f833904814b46968817aa6c301641d0535f8d4e1284332535d8c8e19da9adc33b067a4d66079865304bd4d5e020837a8f631ec438f535586760cfc957524f820a493c3325353876e17240248388a6a3170c1be534f897a47ca9a6c64101c211ba9a5c0e902294d262e1934787a20df29a2c64724114d0e9a182bb05822b729a1cabf057a2eea9a0c33d06720b8a99fc729067a1cdc19c82e30d894cf619e833f2677015c0f9532189ca4c8299cc3330da21e7299bc7b90f9d4cd623b84d4a573194495c53338da21bea998c09308654cbe0e8818aa65b12ec1c083d6a65705943748532991f1d046475329816602d401747798d021de41a553278d320aba992c689024a0a42959c32f04124aca991c55902f94c8608f868509711f1e3dd87c6a63f090c98ec65705094c2e2ac8c1c94c70c6c53147c18f8220ca69cc4f309c234e2934c1c3029e150493485829a1b0b1408e86870521139e9858b3509ce2c6259ccd0d09e22ce298dc12f09a94c6629f8abca62f07240a34d0da62e34342798b14a62f137c2708b18967313bc26e8b38a62b1a14358531382aa0612211c40910c643642119110a62313cc690530f81e203b40dc530d8aaa155c29e8ba89a0f13c42758d06a61713bc2748b12a61300fc08853078aaa155c2a78ba69543118422a8aa0a60b1d0c367854925514c0e19d815903714b6e05f862925b54c060ac83049a57056c1f78534955334ac22e8aa8a5ff15442759210a5fb049434492a30fa54986109862d24c14bee31a80c108a14be6185820925254bde1308c9904c549ae0e7820906161b5c0a8926b05ea1f143e852f58bf2084a979d1a1044949ee0e7926a99ff158c93d4a8b99fe2a8422c8a8a99ff118c22e8cfe950b1154230845f15094bc60ac91f0a5df192433e52ed8356492418252eb824a1a240ce87bf051d19e62df8678a5d3011c0f552bb83620aba94ac19505e94a4636786faa4eb1e243df526f8ab215545ca52338e5645c41555227824e0a9a649c5510392324a64cc0e704ad325609784d2992713ac647c58323ce1be2643c20924e932061b0835f0a6131d61f881630a6931a64bb814698b7198407f8f72985f14d40d5916496cb1e540be4a63829a1b4494a817c92ef1e143c64975835614d228ac75d0fb905fe0bf851512ea25dc53181d1047e31a41858b6492ef25d40bf8c2f193225dc0e9926e92ef05fc28a897716cb476c62d4977863225d60bf851512ee25d45b28c93190e18a464a8c99239e320422f8c75016e07448d8818d2276062c01f81ad02ae323a8e7c74d105932565b28c951902155422f923318e932565b28c93190e02dc314916507be05fc28a823f18d2073c93587d50f9a07448a3818b239e32540a5927e992705fc0e8851512ee25d422c8c750de30634896818b0de2035a5b2ca6316ca30bc64c4b6594c605fc5b281a303a6324c63451bd89d648fa649c1cd24d61f4442387d50f9a20bc3a0845d190e18a42308c81228e459464a853f252248fa5b2cb6514c5323e2bd845103720e3c9134b6582fe145422e8c870c52118c63a897712ea0634896818b239e3b44228815502ae03341c7802f007e394a378c03f00ee4b3228ac17f0a721bc46408b6514c608fc63491bd257632642b38c95191e117c22a81cf0e9231d464380b70c52459422883df07020e2c649846909b2160c4158827102a207425b87190a2946f65b28a63047e31a43788c810a72115464380b70c52114422f9211237a31d25b2c6f108c23202378c17f0ad232645b286f1257708fc9375279a2ae0452378cb6502fe15a464c86f124df0c946344e0386764aea5e4c03f238200ba378c17f16ca15a464c8a630632316c0ac81d306721174643857b08c631d433d8185251a1bc4216842b07ba4ba427e46f1979249e4378926f1c051bc63788eaaa4f3033410f8e2896cb323c29c8b6524f14ba622e8c870c520e2c2254b6582fe08fc3aa8a6308ba321c3148b650c754b9e8618f450952428a946c03f24ab470403d4b658ad2326411f8a6308ba321c314846318ea1d044bb89750c1e1854215928d22ca112c62d81ab24920e3418286e30b5d2ba68f3858282ff2d9492a817f18d21d2457452e580820de293ccc6924f2484296bc7850fa60d2a574cc8f16ca05fc63481c124f2160c41987d723222ba45e452618c0645928c6c74d0c2e4b5a617c74d185d05fe11f817e9bfb070c27580fb24c2488a0bfca6316ca37f40bf8c989bfb1d54617c45d08c2321c640882d8c52) (q (ReplayFast.packedGroup 6 0x34dc6f38df3092e4efc2bb8ded1b67141c6994d378e5e1c9c2bb84a31a6614fc3878d369a9b039c12e4b9d8af20e9428045098e721c9c31d4443a7fe110c6d28509277a1cbc2188b9d1b3e122c1b94b9d881e4ef439781a7035e15dc6e4850706e6154c0c58b928a134ef46ee8de31b8e10842458431034e06bc2bb8d1b0a82062c5c744438b86010c8aa83a5277a36a42218509173a37bc6f58dd51bde36a40db8579034e15ec27584d9236a375c90693e91b66035c6a68201019a29228dac5790af610f45954dd581160d5c2bc857b1baa4fcc6eb4dd5836e15e40d385770af648349f48db301ae35340ec804704024f0c01980cd00e62a9c3b1846b0ead2e769de8b9d0afa37a25ceca310906368a518c507036e069c2bb857b1a5215f421e845d1baa4fac55345099bbe15f46f144438b86010c8aa93bd036e15e40d3857b26920f2c06b8b9d1a7e37746f18d491ba228c4066850b0a1214ec54d8aa50afe16042208443096612d48da4b9d836e069c9a480d70b86010c8aa83cb277a15ec5ce8deb1a9a4fd46eb4b9d836e069c9a480d70b86010c8aa83cb277a15ec51885071a96374c066843d0a762a6a518c1b7034e4d2406b85771462027c2a98aa6946306dc0d3934901ae06bc2bb857b1462062c22e8b9c9463069c0d78577031628c29ffd3bd036e069c0d785771b0235ec0c38d7d0a0e4ffc5d1848b090635dc6bf93491a86035c0668a30a7ff36040bb8d74a7fb1d742f053fb8c92039c13d825ca7f310ac9d947658eca01ca9fbc1a7035e15dc93293baa7eb033421e8a9d15354fce258843d1a4d173602885cd070d4fc6320846e953b15e42bb857b153a11a454f53ef823e0724270874127db498c2c1485b85b2216a9f5c0d727d315e42bd93e88ebf1d7c3f0537d8b224df29f4c059079a0e729f3c0cd087a2a7a9f2c1a7035e15dc07b8173030e141c2478ba2a7c710b49f0c5c124a14f7e205836ca7bb15dc5d385411a694f6e2bb857b27b3026430183faa7af192412e53d5884e4f3a9e9c0cd145d4f46066843d142d4f3e2bb857b07ea0fcc00a85930fcd02be05680af0ead4f3695386f6a79715e42bb93b6a79310841b64b3d81ce045255dcabb0a82156459e53c7834e06bc0c552b781624ada9e2c3cf27514f0e2bc857b25e7349c22e8aa4a3231d248c880b10c464bca9e0d3b30c751d963b68764907f20dc41f53bf8af215dc9dc53bd8c8e47e29ddc1850ad94ee6074847aa76f0d848d753b58d3e47f29d9c5770af64eb62fb83f2a75301641ce46fd8e821bf29d3cba7274b14fc5d153898dd205941825319864e0c6c57b52a98e861b3c954528380c64a0a912c5510cb221b491286b095774c6455d535f8ea21b22365c74d0d954a0628a85e2a2f3067c9404aad89e62ab28b7c5b526bd2016045840f271116e670a826d1c0904ce2c58470818f01040638e2a819f168c10a40c7819e031c1fe8041006218f424a8133085210b406e8e1f1c4a022c0b9850708e2202c402876f0fee029422e83e4826701047148041006216e409980ce818f031c0674d458ea21b0c404c7330c751df6237800d07110dce233853922f1033e02080431c09031e02080430062005406e880906e618f424a8d45274a387c04593a71c3209d48b7877b0efa200c3b6846f08e2144c2028c7b014a0a1c1428219018e033c15882431c264bac2fc8215049a32a29d3c04102e238629d2c4950c7a03742fb83f90a0a11c440587811c3245be13a817122dd4e8e36e852ea2f314bc283840f1a35456e2838d1a9b5717e430d486f84524bd2432c5f707ed213e2798b1e9013010401883731c4e38a42da81328b63084c2cd919a86eb180c1fc4373808238aa008c0410086170c2e0837506e600442d88809092a3aaa404c5b1092a1fbe80e821f1fb11dfe281819b0ea21cf22d8ce7f1e36087c78544ff8ad6056c2ba44118ad615d41acc15b0a6d066e281868f09f5004643280111c0a39fc9d28f1a82db022c2f593a2802316c4018801500264e9c0088e291bf204ce27f8e18802316c49d691790b2616c42c893a5002104162e483b700920e1a008c63d01ba0d646d58fb104da1dfc124824b0fde213c333935f0cca1cfc368869f0d421044405878122de04140b8816d02d605cc09986fb10ce21a43dd819d0336004435482908fdf18f406e87ef101211bc23884af0a0a0e841fc8ff31ffa212e2e483b722b51dfe31e80dd0f6a1ecc3bf8809109621bc332869f082145e62c893a9040608049d28fc5276e3e2a27fc27522f205c4427877f22dd104631e80dd08de11c4257850507420fe427f900f1fee3fb420883b719e54eb69d68ea927664ed29dbc29303f14ed642891791d314ece754863d275a03743c0886f1d463a648bc884b100611bc25784faa7631b7c38653af8b964ba29d6c2751d314e9e9d38eaaa75717241db85e4a7530f1c5fd53a7a03a38ac9d2c41d078e33ca9d1c41107cd4e7e149825a90cb3c6480d8031002640642d885911d4e219413a8fd490cb389c31e80dd273e11bc40588030f02212c8b7866710ca05a4376857520254e7e25783a1273e3fc29d0c4af0d3e13fa9cfc41d076233ca9cec6750e194c6e34d931a87370e6c1d1805907b94bbe13d92eea5a70704969539b81c2190423853998e124e5e2df867ea72b17dc30d53938d7e) (ReplayFast.packedGroup 6 0x15e42bd920d1b0d1a9616e84fc8d431f7c422860a8cc709dc59e461fa2a21d8a0b7c5790af605ba2f7c00f1aa917b635f91fc8b1b1da43f844078916101c8ad450f89be13cc573442f8c0e10ba286c8390bc112d61d983a91b9511ae6a8800f801e4f6c2358d888967009400a811088d708646ca44438a2a0da21f1c43d0b990dce9fe87dc86db00fc900811486af0f0442441e98b96011c10081e8815b16dc9b1400f801e02b46d641dd87824dfa056c21f1b29000e1d78002801f35bc00793e306ae0dcc6ce840b01164efc6cf8da927c60db46ca82191b1207740568daf0fc2124431e883707c61994195866287c71a7c35391fd1b4507762fc93bf1b3e0d4c9f1836d0e5e06bc0918d8b06060774070885d042208549b18d87047a005400e87db0eae011c03d8d4686e74f8c6cc436d8b6e36621abc03b1b3107ae2fc8214815b07ac0568ddd0922379a056cda90e4e15e439a840b015a0da436183a509f507ae20b836c82df172c2e48d87241a366a091c64904f64e62056c40b02420da45ce80ac8243102c1df83688197073c3a4834b232a48fa056cdcb1bbe37cc6f4849127bd01d60d381af0aee4eea007cda90af2069c0d7857b0886003c6c08d7b1a76061c6c183570116103c2da80ad1aee00ec25193c90fb61f943ee915122c61da43b7875d0246135c1b9816f07d216342f685ef07c635e49068dc11ae2350c02383c1019608043ab91d700ea07ac09086a10d521a9438f814287c7360c6c08d77094616d401d93c90fb6458c207808b034e06bc0c384d702de10f41f2416f86e6128c2da803b27921f8441b87db0eb20d5c69d85790aee141c2868d7d06c246bc6b981dd0c7e05bc35086a50f3617b41f1879f102e11ac25b84b90752013c1c3446b8af215ec2a08b9a86e715e42bd85cb0b9235c49068d7882df18fc33186f31ae9048e6c18d811aee128c6d487270e6a15dc6bf86c30d4e048c69940ad9b0636a43938735015a35fc36186a7093246d4091c541174902b60568d7d0a0e06dc0d3857702de0dcc6bc93e91a86035c1e3812286e715dc2bd83af087a33f20b7c1b7034e15dc2bd83cb07a235e46a180d727cd02b61ad808b06ae15e42bb91af1ae647e423d81dd0b3a165406c801f268e46dc6a18d79006610f4024875b0fd20412007c443036e069c2bb857b1b4a003c9df8d9d015a05bc23683cb07a2035c1b98dd31a9610f40668a9b0a762a7a1b9c4431b4a003c6ce80ad02de11b41b9848d08d511b62bc84fa88d706dc0d383cb07a2376c06b8d4f088b10f40668a9c86e7110c6d2800f1b3a141c056816f0e5e06dc0d385770af60dcc69484350b824d1c06b845d154d05be9df87270e6a1b0c2be85771be637a42468db2815b3694221800f1b3a4efc9da80ac8247033454440ad8af215dc0568df31bda120c6ea40ad9b521a9c6f4848d1461003e6d28d99001e36746d485b7277e367c210803b091620143f9836c801f36942218d371b32108401d8da90b6e0d4c9df84d70aee15ec2c5800f1a8237746f6808b09460db43ed87e50fc21dbc41b80ad1a9637046e983a9024601340278431087a344c58e850f0a7e16043b091350f06051a091d3bf1b82374c3ac8ddd011637b42c6858b0b121d5c1c4882501b2048c1f18b22815b4efc0668421094600ec2db836d0fca1dbc05281771b85003e2c585891b4a110c6cc8421007636a42db85790af6122c1b687db1006341469f8de708d635241e080ad273611b4238800f001a037c22284b31b62483425a40cb884200ec0b780cb014912d60db81a7019a10c406b83d7150512ce1e087db22a2108401d8201275e07a43b2937f01624baa222c5770af64cb2056c3c1084200ec2db848b06da1f743ae87db0eb216242bc857b015a04146e8920d1b6208042f140ad878234fc30f850b0daa108401d85b709160db43f088370fca1dbc3ed88030eb2162c29f86630d421a943cf87f9015a11143c584b50ef902b60568dc688d7110c6828de71a7e369469b8d99084200ec6d485b709160db43f088370fb6200c3ac858d0b1616241a98db90daa142c6e08dd107524f1430f877d08d612cc25a80af0a7e198c352879f0f1716040ce471f8f161c7a3bec58b0b121df26e3c421007615046e353c59b8237440338d3f09ae15ec1c28387096a01342188b1d0b024f0e4bb81409b8315e42bd93c49b73108401d85b709160db43f088370fca1dbc3ed88030aee15ec9cd84711b72003c06c8dc1265b10c46894dc1807e4f0c3548dc104ee4cb2682c4431a0a36ba591c08b09ae15dc033803f27861a8435484311646051421e8783102212ea9e1c66504c24cb608781691b8f11740524d058b16369469b8d990916108401d8da90b6e0db43ed88030a0e11c406c916301160f943f08837034e06bc682803f265a19941308dc6a65b15e434f8501079e10f46cd4d059b4a36642458da90a0e15dc9968d4707823412996cda51a6e36642458421007636a42db836d0fb6200c3ee875d0b120e942f084d71b521a94350858b1a7a17b42f7879f102e141c236847102464cb23b2c16f01961d940524dc78316043a69bcda5088636a439387350d8634dc6e38dcf1b961a9c24c91b50a0e4efc6e451b58aee34ca69bc73508861c9c3618da51b5236bc69b86a71b45375e02b80809bab141c26f8d2c9a6f)))) (q (q (ReplayFast.packedGroup 6 0x4fae330817ea7d3196c32c8bc296234fa422a845f16214fa6587845916394f9e22a845f199d0bce36882f295d32ba499953e585ae2eea9efc3211bb54f4e2aa81c927394f260e48a9f0cb21c6464953c58ace4a12529c45514a54dd69ba86b0a78311742308c38a777009400f80c2a76b09348bb53af825e0aba6a8c4611aa14e7657486fca737049425c537f85be1b129a9d19f0b05163602493530b1a01ca9b5c3a71fc94d8e3a085510b054cde8bf8146a66b15641938ddaa65b04a423f5323849a47c298ac24d23e24bae0d482aea5430474147525f83860c5c92f52878a6a14bc0af91eaa503488440d52698d0a12ea8add15b0f05489690683d6a4371eec14851ff87ae13dc90651f9a2ae04c28ebc2f7037125de4bb8142a37b488409f51b782ca057423f51b589e61d1408cc14702321ac28d7c12f055946563c28144a2b71ee41484b65829e2d9494841498e5a1c949ce41458292064c0a2515980be07e28a5d17b055d44d602a84d49cd32c2c2758cea9cb705941834df580c6466a6f3c6bf05d11e8602f8de68bc7172c0f487a10bc516e62dc8e2a868f1d1c0e383469be71a1c54f4d0780c213141d044e79a0e139a6f8c76300e537be1098ded802a00740404deb80ae01541574de7853207e26f1c7bb26490d1e6869337068d3776073825a9bb748fc8ca8d709bab4c3c2404dd384ee06126e8c15906051f8e3f183569b9f105420e8e9a8c3f00dc1e0804703d2187c0394dc983a206126e3cbf506322f626e2c1d10add370e02c839e800f172c1dd85e3107221048a887e3000e0da26dcc63f01b6092a6dbd28106d136ce5fa832f1689103e06d840e9b6300741094d87812a084a3bcc1cb0ef1352e3498d4a824300ec0904a9f8e7e2a7a6c1c1c32645324e3a08c9298b7157c62d4d8189be456243ad33d10e921ce19f887291b303bc46c44b58a8212d26bfc03b27bd1b2e19d86ca9afb0cdc9b54d0789e6341a6bdc151254135e62a3921a9aef08049d74d758d264cd2695c5651a5535ce0e092869ae31d241a24d69816e46ca6b3c5772295356e1d783bb1fb50d5e2db83569aa311746024d4f8a360fe26a5c5ab0b5204b4017839309a5352629d91bc8de307443784d43807e170c1e691549a8301641e791e0992b1a6c64a4cfd8c9209e433e4a9f89d24892147c687051d2a2654f8a8908ba33f269fc15b0a652a7e2318459153d34ee1398e2a9a6f1ccc3968655245134163708d049a6701841ce43ab8756399c1d38e5e9a1706a40d081869a0b056c23985650a652e962fd83fa9743159423f4b9d8b9e0e7a5cdc05d03712a7622f846308b22a3a05ac1d1016a06e2518ca9d173628c41d78e6297372e6c54ec3bd15392e6e5188e5a96470b740fa4a9d878e0ec48684a3187760e9c73449d384ee062246cc1af035a235e95c825c9037071c0a1480583be0d742eb919c8ff3235c46c85ae88df137c23747f189d6154c7b6479b8f361fc463280f9160d1fc607f80fb15b91e6e55a8b5901fa2df23c0c62d0b5d1b4e32486768d5b1d2c36146a383a246c22f6c1d306a113d624484a1093e1e6c6e744b5829e070c0be446f8e8a4c52207c63f049104061368d8a815f069c0d785770bda02bc9de81011ace37a400780f708de061c6f78173096a103c6ef93db276636dc10e8df0881f141c2078b92896b003c6f787390e4e4f946ef84290c7511be39c872708dd040605793bd0e721c9c2be81011bd611be9fb842d0c75040608080f70bdd040636a80af0afa12c4080846f085a1422237c46b088a15f42bc81a7035e35a40c38ba102e23712080c579034e06bc2bd93f724ca061c237810108aa2e6a237c5790af6344439c8727087a4f046f14101814635a2057c5ef0d5a17b436a84b507021fc43fc83d3100a4f2c05780dd1b3d02be9e584450b6e00f41b587e110361f943c087db0daa200c3ac835502de15e42bb8d3d1b3e12c427a83850712342c4e9846f0d4602bc02786d30201201636a85ed0ff21ab422284b50b6e00f41b587db1006362c06d93bd1b3e12c49f847f18fe21fe62f68da28fe311142f686d5096a0e041e9857909c2340a356c6ad0f374ef46e446ad8d5a1b542f68dcb0962111425a85791a061b541c083d28bdb17b43cd8d988d5b003c6af45ed8e721c9c2f686070c7517b62f787f1269217b422280f70daa06dc0d381af01ae201421e87f927aa4f3c0c384291ada1ab46fa47f98ff23592402c57b153603346aa47f9819a291a2f6c79b0ff2201400785ed1ab520163cd8445034e06bc07b8185036e36646ca8d55269205c46a380d727a51fe61018d990fe34d246a3479b8fe21d942f786d5075216dc222803d01ba0dac3f287811b2a3554137879a8fe317b46c747e98b3608423cdc171020d1e2e3a292688efb362c1348d948267141c09988048d5b05cc9e9447b802e4552080c3b3020213d4356814f03860674220879e80eb10b403a4445888a11ec6cc84a91b5d11ee23d8765a77a367a23dc44509263662222c4450b2a170c8fc8daf092a367a222c445268e0df48ff8da31b3e12849de8dae888b1b542bc85770eca111423d80170ed320ec28444459a8e4f540db81a71aaa36742228d9e8ecb1d946d2848f1b3d1d969de8da5094e36ba222c0d708891d6e01283fa88db0f2c236471f959e136456646d59b36) (q (ReplayFast.packedGroup 6 0x5346a6895312a523372a98c2d505b22c0aa97d52f082a107475b552fa0ea105c761552daa423f12a95c7450b053e1e0ff8f86aa530b4c5925527802e007c0404d2fa27e34bca25c4f328955496a908fd6aa475484a79d4f31fad436e74d821d1f253bc67788405082e436a778cee307fe3bc2a90d521043e086c7495521a9e23a62a8fc059173954761c58c94aa3721c4817849f090a3daaa8ccb7d0a8233a2a8bd1d908615456020883aaa270e9c1dd90aeaa23051c9108342aa1f015ca5f4b6b96d6079c5aa4f99a9c63e6410c8ea109223aaa76dc4951db554361ff8e9eaa17336c1918b8eaa133a4410c8f769eeb447c2498f74aa0f2d2418b8bdcaa0b5414a5cd4b91e39541624884a91e25540ea5394a0a937526c80754d7a9ae38922e8c5d103e954065f38c0105ae2b1aa7fd13f29fb2b342798c1aa9f74c6c27e54f995922fa415e8bd0a9ef302c5f482bf17a153d67e28e2903fa3e2aa79cea904323e82a78c21d043e3e42a77cdf9043a384aa76c403083a105476c54eb883a100c77554cda99a38a2a74ce47078e423aa73ce3f204a080483254e5839e070c5a2536f811e4dbaa71cf9304323a6a7cccfa31f2612447cc5247a48e219273ac4a3091639d2a70c2e72989537e39687250e1d53766fc94db8432384aa6ccea704023a42a6bd01304023e1aa6ac35d06b60f5aa63d4c705cd534e2de901aa9a32b2460582d717d1533e7fd82011f0553367c5820120313ce679b8f3d09223ce28fac0dd092647d2a65c28729120a02a64c287298f0a4c14254c5a98a389c70881ff1c2d5316a62820303fa3e22a62cf7b04023f0aa61c5bb0b6e4062a60c493200952fe2e8919aa97b00dc8d5461f8402187aa5dd4bb0952124c84554bba0ee12548364e0fa976382470584911c1d52eea5d84a9092639d2a5dce65092a3972a5cc493201152de7f28f7f0402386aa5ac63d0ccd52ce70c8fd504023df2a58cfdf1e1a12547f454af8ce2140aa56c6752959052639687250e1a0524a56c66d2451524e1869492983f13bc60f54ab999a0b4c58754a9a04e423c1008e46a94f13bc2788ad2a94b19c435654a399e613a467b54a1980213a45fd549f9f3e08047bb4e4da93e39541dd8e4ca93f0f1c1de90a6a93b3e8410c8fd6a9373a8c10e8f9aa9333c5409b8fbea8ef194ca3b5033887a40caa4bc43d1ff52dbe5b78b77062e32caa4ac5411a352dbe191830b16dd524e0a692d2a9233b0c2029082a0d30eec1d79068a6eb0b149ba54878f921eb495b4e699cd213cca43548f84124adaa46cf6709223d4aa45c4d316714fde27e93f70ad952260738110a90f13a458347f181f61fc2a20c6710d8934be69784e1166940f6104903ca84b48aca1291f0a24351048905485834206c406b548387ae519c1ee44b78d0a12da93ed27d0826100484f527da16a0ffc85243d586ba0d6c1ea45498a9249f23cac7950df551e612f82849997135ca3c4b7399960c3c1938b7299972eac1868ccaa8bf289c54048638e761ce42fe821728be02440dc44238cb213a42a88c8e881310242118863084a108486d527d8e860c3c6bd927d2665520652e845914b1333e22e8cce945345ec98d4a27944e28a418d8a70a87750ec958547fa06216baa3ec66d050951ee3d687bca8f3502459c4a27861e0c9c513547781e611faa3ad47528ee29fc1688a10a8ef0b241658a1ca8eb05fc52b82d7141d51ce5428a9d1505511e1269447060551c622c8aa2a7ef1cb439993f695d315645744dd382b2374c181545f812a517aa37c1c923692dc6a378b97061e2dc2a37d335061a331aa36c30f16dd51ae25e83d6a8d3173c1d15467871613f2a32c64904b5518e05b844c9ccf518c1e383af1ccd518e73b83b1220151860e781c303922ad2a2fc5fd042d517664a8b38a0a309a4828545ba0ce3cd4136904ea8135054a0454598bf60fda6a8cd51148a1154521545780260054061545588b22912a29c5fd042551465e08455177d513e2ab8c06983f137460f544d812a06e2a25c4df1661512612691f1288f06a415553e7a7ce336422c8ccca88b26f4a21c455138148c61629230a8831aa4891543f85ae13cc2ab8ddaa87b1b4418c8c92a87745149995439803a0e7aa1bc5550a7e31faa1ac541029e45aa9a9c3612656281a6c1c55926a6360aa19c5fd0421506640b87d4a4631cfc91844ed89da5062918c1bd09da03ec32c937490ab03ec5e148358d9e20d2129c2531ba11e2607d9230851f0a3c3df87b9105e1e2442a886d0286129c358543187360f4aa16d42d264950be0f39324a85b49d498b53ed8e824fb2a15c4730ca94f7e2a893dea6eb04743439374a8530b240bf542785560aa4095919a9b0f0c046c38302a84b058410951c5829a0c4c8e253ed839213ac07e855127d9508e0e48a9ea84305641268302a83f077c0f182a8a83b1cb4392870c8f0318c43c0541b84a60c0aa0bc12f282e4c6aa0cc0fd0cbe4dd2a0bc653055d50561b0835d0999504e0f183610ca616baa08c2510555503e13a9010a81b09b47d5540b89d6072407d92632445502609684d2a80f191c33e540582b611faa01c65f0cb63072996c4d3265a1332a00c09104254ffe8f58536a7fb349432f8c82a7ef14dc0d484d4a7eb03f45a653f3980e03f45df517fa2fe4c5a9f8c6590cb62b923cac79502f5) (ReplayFast.packedGroup 6 0x1eec3e2929505211ec605481590f621cac9808303040e090c111947b05191ec60ac80a90af2463c3d882072492088c0dc87ab0236486a3d8c25301524c049c486cd265a1ec4594838b08c62c4aafbcb372a2719ec57293f106563f62a5dc2df0d221b229f4c51d08f13ce6a5d8f38a13b544c84e50f9a7d22f2a780d0f91e0210547725581ab0205fc16c8bbeab030b341688c0aa7fb56049f593fcabeb51dc98d52e587a24b92af9c27705d157c64de89bb005d233646688cb005d57beaf79429164957be16582d715c157b62349320a5af05140e392d69dc7106c20c8ee28493038412448438f6e210aaf5c405082e3f7287cc417083a43e287ac417083a43d2af4c7332a1e0ab28fcc5f707f1429e0e3834aa13b429c1d7909ca0d747e40dc45998b4e166430d4eb9a0d63adc1ff8eb8a0d7105c202906aabcf10c4aa98438904b105441254eb843e3a5a663c3250616331aa69c5b729a5445620e84151db944362029114a16753ac77c8405221942ae855843d216555260f09548abcb45b48a4559d992a37d48d7556b8d220aaaa5ad2cd0309436e86d8fe6a73b0cec19e827704ad209620b84131df51d5e8ab92e088df13cc23187d310ae20543c282d70e8a49a408f956b08de559c98b85b5009220920edcb8f0ab2347a044c1db01121d5a929c01d2b3941561dd8da89aff12446bf925329693cce3a0939c88e318f42384f31a0aa3ccc2488f30a0ab12a42499054903f14ec6a492d5245d204e40f881282bf058c0af55e3a4ca0632af0d5d30ded577e3a686dd0e2157763a8874d0ced570e28184fd0716570aaedd17728ee45b2ae1d5c308a1576616f85ecabab059494e847d2ba9575e0b295d58dd20c0aae9c86b0fae450aad9d5b307a557461eb8502ab9f06840c255cd8b3216ac33b55cb8b860ddaae4c631072e1142ae3c181022156b61af85bf2b59464e3928723232556cead987e682bf057c01755c58896113439995c383621352ae0c6dd0a6d25d6225844d0e5a25d294ec165253956fe30384328dcb1b8437285aeab7b18a48b255bb816e1142adcc04322a956de00c802b022156d61148df4ab6701041ed55b18a3610caad7c0410fcd56b62fb85ae8fff1ffc3f555ab8c6e1cf23fac7fd0fe956a631495a78ea218eaad2c7512b471a3c361547f80b251faad0c01f0221567e1e880828a1b1d64286553d80820f34a9e559d802a01eaacdd527022151fe1e68080a8e703a4017464186b60dbca3f42498c8209221f4c5eb07d14ba6019807283bb172c02387db03ba454497451cd8c52473497a4a85a8e62a1422e8cf0ab3350cc9889164ab2f0cf4348873c90b70714035885a86eb02641ba558f80c6563aacac68f0d89564e51c806d157d564656f806b14b1563e2eb839eab1b01c40378a0eab171a5c2695589a57209629f5c65927d5192e327864b0e79561e349873d0c9e1352ac2c48d1fbd560e2489002ab03347c63d865b1a3945168a282f4aaff2c3c541806b17ed55f63ff87deaaf71914321873caaf306fc197809f02f955de36785450de955d61929142aae7042c08692428397072c1859142a70f0c0c07a86e90dc611e290bc0b1242d458631181e710b120963e9881524d211749c39161104955c6346868b0b5d55be3a481cd25ae050aab3c2d32acd55b63a982e10bd9424e3a8924b0d1619a43625087a10e424c248906eaad71a1427286b2aad31a3c8c9c38b232606c4228556780d64c5cab0d22103dd0d2e08f86850e8e0d2c3e98785102a215c40d9321092a1ac2934c11f09ca49a2356c6dd0db21cac27b86ad0cde4cb41c8919caabf0e2c97d555b85ae07ba6dfc74d0c521dcc05b8d690d4601646df862922ca1d3431d860d227247846e44dbf8c521d3431d8d69071a0e2c96d835d0c5202dc8b2857b0e9a074430b860d0c2608fcab084d70d460f34aad85af233a557c39e833d2aca0b9c4298d211ab2105c6df55658cd21ab2ab1c33d05ce214c6c655618e9a18a40e886130c1a185c6b4838d07164b6c1ae80b722ca15ecaad85af233a035c0e883cf2abe368439e555fa2721cdc32586950372359c098955d804a0fe2aadc6291ad2185c05b91650c1a0e2c01383f91ace16ac01591eaaab31d3431d55578d1e134aaaac10d0319554e2fb83faaa97174c39e5403a806552aaa8c59307f5553e21a84312a9b17048aa511f8916128c88f554b82fe306c3308c26aa93077c11b55478396450a3d8c3370c461ec411355458c8e11e265cccb9063a0c2c62c4cb9997231927bacf7521ed31deaa28c5f064a31daaa2c31d0656335aaa1c07f00a601642285541a03254fe7cf821b1fa954f602c807eaa7706fc197809f16c954e60218378a2971cb4390863a821304bc64a916d1bea452a081c0af1b5100160848005020554de26a812d035206c404d5535861e2d0aa7bc4ff1b9215d25bdcb7b196e0c6c6724bd9968a2fd418d8bd896ff154c29d8b7ea0d341a483983a720f504862db81209b0314ec6c054118d2a5042950c2c52541505e34d941684a71b8c12953c58dba4f128d7c69b235d37d62eb8df49aeb04a46ba4d2b8dca34aa89ac059226952862738fbe993f53dca508c9f19b9528615d82d51955327e1618c9e983f307ca5055338e120a1aa98d00d03fe3e12a94c2d305aa2cd2a76c41d08063ae2778d4ed1de1))) (q (ReplayFast.packedGroup 6 0x3972b26c15b1901150e2ad8543140d59264829649113e0d6c1af843108c22782b24c1cb02b627ec0ac89a72c9208fc4e15649a4d608f44a9513d8c52112a85ac35d06be02a4055913c88171d3c0e9840a92d713cc270896b13fa1a3c4fc505f86ba0d8408e811f2c9525ae26b84e1282a27e2205c9d30bd9072eb24896b190227ec89d818d031603dc0e988d51386072c4d3840b13fe14fc82f82b105ae0af44fe898b049a55aa82fc35d06c24fbc4fc84cf09ae032a205d1f10dbe09ec3a6870e839732044fd835b06be59340e589ff0a7e3b4485290b5081610c44f041cbac9a062c0e989c30e92074444f964912d6063446a912d190227ec1ae835f20be072cb2789fd0e961c3c396845308ba27aab27c35d06be0d84237845d13f257144f5505f86be0d84338827d13fa13cc16b8ddb20be141c82e564d8316074c18589c2ac97262c98d89f8a27b27ac89e8952ac9300b400d8261022a0632b23c4e12acd59163278478ac8713dcad25641861e108ab1fd63f1e3a09ac783563f84d209d47d9563d8e7a149ca3947078e0e1c0c39e563b89de13cc56f563988564592abed57d08c958de33986c6ac6b2d2499a8c0cac6709341745333861e4cca5d1c53d0aae153c5d15631812e0feab17c5d30d1e4d8262dcc07181a2efc62d8b489bc310842058de0ac5b15542a78c1cac0718a4a8f4bcd85920adc5e6538186ba0e449c09602ac5717cc2fa873c9dbb104c20d8edcac5313cc08e82c5262d589e99a8a20ac4b0b445dd5623981e1154603561d8cc213acb0e56218c8e19fab0fc4e9178558762a88f32a3af0a7c8eb54fd89d253f2aeec5bf0c8e5772b0dc27d05d158663a586c8a66f146c2b74f01889e544a770cee10d4e3c0294cc4e10d12047c99b9298ac2f4ebc079916cac2b3f8480084931e29584e04880930c09584639987250d91530ea618fe70b663f92b07c6690cde16bab06d00d0d524042a5dc75329754b9e973960d1e7e12747a5560d893e128485453f3a7e62b22b05cac909e6302ab04c68f0d360b929d8c74f2761581e836848720ed3d4e7ab84991ea543d62e9868f07453bfe20b803b06d13b8687a8eff21ea105477056058746166c1fd56038d1e1342b00c6d304fd11de1ae8391025211da529d3c114a5001e2db800688ef134423b85aeabff105c74b55fd807657ee2db85cb1b6d57e67e186a71f8d3bae1ff8eeaabef16fc3694eeb882e3baa583c28d160d5796272811f266e49a28bfc4df05b2047c8bf9268abb318a4a34401186f200441bb525b816e56f2002d25b00094ebe34d93aeab33146ca3b5537871656eaa89d5e5241951ee34f85e08c0702643018212a8e7192c23f544b8c8e506e28d847ea8070984a01417d829a0c6c0be4b658a9a2d92514ca2922ed4fc610780bb2b314af62c985a30cfd4a8e15e92ca98bb31741858c6aa52f168c23f52738af24af2927c2db03f13ac695c825e9b6315748e24d8381464b4a59ac63d01ba493a598c22f2335132e26583a294c700fca394797866a04743cb480d83520c0a256c583095a203441448d38e86053c2a692d2905b1a5415682af04a20ba2146c23f14320a3422e8b28851b0a3411f8a19096a2cd43a991970c2e3ac2146c23f14320a3455c809f096a2cd43a981bf11a6235459b87410ab21174594862908c22c7c31d86070c2a183ca9d8a632ae22ccc8c58afc896b12d43a7823f1432118422e8b1f105a2ca225acb37051a2ae4197823f1432027c2ac846108ba118c58f8b29162618a4598844b07be0fac599814f0d9e4a5c25a4b31851a2ae42ac832f0e7e08fc50c809f037e0e041c58b3128961a142c18d83105606549514af18dc6506a3dfc75303aa0d42080cd6f020236ba17ac5910b3a19fa146c23b05ea2cd4ab68ae5051a2cdc195823f14321ea43df47c783ea07cc2cd8db08f7f2b3456c8af103ce3a647be81f300ae1ef60668e188dcf1d4c2f642f585ea0e663aa85ec85eb0e6416d8af104760bd21ccc28d166e2b9419593f10d3e19ec7ec42f585621a1c1468b370e7e0e6458f8ad9047e1b9c5668a191662512c0f381cd264a0bd43df8afd105e11742c18b290a7214fc9398b328f531d4caec46db8eaa0d4217ac3190da208243d4819703320bd43e38290873308fc2308a18851b0e641468ae503a61d3c11d8ad908c22c7c30b856923b61c4436d82110f794cb60ad856703150a3611d828c8f8b195c387428d8e9e074c8f682db15e255b459a8339051a0e6611f8a18851b2b643e28afd04122b340f386870562031405482230f561eec992828d05222cc4121811b0af24a54996912d073151362b48712a65b15a4758c461163d0e6650c85790372056c0ab815511a62354a908eb1050a04340c0802f0e261c3c2fa86170c261cac36c919d07f211fc1cc95369d6309f40c685690e122c7c0508eb0a52b083c048944c8f8b1b7c6e947bda5862bf418887b184123e42373cb370d3e1ec4a8987550bda0ac411d8ad9047e28640548acd03a615e434f82db15e21a1c0f387a915fa056437387bd0f5a089c11191610c3a081c594930127120bfc39594772b851b9e0ac828d0522090c08d830305fe4c0c37392488f631d542f682b1166e1cfc11d8ad9047e28640548acd03a60ce434f95f705b62bc434381e70f622bf43d4c31904121b4411187ab0f52) (q (ReplayFast.packedGroup 6 0xc348a1494d8c4623feb3089f6903b05a447b881d11aa207418d842f0e7e053447f8953222e3d7c11e889e91ff417c0de814d25661f2c3c98d7d2af2225e4f58999113d207618d842f02d216a42cb80ab0cee00b41ad801b06c2196408892148ac357144fb455d903a15842ae89fe903b27a42af89e0815720749d185390156225c2d6823f11220c349084897903a26f40d583611ace270447f835d06be11542268902815720741b08d67138202ac47f846110f502ae40e89c1137a06ac055889706ba0d7c22e844d13b9221e2308455113502ae2178745015600b41b0881d1ace006c088894d274626f40d6819f0dba27042bb82eb085e16b42d4835d06be26cc448874f06a20ac416d825f240e0c249fb873d0d06488c4158857263a1ac2055c02d06c220746b3801b022225349d189bd0356052c4e0842f0b5a16a42cb835d06be19f4a2193f709fa114c98d87450386488c41488330f2236c4055888693670c3440e93a30a7210bc2d684611bb60b5443f494d903a4e8c29c89bd0356052c199842f0b5a227c85a874522d6417c46a492786b60d7c1b090d92212124c7b048a9885e0d741b088a8903b20741ad835f124e270c4f24927924e1184452492786ba35a422a89f0903b59b440e8891047e10bcb36881d222e22444d98d81248200a417585a5042e0d741b08a09129a278c4938209263627f44c24a09a48200a417585a5042e2824230888294130824230887f2be227f60f39509204126ce4f0890d847e118444f481d93ea16b491f8827103a24346bd9661136524364fa842f0b5a0d741b089e11b02278c98d890d130927d629d853d13c126ce21785ad13d636044d949e788d24e6a4d9c989121b0afc06548a98d0a1a1cb25442f915210bc4f3835d1ad211544fa48a9915210bc23089e6885f16b41ad835f06c227f494e89c1136628243a0842f0aca24340e1831b2b7e2ba2217c9fd138228243a0836106be4a744d985ad06b6593448681c3063610bc57449fdacda27f27a6c43d1e9959b630b8a0586b60d7c21949fd940a59844fa966d141227f429d85ad06b60d7cb38c4330c0e27bcb37c741064a48fc8f39290acdb11744544f4d86b60d747ad84911e993d661ae835f06c23d7421e8f58acd7181c9555669aca62242b33c45d2cc2273a4a2c333066e2512b32c1bd038a21ea9c5c35d06c21a149c54e099c123f42b31c0811461206e08f881aacb716a42cb85a50b3e0d741b086850d0e1fe498d88c08f17027c3c55651859a0b640bf560785aa4cd24f7c23f1121275e1af836113ad26261ae836113124c6c4f755f186ba0d84b2d541586ba0d8408f811d13954e2e34389ca92ab0d741b0894126362552968c35d06c21a143439650a1a3556c448508b856a50ba4ecd607093a1214845496b8a0a15c246ec3c321a116b64b592d109ae505446e938b0b5a13cc4ec538b86b60d741e988c891bb13c426b941509de2372968c9f90b52165c2d2859f25a125ae26c896b11a94b4627587f89f374b44aa343458e860d127b2c6cf0e861be27afc09f25a5382675182191f3527460d7873c90a30d6c1b088511c12123c25290de90a30d6c1af83611ea23d7c7b28f6d0a0e122c4e847b78b7a18fc12487b710a24e2aa8dc691055152a688b89528fe70e9c21e8eff0fe605b2880c15905fd41e61d383bb220127464fd93a32c9a23dc4ff480d8e8250d22d6c35b06ba0f4a1d5c931070624aa184c35b06ba0eac18443d5849a0aa4153872b10190c261ea83090b5a388c806892504023e12184ce2307aa0d741b0931b13aa0c24a8d907905b60b7444888c913b2071c1a589d0a0f30f54a8d892506ba0d7c83f9079295249044e395c1887a273aa8dc92504064032184c3d51c46259c18483d511920b34492430986c240041af8ff712ce3f44492951b0612032c283899aaa37445c92094459f0a080480651078a7e4fba86bc35b06be0d8486b8491220d510e1ad8361205e43b47b7cf6f092644624e5c9952636280a463c335066e2502448c891118e272c016802300520d6c00d835f1332510caf889c38c2e10ca4e0c563274526661ae835f28c522464cc8890937b0d7c1b095c09373135ca8d48c7918e181c1ad835d06be26644489463086651124ccc45d2cc22702463c9bd0e82266488b80290b4a0d6c1ae835f2cc2270422c89b9086214e410989c32cc621a441783d3118e135c0e49362acc70d6c1b086fb0dea195c7cc49bd937a5984a2152d58c363bc24ccc35f06c21b444cc4d798ab2070c3a084d91af24b542c1566186ba0d7c89e5117847a445ab2fc4fb03361352b2ec29b03f1275e46d929d1189266e1af836113364a744eb565b91164c6c4505659833e0d42b2bc7bb1a19445e11d9116acab27dc22a89e8aca7074c8f64969a25a08da3cbc93b06b60d8490388e100d639ea055c96312d222f40558796aca323bc98d8906a7470d7c1b093a291ef15642a889049163241445888f6ac9f13dca0ac68f2829445e4e389c108ba224280ac24d050139862b2964c938f18d4730499993321b3c94e89c69cc30d741af80c108a538361ae835f0899382e88b90e70922448a38acfd30e2a4052704c35b06c2445c87384931ed922c645883a500460d6c00d887b00fa01b47058e091cc2124c7064e09891e122c7044e0b86b60d847058e73094a) (ReplayFast.packedGroup 6 0x376421990b10c0e0bc4503845d114a08fc192889085e310fc28884690aba4e2c3a291df05e115762d6873f2aee21a4430882f0f3a1a1c22e923f13de57c22a3c17b01560d7c1b0855c8a8705ec055835f06c2151c2af855d0abe1104217835b06ba0d8437a8659140e150c865843d11fd150e32c8539092a150a37ac5a90b2e19dc1ad836121ca0d7c1ae90d3103a11a421786d7acc215864fb89890ada23422afc547088216a42cb867706b60d741af83612c9a1bd42a590f321a64394283881c8a9705642d485970cee10bc32c9353265e22b429d87968a8f11042d485970cee10bc1ad835d06be0d842a586d70dea157c32c891126a6151c87090cf08d210f42b08a028abf0d6c1b090f321ca141c485855f26a51bd62d485970cee02ac217835b136e26bc32c854521e51b5e2d485970cee02ac217835b06ba0d7c1b0929d12ea26dc4d1865921a5152e2d485970cee10bc016835b00360d842a590e50cb2244408888e101f63d3a2a5c5a90b2e19dc055835b06ba0d7c1b0854b21a619762b7929d2cc2268a2adc35d06be0d8425795c5131227dc481923111a1152e22085a90b2e19dc055842f005a006c1ae835f06c2196424a89b7253a281c2348a032b8a27dc0888f4c888316a42cb8677015610bc1ad835f06c2110486a90dd0cb2123424a89b7253a281c2a1c46914060d741b0931b132a16b447082f1039250541629262888316a42cb867702f602ac1af83610ab6150c885848b0a9611042aec565253a267a220c5a90b2e19dc1af854306c2442c245854b09260d7487e8de50b5a443c1ad856b0866181c217835d06be0d8427e931b2b8a1574217873f088223044c881c92aee479c4364441885e1cfc05586870ada23444eb8441106a55da2b6c6870dad15762d688e1132a1d140e493748a8710bc2d6835d06be0d8432c865d0946435c24890fb0a860e9c77f88e109fa1f6c257931b05e21d644ca882b2302595a2adc02d00360d7c1b0855b092212a40888f5c8ab716a42cb8677005a006c1af83612216124c0888f628a870d7c1b084911dd105ee0bd855b0a8616a42cb86772cc20ff4055842f06b60d7c1b0855d253a15acb2a854b0cb20ffc879455bacc20ff4055835f06c2156c2ae929d0ada4b0c44380290b4a08f4109455d88aa268a2adc35b06be474c2ad855d07fe3b7a2aed66108aa02ac4d1855b02f600b42cb801b124e152c97792f10221156e2a7817a8a970d6c1af836121b244242489112857f1a1c15f86b08a870ff42ae855b0a86244225ac35d06c226ac98d897e85df429424890ba83971cac387417b885e05ec3a3836106be02ac4d3929d13f616b4177890502b2072c29c892f05aa032a177c14f0a960c8c6c1417b921a2242055c17b01560ff42cb85a506b60d7c96a41938222482a0bdc19302f610bc17789050cb223dc39f86d1096a0c6421186f9032306448a244b582f610bc17789050f12445c10488e8832712d40bd96492c9a10bc17785a90b2e02ac33b82eb005a00a42d286590aa21e240c9911704be085c82b904d05da431a25ac4b505de10bc4f08659005a008c014801b287a233236bc2c5284512d629c842f05de1cfc36883330b5a15940c986f51152262c36b9661222e22444f589530c461e7c4178583039212d237ac42f05de196437a943d2cb51bd63c491170aca14e437a881712b2188c40ed66113e11bd632c873f0da20ccc1ad835f0f3a2184adf86f4902f05443c488910a721b44b3083190cb21cfc21186f9039a21a43e6927f087e08fc44d47898da2073cb2046d7861e0afc6ed4193885e0bbc39f86d1066616b41ae836126361b5c45489fb13f20544b3089eb03261e7c3118953222e12ee1879210832720bc40b87cd0b0649fc0c9843d09751b5e177842f0cb20d741b0931b05121cfc36886d71402054418c84230df2073c43091170f864a944aa46d785de10bc18c8d810d0a196439f86d108461be40e681cf10c2229488b93391332256431189f085df05ec055842f06ba0d844ff891105de4c6c50186d713d236047308a068daf02ac1ae836105de4c6c501817b122210bc4ff85430dae281c91784691042205499088e08daf02ac3c445438a7259342a142ef8dae02ac0bd891105de10bc9c589ff06660d741af8745103a281c29d82f1104e1e7430e8833089627da419c62312be0c2c88b481d815605ec40e89108daf02ac0bd89110dae2076b26856513d21e263c4845513ed1e26055817b12220d7c1b083590e5a0d7422546d78156281c4ca817b12220bbc217938b13fe0ccc3a2853b05e2209c419879d0dae1f5c88b82bf1ae11b5e4a6895e85e321b40e488e085df0d7c1b086cd0dae0d64503417b8b52165c055867705d610bc2d6802d004600a42d2835b0b3e0d840a6881d13fe154c3a281c30b06209c41488330f221f5c4d989c3222e085c4af878904be26540fd82ef02f603dc79181e712750bbe1ad836105e20bbc81b903b092240e23c4c81d0156270c88b895f112210bc0e185ad0e8a27fc2a98583104e20cc3eb89b30d9a0d7c1b086d7140e14dc0d5819f10521e448e2897b0f4e0b6c3c482f106a244dc95b89f68f132074055842f13fe05343c488e0938710bc055881d038616b43a289ff0aa6160c41987d7061a35c416a893a9367070c3a2938b06661e744a6895f222e))))) (q (q (q (ReplayFast.packedGroup 6 0x4c6c01685a90b2e16942cf81b11c1a0cc41d584b90ff221dc46888c900de0e0a25cc4b900e201ac44944b9805a0d6c1ae835f1c82390c72283a72b810eae903802d06ba22d443f8925075612e20bdc17b005a02ac1ad835f047a490414581a91d7200b42d6835b06be032c29c8c81086227d44f244b980da390a1c1c3831c8512d61d38e4282f702ac0bd889088831a449af443f8d12279a016c02d074a10be011835b00360d74b31407dacc224aa016c07d005a2324198c35b06ba481c1eb41798e12186a03ec02d056202ac0bc88b511820aec03e417982f202ac348802d056216b445a82c7047a22f4920814107aa23544708331118905e6158817888170d6c1ae8a3086630c3c92e4179815601f63df8890805b01f401682b1015608fc44882d3059205e4490892f12321a44185814125fe24ea03ed20700f90c26b2780aa80fb16b403e830882831d2ca20407d80fa02ac27b802d056216b41b08141066222441698921126224bc91c881f11ca24d4b268d670a7212ec49d433181560d040bdc753222e05ea178c1a106a1050615880ab02f2445c44886e7028105e615e82d312390506016894500fa02ac27b85ad2cca0504160897f131a222c4c5894111de047c03580a9029a03ec9e14141acca25142d6892110fe24c4497891511ca047c054814d0aa603ec3b087830f1e0504066817880fb00a401685a505e2085c011801b00fa0d6c1ae8331124221fc492891500da082471e83a71c750cc617892410046006c03e82b129890bc64e3911706820b4c8f1887f08b62492147d4ef1c5100b601682bd05a6247401682c905a6246401682d3038e02ac158824d0d2251241b0835f253a16b449a893b0d9e14fc14083250cae323a0eac1d123b500b615880ab222e22443a9835103aa0a3c178802d10fe02a448a42f181561d4c0bdc35103424904145402d851e0ac488b889102f602ac3a985ed005a2414463898b023a0d841af929d127616b44068934851f0ac488b889101561d4c2f6802d06a20684160924113160a2e34882ac83271d042c1402d856205ec1b0835f253a00b400d81110326145c2b7828b01f63c5a145c5ad005a006c088817b06c20d7c94e88910ade2144055875306a207540dd9117122223a4485843f10f64d8c27b882b104e241c40a87a708d2047c25c871d0d12216447781e507a9064e158817b06c20d7c94e835d03264c6c14580fd059a00b400d81110b52165c33f893b06b60d8433094b91ead0a2e4bd88eb12e635e44b741938b520ac40bd85970cfe00b400d8111222e008c1ad859f06c2096c0fd8f2303260adc14588eb1e6203ec79741938b5200b4158817b0b2e19fc00d8111132a23bc4b1866101f63c720bdc0ab11221d4c88b80290b4a1b7c1a8819f04260c12055c42f088202ac16b833081570d841af80ab253a0bc422081c9085e1d142d6802d06b6006c1ae817b02222414968851710da20ac3c287bb10ae1acc358902f09fa4c6c4778d0d2c520804472417b85e2064c0bd828f13c215a4b24428f8156064c97882430dbe0d841af929d0882072421785ad051e12d4a10840b13221f5429d882f10d912d62d685a9005a165c00d835d06c219f408a825b29f6510a205c0ab02b2064c97886df088205ec2179421130a15a420590d0851f07243a28687023a0a3a055c2f1088207242178745032605ec05585ad06ba0d844d3899f11e614444e08569135e14ec436882b0f0a215c2a1814301ee214427e84af1a1612d426a86870e461cac3e286b08a8711040c9842f05620b5cb3442f1885e1d14220819302f602ac2d682f1134e267c91189c1105626bc40a851128160b14af684b48a231104055811d023e12d2178c36106be4a74217844105e20b5c288842f08820b5c2d689fb0a82032a178c36106be4a742178745088216b488b83310a220bc44fd905f12a650d405480b1112d14462178745088216b41ad835d1bfa019cae883088663445c22080ab085e0ac416282d905a2247492083308883144422045178a76154c4854511940a185c0c9444182f600b401180290036233221fc02d00360444458433192420f5448c419588d212e40ca851685e30cc419b94a8832705ec055819313c2269c4ff966113d60d841af929d13f614fc2d6835b08ba59c444f41938a861444249843f03260bc422085a90b2e19dc055802d00360d741af83610ade4a74b3089a3087a04447ad4511887e064c17884410b52165c33b80ab06ba0d7c1b090ff087a197221fc2f1085e1964488836106be02ac4db929d140e053c2a184a9092200b400d843f02223d6221fc91106ba0d7c2ad89f71406271ca31844d12be22b40538337037e2384a0a881883270bc42a185a90b2e19dc016835b00360d8421f85110916064a288c02d00360d8488e84a502223daa21fc02d00360d842518491095204447b342f182f60bc42a385112c9a11042d485970cee10bc1ae83610aa2440c88e843d087d151e1ad835f086227a2288c2f1015610bc32c854b136d0bc62a1842f0a720bc432c8491095223849c585ad06ba0d840e4941510da20ac3c28815028612e416289ca85e311042d485970cee10bc2d6835d06be0d84178911921fe10f427e84af2b8a1582178c5470ad611042d485970cee10bc178843f903a11a436b42f18a720d6c1ae835f087a) (ReplayFast.packedGroup 6 0x19c2cf46f5865e0c6445781e303c2440446146d791e2027c44646b38056078418c82091c711ac6455890f013e37e2344c5992a4919760f181e1065e0c6448f910111c516b6446910110f116a6a988fbe8b4b07f47c24561aada15822cfc1df2965165e9d784fc8ac3078c17095b704fd151e2a38965063225e22a3c32b062226d209fc1ff1f1500ae015813f047a151c22e887c87c327141f089ba8a8f145c494413f805618ac11d823d0a2e04fc44c888f08aa073c3a488950ac21d4431d855f0c0e22ac19283490fa2211c2a385511139158611e85170c5615842cb88aa8a8f4ccc95485468b2f08f411d888f039e229c16a81ef0faa20bc44e84e926c5158644c84550abe225209fc02b0a2e077c11e862b03c208ec11b80a70356068c0d8802100321184231845d13b6273403d813e8abf1d343b9413f937e078c0ef813f275e0a9c15789ed05621a440f789f308de233a09fc9bf130e233c41187d30f0a0aec3a481cd00d658a408e877913e604fcab389010ea218ec07b84d707ba10b40c3455d86160c8c478455b93920c644cb454ba9b237e22a3c8a3060e223228bc0c10c6a552218ac813245d00ae2ae88e7062a00ac4a580a31d3100ae2ae88e70a96078c2d3854712ba50944a1802b128e1d242ae88e70a2e524a2a3c3150056251c93d87d1108e1d242ae88e70a8e181c0f181e10ab6156419885170d9a0c022aec55d062a25740158947116e4bfc4a8455d8aba151c30b8dbf129611544a7455d805609022adc3150056251c3a188d312ae0c1c4a185592925151e0f09525062b00ac4a3830b064a250c2a3895c862701ac0a2402b922622dc0158021003208fc2ae888085db0aa4153872305e100ae015894305da0c4449e42ed847e0c4c16d893f116e0474170895b0d0e244c15882ed1102071403591b4862700ac4a181e3062624f4140827f062a257418d88e72ada573218ad6532b6d0c4e015894306260c54473965312b90bb60f1865705da098c140893c85db0ac42ad86570056250c0f1855f127a0a1417082db01ee256c49f823f116e0474489802103c20064440807b00d615843c187b925420bb47094561838a01ac09f455f8ab600ac18889428abb01ec0358e188ab700840ef8019122608fc03d94b2821f027c74c402b83c6078488088e700560bfc0cf83010e420d4445b81df03521cac157893f0a8e2574170895b24622542015c1e303c24404915895d11ce24f4196802b003222dc08780f91e150c1e0b283068a97154c4a8454783c6078491545179286239c2a3895d1ae61f3c3e185168a8f250c473830d0c2e150e0f095248a2f070418686d125620874955451382f61b1c34882e28a230b6c2f644bb8e561c8cb2c8302897303ec07e8b5a896b1a1c08e87850f76215c0a192a10d6203dc98f448780361d448f4445b89c2206a217c6b50d761cf2205c041085a1f9a1d5d17d06d10d8639987250d850d7e34685d886bb40bc43889b91edd01fe020807e86b7127424390e0866b126424b848321c90c1e0f181e10dd20c1a198c5590df50c2629b85310dba15d2092d193232d02c60588321063e2e9a058cc91064e2d7a03ecb4d17da4cd460e40698a063252016cfb9087a3eea014c5bd06d5008e29c80ca80370cd403e8069005200b42d6801b0612008c88b8891047e222c450888310ee04940f3942c80470c24198823d005a16b40e781ef0fa61e143dd8023131a4a244604023805a16a42cb85a50b3e008c3fc942f1171008e01685ad2595006e19a807d00d200a400d842f06ba260c4498d69047a273c4a480b10c46079c11387a70f9e208a00dc891003608fc449401b9122445c011859f03f20d6c00d835d047e222c03f888303ce38d471b83a91c650cd6062920729aa599c00d8023018a01fc205407d80d200a448e833510fe0d7c492845b00f90d7e0148069123a0cc419ac335005a16b41ae8d69047a24ac48a80b106be0c2449888b5023e1a2498b81c9125e1e0c3c288110ec220ac4f3814b26c624d44de893a86bf0d74011835b0036598c492406980ce535403440ab8f824c92034c361004600a42cf81f906ba0eac49288c9130608f4034894903ce3e040148983047a25240f3835d1ad2273c1af84b5206616dc05544b586b60d7c21e902c8157079c01680ab0d3e17242f08839242e1d643d58de307110eae033840a86c3145c45a84bb119105ee3a886c2805302ac0bd82dd05be0d741b0931b0972144400d802301020d6c1ae80291462259a014c89106b60d7425a8d69047a0eac51880290b4a084c92081c7005a0d7c1b0892513aa25244e7949f023e0c74104834313361f543e78d7d0f4e485c10090050a263fea1d5c1c7005a16b420589d5023e0eaa25ac891038e00b42d6835b06ba12d43e987850a2e051c08f8a3113a9145e28b889300d6249225ac4b51121145e038806d10fd144600d8023097202041ad835d1462232225cc0ab02f60b7c44882dd06ba0d8498d802d0b5a12e446a88bd27be032c47085390a764e8c46d44b986b60d741eb81c7005a16b403384b50fa61e140a28147023e417c07e896e896b00b40f743ab863a54421c1d28103dd05ee0bd80ab07060a2c92089c7240e0d741b0931b06620eac25c84b500e212ee0378876896b00b41ad835d096a390225cc4b911910e0e903835d06c2)) (q (ReplayFast.packedGroup 6 0x179e021934a8b0b17a42c285e6887f173caa54315862a10fa00dc01b2c1d1ed600d8a628dcb006c372415f8036057a3d8c01b29691ebe00d92cc8d5b006c35647ad8036424a3cfc01b2ae11e5e00d95728f2b006c94f4793803652b20a4c01b02911e0600d87808f17006c69b46f180361bc23c4c01b265118be00d862e8ee7006c5e447178036492a37ec01b24511be600d91b8831f006c0c746f58036467236bc01b229904b600d812c805f006c01745af803616ba287c50f02fd1ace327851d09011ac6b0895a68d131ed440084648cbb071ca88415182a210ca2d3c5332bcd167e01d83668b3336146d381ff1b19163634784f726bd15860d689d08abb13f41ed434783860d1a1a2c32506890d6e24c835a8ab716ec3f940b7816e58e20eec1fd03b9151e54e8a848a8713dcab444cb8ba6132a28cc64f27d113b6345956487c3039c9ce43df803608840159242868f1d0457443318e824f4a183c3b70b19070615e8346832339e409c8f7082a310e42b283fa804300ac0a881c103c607840c8922b060e054401080190b3e247a183c30702a207840c886172a490c1e0f181e1032248ac1838dbf07c105460a8823f06620c1c0c8815103c6078491580270b4e36fc1fb93c507be0f864d0845513390f7e2d3802707ee00ac0f0820906163e5c1f089be86630c1c0c88151004e169c2b4932f02b60cc41fd861708690cc68e78190833b02dc8b2415180561acc1ef81910e9a0c1c01581df03c2054443e82090622221428889fd111105460c883072ca60ac43a681d3265a0f7c015833701520cc449982090622054448b85110ac222cc48d8937038a04740ce878d0f5e089438b84f309690cc618381910e9a074c996965307be00ac0ef81e1066213b40f3950889db0c4401582090042078400c807b09da144445f806b1c2513b601580a905620cdc0f181df05ca25c40bf88bb275e05440e2806b12da139408f8c6886630c1c1ef8021003215843d4807b06620c444b0433180560824188833111750f7e18381e303c20644915802b0042077c00c888d07be26c437a87a9123e230c03d897d00d6079c70843df83c607840c8922b11861d1428c81e303c20644915888d07be13b44be4519860e078c0f0819124560ac416b9653132d13b60f181e1032248ac0ef93af13521a1408f84f3038a1d3418384ed12ca14444cb834b134913b60e281e303c2064491584ed13490f7e0f181e1032248ac446802b0042006448f807b00d6079c37c43318056077c0f081e700d638b2183c30707be00ac10481e303c2064491588f12a4a3a64051833087bf078c0f08191245600ac10488f10646086410d8997047e223475484610663185c4ce430783c607840c8922b060e0cc44cb855d0d610cc60f181e1032248ac11f86d71d250c1e18383170d610c1e18381e303c20644915823f11ea15747c8430783c20644a90830710f21184198861711f50cc60f08fa0860f06440f083172a4a3abc04f80a30c2e22520c8c55b005607843d883070f1206442a889a483230784a90855b03c21a242a383070662265c0c8855b0f123f4c2b289ad039e4aa2198c55b005607060f087b083230c1c2ad87890a8e00ac0f081c111ea23c410495210da21d0c9998191255507060e083070f12151c0158519132e08240a692b30f961f243c987ad2af2223c1ef83308a330784a90802b0f1235cc3e787d10f864acc423855b0dfa14642ad8fd28a33156c2a183070ab6166421689a5242212747e443df8ab6078405b91470d1107062a387890ab60c1c0e0802b11ea242447886cf04124be40a887cb0f921f0c3e687ad0f9e146495b877307be496c48041c1860e156c01581e103821ec44d641c1860e1e242a3802b0d9e053c0e0899704124acc3e587c90f261f343d695790a32223c1ef925b06634adc4df41c1829e156c3c481e10e8607043ca92d2860f156c3c481e303c20c1c17f865d02b21e2c198898f11da07042a688d30f2b53c495443318f161e243a181e303c20bfc18086cd02b20c1c2ad952106624aac37d81c110d6238c3eb82bb06890cc63a1927b0fa2211c198853f12111e2e2a3865d1302156c2a3802b03be248c0f38f7c8ab71e242a381e303c20c94197855b220223d23c4c54703c607844e4878906160c8c4da9101121d1e2601581e112721e240f389930cba1ec44da478983be3df23b9c7432a8e35cc43c47618fee4dba37ac02b0d67088412046b183c23e422a3c23f0a8d19760f181df03c20c0417f872b25d516b60e992c88a8f16b401080190a8e19742cfc07b0b3d1976010801910fa24e40e687410d62197448f46b190fa078c0f08307220224cc4719521013e2d9232ec07b0d65151e2d687550056008400c86f50a8e01ec35885110df21d840f3865d12711d864c9831912f91be60ef8e108d631ac46fc83190dad1bd601581e303be0784880830105fe1cac0d49509055e1bd449c81e713251bd6015865d065e079c47645ad83c6078437a88ab0df20cbc18c85ac8df31be443e46f583c607840e686f51272197445987610ac224dc2798773123e0c1c88089330f16238a3b9c6d1084624b23b0c6f5127219744598741039a00ac0f089170ec21ec448f47618cba078c0f0830722020c0417f893311c61b340a5854d2a4203e43ca46f580d61be437a88de8df3) (q (ReplayFast.packedGroup 6 0x180a02fc05f00b606e206dc1ab234644e43168450809b0e9c20b85bd007618fc1aa80db095245cc401826d0fb21f6c3f081bd235605ac3d98837081e092c333811d0da21cfc37d943b108e0224026879891630bdc0dc47d989521f648e58028915f00fc22248ad915a22bc7b584a31e9d22be245848d1ead22b6a468f7291571b7c38748a98c5245942279400914f013c06548a5812a06e2451c69126fd22860e99256913f0fdc1fa85ff0a65225e9cb86430c8a2182447c68f09ee1b22084c69b025e0424b0b802f0f1205840dc419d8e66174c0ce839e9107220c09ec88f027a04e4784488f9c2e04ec7024883a932388a411cc110a7e3052005c00b10451fde00587f690ef002c92a443f801610fa430c00b10c110be005842e90eb002cac4485f801658aa41fc00b2c79203600594728e0f002c383477f8016475a3b9c00b20d51da600592788ecb002c94a475780163ac239ec00b0ead1ce600595868e6b002c46b464b8016192a397c00b2af51c9e0059596816b002c05a46cb80161b2a38fc00b0efd1be600592b88dab002c981466580164c3a308c00b0ee517be005928c8b17002c7014589801647022bdc00b10bd15e600591f689eb002c43a446d80161be2235c00b231d11160059168884b002c8ab436780161cf20dcc00b03710c3e005864b1ba909a626c8b08836f1c7c27584e1182d05be5fc845517ed040e22792608203002c3fb839e815b002c0ef86ff0e0a18448fb85ae80eb16d4332883f0bc9013e98688768017002c2f7400f8b120f9a005c1011b4a002c9ed93f9110500362c583e68017367403a803d1b520c3c05687db0eb206dc1b1800f04d2002c1f18d9b1b82368c27a800d1b5e1d9406e83671aaa05c46ca400d80ea00f46d4830f015a1f8441b82690e5e45ba005cd3d00ea00f46d4830f015a1f8441b87db22c61d642db816f036e09a436a8103088a10f46d783870e5e002c006804f009a45bc33383e5101a0d9a187c075082e0ffc6b28075082e10540808da527f235b20dbd05500eb003c0808da500ea36620d3caa11a2a117454b407580821da2007c00f05621c9c2bc873500ea225c6d140af960e2cdc1878afc80eb351c00781011b4a06dc0d3857b0bde04dc03a846d27aa366c6aa80d727a2367203ac4251b51003e39c87271aaa02bc6cc800f01ee01d431d40af9aaa351c0578d8f04d211ac34f86bf1b52003c6d783c10e5e12a4a5e446ba3fa02ba03ac10100ea3692212c2691b3216dc1e091f51b3e4ef49e58daf1006362a057cda31a8e363c44788a1113e1c9c39a80af08d609f436140af914604e439387351b521b0c05784251599228e44f8daf277a09f46cf848908d5228639387350cae1b0a44fc7270e6a1b0c9de8d9f0bde04e4244826915c9227626c84eb1629226e66984e11601226668184e11625225e3648d2e900716f4401489188ba2faa284c2d516e509a644882691b16192413081011b4a4e6428448919b5e365413a85ee8efb009410a42698efa09a42f7477d84861df4448489589121fb61d987ec9127286c26f8a1c9123003c6ae488f8af234ba401c26d1e4d04ce8b18803026522362ac853f16c51fb625888150fda4d32445cb170a7e2c6a444c889059a0b1c5804889958e0b245f34005807a0012440c0dd06cf00f408391cb06cd205625891808e5f18f431f8d9f2796362a2bbc81517150dce2db837306c910961008d4682031cbc21287270a720404388435783ba0d5a080c4250c2e0402212c4250aee22049ee45778a7615dc443c553110b15445d44881884a15dc2ac93a490ff1174670487b802a009408a470b8c2e569a212c539278d107e2a88d28880f2a9c2a88aae8203040421241afabde337458182d118c1040629c81a7035e040443f887b031104062bb841f110221e43858101080e4ecc9ed88839b5a362410e8d54820315e42bb93bf27965514080470b884a107c29c872f0e4e15dc9e788831b3a1c2c9de92651b3e21ac6b74883834e06bc9f08186910331fc29d8c7a90ff107c2bb8878880f15dc6cf8d99080e367243ed1ad164213ac68c487b883e14e439787270af215dc2bd87110e1e4efc9d693e10ce234848fe8dcb1bd2101c6ef487990f2154429d8d2290ef21dc5cb853f172521e668f853f1a3521de2a085591a4521c6a1b8c8290d7141c2478d1a884b107c2bb84218842154ca4a4421972614ec5c7441f883e1004210441fa766107a210c41b1ac9107e9e7841f1b9a10946af441f883e10846b64869acd618ea433d5091ef92056a368b768f9b4c64559830f1569065643487cd10ce20540ca44bb861e376a178c2db0976511c155872105e1218631c95aa90a3183c30a85ae906b19cc33585ae906753f460d84eb15a5208e19c87550c95208611f8852903f37d464a481d81ce09ec08a481b84e604dc59a479da712097a094c79d0252133a38dc1650dd24e241818603230e4a72112c2250e364a9240cc21d2039205e10494872565204e63884d918dd1fe69cb86c28fef01845cd454d8a9a54ea3f9c1650dd24cac23e83028faf097413147d185361a723e5cfd904da3e9a3e4c1d30e9e056c6b38567258d1f1605f802e8847073421147c19bea113cac7479d899a3254349825a8d9f1b3c29f879d104e064a2f4c7330e4a1b1226dc0fd0592136c08f92810685) (ReplayFast.packedGroup 6 0x3e5c7ca83e387c610f43ff4c6985b20b4c66a43ff87fe023e2f8808f087a4e141f14b8383ce3292555cf9919712a7654e8aab16da0c645c14c67ab3a34ba629cc951a5d30a619e85af12ce1be4a134c17847e2084173952c9823032c6304bfd8d3613f25e4cbe9180a46445d84b9b9d522dde2028ffc82db10f40b687f508c92dd65668ac5247a2ac25b2d4ed29212cd60bf84f315c127be19d82f713dd2c86101954096372b1c2708bfc873b1fdc1ce81b8962f468c6e44b09a936567459c48b1867a22c2574cabf158a0b2c5694abd97962b541688c26956b40341018e22916304bc4589176956752cca66821f0a952abea6285990af207d2556c12f0d3609341574aab86160c945ba4aa78f9a2af254fccc7196a0c6466f4a9d86460cbc18b8cbc951b0844107859b287129de53b8cd7063232ca542c74d0e1929de192830b19811f6619787d894e31cbc37c828494c70c74194832b1705286e30686130dea2732504ccf5186a33349358cbe940f293c2a88a4692fb259c155413b827625f2502c0432a99280e4b382ae940313241b346058c0a16ba4ffc095042911de6a584771ae927f656284e117dd27ee397867c93f30d7414649f792e23dca4fac33b06ce268e23589a293e71e7c36149dd8e9a27741b349f187fe3bb20fdd24d0d8a1a440fd49ef837227b607588c893d71ba472d49e990be1baa4f3cd5b26d63fc2265d25325e9131e26584c707a52796397867893c728ec15b8a0c92bf00744af49e18fee0e8a4eec43f07421a4c38b49db8c9647aa4ebc3ed22c9228e3a988a293ab017c0f949d1913e10224e7d28708f127364b3836693970b7441a86c4939301ec02083d29387270c1eb49c786c2584441a82e2938b20d436149c387ba13dca3449c18d220b740a049bf8e961c9a4ddc9bb141926f6315822100560cfc3a8879f06cd26ee15e8a3a9373135ca2e49b799be115467249b596a22fd456a8c27287e30324d9c57903f126c61b3857912ce07e24d7c29b06cd26b60eb82e7053206e2094d187025126ae25288ac935322b4254920a934f29f450c82bd14d926962fa89a38dc616ba4d0d2730d2e16ba4cfc53f2cdd267639f854c93373c54a0690109333140caca84fa84d309a458384e119cd265e5178a7d266a2aaa4cac3910bb1264e230899188ba3362134c4eb04d1263e0e4961c8e3309cc0bf4423839a108c38c8a9e931b0654948498b8c560884015833f0c262422203c4070a7614fc5554989839228424c3c01b0bd1103619f843f235104ee2068df7027637fa4c2c6e52855260e219856527b1124e24984a91ded260633291ea92ff3a1474784911d0d25f62068dfa92f715d499b843292f325e425284a720ed25e683884a9213125d62518f3a92e712a425390e692e3127c250849b21e525be21f839e92db3cec84c84952111259e34c86950b5d224e556889292cb130c90645ff8bfe0d9a4b1c6b70d7a0d9a4b0c8350bea10ba4afc0250261257637c914092b71ae4360836692b302d447f49578122030a4a0c94112ae432435590c092af1aa435790c292ab00ec47b4953a25242fc2528f4492a304b4699494f8c361b642d7494d929e253472a494f929a0ec4857494d875e0f1c727494b8ea220d44a4c79f0d89251e05180a1145525160858788928741641ff905c9283419c83286a720c124fe5388319150124f6387872b0bb21bd249dc85f0e0e186a49cc3d7098a0f7249bd1671de124d6496872b0281103e7418ec71dae3acc20784a9243200a2499c5d52cb923b64768ed2926307946c286f90542217c2d7492f809e3d1a435d09f214a3cfc43590a0925b19c43a5870c9257476489c858b241d24a622c8a7a924f06ac0d18188924b234c14249238e561c843624921923e386c1e38fe4923f0eec1de8e2691ff247447f8b76923b0c941918b8a92371b2c8c5856a923324641928323174d2466676832f16f9245ea6382e8922b36cc191832516a1244e546832514ed244621e81050fff1ffc232490f952e2a4432c8a98921b04c40dc41798b7e05e2485c50325cd24263cf846c920f1c143974905905a0b9a481c3af1fe524067e6843d1f9523fe1978cd6873b13141ce48f78b6e36da47ac3c71c3123ce02385cb22b923c6765843d1d9123be1398fd891db1aa476b43ab87560f8a436d35f0d8e16fc3cf44d99d4e1aa475544b789b221b496e84b691d7170cb1048e991d223ac50780ff141523ae07d80fd144523a650c8a5f01f228ba473c8d109ba2b7a472c1ab036203d2471c6e511892386b1d817e91bf057c29948db813600ba46bc6e50a5d2356139901091a703ac09845358e6214d2466c8cd23b123466338ae7057a313a467c12d099d233699593d891931be412d48c78a5a23162ff83fa8a5714ac2b042fd85fa0852461c52d07f52306520845d17f122fe6678a76917b22e445dc46328e122e6546845d1a011dee372853482671b740b3410781ba05cc01c81330ef6041a45bc59d00ae015400f82e3067a4c9c393858905f6097245ac3f10a6122ce74e8ff3043a3e52423cc5f18e630a49358c52906f118ca2a4803812e0fe23f0c12701e91f66191823f18d51f2e3c480d68f33033472c46fb8f963c2a333d5bb2a850bc612682f08c7f483c2fc84328c5b0e441e9424b87e24df436e8860837b0f7c11b416b8452)))) (q (q (ReplayFast.packedGroup 6 0x581c68e43e38ade579a183c33b037104263fb89c3020103665a38be7247a01f2044c7290e7618ea023c3e3078e0ef48394003800603643a891970c76042406c87510c76465c34f8089047a000c6fa80c5290a0c1ca669019051e0f1c2c288410ece0fa40238f8a87d34ba475443078c4a0784a29801d28d22e7427b89c307d2590a084c6270c4a08f46fa823f01aa0164b01946900f20f3cb2180210e7620d408489c681b30224a79823f0d420b9c04480d9290a0c1a06cc23d0c061bb4044800301b20f3c1e684331de2348480746ed847e1a841738089025e53cc183c23f047a000c6fa860b04aa0cf4183821103a215ec54e8fd68d430224305823d000637d435091af055a521437690192a5a1db41e7949b027e53fa3b6c50116111bb6305823d000637d435082ad290a022411f860301b20f342198ef129a23f12350c08910423f12305c723101117ae8bc81a50eda035a0e0c1e703810f8e72083bb1c910d564278d1c811354841aa9485011218a431287250e66000c11e81e128a600745ce946907c6270c27b86c307d3170c9c043e386aa08f404486290006514c00e8b9d2866180c10394850e6637d411f825505ce2084a6294ed0c1610cc1e587e886ab022431486270c4a08f4001823f018a0354069960300b20e941e783cd28d25484a61873b03c2180ca2984331de202540dc812f138e327c1738fc31f7e0d547dd8fb71d2e1bb42f586a102410226a9083e3290a022431d87510e9a1ca4391823d000637d411f860324b60fa43ef881b05ce2acc6fa83cb060e09540e88a9d10663f4240dc23d047e000c31d87230e9a1d4404483e30c06496c1f487df079652146fa94c5055a20843f4c8331f7d1f7e3018207290a37d42198ef10c160ac45598bc88edb1fdc92487638b360e8a305d4c5055a327c5e443e9840e52146fa8a8d06920954a7043e3aa42000c02c80d5011218ec3a8874d0e521c84391823d1bea08fc062860301b2496c1e783cd08663bc4a68835505ce0c1c0d4812f052a0e8c18187e886ab3bc421994c31f7e3a5c7dd8fb700763bfc2be87db0fbe1db40458fc122c602941f4816912d50c1e12a87648113022418394ef078e54fa183d485074a18ec3a887290e421c8c11e80031bea08fc301925b151a095441082e7298a529c38f8fbe84ab0ab4b1982ae81bb45e406b81010b364922044c3a50006016406c80890082020206cc003047a180c92d8dc30b3637ba044d53f0776436a001c60b1fe6095430580030c7608f40628089297e0074a2994f281130d5466794cd20320f8c14780491d523e2c7d0803325d223cc18387630b6a12bc8a88089203a35dc06c93830512401c07080dd1f62002478d43e3999e180c7548ffd080a0f8a305c25511650f9e2018eee84ab0f9c7f983e729e608f4001863b0e76189430580d301aa189c3968733047e0784a299433012a06e412a8911120637b21f1cf8b07c63ff212ac23d000618ec1f3860b197e206c12a8ea8903708f41f3860b047e206a12ac23d2866180c0f0823f16ee0104a8786270e66031442294d110a6509c779825506de1bf2305c23d0c160f9e1f38c8e8a2b172c28a490387a233544e345158bc2145477f43e7847a240c1f3952099bb1dac05243e78c060f9a66ac2950605314e66a8cf092231b149a486c880d301a428047ff91fe056453b434997f22ebc5f383491805000e11e890300062444a798ff30c06031480c8ea91c523ff42e48049080a10f43ff83869223000c459c23d2a4222cc64748f3840223ca459c603120603144598e9f1bf23a9c20189109167180c06288b2982f533c70f47fb880a1fd2001c7fb18a6000c11e823f0ea2206c001823d0ea2240c60b874d0e4208fca928a77260223fa40dc2e710360f4468047fb98a6000c11e823f0ea21fec7f98c53000608f411f87230e421d343a8890319ba206ca96952510a631dca238a7699bb031403b83d119ba340664a8d0099bb214c0f98cdc9a0334bc8074cf59596304c16b8bea99bb2d944224c53847a54843018c53191d32062c4808098a708f411f87510006337448180c51166548440d83d105ce314c7514c1787a2320460b4cdd92061fec1f38c8f9d3a087c7e547fb8082180ca9688530ff60f44640cc5329351fee3918dd71de50f9e062952111663a7c2f58403087a0f8c2328e910ff6015c2d89163010e0f9a459c21f1f9a05b620e816c800708f4001860b9206182a418ca9d14ee01dc3d8404d90620132422d08307c640a2305c0c529863f9c7548ff31dfe105c3ee87fd08ca10f47fe86032939000e11e874d1206031400194c31b9e22cc74e8fdb0c0600ec77f84331fd61f6c3f287df0bd6022c8b1876f108a0fa4052860b0a0a14fc0b485711fdd000e11e8903000608f430195208ab716442ce867680073bc42ad80c519023a6c74f8003191d32060628c8102da3f72640c21f018a00ec4808c8099ab30d46668cf906934adc8d083488ab73a9c7fd855b1fc9323e21e8c809207323c4819018991f323c669ccd31fe20f1c70e4cd3875e0ec47134c8f93ce323c45983af2a7d333e6679105078e39aa667c3af076239f265fcc8f20320ebc4594c8f874a206e6f682130b260df201ac0351035320620a957d23751fd621e84650fea4dba639cf851fda023c7fb4c71a09641241f1902298df) (q (ReplayFast.packedGroup 6 0xeb239eceb91705102eab1873c875b036c11f8003047a18dc31c80d501a60a8c30686131b7e0e6c17480211b92063458b81a9035a056446c85390e121c0c383826312fa102c4d088211d7234bc608439b818a0e6c3b38ded25ea21941d6803f1bae0204273850300b23f444f394e31dd631cc63843ad9b9206340d687092a661c1c142829705cd0e6e010807700f21bc43d887af0ace1c0c08593ad005e026c9aa92af0e0e06e499189a102610a8e1cd82a3047a000c9be928f01b603546f6952725ea219c6b68ded047e0ba40018767047a4df494786390c6e06a40ac88d902b60a9c8fc925b1b860eb21cdc2a301a60354010807700f21ec46b2800300421bc406a807700f21ec49f180f70546036c11f82e9271a19e406980670c7218dc410839b02fe22dc75c8c6118962b846418345023a071c8de48b780063f0c7e386a71f7e0f3c9708d69098f0094432439ba5ee098c19d89ed0da90a8e11e800326fa4a3c06d80d301aa0a8c3b38ded25ea219c1cd803f0102016402a8d690daa219403483ad847a08fc41082e720d2250a1cdc003054637b4a938767271a4df406d80d5047e372492b815b073647e492d8dc300d301a411f89e7137229dc7e8439b85ce097c13f42a3804208f4001937d251e4e3406d80d301aa18e431b807700f21bc43d887af27c6042c9b9802f075a0cf40dc839b07aa0a0495782a30136217c43085210dd50e6e06a8077004201e43d88003271a18dc31c80d301b61bc43d793e302164dcc1d6833d037204bc9be829d10c213f41cd43afabd61f7c74d439b87a615ac1cd852124b50eb611f82e705024de412f8773037254dc263891a81b7035400186390c6e08fc01080db0c1a184c6df879f075a0ebc64782e3067a286c49d88b723c20632647cded10ca1d9cb0c86c50e121bfc647842e875f00843788709267e1c1a1d6c0030c72035406d860d047a18dc01086130f3e1b2c1088dbf294a27043388f25275a0eb43b3952709f635242ce89091b8636146cb8cf71ac635846b58d57075e0ffa6a4cd5f08fe44d48f043ad800618e43388f2513820084309860d0f3e52940a080d50c6e08f403b80790de20f3c27b81f30f621c0c9dc835f04ee195438b40db9a92000c9c680d50c7218dca9383ad01b60cf4348872710be35740ac8d6da5c206126aec33d0e6a1bac6f5815b23c2061206dc3ad047a000c9be928f1a9237b497a88672a4e1d9c9c680d301aa18e411f802105c6096c06d85bf2b5a186c92d915f1b8635c206dd5270d8a248caca87372c5e0c0448680db1ae10eb6001937d0c7200846ae823d00064df49478d491bda4bd44338767271a18dc11f8021075a56b441a925b0bea370c9808d6d12c635c64f3894394ee2e0c64e8942875b08f4001937d251e35246f692f510ce549c3b3938d01a6035431c8637047e357c01f808100b235a44328d6d00aa162436a818102b61d5c40682811ade0eb435c913509f535be3ff927d170535b611e8cf71aa5357e142925704bd3526001938d01a6035411f802100ee01e437887b10f5e35246af8d65867a1cf26afc2e30b1a1dcc9cb933e9a934df431c80211a92357619e89cb8d22217c4e54d498ad6042c9c6937d004235242c691eb0ee61cc49bc95ad0a6d352608593e304fa590c09887730daa365c6c98a9f082e354a5c4c55917112ea65638c03179e2ef45fd811d27d91bde908927b254e1bda4c6c38d1ad11bde30387490dee263469a85531751349e5fa8ce98e824812673c541266a34d2656c751004227ca55dcce7160e33b48838ce8910b0d0c3ea882f01962aec3a48cad1a92488c4424cad8f9e1e9c3e987bb1a4e4c9465692171861349e61f92171a4d356e2db8443888617826aac0211a8f225c4a44d3d83e60d7a599d18b0add25b6599853f166d12ee5ef8bed0976307246ed1271f8e3f0c03e85b511ba129c4b64d37a6da43d2694c85f1069348ea6b841b08263a6a4f0d179034a46c44f04d1b9842138456a45159aa614546d34d13883610042098ed89a1b336c43e80ca9a1710940884b11962219749f34d019b4e0eec6614cf79b2e36144f38cc3882e2e0a486c589121930e68f7807c9747154c2a88b5088432e8c2104c3597e2032c5f4845517d52fbe5f7845908be330c689926b18712fc65f88b490a9e2d325f8c553289d2fbe0f787cf0f4e2fbc22a8557170d2fbe5c18c35242e33c2561cd69146205ba4c6c53b0a822e9a2a4ccf7158615244c64ac397d22b240e38be0931b2fcc5f78bf117da1cfc4c6454997c2071c5688acb0a922b0a5f0c86925521b445f04cf7984e2b545fa8c1d18420b5c8534cd5a39a4bd400e83a2999f1cbc33b4cbf927213f2652c39109f9327e7e18fb70eda2e742e58f7a91bb3c7c4798e06875b0eb483c90cd075e43a21d6c3b9075a23725c1cbf7170630d2647cd971aa616646f08c0508b205ba5cec9551d2d2dde01e8e7e9617594458482c7059e2c2a584c7e902fd2a3604b895f2ac606e24b5c04128fd240e34b85d8916704b4a04958b0d262142427c6971329211676e900a903707fc7bf48098fd24f9457447e985b20b5456e47dfabd654323b6c413082e3afa3b3c5c126ad070611f823d05ce208475c9069186a329467b8b0f17ee070466646ed8c56543a344c43d0d111a86b1a8be887d3347c03e8cdb171e) (ReplayFast.packedGroup 6 0xf3c6b4839b04ba098c0bf8809136d1ab61258003047a180c0e0823f009a0ba49be928f235e34bc704404d80f2070406a80db01a6092c19e88af000618e431b823d047e00843488727009a184c50d86ad0d961c1c37f86dd0fce263495786c5275a0c3c1588aab061349f4210886b13523432026c0db047e518412580030c7218dc39386cd067a1a4442f807900ee070406a80d3115e08f4010860726fa4e3430d928f0b7e170428986c52c86135c1e782b11ad201341df802523d611141848925114d11160b181610dd50efe19e86d7005e06e407782ae809b4e3430388650736009454e825d1f923c2c7d38d911fb23f2c0268e9884970704001823d047e0b8c99d824b0ece37b497a8867077e111441089ed1f863edc39e890b1d720eec5c1490b8c7221948fc85151ad21b7421f473d847a4cec00192f510ce1d9c9be851524b63ae46e189e71705145606980d510ca47e46b493611a0e130c0dc852d10c111161df824b047e070417180d3000618e431b8021088a183430987ad0f3e13ecae48c8e888b08f499d8003049637b497a88670ece08fc0e082e300424df49c6844524b6370c4f38c9d0e79111631c88652b5a35a4b1786c4877f000c11e824b1bda4bd43b3933b047e07041718639088a20841df8fb6888b37b497a876726760084364886d2c5e17dc485424b847a08fc0e082e301b6034c06a80030c7218dc03c824b07a20f3c6b48515104227b4222892f136e4bd4957809513de47c24dbce971f1e08647da492fa71a19e43038fb71f8e24bc1cd8eb927f924be43a8a9d209e3cd46dd8eb5009a416a28ac24b079e35a41e884d700f201dc11e933b047e070417180db01a603540018637004216341af87ad271a22dc9cb85751246145494389250c2315d40428421125e48443cd45158bee26e2125c23f03820b8c06980d5000618e431b823d0a2a208412585f90c064bd4957809513de162c8f886790c36098c2e08fbf1d722cd2125c0790382036c28a8821047e0b8c0018e091f86184430987e7000608fc06d81c105c6145441089ed1c123f0c30886130c7218dc010824b0dea1c5c1b386931a5d18469c686791f8e1a9c0bf8a631f69145611f81c105c6000c010935f0d8e21b4345860d272d070606d80d301aa000c31b8021038218343098515067a259c36588610dfe1b744db8ded2a4e059c0dc8611050e0a5414249b78382145419e80030c1a184c010896710c21b7437f86370e0e08f436592af0c72286c4e080db01a6035411f8079131a21141e785d91a1653223fac7df1d263a743fa8e9e908b0cf44228df5192a382469089c5206a13cc26f8455165521162ec8995079a0c3c6978fd1108a3e64a8545158006070431c823d136e1cc44f686710a2a1c3ca8a8d971aa634046c249ed80064d5411f882105ce35646de82191b69145603c83a5000626dc6c281c10c261a7c3f38d9726f614524dbc23d2676000c0e086130c1a036c06a86390c6e08fc48489b70ece37b4a9392f513da20841738fb7077e1404a5789031a820a1a1dfc821047e0b9c7e1823d1f7e0efc4338cc31d2d27b6010867113e61e7c4a4895b0d961b7492281670c220a124dbc003047e070448486130c1a18e431b823d004201dc03c81f3136e1f9c12583cf120613f24dcc86505461a5e4af81b8849708fc1738821131a034c06a8003049618b475c8d211f7d092e43293ad151a1a5c12549b78ce227cc1e7835e9213184c30686390c6e008448486f50e2e0b9c1b3864d0c860a020e0c0db01a6035411f88b703821094984494393723f42492c3af124a0c8c1928b96924b26dc1978b78914f229c0278ce9136d242e43389e7075e2e0a1cdc60327124eb20e0c003047e036c45b937d0c7218dc01081c11396249400180210c724df411f80db116e07044e5863708160ac400180210c724df411f80db116e07044e5839b2a4e37b43b380d301aa0a1414a8297049a06e44308a9d02ce1494296927d09ce242c1f441c1800608f41cd8ded25ea549c3b3938d26fa036c11f894324b6370c4f681c110420b9c83488fe93db000c9be839b271a37b4a93823d25ea250c92d8dc3251e219c3b3823f01b600844f6828704fe20d412f879d0bea15cc18289e71add27b6001823f01b622dc9be8637004227b441a85f512c527b6158800326fa0e6c9c68ded2a4e08f497a894324b6370c94788670ece08fc06d88b701a603540338637050a1e7412f857313da135c4ad82fb0372243408d84c116222c5e7cc891893db549cad289e71ade24324a1c0212b5a47e43ce82848737000c11f80db116e4df406980d50c7218dc010807700f20e6c4e5892526fa4e3445b80210c72272c31b894308160a124e2ce9908363f4a4b0c90108c9250e31c8295052e09340dc885f10c2057c375439b800608fc06d88b70c7218dc1cd82e7124b0a1c205c5bf199d0e6e03c8077000608fc06d88b726fa034c06a86390c6e00842ba839b24b64d9420583ad11b3258414348b786762a746c9440ba6fa18e431b802126ca0eb435c86bf12b6102c42f82850372186c0af82fb238d102e35f84f712490eb61e990f510be27121cdd38d26fa00842fb95ad2c860a14469847d054606e419d873104be14ccaae42a382be200a06dc2a31b7e000c309860d01b6034c06a86390c6e08f411f839b0816))) (q (ReplayFast.packedGroup 6 0x24540e88185021a042c3e54789847e000c0108639009a036411e83d71bea1cf4174948522f20ac41ee84d7067a181c5fe82af10c2093c13b86cd008a37243c480d703761a844da855519d11cf6a4282b107ba135c1eb937d067a1ae44e584f7055e11f44f081d10aea021461c4671a9660a8ea6e949f0432536206cc00305464a2c33880d9054601340018639047a08fc01081a522f2184441080470fbe531455781f322921cac009801d19961cf23efcbe717ee3ae430191dd1f6a0c2c5ed467180060364309860d0546013411f802105ce0b8c3cf86710fbe46241bd81a5050a005c92288608fbf08fc173800301b2183401086130f3e0b8ca5284d705621cf6001804d047a036431b86cb255e248430982a30c7208fc0d29179290a218449d86dd033a1cf40f99149003a02d46b4886516de49f46668bef1bb51cf649088671a462e0a0cecbdb17ce2ebc9358bfe81b3000c026823d26fa07d406c94c5054618e411f873d0b8246241bd861b034a45e46e480130bee217c48a819d1f6a253464e473d8006013411e937d03ea0364a6282a3047e24845fb8c9d1d72180c4db40d9809a069411f82e305ce000c9be82a3009a18e431b80210a2a03642e0918906f6186c8bc8285002e17e42fa83050ead19e6518864d98060c945f3439b850a05be23e835c81b3000c11f82e7004218e49be82e30a2a0e6c35c84d7009a45e4158823d03ea0a8c33c80d9122a19340e886a3020228c206cce4d01b21a8c0b74679809a45e4a5989210c9b000c31c8637047e23fc53b81d11236062a1cdc003009a08fc17182e7047a4df40fa82a30735145635b8d288737000c8bc8639047a08fcad286c30e560e6c13b8303255e38240db94b314ee247ca71439ba2f23724142847d06ba246472694b317f50a8e151804d03490d2e17d80ef04bd0a8e02682a3073619e428a83db000608fc11e804d00421844410834b0c26183431c86370c9a1cac9b485d88e33315422a8c568d3b0c2c1918b568c9b00841b389a109f90d2e010861109ae184c31c863703ea242437a8717298a0d9c326872f24e6098c55f817f17762f140e3834b17851846309860d0c721e7c4a486ff10c11456001823d047e00841e58df50a2a53144108611072253fc7df467987360a8c0268003047a08fc01083dd07ae37d4a62851510423294308c6130c1a18e431b802112121bd438b83670c9a1cbc939942504c633545dc8bbb175a0c2c81e45158c26183431c87ad12921bfc21f439b85460e9402680030c7218dc11e823f018a4df49c681f5298a0e6c2e0861b10be18441ed84d70a2a208434e84bf27c2333c8bc8dc929ee237228ac5c10c3617d42fc937d085e4f848bc8515060a1c62308c0030736170430d85f724b618e442f804d054608f49be81f5298a0f2c69b85c10c3617e44198e0887371cf4026800307ba135c1eb82a3047a4df40fa94c5271a18e431b823f00421f7c33c839b09861c6448d871b0de2245430847df8e7a2084026800307ae0f74151823d26fa07d4a62938d074a18e431b839b0986217c30d85bf05020a1c073825f1236327a1cdc003009a08f49be81f5047e0e6a39ec04d00060f5c151823d26fa07d411f858d07351c6643a8263157e2ee45e18bbb17960c2c97f4515804223621cdd4c513c207442ba891517e23f4a151c04d000618e431b823d047e008415882e705c60a8c30686130ce224243cf89f3131a218438384d707361f9c1e580131a790e6e36e83d71bea00843788c350842535a151c23f05c60b9c0268003047a00849be82a30bf2186c41a85c12c8633541eb42a3847a08fc17182e700064df4591804d0c7218dc15185c10c3617d442f896312b61a3c1ed800326fa170430d85f724b60e8c030801f0bea4e3402686390c6e08fc010860722f227847048305016a06ec54e825f29660a1468d89fd27c61dec0278be0854708f411f82e305ce000c9be8b23271a0ac402683dd07ae13dc35f84d713c207442ba82a3269e2c5ca5989c50d410a8e142847d18722c5ca59424b90a626da0e0c5bf0ced036e2fc8dee809b036c06980d5000618e431b823d047e00840e0824b067a01343b38ded2a4e0a8c174839b0c1a184c50d89670b3a218436586ff0dba059c12e83f9037245dc131925b1a6651445849069108d0e6e0e0823f05460ba4001823d009a37b497a876704964df494791af26c235a4432839a85470134a938ded04960cf406d80d301aa000c31c863700421a44393885f0546286c36586ff0dba059c36283f90372496c0978d3305320d7a151c24b067a000c31c869110be1a7c11e804d1bda4bd43b381c101aa036c06988af047e4df430d928f0b7e1b0c28a925b1b86279c63b88671f923f643ef8f0b1faa12a42e58372809b070406a80db01a6092c19e80030c7218dc11e823f0042013417482a30c1a184c50d8967131a218449d86cb0dfe1b749578845079e28a427e42a3838208fc02682e901aa036c069824b067a22bc001823d26fa4e3433c928f235e0a8c2e083d10c3617e4704871914c6143a38cc9411fb23c2c38c8fb48547092c0e0823f009a0ba411e800326fa4a3c8d780770546496c1d186ad89fa0f4a1cdc2e9136e0ebca6842a3847a000c026938d038219e411f82e900f201dc125833d01a6035401085f70c060a8c0dc81270d5a) (q (ReplayFast.packedGroup 6 0x1ecc3f283690b0e16dc1238fae84873f747d48fdf1fb61a2412441d98b3a008430181d9088a0fc40dc91c9053e0bfa0ecc6d7118606e2059c59d088a1494017815d239101a60d4809b0dad014603c807701a60354001804d0c2a183c30b86390c6e08f411f802100a201a4144833d12ce0efc4308025020206e409780b30c064abc21886e323160be44fa86b3055217641e781d9086215bc1748261056200843d880f72c3634bc7f094d31fee3eac80890011d4635fc3db8659064a2aea0ecc0030c2a183c010896703b1067653181218fb203665318b59064a2d9a059c069067a034c06a8003009a185c30786150042259c430807700f20efc08081b900a218e431b823f013610ac3788a9d14c624544fa82ff0bb20a5412683cf136e21b4584406980a201e403b80d301aa0e94001804d0c2e0ff411f802100d206b419d8d8526aa365c45b88310de210ac04d802f02160b8c2cc8d532bfa369a034c05101a60354001804d0c2a183c31c8637047a08fc010806910c2036405980030c2a183c30b823f004210c43788a9d0dc64e244fa898d132a23140128445121902ce0018021047a18dc31c804d0c2a0354069823f07fa183c1d2806901b2014443394e300f201dc30b80c50856048405983cf18de08643fa40b3847e0084001886d0d860b8c13e82790f6220c44f5856e80d3034c06a80210e5626843cf885305ce26dc97a80950d2d014603c807701a603541d28003009a1854307861707fa18e431b823d047e00840598d9310c201a41df8025020206e409780510c064abc21886e305f227d435985c70bb20f3c0ce41d98c2e03820cec2a91f923f4407082e9227e09840ce961b1faa3f3c78585b706e613cc8fa419d9fb23f54353837281c30b743fc40518006364c03480d301aa013430b860f047e0ff430a83a501662184010807700f20efc08081b9025e021c31c8637013610ac1f88fd3061e06742ec85af0c8a194443381d91f923f641a994d31d323f2c7e78fa709460d9401d805101c248b2080c1a9088a19441574069847e000c026860f0c2a02cc06980d50c6e00844308101086201a41218d6907a60d7c47184f7004a025c4864243847e000c010823d0c6e18e4026861501aa034c30780b301b204047e9819d879e05862be8e088203000c010823d0c6e18e4026861501aa034c11f860f01660364430807900ee185c062842b016e0404090816109ee0f3c1af86e50ade1ec40cbc7af0ee505860018021047a18dc31c804d0c2a035406980d900ee183c11f8e0910da0b8c1d68995036d0486173824a82030e947e480b51f223f3474c8e090ff60f3c7e540d9a5ea4abc012816113ea265448640b590ce3f547e68e990b9616dc0ff81211f6a1f74173875d28f502ce010879f12ce01a642982e71f69013600180692516000c026917900d2170406c833d0c7218dc11e823f00420404059860d1436259c4c686cb10c21c1c95786ff0dba065c05a93e12992067418e831106522db20cec7190d3a0c5c5ac40b58ce217644ca83cb02f602d20cbc4211fa502ce0018069009a45e408085c1047e186c05985f90bea0c1454e41018042074437893e3030902ce00180690b82186c2fc937d009a08f4059867126da466a059c0d9067a000c31c80690b82186c42f869b0d0617e402691790bea0c1431b87270bee4df411e823f004204041ed81970ef62714059419789ae000c2e0861b0bee496c2fc85f5060a4e3431c8637047e181c29c87e70a92005c9ff4101879602d6a7f8e0881672ec45f48bdd24d63022034c003009a08f403486370c1a0364010861312ce1b2c9578921067a1c1c43086dd047e45e4059819d0ce237d46b493ad141249f49978b6e8167000c0269485047a01a431b860d01b2008430989670d964abc19e88610dba18e450d823f07ae26346fa93ad0ce20ab415883af17622f741048bc880d31cf4001937d01b20cf4026823f22f202cc034891503a21a8c080867880d302cc001804d290a45e4034873d26fa036419e823d047e39345f38bf7032e37d48cd8d69003a02d45fc8865168e028c47841979c9a52141458c01158e0b5c7da40b380060134a42917900d21cf49be80d9067a08f411f94c51bea466c6b48a31003a02d443288ff1f6a0ebca554069800601348bc873d26fa036419e823d047e01a40cb891503a21a8c06b8101016628c497a8a7718ee088e12682fe832f01a4001804d290a1cf406c833d0c7218dc11e823f0c0e39345638c0317ce2ebc5fb81c70e86450c98287cf17fe1e9c3e182f310c2462c12186cd17b6079410492a5032e088a179c04d00d21cf456180d90d361a4400180690e7a4df411e8bfd19aa307c7044243855e462c1218bdb04120bca034c003009a52148bc873d26fa036419e823d047e01a43c48df5233628c44ac47898e7a000c9be804d047a08fc3388207239a180c97a83af003a0e7c5188c5280d3000c026948522f20ac439e937d01b20cf431c823d047e3934a59829b1bea466c1498d69003a02d443292f505fe01a419e885f0c3616fc36184d7075e333467c933517091cf606c804d07ba1cf41eb823d1bea46bca42828b09f91cf611e804d00060f5c6fa83dd26fa036411f94850e7a19c49578cd509ee1a6c12a473d800601348bc823d07ae37d406c8639047e008439e82e90f12) (ReplayFast.packedGroup 6 0x86475340798ffe23fc53b818b260210ac05b8078816b0144001804d0c2a185c11e80c5016a10a421680d722f24cbc06d8121a2ea4bd206dcfd51fa623d406d86711bea092a06bc003009a02d4028861506f902d611e8003016a013406b84310c06185c0288e4d22f24cbc7e980db0ce237d47ea8fc9290a364c30a860f07fa18e431b823f004204844b38861024613ec39c931b10a2149ca3b82ff2391048e001804d0c2a183c010823f047a18dc31c83fd00a2364c05a9179290a393406b8431265e180c7e48fd50c2e3f4c06d86710242259c6fa8943195a1b2439782dd272d04866fa81f303ea3274009801f0b8e17547da8111107e0b9c26a869f09f6254c1b940db980615645a340d7800602d472691791b26014402686150c1e185c31c8637047a08fc01080c50a7210ac05b80db0242048c97a92af2802007406b81f303a2259c59941239c9a092a090ce4d018a52cc09082070691036e30b80210c0e37d4a598be7175e2fe460187430c46321c5ed858b10a210fc36681cf10d102d60018d9300a20134307861707fa18e411e823f01aa034c05a8d69213a036c21886031f923f547e985b702464a3c99d85c70af2076400a8031007e230c1b488f703721f7414c829f0eba3ed413f85e111121fa2091cfc91faa16dc84e88670b963a647e58eff0afa1f6c3ee8e090eb21d748c093a10bc1036e0268003085602d484e8051047a031412580db0005048684e824a816b08f46fa805901aa000c0268617047e02d421886031faa219c7e980e102c2048c0ff857d0241058611e804d000610c43018fd300b2034c06a8d9300a2183c31c926707e225bc461839d02c10386010818b031a00fc3d740b5847a37d402c80d301aa000c6c98051009a185c31c8637016e370c9d4896f1f9202d409793af03720bec29291c8816b013400186170c1e014406a80d3085618dc05b80591b2618e44b7823d1bde01e46fa83fd047e02d4292856e816b3f546e185c7004206e41ce809b12a20eec7048031016a23da03ccdc30b3a00842b286eb02b21b5404d8dc9007e254203bc1ad0a6901461d28003009a185430786170c7218dc11e823f004203140288429085a1bc445b80771bea01e44b3886101c252141ed84d705e64bd49578247004a49c44be880d05624c6c2ae82dd024206747e942f38492092e7c88e991f961fec7e64121861e546467393a681c3000c02686150c1e008403c8967047a01dc6fa823f0c2e014421686f1116e10a492d863901aa034c1e8928f192a167407086771a5e382497a92af0efe12cc93882851336048485590bf111a3222070c0e1122101e611e80771bea000c11f804d0c2e0084028842d0de222dc214925b06e218543078639267607cc0fa917907b6007400f859d0af2135c97a86cd022209247e980791f6a20846aa924d04fe195c3ce86f7061e5462124ca9d12324e2418781019d4a08647ce407983e6017c0dd84d703ea167400f81e505620b9c27b91eb0a6222145bf951880ef000c11f804d0c2e0084028842d0de222dc21483710c2a183c31c8637047a01e44b3886100ee45e4a428249055e17644ca8247079619c4125407792ce000c31c8637047a0354069807712d60efc2ec8101013627d49574079804210b437888b7085201e41798915153a2464a6b9271061f14ec44342f3885210b401086f1116e01e48bc824929660bcc1ed890306be13f2179c3cb072206dc7e84107891e041a125c1b71c11092601085af0ef6162c9578a9d0ce23f4c091c12304874c2c5a641238a761544612407992d60f4403c890306be0296697808790a60b9c7df4079804216bc39786f913e6214c173828104c605fc4a0891901b2154c7e04051874a000c02686150c1e185c1fe86390c6e08f411f802100a20694a4283dd07ae135c6fa807912ce0abc43082ad0df221442e38995048e19c404386f1122a0292043c003047a091c3388021009a069431b86390df221448bc8617047e181c29c8243122a15946e48519024609dc7cc808706563072123c2f9255d090e2e383fd296602967e48fd511ee255401b8df8810f2f1c5e5966f177501e611e800300a20f5c6fa804d0c2e08fc04384310c0601e401086f10ce224547e983dd07fa029443389b71f9238641ab8fd4814b135c15886bf00fa3f242518fd8810f08f4001805107ae37d41ee9179034a013430b86390c6e08fc05b80870b3a174c4ca843f014a090c48a81d10aca372427e85eb048e4722121c0b71bea19c495785eb23163712052c0030c7201441eb81a5010e10fc36686370ba608f46fa89950b8e16741ee84d7074a013430b83fd047e181ca5982432392029441082e720ca2e7482c40a58006181c11f86370c2e1b3412180b70a7245e4052856f037637242f5824785fe45040918922848714e42b294e5014b48446934087847a000c02883d707ba45e40d2804d0c2a183c30b86390c6e00842d7858b255e01e434584f710c227843728dc480f308fc41082e7136d0146001804d0c1e185c1fe86390c6e08f401080d501a601dc03c8051267a4a3c0f98df50af217544c6828907a6076421880b3037204bc0938299053e1b5c03486b3010e4abc175918b09fa171c2ce83a5018a1a7c926856f272e05a41308243014a3a9c7508e950b6e17844218248814b00ec052876b0ede)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac4033810328c22b0c2b38d2f07362abc76e8ac48acf000c17382b10c5a0e2c097869b105a0954546876322962a1455085668ec7000c010858b10ca01e42b3c8a70c463f42081c003048218ac02c921d11fe494c1e7896b1586159c57481a10362495c11b91d902061d8c10a4ae99a5e000c17382b1105a47ac1ae818d0a723434562c4611221159e00182e7071604bc8b6869b275e20b412a9477031a506c2b3851d10c23bc444688a7198e3f42561c00300b2487448b4aaf9a322c7caf28d1c9543211c7708aa09557229ca4d4a8d8c5a15d43a688c50c7529de33995b294c33c046fa4a2982fe25c40bf8bb7058a2afa3d6d5f509f903ae07587ac941f45b41e7931a9413213c37a48ad90a21fee31385d88e531cdc39486c88bd717ac45684a70ff527f6ac08ac885672b041598ac492e30b644b849f7977a0b4456349f1859a2f324f7ca0f09c229824f0c1ed06bd17fe2ff89e093db17ec1f949e99a9e168ca0d45d18a5617424f0cae105a63182183d4650c9203be07780eb060e09624e6c5fb07f1272e15a8af4938b594415b8bd493730b3416382b515d526d63a586c49357319457282d3178517fe16682c716050eb63a783ac8bf717ec2ff4889a52e0fea404c0cb18c9111e2eb920d2b5a111c39747cb8f9622244048c5e93432c2c57489a113530b5ca1449a1ac4a2fca4cdc72713652656276862f09b52646010846c931b0cbc1918c6a90c7113422592fb034606c4431498b9bd60b8a4bec72705c525ce16382cd160d25c61618ada92df10742018eec92932524301470f8e961c3a4acc33d1399236e3d788da92ab0ff42ba807892a71d2c4f943f587ee0fd42d1879c8acf159c0c6463f8b36164c2d1863e92a313f44a6d1772b324c6a4a4d2fb22cd1bde30086f7042925162a985511715250e01d8b76925b491449649378e561c8436146558e661cb432a8780926b146c21c492f89164462492cacb17a60af45f5491f864e32ca3c4c78929f10d4e010807b06a616ba26dc74b09b524460658a7c921b1af428a490b850e57dc13f49098f02114205ac0b52a0123fe00b92008c33487c30c48f598fa047c57047b19e2a00e4751423f8ea20cf4a5d86910e4e0b7411f85128edb06c441688508c33494c01f807b0eda57cc6f540ad8c3202b201ac495006906562a2819487ff00843d843a7874e0ffa290c7230a410d262fb834891e312844b948dd8c1a262a15fc747057d22d60e1918482c7058c45a48ab8e9e22aa428c02110a10d2e328834a91b3146c213859307f200942ca847e918b184c30680210b5d05860f281609187000c12048b7837e3e6a0aec15d270d178e10085e2829300840a447df8042175c90687df08e62142457c44f1be9229e453845d1a2a13cc58e48a7942a13cc54b488d932229e2443c6fd0bb1221616c8a7e90d7030c0dc484d87fa24da423d11521d6105c77c4821892e2082422cd0f08ba2a42421c84312e23d4a421d0e721da129c7a848319fba3dfc7ed808f1f2518160108604904312744fb4789a3061e2240fc26b1f5920261698ade8fff25f40ef82a68827106c2098ec680f3344c03c47fb891e26ac87246a1a9a21a823fac59b0fd300748cd47e598362fb416b8acc8fbf0f3ca8947d985aa0b4c59647cfabfe3eda3e5c88917791e56676832d16f91db6a0f87948ed71db43b5841b1d6d1ede26b948a8f5b03bc0dc478996060aec577477f95622d041648b448edf2d1c601832717cd1cf63a886c48c472dc431147198e7a1c623b5c76d20e11cf65ec8327061a2f9238ccb512a6a2d1238bc743279a213237bc2f905091bc632588d68d4704b4268469d861a3302302c6fd0c091a262cc8dda8cf3025410b4623996a2de418d8cde8bd7482c4d492371159166698385988ba31994406459983b615442a98b9680f301e48e989f08b17184c3a687170dea49ca2c3c6fd06cd15e64d08366868f0c6c1a345498e9a1c4229ac62b0ba114860ef872b12ce13d226dc79f13e61bfc1b3444580be466a0d6c15b03590efe36f8a84875b1b741b34141828224d21cec10b021a00ba1bdcdf506af5114711435380ae0d7a0d6c1ad0ac205644f443498b8210a430d837b0dba00548fc42f39f6a3f541018e18853f0a7c72a81fd20550a7e10181ff1c61092e7da8f7d03fe3f52124c861047f217c2df86ff0c3508f630786151a8d07664b385d883a300fcacd41418f5a1a340a041a58c4a189c41a85e8833b07940fa81619b0a15e2091cd450cde121a090c74d294a13b431d868d0e2d037631d91971749036e290856a81af207c9d740d388524e52062c1c709b502d66348b0105aa2c6203cd1d31dbd01464b39314809b0954173400380a2000c02686150c2e08f411f80b500f245e4a4280c501a628c4216932f024228c4216824881a7008447f8a7718ee07446e486d5021a2512062c00300f245e405a8051009a185430b823d047e37d4062842d265e24540908670818b08f46fa800300f2069405a8051009a185c11f80c5239a03740e8892111fd031649086710c9901e60288003009a18541be8078816f3a7410c8f9480f3000c02680510c1e08f46f7823f0006013430b8051016a035405b94e300f2279a05bc7ff11fe29dc63b8dc906760434640407981a6035405a80510006013430786170c6e08fc03c83bb1f3e) (ReplayFast.packedGroup 6 0x33ba058c0b10f2a3192011c02306a70cfc46142418d7a1cbc37541db9042210a081d1d9089d008e011804b8006020a011c1030046000c120804b05ce0ba413c835303b6040c01180030482012c17382e904f20d4c1e98003048213f49d782292a450d4e011810300060904025961b05d20b9c31585bf0c721cbc22383098c560084307885112ce07b42ec41db8082182c6f5807a80971afc35b83d30082170c03d804b0cd619244c5404b80f6015c47f83df004218bc4b182370c020d4a011c00300460ba402587511219012e081802305d20b8c56286910006494c01085130c6e218426b83d10096090497d89e110ca1854471404b86da0ba4171869110c21b3431b875111fe0ac412089e111ba076c9c68309009601e429c84610df50c268f5849f04ba45c448d818d14c60c220edc60700421854218885113ea14e437c849f0df6032c0e68c6b18a2014618c8ce8809723d41cd40238006040c0288a5105ce325450783d103b6090497d925300460ff4778804b07e9008e12092fb11fe494c01188890a3610e412ac9492a45008e1738c95121a1d3412092fb0d36186426b812f056210cc44680232992063412a86230d110fd641283f483b7014452882e70d362184507800311fe18e40818c950c6e203436e918b107e147430c92530dee0f441d2844300f22a7c0ed47638cb21c5a0edc07929923f4c0c68fc903b612943b14a51ac8601424f7c46108aa29ea1facee321e2107476f42698c76465ca2c405180a209a41fa83d10ed924b623088928edb34bc2b340518006040c13482410c6e0b9c47f92530042110c1fa80410b8201ec1ef8057046e17e410a80510c351ab6a8294b0888718e431b82e724a6008430a860f1186259c4ac86190dee532411b85d90ed90fd613481030d5909a6001810304d21d441fa8241121a18ac46e835f243e0a121fac75104d2110c00188ff24a6040c1588241121a4e3497d862b10ca27bc8f584d707a21ae4142920315d206b4298807904824bec446887901950d669e08a5084d30b7400188ff04d224b4922860d0c2626f412042698886040c13483d113de3512134c10300060b74221827708fa0d643a892530bd609a4120890d25f621940c6891924f90d6647f925309fe15d42b58185034646cc1ac916707e90d661ac929d0dc2097a221c00302062c04221804107a201ec1b0805706be1d446a286f910a1110e2218b0105ba000c47f925302061d4412092fb0c561d5c3f995e688872c2429c8b0104ee0ff416e869f000623fc929802102060e9415883d308fa135c36086b90482243497d862b10c2185430787570df21bdc4fa83530b8e00c453e8fd51f92534c2214a7d9f32032c43fc87f14f92c06580800324a600840818285243a1d4458883d106de351430789f296234b6c01083d30872579c21886b910c218543f991d9048202f43724b0b823a32c2580c00316012c261e8842d1a892c06142920315d300fc0c1818110ed2b1627b8c949587400478a849520212abe27b95569557101488849ef87a624462e095b28ec73ca47908f41011e3d0a07ec0ff01fa2ada090d5d90c75040e00181030ec61af4090890da4da0902375c6eb12c51d8e0908103079e351237dca5713de032a316ca1509c22a4a28acaa51432138448841218006048224fd63f0df50e6e52d8c6115c231f4b238bbe84d32a446548c07163e336c43e823f823a559a090c059243a23fc0108103079e25ac15887510c6e08fc1718a71024214548f5839b0cae1adc4b18249121a1b342e38269093e585478684891fbd127eb0a849f090a3c4a134c3fd0d3e0e941348aaf1fc20dcc806440d835a0612134c6071fa209a40e7871715550e6e47f805912d60f3c92982410ea218dc53891eb00420484130914900f600c41d2817b050a24dc1cd868d04be103442882370ec60bdc29985390c5a3434557891101423a8a557c269064a2aae8d28d308c5b1a7c6868fc91fb2105c8d5863d1d9914563a8862d0a2a569211fc7510d220b7411f872702f6185c322939695432dcc5c04a8d8e0a1bfc4ac47df86ea113a0b7c0dd0865040e081800311fe494c17482e7079e25ac120862b0abe05bc13c87df126a10cc8a58439151a5084aeb856e951b34bc8ec8e08926b18e430a8cce8fbf0f3c316838b22da4ebc323847f0fbe2144ad8416f8206000c120862b0abe016490e925305d20b9c1e7896b29920a1414b8251049a24d40b78d2f1fa224640c68565151a10cc8ec9605089208da546c60f0dd6218249ac62d22da2144a3b89350865229e698853f1a591f7e21c87df2bcd211e508845d160910260d495ce82070164001921d05d20b9c1e782410c56040c13c8409275e34bc22385679fa2403c10f8ea2888f18e42df8a710492333c34c88c48813159c0818003048218ac02c88ff00420b9c1e7896b045e26b44998229088e000c0eb838b22da191c2e8847f151a577429484091555159e174810304f2000c120862b00b2487417383cf12d606342b393af1a5e229c31d88470e9a44c454f8fd0914f18e453893728ec747e49be844f2861159e02c8003243a040c12088ff00420b9c1e7896b04521d8c223d20d1a5e159c22788470c72111a3b1c18d071645b4a25864726e63bc455545679a423822081c003048218ac02c921d24a60ba41e7896b0702)) (q (ReplayFast.packedGroup 6 0x28451041e983d2187c3d180a10fc507760ee8848836f18d4060413585522fda081c1b70042040c9af81352c6e1e7c0d287510c7617e470443bd877a39dc1dd8e5e877b0f1c1de90e88693391c813908f1d7a41bc10095fc820706dc09a810307b23822154c4611481040e0db813507aa1ca43ca88c30fea53a442991af06ae18ac7338781046e0d2439182ad055234cc1268102869318ac3c08237235e00843e385c10bf225644b38349055a113c69947f5816a3efa3cac7550bda0d5c3ca823b0eaa1f1c0018e09239a20da3e3c003232e20da3cac3570f291ca61ea81b70e521d542f6835712421e560018a41168e027c75140c1818208da394c35700063efc05a84630b4b283452682d7147d0f5609a81b71f7e1ca442988c30c560f742d283db0f0208dc461862b10a6000c0108da10ace0f542e085f903d647644b38015089e0ab46a88617085a24d489d94ca8e5304d41ee81b707b61ca42e0863704761d540108da11c120d4495785f9033e2bc42d785d3087e1b2c123861b126a0a023c0d1af036246a434c82ac8e5306dc2b341fd83fa3a5a147c2c1195506de0db828f1a5d0f66114865f11860bc410887f5041d0a3e0db802107b21ca43c0828f0c6e18e42e084e707b60e448a4893122ed1e06114959d0cbd0f6609a81b70e4e09141a9802107b256748bb93b50d3632540f6862b0f0218e450d893110c20f743e08527238d1e060db872707b25674114828f90660a3ca9643d98e5206dc8a483d88e5306dc393d4c5106519ce506845d159511064968d20836f1d4401081350d8e19ac33986fd26be1a3c34881b70882531446191490c764d7c346866b0006214453b92fb0a8d1bee192830b15fd1b262688d2e8d0747b40cf91dc87b30f64273465f84521f1a2ddc0132b4112de4b382a8853f53d414f821f03fb37e40fe8e90895b3aac40c8fa288d3538c7e443318b6e16ec84d42d1806e00f470342b79d6e416410f9074856b29841ed413d9f8a53ac7da413b915e483209ac13b026a0ad409e8fbf13420f6c30c8356827b0ad409e8003027604d45068abf15a607343a283dd07b61a0c1b1838113420ae411d959d159e2b3432f82b7095a12dc46a80ff08ce11a433d8ab11ace2b4215bc9a10aa2154c1988abc856b04ec16889a1056a08ec15b82cf12e2567428742b7a9fe0adcace82b88c3308ec6fa42b5827604f4168817f15a60ad457a89a10476319a168c13d027604d416883db09d2186422e8d2f07162ca230cc00314310b4609e80030276287470b80cd1d2d04f609d813d2ca2000c09a861905a228e4364965100060b4451c8a2907b60f744d0875500420dbc22e823b178218a41c691970c1e30a230cc135027604f4b288003149a1864364c4612b0118660019651149a05fc4e283db07ba26843aa802106de11746098629071a465c214860f089e30a209ecfbf02761bec30c8003027604d41ee86c9298a09142f3813c8df72684b2894ff056e0ae411d959c8d9353fc92c88928d13353413146839f7e186609d88328663594c55842b986622b4c15c8ac086630b444e242b7ac3e05fa09dc6830d8e584430c800326be1a2c34686910dee0adc5df8abf147202847df934306622f2cb29808502750cc630486c9065e0e645a042b7ac224d7c345868d0dee1a4400186830d8e195c8e886191f7e0acc4f182b70d12594c5668ac9010a2ac405080ff1d110ade00189e3039a0acc15b832906560e645a842b7856e2b5456486090aaa3cca15bc2b717ae2f4430483308def2144ad346c98392195c799855117851a264df82b32ca602144414683826a18642c681b6856727c41594623845a514a15dc9b90c462b7415d8ada8c470b4c1608c46851f2c841474619826a4d7c34892e32989138e55a8fbe899b188c27182b5059a2bb2163c00314b104d609a84cd058e139c55a80030df604d416384cd09ce2ad430c80031041186600182d109bb118c52644cd826a0b1c37b965116320b3c56f42c7826a5282122d16d2292133426785d522b104d626e82c70c323efc9af868f0d064744b0887510e4e000c58d8813298a11040f2889b1c2e09140e7831d068601ac09a87d3243629a2122cadf0e524744b0886c90e5e1c9c4cd81610d1e2bb40fa9149003e2c541148fb928ca12c47d28fbd048a12044f58af88a371a3c9af44dd858e53a416383c5078639221a9c33906a50b1e3c082c7156911063a894c523a252ec11d819c858f1e0416387cb29761a2431142c78f0258448e882c708821d4428d935e88831d4ca5d86c90d1e1372163c2b5059a0b1c344844115d51a263a994bb0d921a3c34447818f02000c37d80030f2a20862318a0c8f2b4744b08879513e21d443934795a976118c4f147818f962ef456382b729762f3a37dc46314711bde4fb8c008dd72b1c2758bfa89c72b1c15b8bce89bb138c26e8ae689c7138c1608c4e8d130b3415a8aed09ba2bca2d2c5a51c45186630c86c72941186636380030c322384b06817e8c331864a819651059e287458c806f1c5609c470c462398922b7c1608bbc8a371c9c347851a8c333f44138901081d703ac12e451b91a2138c4734447aca20b3c4e544438f02112a1efcea902e23c6a1d3c3df088605c47868f111e1e0e9c78244439d3e3a6c74983a71d390f7e74881711e050e6e5508cbb0636) (q (ReplayFast.packedGroup 6 0xd4c308429f800e077402341fd804218943138986808f00dc02394c5109a19ca023c00700420ce4023861103bb06944918a84834b1d4401086690cde1bf431d4047800e1d442f694c50ce62354023832b1819011e0038751008e1b142f4868b0d1a21440d24047800e1d442f68339010a225c11d94c50ce6000c0d28629008e0a7c4df41a5ab4e001a01bc037000e546c3a886910d8a09ec4e0828b03420d4412694c50352061438c8fb50df623845ba403786a6077401b89cb034a001c3a886c50d1a1a2c4288789000653142308982834b001c3a886c71186266402382211256001c3a886c50d1a1a2c4289595000600840a083d7235253141408287056e35440738915071e04c489740379396001c3a88349000e000c01081a503ba19ac4e58037298a183c428886d06be249427d839703f924960038021034a0d7c1c6800303f9244e3a195e08693092435a810283fb249422e8982806f272c02381dd000e000c01081410ea21beca6281fd06921ad412483fd0ce600dc48941fda98a272c023800703ba000c01081410ea21bec1ee86b504920ff401b8a0703f9242e540845d19c919ce83290591c7e0f044dc41dd800e00840a08751047655b41a8819f13960774aca86c512461a2c3468851298a220c1828cd50c060f5c518895517ed0ade023876b121507764e58007020600840d28751085e1ad412489ef298a001c0018021034a16fc081842f0bea252c1af81dd09f60e5c41b41dd800e000c01081a50b7e040c21785f512960d7c3a886b504920ff436686572ada08ec0a083a5071a19cc4c589f108d2219c15b81dc93e34bd412384b304fd27be1fe86cd0cae5314003956d000600840a08037131628321eac3d51692027c52149cb800e26ee01081a52b4d262e5278a21148e0cbc6494983937628fa4bcc1cd032525d651f9627149d23064bc8f3712ea3cf21a4c04720de3af420b8348806f011c01b4007800e140c0814837906e2302485c003006e290a0fec003006e032c51f40c188c228e2003c00707ba03040fe4347981a2d241a38bdc80d306c403441e9871a3542060c00703d20f7431c863706a6030427e41dd9faa077470c42b788ba24d2060d4c507ae000c8d7838b056e214c48585ed1aa21854060494988ba2dea49acb4b065e305244ed46710c900de44e8037019a3904afe8e2e856f00841c8858a806f37ec75b8037056e3ab244ece49019a3b02060c617096603022e5c09303710b461c889a50af10ade2e589828183183c1eb802107160e442bc83e30dc22142003c7cf03d20f5c31c8637074a0adca628fb5000e227406088c2800f3ed4a6283530c7218dc00189e505a2230c11089491c2e001c0668a4e85a30d4c31c863704760d442f681a1298a3ed446a82630df20b44428832916910b46a6285c70ba610fc15682471192039c89382d10432260a46ac8d517950ade1d281e907ae18e431b82b7113a230c110892b298a030630b80c117d20c8c5a4489d8c720d440cf85ed0476185c00194c51f6a3544a8391cd23b90ade1d2889d118608844958935298a0ada49ac1e90c2a183c1a983d707ba18e431b802109fa24d41c8857905021944428489d83d218e411d83510bda067c44e49839d8223dc75b489d874a53147da8983113a2d241978c0c93073ed4957886729c63f0c2e58b9c913b0f5c1ee8af11139241e48386ff127f10fc462492ba0ca41642db898a913b3294428484d92922fd418e8bca8183000c30686130c2e35441c680c11256113a15bcbe9064a30320fec2b70571001e0fe8ec1000e3ada3c0d58113fa2b841678b248d4324fc19289ca866317644fa42b7a35e13f20f4c9d907ae000c48688c30e4a07a411b878110a654b20f4c9d911860884001890d0e9a0f5c1ee83a504561a84a33884d056e53440f442b7930610e20f4c2b703d20cc44c5821f03fa3b04003c0071d591a8604486fb0006520c0eb884d13de5344a9781d713de1a84a73889d043e07f24f7c3dd086647649ec95d705ee32fc0dc49d984761d548cb89d893c709ac13a8f2a93b3000ca91829f8c0610cc14f49cb95020c2c53a49c586320c9465b49bf85a2086c4df42d1a08a40fc168901e937f426c83a902905a30b44afd49b9a0ca38fc82c9025006e57ea4c5d0651c7e178c81248d191a2291a4a4c32b064a2eea496c63b07ae1fdcaec48f581962fb2473c1cd0386282a457c8af1439111e1a888c285730ae42238a2891c3386409b8f0a853f0a7c6a848d5865e2d02468c45d181d023e7dc8f8f1ef6023c7dd48af88ba2cb237dc4d70205137e59d84df167d13a637d8b0d06322bda1aac35509d613a4592489d9c9640a4100909a9137546c159489993b2421a446c7e7002e20323f2c7e52a522c1c16c8cea910b22341698884911b284416a8a1c91131f64582488385024ddc14342b9857228a2424c9ef1119209600983a090432a1c22e8cfa8577227444c42b385760acc9a148198dca15ba3e6c4e902fd1096061842487371f34279839a8f9b1f345538b0d061a2bfa1cdcb730735204e84086a721091fd63fa80a3014228ba3facb8f013e2a423f1c2c315dd1f1e0b0844483d33b0c83a909b205207a472547a38eaa465a3cac5c326b90a7e14f813c841b083411b45d18ba206e2394c9670559187e97a8e0883bb16dc0ee43d58146) (ReplayFast.packedGroup 6 0xe3c57a4b739e7223840ff8f2296e3239ca954b6f88620f2c225493d8e9e24f25b6c3d729660bcc031924e96b304041ec94d686270b64189410182023f4a5a5cb1b02ee05d47404b3f960a12343cc4b3b9d163bf424a8ef4966b536c70c47e1872612f43d7802f049e042c3f048ed91da3ad2599c33929be22ac3a78734965b2d7c1978c9096571ebc0c54099813210c208bc015022d2ca618e8311065632f204cd1d90132180c9959553005e0e3c97d4b23813e2c861978ed082ab06240aa815b09012c6e79a906302e63ad212bc0e309a9039e0738256943b44ac83b42579bba287412b489d8966227258cc5f9284a4aba58bd3131abd1df63be83668fbf1f7c0db4b1596820c5c5dc492fa8ee11e423f93af045e1992473c1c911cd200e0508a22846b08d4a0045cb9006172c8fc4497892e24ba588c7cd15972b2c57248ef8b3a1a54a13426f962209bc4778f0a84df09c41378f1c96233ed47e382751e111cde3918736835f51d423081ae961b4f84584c3d307ba016490e4a758b324842503ca071cf51846308945a9027204c83f4a4ba13242343539094947b3f44a078f14944f01040638e20862b292c51e8a3b062a2922100c20129650c36a2f8a2714ea0c3451a4b059ca203347664b019da203347294affa352483411b4a7d802e010ca3c41b5836a1cec8b246f1871a18c4225409b82ae026a03bc59d00ee1bc23ccc7991dad06ce50481b326b629f203fc05700fd02fe2278df5017d2be624484a12179235e46b853103e2057a435d3b902b621aa48fd58f089e247a57bd4d31fd216d47f2433b867626944ad40e183a6038257ac7c508a10466343811d02312bce19d825695e3057c29b44ef89de13c459246a389664e4435149d7805e1f144eb4aed8ba64b3a4c8c35f13212b06560818c94d729ac1724863a622218a02ec05d01852bae19e86f925764592573c79707792b7e035917e95bb2e8c1214adb87260ffa568cc270ab22d3a567cc1d0a7e3062565c4f302fd065e0868196941328242bc4a018c962802562c2772bad2b0608a80e503152af623e8a310509280e53b85ba937f280c173491fa50645b49b340bf889a112c05f94be90d747cc9dc859d0ef51a7602f829910d515de25e920c877b06ac0d1818487730ee41de431b852a0a5c17d8561037109ae2bb869d123e0bac18d85768403272c13589bf1ef208047d747d1957a3f52122c2450fa12af67e886a71fb11bee01083eb12121bec8e44abb95aa14fc56847c581761f1255ac451017647e20e5c72303952a9e15d83569543491c9d64a85872e240a263c47923d6131c9434a7d8e6e13421e1c4eb15c10ee61e283b90786398a53dc33d045e0a6453bc183030206e2535c4fd275e27bc98d4a01a41214745008a3094d3032c55d4a599d260334709449da29207dc4ac4485890a127250ec65126010bee0dc82fb01d51b5e36b82ae94231b74b224a098e5a2822245ca11091628724ecc9d929ad29460668e989463192c8f94a29a83249a250cd1eb277626021add11f14310cd619a835a943b56147f44a19a1c6123487b469d8d3a335a508d0172b063f8a507d12521de124488d42ef85de431a503ce751cba1234732497f992214fc646492f991a14f463d4335866a24bc251897e925f0cd449790ec914f14ec2a88c96892f153c29d8c7e88b72aec45381ef2442116a242c485092e12648544485a186128c8514301a71251dc180435b9c160d6c87984852239127685f90c7093a4292180c30105fe193c8db49fd82b614c22cbc59705cd27de2dd81f293e3301cb1688f493df51dc9c4917a903f207c7e949d9891656144e5ce2b203608047c6448b8946122c80449bf9c5609ac70a49b98d4e3a9a4ccc2e10045207e40f90168e6f1cac39987370af1200e2fb880281df03bc12d498ba5f645240db498385b6008a4bfc48d21bd255621f85ae928f3f4c78581731d3124b61b088c9093d24ae8a483d2924b37e41018ea68ba304bc34d85d1263522260bf8ae305ae318a3ecc7d919c60b64444413383ea058436f81e51b0a07d40f989d502c2007400f813291e7080c80948e19eea48d47b484911ea90bf604a82fc8efb180417c877d0ead14de3728536914b500c87c817e818303045df449392fe124c76d8ee4910b11745c347cb819a23ca3b5c463148506560ca95768df706ac17f46e9994e117453546739a5634142d746118c2209cc1338f2c8c233d2c13290528b4b4d6437494768a131fdc0dc8091005d0f065e0845d14710d262848948868f0244452428b928e475201ac6a90b6a00d211ec33b265627b2090c8850b49011e25f883e806f0ce444b4007806e001c3a8823d2a360a2c34881270d8a4f5c324829f272e001c11e8751006e0a2c0d08351025606a48d7833d008e04844968a310f9509263a88003121908f60238037000e1d4437d8021298a0acc19c823b02060d442f6819f0692181c31b8611047a092449183c1060a0d1c43a82630aea23545e585551fa50f0600191cd1aa108f601082b3067218443a8823c869300dc02389d905650a7e0fe86ca84931d4435a824883bb2efc5e88ac9181a04749f68c06808f001c0108047056e001c0ee8047808e00dc003829f07fa1d442f685750ed50a7ea6288c3109a088482c8e3f20ca0f044954047800e0084023829f056f)))) (q (q (ReplayFast.packedGroup 6 0x18dc0ca898305ce08ec99d8110832b0f5c31b804f004206541738ca5118d0656027874d0c6e0d4c3068613047600841eb8df50223282427e40e5973e117451a404f81ca2c240ca804f05d102be24f85550201013e057823b09960d3407286370c720d4c584819524a623fc1728289052e218402786f9081a45c4088404fa71a09742069389009d0a2624f80d70a1e38220cac0af13060b9c05782851306039419c875524a623fc1a6863704764bd43ab86f92712357c027811187a621441c683e281cb02bc47f80e525c2044405780e5004608ec92992f5079e29aa088c0af01ca0b9414480230476494c97a86370c720d341a988ff079e135c30383a5251e0a6c14980570b3a4df40b0840d093e01ec01881110d3a030c39d85d10862149435982d102fe2d9c5b08b63032a2d7a168c49f0d5a2cb452f809f081d094e5ae845d144504462ce85910df644f2072c0af004608ec92992f5069a0d4c47f8253243a00fc2f792db01ca04440ad95e702b6468c03c88790201094e05780230476260c92992f50c6e18e41a6835311fe29c4142879d04a6214458b804f8ae6013c08042538c6e23fc1a98639050a1d5c538823b2676494c97a8af7079e135c30383a50b36171c9be89030bb20ff4240872b25da0c1498091b32c62579c29c86ad051a094c3688a4684a7219c1308b6b05a20e9c087825285a340147ea83a729c6220478c425390620d941b987dd0ffa119448088e70e8a160c1d3882b096a2892128ca5f19220c6422e8c59190a4734880423d94da2a9497e81ee828b307460c853f00a102be05782e9028a074c3aa833905ca0f5c31b823b1bea08f40d6869b071624e41c993af10f60d9c06186f905f508f61eb80af05d21d540a2823b1bea18dc0e9833905ca06b434d93af0df210320d6c4fd07b9065639f93eb0d0a06520a2c0af010a02bc174875505ca0f7426b83d70c0e051427e869b07220e2c25e81ad0eaa0ce44288619275e18dc37c41ad8bd616640d6829329ae316c028823d00f106b624f845518f505161ee83d7004201142ba861508560b42085c32906562d42057c3dd09ae0f5c158802102160b9c19e81ad04a20fa407b8277021a165c27e82991bea018c2eb838b097a1f843cb87af037206ec416885102c6094c24580af159e12ea057c0af10fe255c1a1896d080e1f4c0359194815f02bc5ac840700d605143c287d308ba07bc670482d905a122c422482d891611521f4c1ad031a09460d6810b05ce0ac4010825104ee12cc1ee83d709fa1a6c1c883e90c2a25bc42843e987ba0f5c27e84bd09ae227403c848b07d1094608583dd07ae20b44c282e709fa165c1c8825110a1261608594c692df0e2c4c295e6905b06b408582e707ba0f5ca64859909fa0e2ca6b8d5090332fd45788b44835b042c17383dd07ae06b440c84fd072224e4428882d04a237d453d828492af376c43f4819804206b430a842b07ba0f5c40c8277008a0b4240cc10b035a00841ee881907ad1b463688b4c91c7272ca5b849112dd206617386150c1e259c2cb84fd0ade175c4c28850835b042c158853907ba135c1eb84fd0716032c424410b835a042c13b875506720f741eb84fd0722214431b8a708217042c1ee83d700422064aaa81d309fa0e4c5954819821606b414286150c1e0ce41ee83d7004210c427e84b307220e2c39b88e310c1042e1ee83d7021609dc022881909fa074c56d4819835a042c13b8045085618541eb83dd00420b4627e8391072612f44ab410b835a14e430a860f07ae0b6c8a4875506720f7426b860700420a141a686371402206427e810b021a06041c589390af20b4428486cd0ce201444ce81cd1f3211746748c14933b293c5068a4d0ada28ea40cc33907ae0f74010881880a30a345ef80511839206627e8391103215e2368cc1b183a267460c405183921b440284af1865e33a20d6c2db0eaa0f741eb937d271a0d3431b8af115ea13f426181ad03152bd61eb914907ba13f41c584bd1aa22db4691848b29ae152c0bb8b8e95e30d342ba938d07ae0b6c8a4833907ba008458b810b021a060427e838b127214243388d5095cf0ca44a34a858ce253fa510d4d70a9652cc100817716ae0c645b3498f86520c445a14871949e283451c898f148d155e93785571a4919e643894370a7a325a10bc55b26ba14da048c2170cf2024434b445588aa118454d4557a4de155c5d5425788aa297208ac1152696095a2aac55518f6154464145558a9e15546484a1b823e559a4abcaf10add08ce1198956941f1e7c39e4495a18642e424a8f4486b70d6c50749e1ac020a1a4ebc8f31c49239611b88e5037909c67e08fd304e2405a4bfc093121125c61eb8df5000d109625984250221236e0c6912d0216236a4b7ce21019a3a82453c8a712fd1a2629e85551a691686344826e8167168405948c7867a275a0edc4d703b518ce0108ae681cb0394ae342cf859e25c2318c63313c1106620c896e8bfb18c454243ad86720eb2106c7432ae902e605c820c846b17f411a473b812e231a084c73b021113362668ba8896b0b1425a49d187fa274223bc59508ed02ce2cd80b293af1d3450d493183c624c20a0c02102810c3e18793a68fe3291c51087f1141921ae95a818b02ae07aa31ac36d04dd0e3e31a838f13ad1ca6435859523e501a60348728871f) (q (ReplayFast.packedGroup 6 0x232201bc89f0a61002e0278021001616fc35f86bd0d6e00dc37f84ed07a60d4c42f8954806f013c00586bf0b7e0f744cc867f257a19144de88c3133200da005c04f0256002c3a5934100a20f4c49b84ed127d0146027805100460b7c095800b26820f3c35c8613047618dc99d899080a3013c005874b02564d041ee83d709ee1ae402880ab0c2e184c430863712761b7c36e88052c8a52cc4ec8cb880a3013c005874b02564d041ee86b910be0f5c27b82df00a201f4055c0210c2e184c43081e90de901f604287c903a60f5c8a480af1156535c64c82010c2e125a028c04f07ba1ae427b83d7001604ac9a080510d5a2844430405185be1ae43a593410042184c43086370dea1b7c1c68875093e06b2005c04f0016008c3a9805109ee568a028c04f0016008c3a982df02560db447f934100a201f431b89db0d5901f65e1849f0c6e2322028c04f0016008c3a982df02560db447f806726820ac402883d306c224b41c089db0d5a27e46268c8b14be071494c405180461d4c16f836d11fe019c9a082b109ae1ae411d863700a2276c46485eb093e0a346268c2d1916297c0e281e7264a49d494440518a7208ec43086370a322324356849f189a30b46488c8b14be079c0558978801704ac9a0804f07ba135c27b86c10016014403e863714620ac407b88c3032e181c426887101662cfc17740b3909a03dc29c88f501da1e643308bf515aa0314610407d82560144005804f07ba1b0435c84f709ae0f5c1d293410c6e28c443088c3010a0b8c57b807d091602cc09394b3040232e417c8968824f230c90691a7045210ec40f910116523f242098e9906ca1f743fe87bd08c901f604280f7056214e453d94b300fa049c1008b2905f219c2093c8e30163032c52b407d9972462c53440518256002c02783dd0d824d0435c84f709ae0f5c30382b100a2213443888c310c22134058807d0bd611f4b22849f0a4e113c1e0407d831a01f2058c5390a3223d470780cd2425014617193411186218431b805105c64d0409d94b301622764325847d23d6049c15740b1831a02c209dd3410276469c24f80b30916192c29384788167322c5728a5f14363192028c2b10a72146435685150562202424f8293296632e417c845d019606dc670400b809e0f74360812b26821ae442f84f707ae0ac416f9149001602cc028887b010a08ec31b92f51462039c880848b09ae181c2d6814480a302140e9887b10be06043fb87732492039c30384d70a724404028823b10c2030c28c8449075e07742b283151f322c143cc84911f9103b65e58abf27de2f12059c08503a621ec05794b3047618dc97a8a3101ce27641008250815f06043fb8773249219c2005c04f07ba1ae427b84d707ae04ac9a083a5016605541a6823b10c218dc366815d071a473407685eb001611f437b80ae81db181c076818d0485057646885eb001628620aac2df22924d0429c8af70c0e2184366851901da23847918e0f224e1f2c24940ed97860a3460e81c9065633a2059c3d7009e0b7c8a483dd0d8204ac9a086b910be13dc1a680b30306535c01088610c6e185407685eb03120e3437b86e50ca2080445340ed801611f40aa91eb144203b40ae4189a96606b4100832906560d2c0c48ba6835b321422e8a5e8307535c0c6859881670f5c8a494b3047602cc4304167a39a19c2059c045054633549248213072a02cc34b412b809e0b8401183d707ba13dc36083a50256059c16e91490702135c15880210c2e184c0c1870f29be1cc436f86f514620e340d6848b2c4506b6a5989d9109208f41858c9b047e2bf20c1c6130c2e013c16e83d722920f7435c802103060d4c31b81e908d9060e30b94d706a6218436e818d0841059e02782dd05c2008c1ee83d709ee1b041d2812b0d72135c1588353118618dc0b3818301ee28c42458197959a23d44f888d124ee116a0c1c63711860d4c1428abd0efa17ac4c588d082cf013c170802307ba0e941eb84d709ee1b0416e9149025618dc1a9895b11860e0435c82b129ae059c07b8a312966122c0c1838d1316113c8ec87f30dc61bdc3ef418390fe0c9411e8b3700d615fc96b4167a29218dc461835300460a1455e94b30efa0d2c24582370346274c48c412b85c204ac381860d0c2626f4461412b85ba1b0435c82e10a72452426b80230c0e0ac40108af702560d4c461886111ea0884366851902ce060c29c9461019620620b3c8e11e46178c707412b804618dc8a488c306a60084a59812b02ce060e3cb818103061fdc0cb41678ade462c54e412ba2920d4c142877d0ce1013e31b804e82231ccc9d782af02565762027c63906a6013c2df80210222183430b86ff120e15e427e95b28223013c1a98639081503860658890809f18dc0d68111009e184c306874d004203840b383cf16120d4c309860d0042008c92988ff05ca08ec97a896705121c1c599416780460b9449e870312b103861a981ad0222013c30b861300ae24cc43086cb0e0e1b74402802324a623fc17280e1069a08ec8fc816708961a720d6c04f004206b431b860d0c261cdc3a6835310c20f5c4028a08832b0d4c2bc411182220f744c1892b1612013c309860d0e9a008414281950c6e06ca0cac11116120f74142898307a60164027874d2bb22bb4365835311fe1d5a088c04f0c2618343a6802106a6) (ReplayFast.packedGroup 6 0xba23b9c35326be10bc39e40fd82d2021407c93fd0cf63c7207cc16901f22c7c07e8ae081f303e407d8c7a89df13bca514771a5f6230a2f5d2fb0c0617aa251c4a31e391d9600183d48ebf000c005473f80060f3400547318fde3aaa1a3c353068d1c8e0218438881b1034b068fbe851b4b041eb40ff851a2ac407f8abe8997109c265471d80ae000c90e432d865a07ca388c75124d91bde37b8f491d1a05dc7b8470f80460d3443b4071aafe01bc0388a14805300f425480288df75074aac46f78dee05d40b88efa8def3b540b990c48deb047c585418583a606120aec84311e2076c252912280e7000c03d402982ba00a2024c3b7009201ca377c3752bae4762344c4e706ad0a4614c89d4847b0ef411e41b79bf206dc7144227823a079c054806b0d021dd43b887bb0f4e0a4438e82268c5f012431744cb91b21f9c00a801713d10f9e20e83e688ef168c23b43e18006132a05cc3e112b9009e01380b88b9f153c34441938aa2064a02dc05b166108ce02d82328b0f00840f28d850e9a161a084c5cf02110cfe19f8994867b0cf449746e383a621aa34ac69515d51a8eadb86a28a13077c46b449d83be1272122c5d50489011e02389da83c3078428446d18b8627ea184c61506111b3e01088b288ef16ac23b46c18e821b3a35ec02116551ae63a689068d67000c42346ab8b7e2a32302c5af07de1812163c461058d0726636845d058d064e0e484eb03250d1e1a3821287e70fe44bf83f2891f2cec3558f1d091e3bda355c48d094e3a1a34ec73709f90c8609782e6863f0c845fa8bcb063e2d4234bcb4b16363afc0b88f3a8d171cdc3cf85008cff0d04a6889c10f11199e0018547000655fc041823b239a0a5a1ddc469077619867538f9f04323f5232acd730faa20bc45a4413aac24a221d3c50116720dca069c5c101a509061a99249045221bc32f88c3012a0a6420941b58c521d44ad4800b0c2a183c214842d0f3e2dbc37881b5074e05ec4fa824084d70c34231826a8c5f022c01980cd001e37c230fc45d182517fe10984918476008a229c6290e3d0b4601082d0886f118ca404387a2ee24c48d7400fa2c61d64024843d001e0e1a096c12d030d086e30a888710a1082e32a845283f71d440fd40998132287484c4099813242242489070813344ac246906c8113480c01f800300f6016492988ff243e020c2ff912d0112194431788c3013217e4105821a813344b4328862f236644ec010821502b2207415395d725e24d149ec84370b7e026430d443793a210dc30f462fa56a18bc10a4651873208de461862b046d086e10a86010a92086a317c5a30b26594c37386768437008410d461f8f1204f2308c08100b218a433345ff8006102e1a98ae88437164c2d184870ced022601f800300f60154029821b14ee4f8c044421b807e000c03d8055243e2074153805324a649946a19349004246cc10d86390c6e183c30b835310da102a10dc399004210d48a5860b28124d7c9628d2f10a634fc9ec821a8be704a423e45ef93fe061217fcb2918ba0c641928c5081cf056407382fe8bd7112c11a844c8bc707fc7c045d990363eda2e8c5cd1f7102ce0598ea281df1be4077415f82be11fa1d5cfb700763f0c7dc8f7b1f7616dc1d545cb84de05fa10dd0612122086c82045bd8b7a4fd45a045bd81f2215205cc5af0c5e02e22bfd00309123c5a2bcc95f068d07d6395872302c207d20bcc70902f24e349be85f326e610be2df852d085d1586543846119e5151655a93ac85ab069c42482d51aa114b62fa894e8a4b1564578451987961f0228ac5c1268d131e34889b4865b0b7c461432186420cb41938bba86432d041908b4489832734012880c89770d9c21792df031d12d630889e320a23cf2249c4d72bb634ba0a2c71314ee44cc0a2446d85d211b2240c2e926460b9a23cc463152111b64d08d2f09fa3efa232c06d1485116e36f871088930ddc1bc85911049080610081b8883f1d441f14413869a06e2207cfc11f0e404a206d5f90d5e1aac80d410da3d60cd2022c10d00890c6e062894081df0c6c07743e9ab660dda1f1c6c50c761a2c3468850874f0fac2188c2f0de20dbc37243738c3e159a1b2c54b296619c410f92f529990d0e16f8022868317fc5f48ac905922efa19cc89b13410c561a088c285f7020c08142f9889611440d885ca84db09b46dc4061898a0182177c4bd120503d60d580f485a317f42c5429b9ce6031c70041f5853607d214bcb351bf10a266018bfb0a8a2ffa039c07323ca4eaa128c213041e18046e84243a276476c3b2423fa92e3fc2098c6ef1a1101860308130847b10243b284090da9033e14a80cf037108c627e946b0a05080626089808307060c5de4197812e065c2b041e988fa0a0a0eed5f522ed07664c588c2839f263c58a41bb8b8656e20dbc21f1c3106ce4eb8fc0832f14b41fc40eb846226ba067c09505ee033c07541898b8633f20c3c73709a9031653180c483070ca45a34181977e30ac62581e710cd042e08588d482bb16f43af4155aa46197c55941458e621c3203ec1cf00f903d60d880f50f8904ee8c582972bad04ae185832517c904a664a8128824f184c30681d9118d03b62638aa081b349c490440c5931a0362059c9b91d5502be0dd818728c102ae29f841e80fb07344c44051a42e2164547404f95e6))) (q (ReplayFast.packedGroup 6 0x2e345bc8b9511f656a415b8b97064a29d229fc6290ea256a496d88c325f6113c1c685f70ee62374436872b0d22034c1e7853e83b314ac5c68b9511f6135c36a95a926be21b434885f903b11b562958b8d000628b45ca86758baa18be2318b848bab000cad4800b11864bec227838d11ba034a295c00308ba28b2249c80d0c35120655b82d9169111ee0ff8f8c88db4834031857e88b7014c02a8886886f2f9c3759210860f1b14491869103390a569a886c684bb11ec02388750ffa1dec25f852a84b70ec431741c9886e0722067c279019e0c1a0fcc8851455078e0b0919a82b319240f185930cea056412e8025042a548a0acd2c303c6170c33a81a50c9207e40ac80092586078c33a8593034a1dd414a92490da905660ac92c303c6170c33a81a50c9207e4450848083f3594c23688c30452001c8d788ff04b5078e0d2864919fa19f4b2981e3049a214c09e41e3834a19243a6845b03c61bf4380836719fa15a40fc85d504be1d3438083670d3646640d2849309fa159a2eac017003e454c03d800683f30a842ea81f9003e1d5a22dc45b27f606323ddc7bb055919be37f881907e7190c39980210b7e183435c873701db008430686170b7e1bfc38481a509fa0fcc01093c5265a03b40d1890887e7000c1f9913d2b66151a0d2c66f034a1bfc010860d0f3e2062421d3e1031920fe01086fc9013454c00b9382845b08b4a1947e38042121a251c0bd11850f0e60883c318f5076e502953922aa554421a415d83b6210c0ae84a31ed915862b0847988be11e23eec92310cd00ee44f803a8ebb25145c48d088d77191440c46698ea21adc40686bf0b7e008433486fd09b51746a5985cd864a1ef22dcc8c30c620b8a29fc83f000d0a4e149819c81df03bc24f44d587964ab224ac68f0d76202426a42a58b820fa214ec2a5053a001a18ac87d0b1a0d52147c28f05b21f8a147c28f16490c4eada9522801f022c202800e851b3c2c57c8494807700ec2ec41b58006295456c81c5051a00ac1898c330ea6118c230845d186e30ec61e83150a7e18a4303860f0c2a185c61f879f188a06d427083670d9a14942f68b548627000c52a8463186e0c4c61f853f851a000c52a845d187a13b63148542862b0a340018a5508ba56a461e431380062b6452a811f09c2559c5d9412389da048a146c00314aa0a340e28ad8851b2b641468c3f0b9a310c0018a5509fa117461e92db17662b7c1c089c90ab90a360018a55062620ac3c2828d00d62eca189cc430b9a13cc0018a5508ba54ac2308c3d0a7230ec314838b08960fac620853f231a3112146cbb3062a30cc3aa85d10b9a310c0018a5509e64c5cb14845d0626046c6188c3d01ee547434d86290716570c1b3913d0e72011c29388ff01e6077416d8c2d051a16e22e8cad918860b645d945cd986e000c2318a548b3f20b41ed457f805e11d446f448381f22e3a21dc3670dba21aa1b4c08506d10eae938830e86d30ca478542cd945e11745cc423f8afe120c24d8f1283d7256402740899cfe0874782403b800600ec3ed875903d500ee1a9803b01060e9444d8363082a00842cf8eff15ee05e420784a501123c620f5c03b01060f3c1d292531f123fc42e6843b10ca08fa01dc08303d6230c20a83a506a6226c01d85b706d21f743ae87db0eb20f3c1b1925325ea0b341d5843b0ba23dea166c5e303fe17247bb85e10d3e0b64161878115ae2bbc10482f115f507ae20a8083074a0d4c44d803b0b6e0da43ed9163079e0d8c97d925310ca0eac2f181ff1f0610f49b78b1d1eee0b0416982cd03d6329c66c82f118f10eae43283aa882b0d4c1fe8415113e22742ec489f87a21d9a44ec4171137226c74b441587fa0d4c20a92e50bb317647f2441586a6227420a8fc4913b105409fc13f2031226e75381ff1d211fce311863a86a7000c3f9429186a60a42387c3530e1d114e1a98452912f0d4c685457986a615e2168c35305a112ee1a984ba82f30d4c0bc442f86a610ba260c3530981090e1a98242847b0d4c11e488d86a6223217cc35305f1033e1a980ce81df0d4c07740eb86a603aa222c353088910961a984248efb0d4c3be409186a60242448c3531461221e1a98a0291030d4c53b404786a6011a43bc35314111ae61a986b883c30d4c0f046d186a61b423e3c3530f8d21d61a989da90e30d4c4e645fb86a617ea435c35313d9219e1a9899a8b170d4c2c544db86a6136a430c353199d217e1a98a7090b30d4c4f2485586a626b2423c35313b920fe1a989b290630d4c4b1482d86a6256a412c35313a9017e1a9805e903f0d4c49d481b86a6225a056c35301591fde1a987f6887f0d4c21f481986a62182406c35310bd20261a9883e8ffb0d4c406470786a61c1a3b4c3530ed11d5e1a987568e730d4c39c473586a61cd2325c3530c951cbe1a9872e8e3f0d4c38f46f986a61be2332c3530cc916261a985888af70d4c2bd436786a60d9a0dcc35303711fce04183d10016494c011834f24da18eca2995228fdf28b43f0c45d17190aee5438cd11626340c15d8a1b17f51f7e1a989b08f8b201424e420186a608023dec7bd125222fa3dec463117d15064e28cc906163392187c30f0a82154c2ac8d3489471294251448f813e123a3ddc1ed11851ebe0e392a28f3b0d4c9b880c30ed11e6639589a28f13000c2a34775869a) (q (ReplayFast.packedGroup 6 0xf44358401f81020f4400f899906860f34001804100f6494c387802306da01540cf8aaf01e20244785823b25b60dcc7e9849b035a2b9c1664091804220ec091823b1a8a4af42b7871b01225492078c19f031a20ec11d823d2a49007e0e88189025202041e683d1000601040ed801d003e01543878d2f099e134c6a5847f01e2147c2dd82850b86454c9ae86cf257d076e020807283ab015c03941d181020f447e841898252260c04083cd07a201040108fd11a5e000c47f92530e1e352c46791b704bd04a604083cd07a201040e88b3d025217cc697818900060a3451e81ad25b601ca0e8c00306da0104001802103a2170c96f818f00f637ac17241d181020f441e680030fa205fc24f8a3d025217cc449828d155211842be913d1a3a109c7e940d592821b1c2e540818106074402091550b2655349a8952301aa02046eb8ded0b12085410982f704720a140118339027907460e880412a9a25ac040801d00aa014c4408083265e07540ad81db08e2548a2a1c353049515067858fb504ca3e9a1cac04310390b5e35f81c0822b1bfc16b40ab872a045431b854107b6082c39580aa8a83000c31e81150c72183c00586870b82008428a802313e6494c11d8d2f06e5082e41684fc8157000c005863d072a010c2e080d3004202ac042934b167a21ec9b889fd243a183c1988ac103a6082a198c6390c6e21bc19882148417440417f8101080e3a6406682968157000c31e83950156002c02180d3227a082c46184c7045e075c44b420b8b7608ec1a68424815709dc08a800300161a1c1ca80d300421ca4055817b07b634bc011925304760dca055d12d0016170406980210416002c1e880d313fa170401086370c7215742a182e10156197c198854129ae04ac7e94541880e150422e88228a8352cc22e8540815727f40808407052e117441180ab00d62cba08ac003001618f4343839500861704010860f0c6e18e4b218737032a045413b8691030e1ce4904939110a2086c56285ad10ba230c8e182e68d2306840d8913b112d0e56001800b0c7a0f2c1ca83910c72002c02185c10042183c39b85af0c6e192c23b84d1227612ca1cac003001618f434383cb0e7e010c2e080210c1e18e41ca95b513e6492469783570d2209dc8058add0dc644ec4df46918eea1da2343c27d1035144e0668e22872b18dc001800b0c7a18e4448860f07961cfc02185c1072a002c1e580d30042298446184c7046e1e5c40d851305d10e56010823b0c320d34343838d072a1af421246878b5e1cbc4f98a851c1118f600193e1001507167ea8f911f963f341128e18826f04dc0e242758c6e231a014cec51d6a3adc75d82750c7a00a233ac8030139196632c860d0c26008438188190e6e0adc27e46599f7e183430980210e06206439b82b71a5d18be042879b1e11188631c838688cb00cc2d983c70f9501c6abf807108ca2b22044c0891e351776ac695928bb71a7c48788450cb2117468b435994a60d622c7c419155503c607894048a874c6c352453f953e118435040ef84c203bc137452b9ce210f47364449a27a35421d0c3cb251611241d0900707960042224c3cb097a1122285d3570b224d82154c45f05510e861e5837706f20044972859100260e8425e850b1d42388420e80cd00062a0a285c3cb00224b941bc801306ee16441d084bd1c420f1c80244e584c21f5a18dc26f050e0c6c0bf44c78042002c263842d1fa6008ca6b8914898f10a4216860f0c2a0c3c56e9271153a18e431b94b300ee25ac2d7821b12061cac943448d861e0402240c84f0e6e27d2238d2fb10c504ae0958dc687e710cc778809c820b4e1408242d78e0a0d9a15fc61710350ace001925310dd0896425843d0ec21faa0ecc42d0015072e70b8d3b1c0907162da8ca2823f0ac408f81a50282594c26382b2823f0ac4b29811f038a26842b49653029a44ec0c6941105561eec13d885128990716158965300065344230812082a718dc0a4414da57e0fcc0e5411f8562594c42941138aa22c7a06fc74d0dba3c948cc83f306cd03460a682090449029e2ea853e813b2adc0ec82bf172213940018a2d169201ac16b81c525121e0c408932108ce1e1441587870eee57941c0811f0d0a23e447e87ef2a5646cc97d8539014e06ac5a980d1066e02743c6874528de123406f885b0a1618f423885db0bba2e4c40588070226054c2c78b970c424ce216bc48103b10afe31781d9000628b42958b79156e0b5c27980cb08ba2e341c5913d0a860afc5b44543871618a434d931b08421664293874d06cd0afe0018a2d0a562de40ec8ab72ab61f4c42b82d709e6032c08e82bf2ade129c5c7452b8eaa000c51681d916922adc03587ef0c520e2caaf913d16a613c45b4869b26360d9c260c527098113c616c86872c5204740f3915a83b32adc5ca81d909e22d242a1852b171a18a43a888fb0c5e223cad492db17220adc9be84e10ee608ec3488b5323362da416081e7204e00ec717462f800618bc5164543800628b40358ab689e313c40018a2d0c521f82278c003145a2e5455b867509c213c45c88b850a861f8233ac003145a18bc0018a2d03b22e545a48ab700d60b7c5b4811d05624c5c3c187b9172a07645a482df16d20b845ad8003145a11745c6823b0a862d4c8458b9083b3000c5168b950a562e3433a81d90a56) (ReplayFast.packedGroup 6 0x154414285ed013a15d4591428585620b6c6f98aee81db03b4158808116062c7c18a8285164e15441929210850b19fc076c08100062854089845d163a18a407695590166184c306800b1f7e08e63a688c325f60f3c3e2800681db2c0c08980ed0195044e1aa887d0102000c50a845d09da2c72076c113164d0206587800308c62852028c239000603b4059836301024b94305914b050a1c9431386290c563544a6281e30a6a004ca13915300061874314862b06b2079402887ab101e0b3429a80f5034e452c26b84fd0f5a4c6c23386fb0bb612ac29c92850b310a16059863b0eaa08e43b880b3010203b431d875525ca000c6a882d5298a08fe46182292a5906060218896810308fc00180ed0102060427784e2847f000c521818108c62fda0c0c1810473000c1d9418180060f6c040c041010201040c08d5125b601ea0c0d53d008203b4059860b030107f683d86a720f90606010925300e6502402a80571a420ab41478fbe824f06bc7df40ed81da02cc0108127016608fa093c5c30cd6121a076c00301da049c27b83d10166182c3a895a92b4e452c39e81fd22a6202411c801504d214bc43c81b31aa1049e07686c70b860d8408140f981f23c22076c0ed25ca572ca9c83790026049c3a5875304de0a1c2aa83410785049e2f487dd298a0e7a076d5cb0d8d02ce01080b301da0adc06981810d8e0e849f0913d024d060605985c1004203b415b937d0c6e10bc1c440ed816618e42e080ed0d6e19a424940ed80424a2c05980ed0b821f9c0208017002a004c9f096430c7218dc142823b11460cb497a804f093e0602142c6370b82029c142861b26fa17d41d1859e850b230c31b85c10c1a237426d83a10b7103b62e087e7002e4f84b2186390c6e0b84142885f05ba17544618a7d01da166c9be9245137903b62e087e700260cec1d183e88167000c2e080b3076603b41f44127800609bc1438a5b08ba31e2076c2a500064a2c05983b3004218e431b85c1113e4f84a628c0b06fe1834093887717a20e7c397870901da027434b82c515910e7e1378287177d0dfe44f82a5000602cc1d980d3073d0a9600180b3076618e431b85c1054a227c9f0837f01a62784430913d27fa09bc63c8a5b0a5610460668ee686ff17043f380170006008431c863706fe1c0c36f86dd0db21bfc42184e5111a0a1c04e8a5b091e31ea152c00301660a941d9c3a12a7a040a059c0210c7217041d980b30bae37d48a4852d01d502ce94583b30742000ca9e80210c7218dc2e084110c1a1ae443b8d2106ae290c6058513016510461d983a1000654f42e08dab0ce2582c70443b38b820fa431c86370b821f9c0098015076624cc4378819101a207c30d88430dba108408043b38b824a2c01086390c6e0ecc2fb80d307ff21dc27e43b38b821f9c00a889f0006008422486710bf21a74198439fa27a000ca628d50871356bc081437f8c7218dc2e0860d26da1f7a1b0c96b2b6507ae95792f516321b7c01281ea86172c1c192830b06462cdc57e92f115710d7e9f180aa85ef075c0dc429592a210ca098cd3f0b76237a03fc4990261006e00181d6800301fc4a182f7224e00043d89349003608fe2f495a680ff250c17b9127000214543d8400189ae006c893894305ee01fc3638031000220ec001961123a20f341bf91530852112c2c6829507fe08fc25892f2852b191c4e7400192860bdc26b801b224e01fc36385c3079a00841d2869f0002191c243407f8036135c4a182f7052a449a000c001073e0ffc208837f096216cc2e4850d071100e6062801e8037250c17b91271332008403f835f0c4a00e42268361003623aa01cc35f0e661d44001894305ee449c01c83432b3e1b0a1a1c5c30c9220fa01cd12712860bdc1af8629068600e41bf4343879a547a01cc3ff12860bdc893839f06be0d0c4cc807f23f600c434f85c900723c1c781844d06c21ec42e183b30fda1f9c40a823f0eb210b441c84110b661782226c0032b3d00e64a182f7224e0e7c1a1899900fe47ec01c8e951d2222541a98ea288233aa401c8f1a86bf1d441af863a87ff3c4c01c8ea0873f3c6401c8ea686ff3a7401c8f0e86bf449c4a182f700620ce6001959f0b8226643f385c100421d44385860f103627ca03fc00300421d442c8859d0c4e1a3403f953d090e567cad986170ff101fe03f953d06bd0bde74d80391e190b3631586270c521fa4a2c428d81f23c2a12fc015003a21ec1ff4239a2a623ac00a9459082103463d387c301a1076ea5f863a83a34cc404b81b8831313dc1744129873e13dc1d141238832163c77d40f588aa2112078d13d0a8d01be3a195d31ec901b60378abb00da0a22037c06b00de222a06ad14b237d02063088788803f007c040951507a202467e8857d1fa5007e7ea81d10122007c04083cd07a2000ca91813d0bd61abc305935f01aa304c22e8a4c81ab1c741254091803e02041e88041012203542e1915301e2048c41d80f50c9219f40a4855e81eb02041e68041024620ec1e8801f01aa170c1bf809122a603c42b181291f9e008407a8f0b000609fc2a081ad0912159a094c5c3280e51dc13f412381020f4400f804101aa024409140f588861134323864901e9035614380d48247170c8a9918d01e3278433d4091803e02041e8804100421b1c8a980910c1e21b2048c081003e))))) (q (q (q (ReplayFast.packedGroup 6 0x73c01d81790bb2183c30a841f007a12a41b587e50fb61ecc01b821506620bac143896704da013c7d24037809600140058023039e0f442ec84a9074a18dc01d841f0fca105400188ff24a60f3c46192fb0c72008411b81ab011e10ac02395530b4e1b8401b40298096000c47f83cf0016001446192fb0c7218dc1e8802300ae1f7401487e503ca000c97d806700fa21fc554808d0fa61e9410240298c7218dc35680470052230421882d4805318e431b864b08fe064c43a400b8052113400540298052020c3df8503005300141e783d1000623fc0ef8053050e00a40b887210e5a248c2f6804f057208ec99d81fa82e300141e783d103be014c014828704de000c47f81710ea2223c2f4835109ea21d40d18451035a2dcc1e04171800a0f3c1e881df00a600a4143800311fe0ae43aa8637073213d402781fa80530a1c00188ff24a6228c3aa823b0c6e0e641a892f5033e06840d1845100520c1440c87350d324a3c176402984de0a1c0bf83a50e5648cc15581dd276e198435482531e123ed40b8832f0051086e13382731e0d08262f4841e83f70a0c78484b511d23edc2548b5f1786027c44d40538006014a0efc00303be014e01f871d00f6014c22d85bb0dc6194201bc533006e1cac10d41df800a08240e78057000623fc1e883cf074a1d5411d81fb03e64a3c0f185910b3609bc36d81a10ffe0a1c8b881dd276e3f1cb2881de84130f3c3aa8637041211440d183508413001400181ff84de0a1c1e041df95ee3c7480491f51fd1073e7e3847b203505e67848f1903fe3c0a0bacf1d1f66099425a400b8ebe012a002c175000600149a48083079e002c01d81cf0b7e186c2fb844882eb000c01080050b7e185c30780830c7218dc1e7872f043621443cf855a82e7190c35d40ad91860c244294005815a000c0028082815b077c0bc870910360ff402b8073002a21bc018871d0b7e4d241a9827f13c2192434f800310a2020c2e383a50cc2356c23440058006494c437871d031a02b4002809d128e04040ba81771cfd001600282be815b1bb400192532692002c2df83fd00f217dc43283f90c3614841d68238800b1c749a48003001609fc324805700e600c4929886f074a077c2df83fd015a10c4ad685c7000a05cca7188f70cc105ce9a4866111ee3f22002c261074a4d241048f0b1d3204043308fb502e611a42db8d5b094a0b6400242098cc209fc32483a529c6356c34f8676839f082428182090dfe19bc38285bf113e000c005803b07aa3a640e7866d0042183441f83fe839f00842df92df0cfa12ec0e786490c56361a104c0210d7e0ada0ecc0210b7e4df430d842f271d064e28e814f897e206209ac13505521daa0a1c72f2b59035604f8a5a8147028c33a40d18142028c519406f81a22fcc03780031816118452640d18286309c06a8b4f0006293404f832f15a208ec5da80a9029e2f8c92f80d10f1d053e0c98003149a117460987550476053c0a18c2701aa2d3c0018a4d08ba304c3aa874113d6308c0ec854c8327050c61380d5169e000c526845d18261d542308c0b08c6300431487410df2465c30388510a9a1bc41f58c22829f47348cb406f81aa050c5688c27169e01bc1478c228287000c526814f028503560018a4d08c211746058c130c5203542af8c2681ab000c5268461181603540c98bf283b3181c8cb40d581aa0e620c9c2cd0621037e461862b01bd03560018a4d01aa050e2308c0a81ab0ac40a18bf303de1f54417800301aa29320a1c193064e000c52692b503b2050a0c9c23b176a000c5268c1b17c6082406a88270f4e1f0ca4781931826053c9f88c2706324a4c82385651845050e0a7832d0eaa309c60d82b115a620cc06a882b0f0a050c9f58730828707342888bd5023a050c07b88a0865b309c60d86570cf62b4c13e943d11422f8a0c9c5510a9e14ec6138c0b184633fc30f40d59066306c56982b10326309c3a680d50a9e14ec6058c230c2e466206ac0cb17e6118460586170ad20352193cc0100061372188cc1b25fe2b4a166c14f064a309a0a7c6170e9a000c526845d232e304a037c14f0e92000c52681cd064e01bc90888b70942306a147c003149a0a3c61383272422118c22e8c01182618a41f5844b071653fa147c6170ac6577a146c5dd2b222ef2142c58900e507ae9c491672ba903b6076809c81f3027404280f882270634573809c821f1d3c9d892d90e1903b6042828c810302040f5811301da08ec56b828500062854087828f15f608247c881d304be083a087c10f013902060f58113050a000c46580b30102002c7da82b70f0107ae076823b050a044c570875511960c441948afb013a1b7c980828f0c6e184c30681ea851f4bc40018159077d0a160898ae100062854593828506562942142c081164e044c57080ed00062854142823b0656007c74c809f013a074c1cc800b2a4a08f42058242850b2c9c0898ae106563862089cb1f01da000c50a8113164a55b4170809d0aa6027c0a08b270aea2c82089c11301da1d540018a15050a0a3c16d8ac915de118c58782a5059a209c3d3823b232e2b5c8b08b1c859b1d140e685830a720352152c0b300150a3e1428745022603b43aa8003142a17b41a8809d034608ec2a9809f244620a43c8925f08ba2bec58e95bd0c061a0a142c003142a07340768755164e) (q (ReplayFast.packedGroup 6 0x47642fe89a480db01b420340af815e17ac14b40af80420e5c19d9517052d011e0018083010e02ec21584290c2a183c01080af0a061a2c35f87510c6e2064023848b12422082023c0470a4e1d6a057c003010e185c05d842901060ee445c88370856185430780210562181c31c863701b627cc418865710361b3439d82e104fa02bc3de818d123a1c5a06dc0030282139c0b58e088177036c31c814b010e183c45480bf009618dc001811d017603ac1708671052e02e4520818314a103ae0018503017e185c0a0806f158e300c5e7856d17f502eeade80bb227a113c34a82df10a20e5c1d340db809618dc31c80870c2a183c30b83fd00060ac430380db1172044c3e081710266059c46187bd00fa0c940be829901d60b7418486cd15161ce43b182ba82fb22e43de832500fa0b9c4de86cd10d2154441041678006021c1fe86170096036c45c811302e204cc3e0834d04760b840cb81f50f6e140c70441338f82072419581c48227000c08988370a060502089c003010e185c06d88b9106e012c08982e10ba1044e00180870c2e036c45c88370096072419594b281b7000c41b804b010e185c45d80db03920cac669958f2965036e00180870c2e22ec41b804b0c6e18e430a860f00420ac430380db0bbe0f1c545879f05c220643de807d0d9a0c941a2891310d21f4c32b85390f4a1b0c08981e50409044e2a584fb0862553c51382ef04b9036e00180870c2e22ec41b804b0c1e036c1a6823b05b6047497a8171068e15e46698e27098a0f141ab40db8f7a0c9422c8463142e4bfc54d40878c72000c2b0808726fa4e34945878901ce044c06d808309f60ee455340db80061e24073928b010e4e349be85610226008406d81332b5a56940a0c0830d1104ce001814b01060ee41d7866681b7000c3c480e72516021c9c6937d0ac2044c314808303b2066c22980db089e059a06dc4c101b6122a089c6290006008405f87a100b656b42288063229218646fa893301d605640dc84c109161ab453d81d6810f1e2431480210c1a184c04384d709b6139a043c0030f1218a43a686130c1a039c0899543010e04cc16884fb06ad04ce05f87c50a89021e309860d0e9a008436e881912b2065438f879f010e0d5c3e4834d047604ca089c0030f1218a43a686130c1a4a2c07380210026044c36e8819032a1f7c3cf84f901060d5a089c017002a004c2b0874d0f1218a401091f90ffa03c442386b90e06122a087c17129ad02a60548cf3000611e2054c003028202a4130817d036a0a940e3836d24a6044c0c29523114213fc11189ff0c46077c08741c7800606d41528c0701022a4403581b6836b02a40a0839902fb098404e848306d102a605481419186301c04080031522336c16989df03de03d4053955f1a3a11bc68c40a998f6020460380a90e9e000c11d8a91036a05f465482db05e214440a08cc5013a1fd468e831705b23ad20bec06b09e2089c68e956d013902a6603823b036a000c54880a9010201ac3aa8d1f18f6071c68e835509e232a41788511198a05f404e41c7aada0b8404e8599062a1a048a78978837f557c461414b889e230a09ac49f0c7218dc37c939e823b0a5c1e3866081df4d943af40b9837e0e6411d87a903a61d4412f80b9047a03bc31b952281df1ea41cc82b1037e074c3a8823b04be02e40c2814b24ae08f41de87510006548c0d280ef17722edc5d68abf14722f0c09a8333023906960d2881a826b28e41e0846122ca10ac9f940b98172000c1b6820f2a464f8c490875f099a185c09a41bf873208ec3d481d3037e0634560824300861d7ca91411d81520734275811d12ed06fe073818d1582090c02187230c2e0eec26640e7800604d205cc0e728a602e4128417d837e22d48cf817c811b071c514808c844f0b0411342578b26168c2fb844284a71c7c27d8503092a248a120c40504b5088e30082fc83d34e0c0f4415f837219940af421b91060962062ca9d044603120c5cd2f1f7d0466162811881ab118412b40a38cea028c06a414d829a0f4a0bac4b5043605d20a6c00507ad03ee07d808081ff16f407f40df8a720ff4120962d01be1d3c0e9814d0b5a094c0c5815710e201e493293e10e25094e29c818d0481037e120962d0a9e14f406f8c1884830ff45f8423991fe494c0208057005d085e1a7802283ff1dbc21b417d8ab2027c0be41fb8e5227f20efc83125bd073e3c9955882a7054caac400f8762003a0dec7210f31065e0d482908327117c16341718bf209020acc5fb032d00a62d58028827f1a4c23b408f879a142a03dc66f02b101de13e8085272619bc35f84fd2c12379c001815905ca04bc157874f23324d14189931a80ab008430240538b761092027c02111b500fe020829a807b573410b403b827e3f1201bc1c30a4900a62ca80768017145c1c74005800a002c011804b0006008446186370c7200a401f871d24a623fc0de85f9042a00dc01d8615083e120427e4037809600a438e8005001618dc461803f000623fc0de85f924a608541e792fb0c72008c01b83e31aa100de001803f00f6015438e83d1004600dc4d08853049a0a9a01bc03f00f6116c47f802325c2234427e93b501320a0425f877c8053002c0258003000a008c1e788c325f607fc002800b009618e431b800300420f4457b83cf074a008c92988ff0052) (ReplayFast.packedGroup 6 0x1ee31f815080ef46bc23e922723d5017669c84de8057572c019400b8006350402e802b00ee001c0319149118607b4ada800b01c62204315810f022613f41189177071601ec08a84390c2a188208ac10105aa03d48958fb680f701ec13d867a822707b431587512ad61c443ee85bf1261043e8a481ed0c56008427d85030f821d4438881432b29038e117800700ef010c1d084d507960186104850280bb0e64015c0770056044c1a7804704760184ab6887b232e0172030c047004213f428184bd07961e8c2e2863b28ae198c3c5402b918600ac13b8061008e1c42030c0470626165a015c0470e220ba2005c4c509f6350426280e300c2230c1e5829d000e4834015800b008a13f43a88711034a1b12015c8c3044200ac053810e82271d54089956d022a011c43d812d806a548a08ac6e7022717b40e98021008e01dc0878145037222040ab850309fa0f2c1c983f508720e749fe8730821f131427e4107873208ec4fb40c78732021a051c5c102e619da03ac12d09f9012602b806307b500fe001836c806b1d543f9401780820752006c5c1268e00cc01a8047039637e421684291c3e38147158e250116041c7108e27085a389470284a70852387c1fe8047001a0e94669954d097a005c0f48bc2801b16d470b86a9007e38742e4800d107a179201fc3cb17f500362e4843d001a01d201acdf9006610b421483fd0b82011cadc83a50796385c7138e1d1c3e38ac71286a90b6a1724045843d0bca20e43ac9163070a0f9425785050a0e4ee47104033a7c2227c0198035107601246fc80150166028c20280c71cdd00d6019889f016600d420d8df8806b17043f38033009200fa019c89f27c202cc1d08047021e044c01a841b2026405c4798032806b011c1d093e1113e02cc08780350227449c0868ea71d3a39fc75584d9026d00d6059810f0b821f9c00a93e1080a028c7fd80490069028e00180470996034c8fc95331ace09bc051410f808e3a5c20d84051f823eec32c80d2809317043f38017003201249c6937d23d614b40a740498b821f9c00c80170e9a183431b888d10ea1b740ca40359ffe3fd401a8f1080673a9401983a11fde16d435480cd009104364928e96821726ac4b98acd05922fb2082c7cd1585021e042808681ff168c32286491b0d03be9ae86770c861342075c4190ded01ce00e801500e5037e0c384fc81b74d7427e938f025902ee086833501d2057205bc047020502be0c781148157022c2f88104810f229407f8f1c81070b8405c406d869a075a023c0470ebe020c04380ab010601b402380031aa21d7c46180af06be034c1de95bc815f18e41a686290ebe1704010860d0cde3c9417c83a1071a254c2d782750df24944a3e82e4815701b4023875f0b8202ac05b80af002a010497a86390c6e207c0fa8670815f02ac05740b78156020c02388430ebd02be07780468157020c023875f010f10b430b835f0319020e023875f010610b4214806d0c2e183c04380af04220eac05540af808e1d7c0418429015e0e0489e8617085a0ff400181010cc218e431b830f0052214405d829707b60b5c0e280b71f2e29647d1843d0de62a8a05bc219044a3a7a057c0870106183c30b80470ebe10b421483fd00da02bc1879271042202dc00f94b31bea071205bc0470ebe020c21686170c1e01b421480af061e49c41088637010e2a743aa802910a202ec1518df5016d02ee00180470ebe020c31b83710042001411c83391c12213c69740af810e011c3af8083085a01b408080ab87c2043a043c0470ebe020c30b835f0c1e10b4214800300da0ac456e80ab015e245408582e1106601bc0808b71040e22a441380870f4e117495b8a36815f000c023875f003e42b458083cb0fe102ae1c0913d1ff210f45228935003e2c02043c935181e29142118c148107011c3af85c10c6e020c002873f2b65020e00180470ebe17041528083010e0f6c31c80ab0a960d5c20280a1015e034c60b40af8042183426d8877112502ae02380030ebe17040368639004235441c5838d239a14b41b380ab0c1a136c46388c505ca2bb4928947c8157011c00182a501be35443af80d32b7a06ac94d85710201021e023875f079617040018021010e3544224825701a615143a688770dba082a043c0470ebe17043f3801500da0d92041c003008e1d7c03685c1004207d49f087e70026005c8cd81f30b3616749be86ab29921c1c2c381350dba125c0518ea480db000c023875f0b8218ac248863901060a9404383cb25f61f9c009801510ca02ac0b88933103e040403684011d3d021e248804707b6000c04182a50c7218ac3af85c10042021c306833f0f8a21dc055887323b20dd437786cb02762bb2055c44f1aa2152c2028c16810f124402383db010618e4315875f0b82000c069938d26fa36ac30d844f15fe20346a8868f0992091433840838c721244315823b008e1d7c00183fd085210b430b80ab031a131c0b880830bae0f2c530864b10a1020e080830f24e22a740e2406d880a106c7fc4047810e02ec02384290006020c03683b907da0fac21586150c1e185c31c80af09ce0dcc704823b02d60d5c3268289086d02be0018083004227cc40d82e105ba09f4461818d13160c3c08781fe80db0fac3148003010610ac21486150c2e0084229850309f602bc036810102d6))) (q (ReplayFast.packedGroup 6 0x11c30986170e9a18341d080170c52013c0038063100a1f7a027c0050019005e00686170742011c00b8029800a001a00bc00d0c2625944028818801b0084023800d002e00a415b8047023e062a014c017026e000c004863700524df40238399001a008431c804f077a56f42fb814310da0a1c137850f024d013e0278137000600a496d921c809f04dc014801707ba034cade83bd27c644b2014c13700124df4023800d009d005e00681370012011c00b937d0052013e1d18059020500a60238103026e0024006808f002e4e3401080470052164c2df886d009e15d42cc80bb04e22cb448c8075050d013e0048003008e25042ab8575009d00a609b80090c72005c023861b0bee0096ade81a306a2052a00bc1370c6e0084023874d056e1ae400b838d118a1be41408263081a05fa00bc6370d721d3400681370012011c0818059011e0e8c2ce85d30e0e10ec05d8016801b04dc0108391001a18dc2c5400d826e0e2c023851b00124e340e0800d0aea1664012831b050e186420780c6804b4e34001804727c200940278919153a00a419a91670601013e24287f51da100a648c8a9d01b20cd2012c0750205005e03c80a8801b04dc004938d008e146c0e0800d050e000c586400d808e0e6409b8009271a146c0e0838b001a09bc0018b111f7e51d422e8888801b011c1cc813700124e3428d81c107160e4c00193e110f600841ee80f5035e1ed444c40098c72002430786170c2a0084023814d001a045400b86190bae12740de82ff13423ed200bc60f0c2a008400681150c7218dc30b8859001205340238007079e005c37c8851109e34bc7df85a9018e268200bc009029a011c00383cf0c1e18540018021001a045431c86370c2e216425b8017072206542d7864f16120ae40ba835d15963efa00bc009029a011c00383cf0c1e1854010800d022a18e431b861710b200940ba850f002d009600180470012053400383cf16110036004814d0c7218dc0018047001a001c1e780250df21cbc5848282804b000c3078009001a011c0038021029a0f3c436861703822c2414340178b521034037400d8012053431c86370c1e185401080470bae12748a485af126219141404009808e183c010801710da0f441e5869f0c2e034c1d283fd00120bcc0068e990b0a21044008e19019a2582006ced3216e395412090ae801300843078615002e1e7c023886d07961d4410486370e5e22b408a894b1032185c069858d085a00940c6800d08fa00a4123800906a2067c298848c80132a7412680088053000c318823b045e08a405e88d306960bda012c0030042183c30a80170f3e011c43683cb0ea2082431b872f115a04544a588190c2e034c89e83d10b1a0dc421680f70d220e543ff8107004a00a40d9810d11860f640bb80bd009e154407240298042183c30a80170f3e011c43683cb0ea2082431b872f115a0e5421683710d221ffc08381151296206430b80d3005208a405e804f122900a600b80470c1e008443686150f3e0f2c1048395085a0dc434887ff0ea218dc39788ad020e230a012c4d710fe0c2c19286f5010a0e0a00bc617014600a4216861701a6183c30a8021008e005c0129271003e01a403a8a9d250a44ec0fd86e10c8101d60018399240501a60699271008e2784137818d001a2cb48bd810480530f44012c025002f01a4014801f07a20f3430b80a30c7218dc216860f0c2a00840238017122a213409580ab202a029200bc02907a210b402380170b5215f420740698c2e028c1b8842d008e0e6418794cb010e04040d982b3081d00a631c8637004a183c30a8029085a011c08183cb004202ac2ae4029808e185c012842d061e06cc48a8fd2804b18dc216861701a618e40148851014649c41b8860f0c2a0084023810307960094034928502b627f42ae8475225a026c100802f03a6128a012c85d042a240c01291eb02c501a69388021008e01d410d80690a12532c4f740ab831a44ec0c3873924110216001808501a60f2c89e845d19ca32bc15e8b2e810b29bc54082bd143d00262d280090696091c298818d091900b670b810d1f863e3c0168fbb01563ee203ac075008e0a0203ac0af0bce02cc01080430b82011c04280330796183c104887b00e9021605785c124a210a405780470d8e179c9f180e30c2e05fc0428b1113fa3efc453912081672814057c00d021e000c0068047015e185c01983b31221003602380af0506038c001813501a600341e683d1227a04ec0a080d5016505062e0802107a2000c1e080470d8e05fc30782cf047212da09dc0470d8e05fc7df81fd102610f452e84610afa02cc2168a4a801b04d402380af0506038c081800301a60f2c89e8033008e0824216800d0366043409d80cd1c56050422e8c8882834fac0d6413b94ca154452f400d947200344528411178104d602380af0506038c00181c9026e04d4214860f0006011c057828301c6170489e844f2b7a06c43ff936706fa011ca62828d001904de001804705f504d602380af0506038c0c980b2815f00842e080470c6e02bc13f881a815f011c13f860d015d04ce31b844b0006011c30388370f7a06cc45e85811225043e02386170ece00ac08140e38042098402386370c72038c397810f056e4e5a087c6390c6e043a08ac047056e206c507410f84c21b42071c04704c5) (q (ReplayFast.packedGroup 6 0x2de0018a5a816b000c53940b3800629e2057c003153102b60018a948157550435384ac814f032c31740a58fb233d204dc3fd014a00642e183e90fce010400a8377000a4e3c932838b01de0fdc0d48409216600f42b9930d083203ac0c8809a814b0064002876c8033029c00c85748123152c20e94cc8033001405286bf1376572c05284f71012029c27f856b22a6006400a80050b860bd40488536814b454c00c83a124ca102405240a7814e578c04e80a924ca03ec2cc8f16814f49940c68599000a0e8412a8122814b170c9ae938f01bd026e0018461141502463a88268811f00140db4085810a001472b40858c0e06da03fc005229501f611d800b00fe001403e8103010a1ad414f857b0422548a042c00b004200140e7807f00fa040c11d800b0e9a001496f84fd027a548c15c8213042246bc00e86df03c501f603f91ed034208ec0018021000a494c3059559006a15ec3138149130e57a403e407f8016001411d834d2a465564312822d046a033ca12407d857254b203dc0052ab1010e0cc80c90cb9007e1ec95228023007c03d8011016e3f5a008c07b1fa2007c70c83c500863f3c0428fd500fa0044021808500f6007c70c84271d3229447e6846502da3df448f8fca8087021403d8fd1003e386404780911e16010ca9c95b901d206ec2ca91eb1faa13241e4807f17421a8a03fcfd90c0e01fc7e94091810a01ec7e8801f1c3204e452883c50006284a03fc71300fd023e7e5807d00f63f4400f8e19076a132c7e68e9914a205b2042c07b003e0f6c7ea8e99003e38642328f7d2b6a53c203ec09100f73a6403d80051fad01ee7ea801f1c3211947be83c714a201ec03e84271f9a05b428c8fca80fb01ec30384351faa007c70c84651efa05aca91407b8742007c0028e1914a23f547e583b71fae05b412a8fcc804b0094042806100f60e644d0407b873200947df808500c239a4588831d1f69018600286b0804b0e6402583cf0ee2021400180a300c200944d49475115e11741658ae2804b0094001804b07a20014929807b2a590096001807d00c2009410687d30f0a028c0258085000a182c1e884d700ce06bc3e780810f5e051c08d952d0dd20ab411488c2804b028c001804b010a0f4404781af0f9e009468b845d1531023e0428003011e026c051808f010a000c33d863481331c9400b408f800a452c04c4061800a452c001884900c20264485406180ce000c26b80a300c21d14359884900fa021404780a708ba318c0528ca0814f295c53380a58cb60462051c751002d026e644845d14c902662b48548811f012c00283cf07a20a5421c4087800a054a042c08500d246bc1cc807510a6001409e408580ea34bc27e8079800a159a03ac005137501a61ec8063800a548a030ca7f08ba338a027c0050c15011e2ec85e3075217246ad4037ac0600ce00295a6805b1d44015c005232e1e22014c005232d00963a6801780060014486400b800a1bea004c711000b009401480170b7e18dc0028009001607641f440258052005c00280090c7218dc2df800b0042011c30682b70dfe065427e83e8802f009400b80050012002c014851507d100a6002800b02990096002800900160f6c01983d6802f001400585c10299003643d879c800b04dc005802913ce005c30786170c2a135c0018047000a001c012802d0eaa00340fc88bd0eaa008431b823b0056181c3668036805b185c00589e711864bec00181f9117a19543de402b92b20672012c047002e135c0128399005500960238399002e000c023800b000a00a42188637005a20dc30b802505e500b622881b1124e597c07482528057185c00580030c0e10ac2b2913d151222f44cf87bc805318e431b800b002e185c069913d0c2a56e421685150006011c05786f910a200a411d8837298a06cc0b0824700c2145402381c10dce04743ae4029802e18e431b86152b7202bc37c800b0c2e034c89e842d0a2a183c00188c30052195c0e089bd0d9a00940994029918618e431b80af0df2002c30b80d3227a0ff40018047041200a441b94c5045200b2014c00b0159005e0058789002e4df43148451034606ac97d802b088a011c014401780161e24314800301e2151401082570c261d3436e868b06cd0036005862908a2068c97d8047088d002e005804f0012005c0068047079e0f2c003800300c615d41cc88490a72259426b86370c72246c29f921080c7005c0278009271a011c006800b26fa0f3c1e5800700c604a40e08577000603d4503835b0132080c6a8404f808e002cac7804f00b3000ca628836804b173445e400b801a001403a8629002e00340238639004a175c0319283233645243e086192b6a341c08984c3070e034c30a815900b2002c0628e4d016a3ed202cd2830bae011c31c9149070e185400680210f82050c00b80d300c6466c68381132b6a186426b94c904de01a402c402580ea18e40068047000e00ac214802480eb18e4023800d0796001c00b8009271a0e3431480210c32029c0a591492b6a050c03a826104de1684131800b27120a8408b887080eb002400b800d008e0f2c00395b52292186426b805905e601a4140824d2992002c54e4069808e0bcc17f938913423edc0868679082e304202cc01722921864006800300de0164a6480c080b3011c00583d5122a23b200bc00d0042) (ReplayFast.packedGroup 6 0x10e00c801f047601f400784d70006001416f805d192a37d4016c09101bd007e0a68002801f039c002801f1de2007c07380052166003c00580e7074244f403f8003089a00b400f80df0086024427e805100ae1d5411d82db0339015e48b82e724a20a6498d85910b2a482402d888125090146001814705d1010e07385750b32015a016c01f00060ac43a880430d7e00b400c805107a201fc019800901be189c048919b033a053c149937105be04ec24f85550161014600f80e7075d010e073801f000a42ca00fc08100060ac4021807d010a014400f807100de01ac06093c9015101be00182b101a601bc2118c0680a302bc22e846300a1007e021823b00060d3403e801f013a0204002832b063201c4033808905b6548c0aa823d04862f74562856a811302dc5df407180e2010a042c0430006007c04e808305be02140028154810b000c00283530acd01ee002806702a9010e0018005008609241744043810e01fc00180e701660ac406585390249007e02180a3003d010e00f8169000601f417080ed065e0ca4641401f803e010c038c005036e0196a9180730069010e03e80fd00ce000c03e8169000a0b6c0aa8765181a0cbc74c401f80060ba4002801f008602cc001832300ca008ca59406588ba034a021c0810006010c032823b004601c400c808880e3031c602806b1c45010e0b4808100060ac404280b300e200640638d15180a1d1c035832300861de2038c003004601c404f809700060b9c280862905d2008c07380bf00f62ab4095409f97ee118c069409799e234542ef8e26810b0204001807d012e00640638d17180a0d4c035832f0109025e002804b00e206da032c16900ca01f404b8019009601c46ff8e770eca03442ef811a812f031c68b809f065e3b3a032c00300460194044c0711c45019600c83db06f63012013c065120a009c0174057800a048a028ccf90032345a001c0e7000a025c00c80031de22d94078810f00a20f440a586af2165014605280970032037c0a394c48007025c00c80df0006014408782d90101014602880a50476025c00c800500ea00cc4b8808100e600fc07a8623004a12e4044400380a2029411d8097000601d44b8802501f1000e02880a5012e08ec4b880970032043c00280e700a200941f98003014a025c00c823b0226037c03e875501de1874313943100ae135c19b809f018e02ec05781c3102e1a1436080b503d602b2001c051014a025c00c823b0226037c3aa858d021e25c407786ed235e000c16181e71ef5029604b801901ce0014052805101660514033802507e603dc080858d021e1d1c0408dfd01e9040607b80a501020514012946100ce02cc0ab8101082602ea0abc0f7014a02040a2802528c2019c0598097003207bc22e87d31a221e142709288828b02940288097028a03dc0464107803247fa07bc0a529a201d41a040a5812e006407380051de22d9405280f180c2013c007873c814b041c22b80a4812f039c04b80bf0f11025e025810301ce012c00383a101e1024e049809701ed0246002809082a70ba43a8897d05d1054600d828481cf00140a8806322ce05ac00c8ab301cd0546002804b0032459ca91414f8ea20b740ce414d81460ba2095c12b296502e605c8016814300640508137820e117405241258b324a1409240f3800a03cc3299413005e20fcb09813682970f9c8868ea6808b0f5c0228393005d015e44d810d136e015c11480730b6105267db80d99c2e113406c4041809e010206cce17009e4d7c7df804192d6010403980d91a5d051e0028755047603bc0ed8625003a084ca91402b8eaa00aa0a2c051000d02ce05981450166118c66641458032264a0a1c02307b905069128006816f01ac05b413b80fa1d2c00b41398a8652ca02ac00500a9037600280dc824b173c43c4119800a351207dc0050fc503be002863a81d700140b740e3800a25ea02ac0e300a9038699d92e28163118405840ab8156526a06dc0fb01d50346068809d013e030206ac62501dd032656e80bd81c20462046c005011a0f5c376863b0eaa08fa046c005011902860028025000e0f5c046d5b52a59006600c8079000a56a400c81251a5d01760648d2100ba02843048ea880630d5c0378ea30a2602f4067808d01a9006600287a32b5206fc27e4015820a0d2438c400f800a003c7549153002a00c400c408b8e9a49b40ed4031aa42188caac400f8b864d1c00281b7001e087c008400fab960f2c0028ff3019a454c0189265002204e41ef80db1ffa022c0078cdc82730f2c002825481b72e6c20e84031d3d000e00186e8801b000c006406d800601b2010c02101b504de010815e81e3000c0784131804204c2068c00301a104d6010846c826700842bf412b800609aa094c0210dad03d600180f48163000c058412780062342029c00300a5048601088de823f000c119411d8006110208dc003051504660018974822f00843394115800620da089c00306b1043e00181a680e3000c038410780060482082c00306190406001862c81f7000c4d340f780062152077c021138d03ae001899681d3000c35040e5804220d2071c0210dc9037e0018d5081b30084a0440c38006030a017c021005d03560018a4881a7000c52140cf800628fa064c0031125031e0018a8e8183000c54b40bd8006283205dc0031525)))) (q (q (ReplayFast.packedGroup 5 0xdbc1b8804f000e0f2c00d801305d200742cb87fb155a505c3d691d900a90076007800306e2002c1e580070036245c009d31b025e000c002843500fe013c15681dd18ea14a402f81328017003c003801900160b9c06c8f09001a135c064810d03663f1c06684a701b5003600783db1f7e4524393400b86c6019c1738148800f003c00580050032001c006823b026e04f2006c8c300160e62003c00700fe002c0128751001201d40ce94c50171001e0058003001e001c1b7800d001200cc10480fb068623ba006c07f00160094081800b0006003c003836f06e20f2c27e91af263607742b2811718ea11d40f8802e8017000c007800706e2001400c800b0eaa074c11d80ef0c4a004c16d800d114217bca91401380161d54077823b03a601fc002801d05ca374c009401d801600740278007000a05ec041844d02a90076001800f000e0dbc005875501de20fc11d800501fe004ea199522801701fc005809902a5002e051800b05ce000c00784fd025e001c1e5802306de0dc400b88c30e4a18cc034884f0b2e093c013400b80f2008c03f800709ae004c08c800b05ce0ba44199421002203a4274806b011d004e001800f0046135c1ed807f009e001c1b78013010e09e413e8409031a109c00e82af05ce19ac07d401d801e0f6c15a8df500121e52009c15305c60d0c0fb8110800f000c002800f087215942198019000e1d4401980dd003a01cc4e140078006003c00f83dd0026001c0028433003210e42b293d909fa24e4014933103a20d3411b4029800600140078439003e0f7427e801300fe001c2b2843300322e94075875505ce054c2cb824f0089007e0038003000a10e42b28073042e03aa009c00700261bb410b80ee8027003c003801907ba0f5c906861900d20622003c00f004a001c081810712e208ec050400f801e140c2738078801f028c00787510052012c16f800502aa0452007c751014608ec00f8307000a003c956801303b5003e0258103003e028c11d87510006003c002807f087210cc27d894d0339007e3a8802900960162007c037001e1d440148058801f186405140038056000c007802300e60014096400f80860064016801f001e135c07380051de20f6c06f810f023a0e4c048808b07b2026c055404389ce003a016c00f06aa00ae3a880290f12007c00182dd13320b843a8800f09ae01fc1ed80ef087e035200fc00f0006001400f8755047600b4a91802b036e01cc2ff820f08d6582443e402b801e007c0158019005a000c02182df00f6037a021c08109e6582c03580c0805b00b4015c02b003d00b600f800500ca010c00c801f0476003c26b80e10059) (q (ReplayFast.packedGroup 4 0xc005856f084e0dc4006801d2baa4a740b28151003e028c0058539001e00860038019026e02f200fc00f000e006400d9391003e08a408f89171162209200fc04f298a0c84026401d801a005600880138146002c29c800f000e006400a810501962522006c0030146001c005856f084e0034aea839b0021003626b8007001e000c005856f06e200348b68c95025e147c23984752b6a07840368076801b135c00780a3003204dc17380410019002e461800b0006003c002843506de0064004935d119a003c001836f001600249ae938f0da618ac1b8807f0032004c472801d18ea048409a8021009100760028007061e1c52009c003001e001421a837100fe001c00c84b302620fea005c00f00060dc403f80070032002c009801d003604dc0299391030204c4115830f000a3afc84b821d208500760058013000e006c007800306e2013c003801905ce12cc0299489030208bc0944013801e000c1b880070032002400d80528017028c0078019026e004c27e800f00160074009801907b60e049068d2f006100761b1800700ce05244c180388027002c007801307a225ac64a40138026040c005800f00260f6c0078393025e40c48b68003000a10d41b7837100fe001c00c801b01e64ebc06b8093026a04fc19e40138016000c0078005086a) (ReplayFast.packedGroup 3 0x184085803f079e1f1c2ec800102f2011ca60400d8022004c419800c802b003c00c81408027000c002800f001610e42198007003200cc104856f0036008c291810907ad0046007800b0022135c1ee883300460182008c003000a003c00584390a7210cc003856f07de0034019862701ca0c7c008814300c100460078019024e001c35f80a70efe48ec5f5845d019d00360018005001e002c21c85390041002e001800f06de028c003800b0ade109c006803d03524d74027801109ae1b22008c003001e0dbc0518007001615bc213800d26ba4a7400a400d800e002c2b7800d2712028c008839b002500360518007001e))) (q (ReplayFast.packedGroup 2 0x4a004c0070036000c002800f001610e4219856f0a46000401183d70fee0f741f8800d003213f41738939072206e4061805b0456031409c4001801600340038003000a003c21c80e3086615bc2918001011a00ec44d821f04950006003801b0006003c03f801907fa0ac409b80750b1a005434f87510012) (q (ReplayFast.packedGroup 1 0x60318003001e00043aa80ef0c4a189c11d807f000e001401a86032866025421a843306060dbca09929d0add0006007800b0002008c1ee80090d7e) (ReplayFast.packedGroup 0 0x43a6807d002d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36595 : (runProg 6 (evenMask 217) (s36595,get4 s36595 0) p36595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h22 h40 h48 h70 h76 h82 h84 h86 h88 h94 h104 h106 h112 h116 h120
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s36595 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3694,(R (R Z7278 u18 18) u82 82),(R u1 Z3 1)⟩,⟨Z980,Z4676,Z980,Z980⟩,⟨(R u40 Z1926 40),(R Z5275 u84 84),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2744 113),(R Z6727 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3990,(R Z7664 u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1336 u82 82) u94 94),Z4858,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2135,Z5557,Z2135,Z2135⟩,⟨(R Z3017 u106 106),(R Z6889 u70 70),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z481,Z4158,(R Z7788 u116 116),Z481⟩,⟨(R Z1495 u94 94),(R Z5002 u76 76),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2293 u76 76) u112 112),Z5767,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3209,(R Z7036 u70 70),Z3209,Z3209⟩⟩,⟨⟨Z704,Z4426,Z704,Z704⟩,⟨Z1765,Z5146,Z1765,Z1765⟩,⟨(R u48 (R u40 Z2469 40) 48),Z6156,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨Z3420,(R (R Z7179 u18 18) u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3737,(R Z7296 u94 94),(R u65 Z26 65)⟩,⟨Z1129,(R Z4751 u84 84),Z1129,Z1129⟩,⟨Z1942,(R Z5302 u84 84),Z1942,Z1942⟩,⟨(R u63 Z2821 63),(R (R Z6758 u18 18) u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u22 Z263 22),Z4028,(R Z7691 u94 94),(R u22 Z263 22)⟩,⟨Z1382,Z4881,Z1382,Z1382⟩,⟨Z2152,Z5600,Z2152,Z2152⟩,⟨Z3073,(R (R (R Z6911 u18 18) u70 70) u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z524 15),(R Z4208 u84 84),(R Z7843 u116 116),(R u15 Z524 15)⟩,⟨Z1513,(R Z5023 u76 76),Z1513,Z1513⟩,⟨Z2329,Z5805,Z2329,Z2329⟩,⟨(R u127 Z3248 127),(R Z7057 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4482,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1815,(R Z5172 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2533 113),(R (R Z6214 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3498,(R (R Z7200 u18 18) u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,Z7429,(R u65 Z65 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4774 u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u40 Z1983 40),(R Z5489 u106 106),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u49 Z2932 49),Z6819,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4072 u76 76),(R (R Z7724 u94 94) u116 116),(R u79 Z346 79)⟩,⟨Z1402,(R (R Z4924 u76 76) u84 84),Z1402,Z1402⟩,⟨Z2219,Z5671,Z2219,Z2219⟩,⟨Z3116,(R (R Z6979 u70 70) u116 116),Z3116,Z3116⟩⟩,⟨⟨Z587,Z4320,Z587,Z587⟩,⟨Z1606,(R Z5059 u84 84),Z1606,Z1606⟩,⟨(R u48 Z2352 48),Z5930,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7119 u94 94),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4524,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1834,(R Z5227 u84 84),Z1834,Z1834⟩,⟨(R u113 Z2573 113),Z6464,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3579,(R (R Z7234 u18 18) u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,(R Z7638 u94 94),(R u65 Z129 65)⟩,⟨Z1288,Z4820,Z1288,Z1288⟩,⟨(R u48 (R u40 Z2045 40) 48),Z5533,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨Z2984,Z6844,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z426 1),(R Z4120 u76 76),Z7755,(R u1 Z426 1)⟩,⟨Z1433,(R Z4970 u76 76),Z1433,Z1433⟩,⟨(R u48 Z2249 48),(R Z5725 u106 106),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3162 127),(R (R Z6998 u70 70) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4370,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5109,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2368,(R Z6066 u70 70),Z2368,Z2368⟩,⟨Z3327,Z7148,Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4596 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1873,(R Z5253 u84 84),Z1873,Z1873⟩,⟨(R Z2668 u56 56),Z6614,(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3637,(R (R Z7252 u18 18) u82 82),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3704,(R (R Z7282 u18 18) u82 82),(R u1 Z7 1)⟩,⟨(R u22 Z1025 22),Z4732,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1930,(R Z5280 u84 84),Z1930,Z1930⟩,⟨(R u22 Z2773 22),Z6738,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u1 Z200 1),Z3998,Z7674,(R u1 Z200 1)⟩,⟨Z1341,Z4863,Z1341,Z1341⟩,⟨Z2140,Z5565,Z2140,Z2140⟩,⟨(R u63 Z3037 63),(R Z6896 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z485,Z4170,Z7804,Z485⟩,⟨Z1501,(R Z5006 u76 76),Z1501,Z1501⟩,⟨Z2301,(R Z5773 u106 106),Z2301,Z2301⟩,⟨Z3220,(R (R Z7041 u18 18) u82 82),Z3220,Z3220⟩⟩,⟨⟨(R Z720 u94 94),Z4440,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1789,(R Z5150 u106 106),Z1789,Z1789⟩,⟨(R u49 Z2514 49),(R (R Z6176 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3437,(R (R (R Z7185 u18 18) u82 82) u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,Z7341,(R u65 Z30 65)⟩,⟨(R u88 Z1156 88),Z4757,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1956,Z5421,Z1956,Z1956⟩,⟨(R u127 (R u120 Z2840 120) 127),(R (R Z6762 u18 18) u82 82),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4044,(R Z7696 u94 94),(R u15 Z308 15)⟩,⟨Z1389,(R Z4887 u106 106),Z1389,Z1389⟩,⟨Z2156,(R Z5618 u106 106),Z2156,Z2156⟩,⟨Z3086,(R (R (R Z6915 u18 18) u70 70) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z551 79),(R Z4222 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u22 Z1517 22),(R (R Z5029 u76 76) u106 106),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2339,(R Z5818 u106 106),Z2339,Z2339⟩,⟨(R u127 Z3252 127),(R Z7071 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4490,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1821,Z5186,Z1821,Z1821⟩,⟨(R u113 Z2537 113),(R (R (R Z6224 u18 18) u82 82) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3538,(R (R Z7217 u18 18) u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,Z7456,(R u1 Z92 1)⟩,⟨Z1259,(R Z4778 u84 84),Z1259,Z1259⟩,⟨Z2016,Z5511,Z2016,Z2016⟩,⟨(R u113 Z2947 113),(R Z6826 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4084 u76 76),(R (R Z7731 u94 94) u116 116),(R u40 Z360 40)⟩,⟨Z1406,(R (R Z4928 u76 76) u84 84),Z1406,Z1406⟩,⟨Z2229,Z5686,Z2229,Z2229⟩,⟨(R Z3122 u116 116),(R (R Z6983 u70 70) u94 94),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z591,Z4332,Z591,Z591⟩,⟨(R Z1630 u24 24),(R Z5064 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2356,Z6000,Z2356,Z2356⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7126 u94 94),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4550,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1838,(R Z5233 u84 84),Z1838,Z1838⟩,⟨(R u49 Z2597 49),Z6548,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3594,(R (R (R Z7238 u18 18) u82 82) u94 94),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z149,Z3878,Z7643,Z149⟩,⟨Z1294,Z4828,Z1294,Z1294⟩,⟨Z2084,Z5540,Z2084,Z2084⟩,⟨Z2992,(R Z6853 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z441 65),Z4132,(R Z7760 u116 116),(R u65 Z441 65)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z4977 u76 76),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u48 Z2254 48),(R Z5733 u106 106),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3166 127),(R Z7010 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z671,Z4392,Z671,Z671⟩,⟨Z1735,Z5118,Z1735,Z1735⟩,⟨Z2394,(R Z6088 u70 70),Z2394,Z2394⟩,⟨Z3359,(R Z7160 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z940,Z4620,Z940,Z940⟩,⟨Z1896,(R Z5259 u84 84),Z1896,Z1896⟩,⟨(R Z2673 u56 56),Z6656,(R Z2673 u56 56),(R Z2673 u56 56)⟩,⟨Z3644,(R (R Z7256 u18 18) u82 82),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R (R Z7286 u18 18) u82 82),(R u1 Z18 1)⟩,⟨(R Z1071 u86 86),(R Z4740 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1934,(R Z5287 u84 84),Z1934,Z1934⟩,⟨Z2787,(R (R Z6748 u18 18) u82 82),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z232 65),Z4008,Z7680,(R u65 Z232 65)⟩,⟨Z1366,(R Z4869 u106 106),Z1366,Z1366⟩,⟨Z2144,(R Z5571 u106 106),Z2144,Z2144⟩,⟨(R u127 Z3051 127),(R (R (R Z6901 u18 18) u70 70) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4188,Z7813,(R (R Z507 u76 76) u106 106)⟩,⟨(R u22 Z1505 22),(R Z5013 u76 76),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2312,Z5790,Z2312,Z2312⟩,⟨(R Z3227 u94 94),(R (R Z7045 u18 18) u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z726 15),Z4452,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1799,Z5159,Z1799,Z1799⟩,⟨(R u113 Z2525 113),(R (R (R Z6189 u18 18) u82 82) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3452,(R (R (R Z7191 u18 18) u82 82) u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z7361,Z35⟩,⟨(R u88 Z1162 88),Z4763,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5436 u106 106),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u127 Z2849 127),(R Z6768 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4052 u76 76),(R Z7704 u94 94),(R u15 Z320 15)⟩,⟨Z1394,(R (R Z4904 u76 76) u84 84),Z1394,Z1394⟩,⟨Z2191,(R Z5632 u106 106),Z2191,Z2191⟩,⟨Z3094,(R Z6944 u70 70),Z3094,Z3094⟩⟩,⟨⟨(R Z562 u76 76),(R Z4232 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5036 u76 76) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2343,(R Z5842 u106 106),Z2343,Z2343⟩,⟨(R u127 Z3256 127),Z7101,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4506,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1825 40),(R Z5213 u84 84),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2541,Z6264,Z2541,Z2541⟩,⟨Z3543,(R (R Z7225 u18 18) u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3849,Z7577,(R u1 Z104 1)⟩,⟨Z1265,Z4804,Z1265,Z1265⟩,⟨(R Z2028 u104 104),Z5521,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2956 113),(R Z6833 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4092 u76 76),(R Z7738 u116 116),(R Z374 u24 24)⟩,⟨Z1410,(R (R Z4932 u76 76) u84 84),Z1410,Z1410⟩,⟨Z2238,(R Z5710 u106 106),Z2238,Z2238⟩,⟨(R u63 Z3128 63),(R (R Z6988 u70 70) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4342 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1655 u94 94),(R Z5072 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u48 Z2360 48),(R Z6032 u70 70),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 (R u120 Z3295 120) 127),Z7132,(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4564 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1859,(R Z5238 u84 84),Z1859,Z1859⟩,⟨(R u113 Z2633 113),Z6572,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3615,(R (R (R Z7243 u18 18) u82 82) u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z161,Z3882,Z7648,Z161⟩,⟨Z1301,Z4838,Z1301,Z1301⟩,⟨Z2108,Z5545,Z2108,Z2108⟩,⟨Z3004,Z6862,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z450 65),Z4142,Z7764,(R u65 Z450 65)⟩,⟨Z1456,(R (R Z4984 u76 76) u106 106),Z1456,Z1456⟩,⟨(R u48 Z2260 48),Z5753,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3195,(R Z7014 u70 70),Z3195,Z3195⟩⟩,⟨⟨Z688,Z4402,Z688,Z688⟩,⟨Z1751,Z5129,Z1751,Z1751⟩,⟨(R Z2398 u112 112),Z6108,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3392,Z7168,Z3392,Z3392⟩⟩,⟨⟨Z963,Z4632,Z963,Z963⟩,⟨Z1906,(R Z5263 u84 84),Z1906,Z1906⟩,⟨(R u49 Z2719 49),Z6684,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3651,(R (R (R Z7262 u18 18) u82 82) u116 116),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3724,(R (R (R Z7290 u18 18) u82 82) u116 116),(R u65 Z22 65)⟩,⟨(R u22 Z1084 22),(R (R Z4744 u76 76) u106 106),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u40 Z1938 40),(R (R Z5293 u84 84) u106 106),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2796,(R (R (R Z6753 u18 18) u82 82) u94 94),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z239 65),Z4018,Z7684,(R u65 Z239 65)⟩,⟨Z1375,Z4875,Z1375,Z1375⟩,⟨Z2148,Z5586,Z2148,Z2148⟩,⟨(R u127 Z3062 127),(R (R (R (R Z6906 u18 18) u70 70) u82 82) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4200 u84 84),Z7836,(R (R Z511 u76 76) u106 106)⟩,⟨(R u22 Z1509 22),(R Z5019 u76 76),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R Z2319 u47 47),(R Z5796 u106 106),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3237 63),(R (R (R Z7050 u18 18) u82 82) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4472,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1811,(R Z5165 u106 106),Z1811,Z1811⟩,⟨(R u113 Z2529 113),(R (R Z6196 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3462,(R (R Z7196 u18 18) u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,Z7417,(R u1 Z40 1)⟩,⟨(R u88 Z1216 88),(R Z4770 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5473,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u120 (R u88 Z2900 88) 120),(R Z6782 u94 94),(R u120 (R u88 Z2900 88) 120),(R u120 (R u88 Z2900 88) 120)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4064 u76 76),(R Z7718 u94 94),(R u79 Z340 79)⟩,⟨Z1398,(R (R Z4914 u76 76) u106 106),Z1398,Z1398⟩,⟨(R Z2212 u47 47),(R Z5656 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3107,(R Z6974 u70 70),Z3107,Z3107⟩⟩,⟨⟨Z580,(R Z4250 u84 84),Z580,Z580⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5045 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2348,Z5862,Z2348,Z2348⟩,⟨(R u127 Z3260 127),Z7112,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4516,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z1829 40),(R Z5223 u84 84),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2546 49),Z6420,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3572,(R (R Z7229 u18 18) u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R Z7633 u94 94),(R u65 Z118 65)⟩,⟨Z1283,Z4816,Z1283,Z1283⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z5525 u106 106),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨Z2977,(R Z6838 u94 94),Z2977,Z2977⟩⟩,⟨⟨Z406,(R Z4100 u76 76),Z7744,Z406⟩,⟨Z1414,(R (R Z4959 u76 76) u106 106),Z1414,Z1414⟩,⟨(R u48 Z2243 48),Z5717,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3151 127),(R Z6993 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4352,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5104,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2364 48),(R Z6054 u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3318,Z7139,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4584,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1868 u116 116),(R Z5247 u84 84),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2645 u116 116),Z6597,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3620,(R (R (R Z7247 u18 18) u82 82) u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z180,Z3978,Z7655,Z180⟩,⟨Z1318,Z4850,Z1318,Z1318⟩,⟨(R Z2130 u106 106),Z5551,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3013,Z6879,Z3013,Z3013⟩⟩,⟨⟨Z471,Z4153,Z7768,Z471⟩,⟨Z1491,(R Z4992 u76 76),Z1491,Z1491⟩,⟨(R (R Z2289 u106 106) u112 112),Z5760,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3200,(R Z7029 u70 70),Z3200,Z3200⟩⟩,⟨⟨Z693,Z4418,Z693,Z693⟩,⟨(R Z1760 u106 106),Z5139,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6136,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3397,(R (R Z7175 u18 18) u82 82),Z3397,Z3397⟩⟩,⟨⟨(R Z967 u84 84),(R Z4652 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1922,(R Z5269 u84 84),Z1922,Z1922⟩,⟨(R u113 Z2733 113),(R (R (R Z6714 u18 18) u70 70) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3686,(R (R Z7268 u18 18) u82 82),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3697,(R (R Z7279 u18 18) u82 82),(R u1 Z4 1)⟩,⟨Z990,Z4692,Z990,Z990⟩,⟨(R u40 Z1927 40),(R Z5276 u84 84),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2745 113),(R Z6729 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3992,Z7665,(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1338 u82 82),Z4859,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2137,Z5558,Z2137,Z2137⟩,⟨Z3018,(R (R Z6890 u70 70) u94 94),Z3018,Z3018⟩⟩,⟨⟨Z482,Z4160,Z7793,Z482⟩,⟨(R Z1496 u94 94),(R Z5003 u76 76),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5768 u106 106),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3211,(R (R Z7037 u18 18) u82 82),Z3211,Z3211⟩⟩,⟨⟨Z710,Z4432,Z710,Z710⟩,⟨Z1770,Z5147,Z1770,Z1770⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6168,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3432,(R (R Z7180 u18 18) u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,Z7302,(R u65 Z27 65)⟩,⟨(R Z1150 u24 24),Z4754,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1943,(R Z5305 u84 84),Z1943,Z1943⟩,⟨(R u63 Z2826 63),(R (R Z6759 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u22 Z267 22),Z4030,(R Z7692 u94 94),(R u22 Z267 22)⟩,⟨Z1383,Z4882,Z1383,Z1383⟩,⟨Z2153,Z5606,Z2153,Z2153⟩,⟨Z3079,(R (R (R Z6912 u18 18) u70 70) u82 82),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z525 15),(R Z4210 u84 84),Z7845,(R u15 Z525 15)⟩,⟨(R u22 Z1514 22),(R Z5024 u76 76),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2330,Z5810,Z2330,Z2330⟩,⟨(R u127 Z3249 127),Z7058,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4484,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,(R Z5173 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2534 113),(R (R Z6216 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3505,(R (R Z7201 u18 18) u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,Z7430,(R u65 Z70 65)⟩,⟨Z1235,(R Z4775 u84 84),Z1235,Z1235⟩,⟨(R u40 Z1984 40),(R Z5492 u106 106),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u113 Z2940 113),Z6820,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z349,(R Z4074 u76 76),(R Z7726 u94 94),Z349⟩,⟨Z1403,(R (R Z4925 u76 76) u84 84),Z1403,Z1403⟩,⟨Z2223,Z5672,Z2223,Z2223⟩,⟨(R Z3118 u116 116),(R Z6980 u70 70),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z588,Z4322,Z588,Z588⟩,⟨(R Z1627 u24 24),(R Z5061 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2353,Z5960,Z2353,Z2353⟩,⟨(R u63 Z3268 63),(R Z7120 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4528 u106 106),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u40 Z1835 40),(R (R Z5228 u84 84) u106 106),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2575 113),(R Z6512 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3589,(R (R (R Z7235 u18 18) u82 82) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R Z7639 u94 94),(R u65 Z130 65)⟩,⟨Z1289,Z4824,Z1289,Z1289⟩,⟨(R u48 (R u40 Z2048 40) 48),Z5534,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z2986,(R Z6845 u116 116),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z434 65),(R Z4122 u84 84),(R Z7756 u116 116),(R u65 Z434 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z4971 u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2251,Z5730,Z2251,Z2251⟩,⟨(R u127 Z3163 127),(R Z6999 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4372,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1712,Z5110,Z1712,Z1712⟩,⟨Z2382,(R Z6070 u70 70),Z2382,Z2382⟩,⟨Z3351,Z7151,Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4600,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,(R Z5256 u84 84),Z1885,Z1885⟩,⟨(R Z2670 u56 56),Z6616,(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3639,(R (R Z7253 u18 18) u82 82),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3706,(R (R Z7283 u18 18) u82 82),(R u1 Z8 1)⟩,⟨Z1064,(R Z4733 u76 76),Z1064,Z1064⟩,⟨Z1931,(R Z5283 u84 84),Z1931,Z1931⟩,⟨(R Z2774 u56 56),Z6742,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u1 Z201 1),Z4000,Z7677,(R u1 Z201 1)⟩,⟨Z1343,Z4866,Z1343,Z1343⟩,⟨Z2141,(R Z5566 u106 106),Z2141,Z2141⟩,⟨(R u127 Z3045 127),(R Z6897 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z491,Z4172,Z7807,Z491⟩,⟨(R u22 Z1502 22),(R Z5010 u76 76),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2302,Z5774,Z2302,Z2302⟩,⟨Z3224,(R (R (R Z7042 u18 18) u82 82) u94 94),Z3224,Z3224⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4444 u106 106),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1796,Z5156,Z1796,Z1796⟩,⟨(R u49 Z2518 49),(R (R Z6184 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3439,(R (R Z7186 u18 18) u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R (R Z7350 u94 94) u116 116),(R u65 Z31 65)⟩,⟨(R u88 Z1158 88),Z4758,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1958,Z5422,Z1958,Z1958⟩,⟨(R u127 (R u120 Z2841 120) 127),(R (R Z6763 u18 18) u82 82),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4046,(R Z7700 u94 94),(R u15 Z309 15)⟩,⟨Z1390,(R Z4888 u106 106),Z1390,Z1390⟩,⟨Z2157,Z5623,Z2157,Z2157⟩,⟨Z3087,(R (R (R Z6916 u18 18) u70 70) u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z555 79),(R Z4224 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u22 Z1518 22),(R Z5030 u76 76),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2340,(R Z5821 u106 106),Z2340,Z2340⟩,⟨(R u127 Z3253 127),Z7095,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4492,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1822,Z5192,Z1822,Z1822⟩,⟨(R u113 Z2538 113),(R (R Z6225 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3539,(R (R Z7222 u18 18) u82 82),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3842,Z7463,(R u1 Z100 1)⟩,⟨Z1260,(R Z4779 u84 84),Z1260,Z1260⟩,⟨(R Z2024 u104 104),Z5512,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2952 113),Z6827,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z364,(R Z4086 u76 76),Z7735,Z364⟩,⟨Z1407,(R (R Z4929 u76 76) u84 84),Z1407,Z1407⟩,⟨Z2235,Z5707,Z2235,Z2235⟩,⟨(R Z3123 u116 116),(R (R Z6984 u70 70) u94 94),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z618,Z4334,Z618,Z618⟩,⟨(R Z1631 u24 24),(R Z5065 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2357,Z6008,Z2357,Z2357⟩,⟨(R u127 Z3291 127),(R Z7127 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4552,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1846,(R Z5234 u84 84),Z1846,Z1846⟩,⟨(R u49 Z2598 49),Z6552,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3595,(R (R (R Z7239 u18 18) u82 82) u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z158,Z3879,Z7644,Z158⟩,⟨Z1295,Z4829,Z1295,Z1295⟩,⟨Z2096,Z5541,Z2096,Z2096⟩,⟨Z2995,Z6854,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z446 65),Z4136,Z7761,(R u65 Z446 65)⟩,⟨Z1447,(R Z4980 u76 76),Z1447,Z1447⟩,⟨(R u48 Z2255 48),(R Z5736 u106 106),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3175,(R Z7011 u70 70),Z3175,Z3175⟩⟩,⟨⟨Z676,(R Z4396 u106 106),Z676,Z676⟩,⟨Z1736,(R Z5120 u106 106),Z1736,Z1736⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z6090 u70 70) u116 116),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3372,Z7162,Z3372,Z3372⟩⟩,⟨⟨Z941,(R Z4624 u106 106),Z941,Z941⟩,⟨Z1899,(R Z5260 u84 84),Z1899,Z1899⟩,⟨(R u49 Z2706 49),Z6660,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3645,(R (R Z7257 u18 18) u82 82),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R (R (R Z7287 u18 18) u82 82) u116 116),(R u65 Z19 65)⟩,⟨(R Z1072 u86 86),(R Z4741 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z1935 40),(R Z5290 u84 84),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u120 Z2790 120),(R (R Z6749 u18 18) u82 82),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4012,Z7681,(R u65 Z233 65)⟩,⟨Z1369,Z4870,Z1369,Z1369⟩,⟨Z2145,Z5575,Z2145,Z2145⟩,⟨(R u127 Z3056 127),(R (R (R Z6902 u18 18) u70 70) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4194 u84 84),Z7814,(R (R Z508 u76 76) u106 106)⟩,⟨Z1506,(R (R Z5014 u76 76) u106 106),Z1506,Z1506⟩,⟨Z2313,Z5791,Z2313,Z2313⟩,⟨(R Z3228 u94 94),(R (R Z7047 u18 18) u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z727 15),Z4466,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1800,Z5160,Z1800,Z1800⟩,⟨(R u113 Z2526 113),(R (R (R Z6190 u18 18) u82 82) u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3456,(R (R Z7192 u18 18) u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R Z7374 u116 116),(R u1 Z36 1)⟩,⟨Z1167,Z4766,Z1167,Z1167⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z5457 u106 106),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u127 Z2850 127),Z6769,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4054 u76 76) u84 84),(R Z7707 u94 94),(R u79 Z328 79)⟩,⟨Z1395,(R Z4909 u76 76),Z1395,Z1395⟩,⟨Z2203,Z5653,Z2203,Z2203⟩,⟨Z3096,(R (R Z6960 u70 70) u94 94),Z3096,Z3096⟩⟩,⟨⟨Z567,(R Z4234 u84 84),Z567,Z567⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5037 u76 76) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2344,(R Z5845 u106 106),Z2344,Z2344⟩,⟨(R u127 Z3257 127),Z7106,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4508,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1826,(R (R Z5215 u84 84) u106 106),Z1826,Z1826⟩,⟨(R u49 Z2542 49),Z6280,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3553,(R (R Z7226 u18 18) u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R Z7587 u94 94),(R u65 Z115 65)⟩,⟨Z1268,Z4805,Z1268,Z1268⟩,⟨Z2029,Z5522,Z2029,Z2029⟩,⟨(R u113 Z2958 113),(R Z6835 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4094 u76 76) u106 106),Z7740,(R u88 Z385 88)⟩,⟨Z1411,(R (R Z4935 u76 76) u84 84),Z1411,Z1411⟩,⟨Z2240,Z5711,Z2240,Z2240⟩,⟨(R u63 Z3136 63),(R (R (R Z6989 u70 70) u94 94) u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z643,(R Z4344 u106 106),Z643,Z643⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5093,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2361 48),(R (R (R Z6034 u18 18) u70 70) u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3297 127),Z7133,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4565,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5239 u84 84),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2634 113),Z6580,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3616,(R (R (R Z7244 u18 18) u82 82) u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z164,Z3885,(R Z7649 u116 116),Z164⟩,⟨Z1304,Z4840,Z1304,Z1304⟩,⟨Z2121,Z5546,Z2121,Z2121⟩,⟨Z3006,Z6870,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z452 65),Z4144,Z7765,(R u65 Z452 65)⟩,⟨Z1469,(R Z4985 u76 76),Z1469,Z1469⟩,⟨(R u48 Z2261 48),(R Z5754 u106 106),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3196,(R Z7015 u70 70),Z3196,Z3196⟩⟩,⟨⟨Z689,Z4404,Z689,Z689⟩,⟨Z1754,Z5136,Z1754,Z1754⟩,⟨(R Z2399 u106 106),Z6120,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3393,Z7169,Z3393,Z3393⟩⟩,⟨⟨(R Z964 u84 84),Z4642,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1918,(R Z5266 u84 84),Z1918,Z1918⟩,⟨(R u113 Z2727 113),Z6688,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3661,(R (R Z7263 u18 18) u82 82),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R (R (R Z7291 u18 18) u82 82) u116 116),(R u65 Z23 65)⟩,⟨(R u22 Z1085 22),(R Z4745 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u40 Z1939 40),(R (R Z5296 u84 84) u106 106),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R Z2804 u86 86),(R (R Z6754 u18 18) u82 82),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R Z244 u70 70),Z4020,(R Z7685 u116 116),(R Z244 u70 70)⟩,⟨Z1376,(R Z4876 u106 106),Z1376,Z1376⟩,⟨Z2149,(R Z5591 u106 106),Z2149,Z2149⟩,⟨(R u127 Z3063 127),(R (R (R Z6907 u18 18) u70 70) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,(R Z4202 u84 84),(R Z7837 u116 116),Z512⟩,⟨Z1510,(R Z5020 u76 76),Z1510,Z1510⟩,⟨Z2326,(R Z5797 u106 106),Z2326,Z2326⟩,⟨(R u63 Z3238 63),(R (R Z7051 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4476,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1812,Z5166,Z1812,Z1812⟩,⟨(R u113 Z2530 113),(R (R Z6200 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3463,(R (R Z7197 u18 18) u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,Z7422,(R u1 Z42 1)⟩,⟨(R u120 (R u88 Z1217 88) 120),(R Z4771 u84 84),(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨Z1977,(R Z5474 u106 106),Z1977,Z1977⟩,⟨(R u120 (R (R Z2906 u104 104) u116 116) 120),Z6783,(R u120 (R (R Z2906 u104 104) u116 116) 120),(R u120 (R (R Z2906 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4066 u76 76),(R Z7719 u94 94),(R u79 Z341 79)⟩,⟨Z1399,(R Z4916 u76 76),Z1399,Z1399⟩,⟨(R Z2214 u47 47),Z5661,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3109,(R Z6976 u70 70),Z3109,Z3109⟩⟩,⟨⟨Z581,(R Z4252 u84 84),Z581,Z581⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5046 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u48 Z2349 48),Z5882,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3261 127),Z7114,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z758,Z4518,Z758,Z758⟩,⟨(R u40 Z1830 40),(R Z5224 u84 84),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2547 49),(R Z6449 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3575,(R (R Z7230 u18 18) u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R Z7634 u94 94),(R u65 Z126 65)⟩,⟨Z1285,Z4817,Z1285,Z1285⟩,⟨(R u40 Z2037 40),Z5530,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2978,Z6839,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z414 1),(R Z4104 u76 76),Z7746,(R u1 Z414 1)⟩,⟨Z1421,(R Z4966 u76 76),Z1421,Z1421⟩,⟨Z2246,(R Z5718 u106 106),Z2246,Z2246⟩,⟨(R u127 Z3152 127),(R Z6995 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4362,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5106,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2365,(R Z6056 u70 70),Z2365,Z2365⟩,⟨Z3319,Z7144,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4590,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5248 u84 84),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2656,Z6600,Z2656,Z2656⟩,⟨Z3632,(R (R Z7248 u18 18) u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3980,(R Z7657 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨Z1324,Z4851,Z1324,Z1324⟩,⟨(R Z2131 u106 106),(R Z5552 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3014 u106 106),Z6880,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z472,Z4154,Z7770,Z472⟩,⟨Z1492,(R Z4993 u76 76),Z1492,Z1492⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z5761 u106 106),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3201,(R Z7032 u70 70),Z3201,Z3201⟩⟩,⟨⟨Z694,Z4420,Z694,Z694⟩,⟨Z1761,Z5140,Z1761,Z1761⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6140,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3412,(R (R Z7176 u18 18) u82 82),Z3412,Z3412⟩⟩,⟨⟨Z969,(R Z4656 u106 106),Z969,Z969⟩,⟨Z1923,(R (R Z5270 u84 84) u106 106),Z1923,Z1923⟩,⟨(R u113 Z2738 113),(R Z6719 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3689,(R (R (R Z7269 u18 18) u82 82) u116 116),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3701,(R (R (R Z7280 u18 18) u82 82) u116 116),(R u1 Z5 1)⟩,⟨(R (R Z991 u18 18) u24 24),Z4704,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u40 Z1928 40),(R Z5277 u84 84),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2750,(R (R Z6731 u18 18) u82 82),Z2750,Z2750⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3994,Z7666,(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1339 u82 82) u94 94),Z4860,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2138,(R Z5559 u106 106),Z2138,Z2138⟩,⟨(R u63 Z3024 63),(R Z6891 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z483,(R Z4164 u106 106),(R Z7794 u116 116),Z483⟩,⟨(R Z1497 u94 94),(R Z5004 u76 76),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2295,(R Z5769 u106 106),Z2295,Z2295⟩,⟨Z3214,(R (R Z7038 u18 18) u82 82),Z3214,Z3214⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4436,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1786,Z5148,Z1786,Z1786⟩,⟨(R u49 Z2509 49),(R (R Z6170 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3434,(R (R Z7183 u18 18) u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R Z7332 u94 94),(R u65 Z28 65)⟩,⟨(R Z1153 u24 24),Z4755,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1944,(R Z5306 u84 84),Z1944,Z1944⟩,⟨(R u127 (R u120 Z2834 120) 127),(R (R Z6760 u18 18) u82 82),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨Z269,Z4032,(R Z7693 u94 94),Z269⟩,⟨Z1387,(R Z4883 u106 106),Z1387,Z1387⟩,⟨Z2154,Z5608,Z2154,Z2154⟩,⟨Z3082,(R (R (R Z6913 u18 18) u70 70) u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z531 15),(R Z4216 u84 84),(R Z7850 u116 116),(R u15 Z531 15)⟩,⟨(R u22 Z1515 22),(R Z5027 u76 76),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2331,Z5816,Z2331,Z2331⟩,⟨(R u127 Z3250 127),Z7062,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4486 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1818,(R Z5176 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2535 113),(R (R Z6220 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3510,(R (R Z7215 u18 18) u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3813,(R Z7431 u116 116),(R (R Z87 u70 70) u82 82)⟩,⟨Z1236,(R Z4776 u84 84),Z1236,Z1236⟩,⟨(R Z2003 u47 47),(R Z5493 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u113 Z2943 113),Z6821,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z353,(R Z4076 u76 76),(R Z7728 u94 94),Z353⟩,⟨Z1404,(R (R Z4926 u76 76) u84 84),Z1404,Z1404⟩,⟨Z2224,(R Z5673 u106 106),Z2224,Z2224⟩,⟨(R Z3119 u116 116),(R Z6981 u70 70),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z589,Z4324,Z589,Z589⟩,⟨(R Z1628 u24 24),(R Z5062 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2354,(R (R Z5961 u18 18) u82 82),Z2354,Z2354⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7123 u94 94),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4534,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z1836 40),(R Z5229 u84 84),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6520 u94 94),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3591,(R (R Z7236 u18 18) u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z139,Z3875,(R (R Z7640 u94 94) u116 116),Z139⟩,⟨Z1291,Z4825,Z1291,Z1291⟩,⟨(R (R u40 Z2053 40) u56 56),(R Z5535 u106 106),(R (R u40 Z2053 40) u56 56),(R (R u40 Z2053 40) u56 56)⟩,⟨Z2989,Z6847,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z437 65),(R Z4124 u84 84),Z7758,(R u65 Z437 65)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z4972 u76 76) u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2252,Z5731,Z2252,Z2252⟩,⟨(R u127 Z3164 127),(R Z7000 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4374,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1733,Z5113,Z1733,Z1733⟩,⟨Z2383,(R Z6072 u70 70),Z2383,Z2383⟩,⟨Z3353,Z7158,Z3353,Z3353⟩⟩,⟨⟨Z917,Z4604,Z917,Z917⟩,⟨Z1893,(R Z5257 u84 84),Z1893,Z1893⟩,⟨Z2671,Z6625,Z2671,Z2671⟩,⟨Z3641,(R (R (R Z7254 u18 18) u82 82) u116 116),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3708,(R (R (R Z7284 u18 18) u82 82) u116 116),(R u1 Z9 1)⟩,⟨Z1065,(R (R Z4734 u76 76) u84 84),Z1065,Z1065⟩,⟨Z1932,(R Z5284 u84 84),Z1932,Z1932⟩,⟨(R u120 Z2781 120),Z6744,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u1 Z206 1),Z4002,Z7678,(R u1 Z206 1)⟩,⟨Z1363,Z4867,Z1363,Z1363⟩,⟨Z2142,(R Z5567 u106 106),Z2142,Z2142⟩,⟨(R u127 Z3049 127),(R Z6899 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z502,Z4184,Z7810,Z502⟩,⟨Z1503,(R Z5011 u76 76),Z1503,Z1503⟩,⟨Z2303,Z5777,Z2303,Z2303⟩,⟨(R Z3225 u94 94),(R (R Z7043 u18 18) u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4448,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1797,Z5157,Z1797,Z1797⟩,⟨(R u49 Z2520 49),(R (R Z6186 u18 18) u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3449,(R (R Z7187 u18 18) u82 82),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,Z7354,(R u65 Z32 65)⟩,⟨(R u88 Z1159 88),Z4759,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1967,(R Z5424 u106 106),Z1967,Z1967⟩,⟨(R u127 Z2846 127),Z6764,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4048,(R Z7701 u94 94),(R u15 Z315 15)⟩,⟨Z1392,Z4892,Z1392,Z1392⟩,⟨Z2162,(R Z5625 u106 106),Z2162,Z2162⟩,⟨Z3088,(R Z6920 u70 70),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4226 u84 84) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1519,(R Z5034 u76 76),Z1519,Z1519⟩,⟨Z2341,(R Z5838 u106 106),Z2341,Z2341⟩,⟨(R u127 Z3254 127),(R Z7096 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4494,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1823 40),(R Z5208 u84 84),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2539 113),(R (R Z6228 u18 18) u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3540,(R (R Z7223 u18 18) u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3847,Z7485,(R u1 Z101 1)⟩,⟨Z1262,(R Z4782 u84 84),Z1262,Z1262⟩,⟨(R Z2025 u104 104),(R Z5514 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6829 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4088 u76 76),Z7736,(R u40 Z366 40)⟩,⟨Z1408,(R (R (R Z4930 u76 76) u84 84) u106 106),Z1408,Z1408⟩,⟨Z2236,Z5708,Z2236,Z2236⟩,⟨Z3124,(R (R Z6986 u70 70) u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z621 15),Z4336,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1649 88),(R (R Z5066 u84 84) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2358,Z6016,Z2358,Z2358⟩,⟨(R u127 (R u120 Z3292 120) 127),Z7128,(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4558,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1848,(R Z5236 u84 84),Z1848,Z1848⟩,⟨(R u49 Z2610 49),Z6564,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3613,(R (R (R Z7240 u18 18) u82 82) u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z159,Z3880,Z7646,Z159⟩,⟨Z1298,(R Z4831 u106 106),Z1298,Z1298⟩,⟨Z2104,Z5543,Z2104,Z2104⟩,⟨Z2998,Z6855,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z447 65),Z4138,Z7762,(R u65 Z447 65)⟩,⟨Z1452,(R Z4981 u76 76),Z1452,Z1452⟩,⟨Z2258,(R Z5737 u106 106),Z2258,Z2258⟩,⟨Z3177,(R Z7012 u70 70),Z3177,Z3177⟩⟩,⟨⟨Z682,Z4398,Z682,Z682⟩,⟨Z1737,Z5127,Z1737,Z1737⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6096 u70 70),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3375,Z7163,Z3375,Z3375⟩⟩,⟨⟨Z961,Z4626,Z961,Z961⟩,⟨Z1901,(R (R Z5261 u84 84) u106 106),Z1901,Z1901⟩,⟨(R u49 Z2712 49),Z6672,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3647,(R (R Z7260 u18 18) u82 82),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R (R Z7288 u18 18) u82 82),(R u65 Z20 65)⟩,⟨(R Z1074 u86 86),(R Z4742 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z1936 40),(R Z5291 u84 84),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u120 Z2791 120),(R (R Z6751 u18 18) u82 82),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R u65 Z237 65),Z4014,(R Z7682 u116 116),(R u65 Z237 65)⟩,⟨Z1370,Z4871,Z1370,Z1370⟩,⟨Z2146,Z5579,Z2146,Z2146⟩,⟨(R u127 Z3057 127),(R (R (R Z6904 u18 18) u70 70) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4196 u84 84),(R Z7815 u116 116),(R (R Z509 u76 76) u106 106)⟩,⟨Z1507,(R Z5015 u76 76),Z1507,Z1507⟩,⟨(R Z2316 u47 47),Z5794,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R Z3229 u94 94),(R (R Z7048 u18 18) u82 82),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z731 15),Z4468,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1801,Z5163,Z1801,Z1801⟩,⟨(R u113 Z2527 113),(R (R (R Z6192 u18 18) u82 82) u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3458,(R (R Z7193 u18 18) u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,Z7387,(R u1 Z37 1)⟩,⟨Z1171,Z4767,Z1171,Z1171⟩,⟨(R (R Z1974 u70 70) u104 104),Z5464,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u127 Z2852 127),Z6770,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4056 u76 76) u84 84),(R Z7708 u94 94),(R u79 Z331 79)⟩,⟨Z1396,(R Z4910 u76 76),Z1396,Z1396⟩,⟨Z2204,Z5654,Z2204,Z2204⟩,⟨Z3100,(R (R Z6971 u70 70) u94 94),Z3100,Z3100⟩⟩,⟨⟨Z574,(R Z4236 u84 84),Z574,Z574⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5040 u76 76) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2345,(R Z5846 u106 106),Z2345,Z2345⟩,⟨(R u127 Z3258 127),(R Z7107 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4510,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1827,(R Z5220 u84 84),Z1827,Z1827⟩,⟨(R u49 Z2543 49),Z6302,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3560,(R (R (R Z7227 u18 18) u82 82) u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,Z7622,(R u65 Z116 65)⟩,⟨Z1274,(R Z4806 u106 106),Z1274,Z1274⟩,⟨(R u48 (R u40 Z2032 40) 48),Z5523,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨Z2961,(R (R Z6836 u94 94) u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4096 u76 76) u106 106),Z7742,(R u88 Z396 88)⟩,⟨Z1412,(R (R Z4936 u76 76) u84 84),Z1412,Z1412⟩,⟨Z2241,Z5715,Z2241,Z2241⟩,⟨(R u63 Z3138 63),(R (R Z6990 u70 70) u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4348,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5095 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2362 48),(R (R (R Z6036 u18 18) u70 70) u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 (R u120 Z3299 120) 127),(R Z7134 u116 116),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4568,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1866 u104 104),(R Z5245 u84 84),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2635 113),Z6584,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3618,(R (R (R (R Z7245 u18 18) u82 82) u94 94) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z165,Z3886,Z7650,Z165⟩,⟨Z1307,Z4848,Z1307,Z1307⟩,⟨Z2122,Z5549,Z2122,Z2122⟩,⟨Z3009,Z6873,Z3009,Z3009⟩⟩,⟨⟨Z455,Z4146,(R Z7766 u116 116),Z455⟩,⟨Z1471,(R Z4989 u76 76),Z1471,Z1471⟩,⟨Z2266,Z5756,Z2266,Z2266⟩,⟨Z3198,(R Z7023 u70 70),Z3198,Z3198⟩⟩,⟨⟨Z690,Z4414,Z690,Z690⟩,⟨Z1757,Z5137,Z1757,Z1757⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6128 u94 94),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3394,(R Z7171 u116 116),Z3394,Z3394⟩⟩,⟨⟨(R Z965 u84 84),Z4644,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1919,(R Z5267 u84 84),Z1919,Z1919⟩,⟨(R u113 Z2731 113),Z6696,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3663,(R (R Z7266 u18 18) u82 82),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R (R Z7292 u18 18) u82 82),(R u65 Z24 65)⟩,⟨(R u22 Z1086 22),(R Z4749 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u40 Z1940 40),(R (R Z5297 u84 84) u106 106),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2806,(R (R Z6755 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u22 Z250 22),(R Z4022 u106 106),(R Z7688 u94 94),(R u22 Z250 22)⟩,⟨Z1377,Z4877,Z1377,Z1377⟩,⟨Z2150,Z5598,Z2150,Z2150⟩,⟨Z3068,(R (R (R Z6908 u18 18) u70 70) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z518 15),(R Z4204 u84 84),Z7839,(R u15 Z518 15)⟩,⟨(R u22 Z1511 22),(R Z5021 u76 76),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2327,(R Z5800 u106 106),Z2327,Z2327⟩,⟨(R u63 Z3241 63),(R (R Z7052 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4478,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1813,Z5167,Z1813,Z1813⟩,⟨(R u113 Z2531 113),(R (R Z6204 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3465,(R (R Z7198 u18 18) u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3795,(R Z7423 u94 94),(R u1 Z44 1)⟩,⟨(R u120 (R u88 Z1218 88) 120),(R Z4772 u84 84),(R u120 (R u88 Z1218 88) 120),(R u120 (R u88 Z1218 88) 120)⟩,⟨(R u40 Z1978 40),(R Z5481 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2920 49),Z6784,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4068 u76 76),(R Z7722 u94 94),(R u79 Z343 79)⟩,⟨Z1400,(R Z4920 u76 76),Z1400,Z1400⟩,⟨Z2217,Z5662,Z2217,Z2217⟩,⟨Z3110,(R Z6977 u70 70),Z3110,Z3110⟩⟩,⟨⟨Z585,Z4314,Z585,Z585⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5050 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u48 Z2350 48),(R (R Z5886 u18 18) u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3263 127),Z7117,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4520,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z1831 40),(R Z5225 u84 84),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2549 49),(R Z6450 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3577,(R (R Z7232 u18 18) u82 82),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R Z7635 u94 94),(R u65 Z127 65)⟩,⟨Z1286,Z4818,Z1286,Z1286⟩,⟨(R u48 (R u40 Z2039 40) 48),Z5531,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z2979,Z6842,Z2979,Z2979⟩⟩,⟨⟨(R u1 Z415 1),(R Z4116 u76 76),Z7747,(R u1 Z415 1)⟩,⟨Z1424,(R Z4968 u76 76),Z1424,Z1424⟩,⟨(R u48 Z2247 48),Z5723,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3153 127),(R Z6996 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4366,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5107,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2366,(R (R Z6060 u70 70) u94 94),Z2366,Z2366⟩,⟨Z3320,Z7146,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4592,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5249 u84 84),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2662,Z6608,Z2662,Z2662⟩,⟨Z3633,(R (R Z7249 u18 18) u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z3982 u84 84),Z7659,(R Z189 u76 76)⟩,⟨Z1330,(R Z4852 u106 106),Z1330,Z1330⟩,⟨(R Z2133 u106 106),Z5553,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3015 u106 106),(R Z6881 u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z475,Z4155,Z7775,Z475⟩,⟨Z1493,(R (R Z4995 u76 76) u106 106),Z1493,Z1493⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z5763,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3203,(R Z7033 u70 70),Z3203,Z3203⟩⟩,⟨⟨Z695,Z4422,Z695,Z695⟩,⟨(R Z1762 u106 106),(R Z5141 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6148,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3415,(R (R (R Z7177 u18 18) u82 82) u94 94),Z3415,Z3415⟩⟩,⟨⟨Z978,(R Z4668 u106 106),Z978,Z978⟩,⟨Z1924,(R Z5271 u84 84),Z1924,Z1924⟩,⟨(R u113 Z2739 113),(R (R Z6720 u70 70) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3690,(R (R Z7270 u18 18) u82 82),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3703,(R (R Z7281 u18 18) u82 82),(R u1 Z6 1)⟩,⟨Z1023,Z4708,Z1023,Z1023⟩,⟨Z1929,(R (R Z5278 u84 84) u106 106),Z1929,Z1929⟩,⟨Z2753,Z6736,Z2753,Z2753⟩⟩,⟨⟨Z194,Z3996,Z7673,Z194⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z4861 u106 106),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2139,Z5564,Z2139,Z2139⟩,⟨(R u63 Z3025 63),(R Z6895 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z484,Z4168,Z7803,Z484⟩,⟨Z1499,(R (R Z5005 u76 76) u106 106),Z1499,Z1499⟩,⟨Z2300,(R Z5772 u106 106),Z2300,Z2300⟩,⟨Z3217,(R (R Z7040 u18 18) u82 82),Z3217,Z3217⟩⟩,⟨⟨(R Z719 u70 70),Z4438,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1788,Z5149,Z1788,Z1788⟩,⟨(R u49 Z2511 49),(R (R Z6172 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3436,(R (R Z7184 u18 18) u82 82),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,Z7338,(R u65 Z29 65)⟩,⟨(R Z1154 u24 24),Z4756,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1955,(R Z5312 u84 84),Z1955,Z1955⟩,⟨(R u127 (R u120 Z2837 120) 127),(R (R (R Z6761 u18 18) u82 82) u116 116),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨Z300,Z4042,(R (R Z7694 u94 94) u116 116),Z300⟩,⟨Z1388,(R Z4884 u106 106),Z1388,Z1388⟩,⟨Z2155,Z5617,Z2155,Z2155⟩,⟨Z3085,(R (R (R (R Z6914 u18 18) u70 70) u82 82) u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z550 79),(R Z4220 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1516,(R Z5028 u76 76),Z1516,Z1516⟩,⟨Z2338,(R Z5817 u106 106),Z2338,Z2338⟩,⟨(R u127 Z3251 127),Z7067,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4488 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z1819 40),(R Z5177 u106 106),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2536 113),(R (R (R Z6222 u18 18) u82 82) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3536,(R (R (R Z7216 u18 18) u82 82) u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R Z7440 u94 94),(R u1 Z91 1)⟩,⟨Z1257,(R (R Z4777 u84 84) u106 106),Z1257,Z1257⟩,⟨Z2015,Z5510,Z2015,Z2015⟩,⟨(R u113 Z2946 113),Z6824,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4080 u76 76),(R Z7729 u94 94),(R u40 Z357 40)⟩,⟨Z1405,(R (R Z4927 u76 76) u84 84),Z1405,Z1405⟩,⟨Z2225,Z5679,Z2225,Z2225⟩,⟨(R Z3121 u116 116),(R (R Z6982 u70 70) u94 94),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z590,Z4326,Z590,Z590⟩,⟨Z1629,(R Z5063 u84 84),Z1629,Z1629⟩,⟨Z2355,(R (R Z5964 u18 18) u82 82),Z2355,Z2355⟩,⟨(R u63 Z3271 63),(R Z7124 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4536,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z1837 40),(R Z5230 u84 84),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2594,Z6540,Z2594,Z2594⟩,⟨Z3593,(R (R Z7237 u18 18) u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z141,Z3876,(R Z7642 u94 94),Z141⟩,⟨Z1292,Z4827,Z1292,Z1292⟩,⟨Z2083,Z5536,Z2083,Z2083⟩,⟨Z2990,Z6851,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z440 65),Z4130,Z7759,(R u65 Z440 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z4973 u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u48 Z2253 48),(R Z5732 u106 106),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3165 127),(R Z7008 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z669,Z4384,Z669,Z669⟩,⟨Z1734,Z5114,Z1734,Z1734⟩,⟨Z2384,(R Z6084 u70 70),Z2384,Z2384⟩,⟨Z3357,Z7159,Z3357,Z3357⟩⟩,⟨⟨Z922,Z4616,Z922,Z922⟩,⟨Z1894,(R Z5258 u84 84),Z1894,Z1894⟩,⟨(R Z2672 u56 56),Z6628,(R Z2672 u56 56),(R Z2672 u56 56)⟩,⟨Z3642,(R (R Z7255 u18 18) u82 82),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R (R Z7285 u18 18) u82 82),(R u1 Z12 1)⟩,⟨(R Z1070 u86 86),(R Z4737 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1933,(R (R Z5285 u84 84) u106 106),Z1933,Z1933⟩,⟨(R u120 Z2782 120),Z6747,(R u120 Z2782 120),(R u120 Z2782 120)⟩⟩,⟨⟨(R u1 Z213 1),Z4006,(R Z7679 u116 116),(R u1 Z213 1)⟩,⟨Z1364,Z4868,Z1364,Z1364⟩,⟨Z2143,(R Z5570 u106 106),Z2143,Z2143⟩,⟨(R u127 Z3050 127),(R Z6900 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4186,Z7811,(R Z506 u76 76)⟩,⟨Z1504,(R Z5012 u76 76),Z1504,Z1504⟩,⟨Z2304,(R Z5789 u106 106),Z2304,Z2304⟩,⟨(R Z3226 u94 94),(R (R Z7044 u18 18) u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4450,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1798,(R Z5158 u106 106),Z1798,Z1798⟩,⟨(R u49 Z2524 49),(R (R Z6188 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,(R (R Z7190 u18 18) u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,Z7356,(R u65 Z34 65)⟩,⟨(R u88 Z1161 88),(R Z4761 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z1971 u104 104),Z5429,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2847 127),Z6767,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4050 u76 76),(R (R Z7702 u94 94) u116 116),(R u15 Z318 15)⟩,⟨Z1393,Z4897,Z1393,Z1393⟩,⟨Z2189,Z5631,Z2189,Z2189⟩,⟨Z3091,(R (R Z6935 u70 70) u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4228 u84 84) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1520 22),(R Z5035 u76 76),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2342,(R Z5841 u106 106),Z2342,Z2342⟩,⟨(R u127 Z3255 127),Z7097,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4496,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1824 40),(R Z5212 u84 84),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2540 113),(R (R Z6232 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3542,(R (R (R Z7224 u18 18) u82 82) u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3848,(R Z7567 u94 94),(R u1 Z103 1)⟩,⟨Z1264,(R Z4783 u84 84),Z1264,Z1264⟩,⟨(R Z2027 u104 104),Z5515,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2955 113),(R Z6830 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u40 Z368 40),(R Z4090 u76 76),Z7737,(R u40 Z368 40)⟩,⟨Z1409,(R (R Z4931 u76 76) u84 84),Z1409,Z1409⟩,⟨Z2237,Z5709,Z2237,Z2237⟩,⟨(R u63 Z3127 63),(R (R Z6987 u70 70) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4338,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u88 Z1650 88),(R Z5071 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u48 Z2359 48),Z6028,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3294 127),Z7131,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4560,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1853,(R Z5237 u84 84),Z1853,Z1853⟩,⟨(R u113 Z2632 113),Z6568,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3614,(R (R (R Z7242 u18 18) u82 82) u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z160,Z3881,Z7647,Z160⟩,⟨Z1300,Z4837,Z1300,Z1300⟩,⟨Z2107,(R Z5544 u106 106),Z2107,Z2107⟩,⟨Z3002,Z6857,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z449 65),Z4140,(R Z7763 u116 116),(R u65 Z449 65)⟩,⟨Z1454,(R Z4982 u76 76),Z1454,Z1454⟩,⟨(R u48 Z2259 48),Z5752,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3194,(R (R Z7013 u70 70) u116 116),Z3194,Z3194⟩⟩,⟨⟨Z686,Z4400,Z686,Z686⟩,⟨Z1750,Z5128,Z1750,Z1750⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z6104 u18 18) u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3380,Z7166,Z3380,Z3380⟩⟩,⟨⟨Z962,Z4628,Z962,Z962⟩,⟨Z1905,(R Z5262 u84 84),Z1905,Z1905⟩,⟨(R u49 Z2717 49),Z6676,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3649,(R (R Z7261 u18 18) u82 82),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R (R Z7289 u18 18) u82 82),(R u65 Z21 65)⟩,⟨Z1075,(R Z4743 u76 76),Z1075,Z1075⟩,⟨(R u40 Z1937 40),(R (R Z5292 u84 84) u106 106),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u120 Z2793 120),(R (R Z6752 u18 18) u82 82),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R u65 Z238 65),Z4016,Z7683,(R u65 Z238 65)⟩,⟨Z1371,Z4874,Z1371,Z1371⟩,⟨Z2147,Z5580,Z2147,Z2147⟩,⟨(R u127 Z3061 127),(R (R (R Z6905 u18 18) u70 70) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4198 u84 84),Z7833,(R Z510 u106 106)⟩,⟨(R u22 Z1508 22),(R Z5016 u76 76),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R Z2318 u47 47),Z5795,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3234 63),(R (R Z7049 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4470,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,Z5164,Z1808,Z1808⟩,⟨(R u113 Z2528 113),(R (R Z6194 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3460,(R (R Z7194 u18 18) u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3771,Z7413,(R u1 Z39 1)⟩,⟨Z1181,(R Z4769 u84 84),Z1181,Z1181⟩,⟨(R Z1975 u70 70),(R Z5466 u106 106),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u120 (R u88 Z2889 88) 120),(R Z6776 u116 116),(R u120 (R u88 Z2889 88) 120),(R u120 (R u88 Z2889 88) 120)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4062 u76 76),(R (R Z7709 u94 94) u116 116),(R u79 Z335 79)⟩,⟨Z1397,(R Z4912 u76 76),Z1397,Z1397⟩,⟨(R Z2210 u47 47),Z5655,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3101,(R Z6972 u70 70),Z3101,Z3101⟩⟩,⟨⟨Z579,(R Z4246 u84 84),Z579,Z579⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5041 u76 76) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2347,(R Z5852 u106 106),Z2347,Z2347⟩,⟨(R u127 Z3259 127),Z7108,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4512,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1828,(R Z5222 u84 84),Z1828,Z1828⟩,⟨(R u49 Z2544 49),Z6332,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3561,(R (R Z7228 u18 18) u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,Z7629,(R u65 Z117 65)⟩,⟨Z1282,Z4815,Z1282,Z1282⟩,⟨(R u40 Z2034 40),Z5524,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2965,(R Z6837 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4098 u76 76),Z7743,(R (R Z401 u70 70) u104 104)⟩,⟨Z1413,(R Z4957 u76 76),Z1413,Z1413⟩,⟨Z2242,Z5716,Z2242,Z2242⟩,⟨(R u63 Z3140 63),(R (R Z6991 u70 70) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4350,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5103,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2363 48),(R Z6042 u70 70),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3317,Z7136,Z3317,Z3317⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4572,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5246 u84 84),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u113 Z2636 113),Z6588,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3619,(R (R (R Z7246 u18 18) u82 82) u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z174,(R Z3976 u76 76),Z7651,Z174⟩,⟨Z1317,Z4849,Z1317,Z1317⟩,⟨Z2125,Z5550,Z2125,Z2125⟩,⟨(R Z3012 u106 106),(R Z6875 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z459,Z4152,(R Z7767 u116 116),Z459⟩,⟨Z1490,(R Z4991 u76 76),Z1490,Z1490⟩,⟨Z2276,Z5759,Z2276,Z2276⟩,⟨Z3199,(R Z7026 u70 70),Z3199,Z3199⟩⟩,⟨⟨Z691,Z4416,Z691,Z691⟩,⟨(R Z1759 u106 106),Z5138,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6132,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3395,(R (R Z7173 u18 18) u82 82),Z3395,Z3395⟩⟩,⟨⟨(R Z966 u84 84),Z4648,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1920,(R Z5268 u84 84),Z1920,Z1920⟩,⟨(R u113 Z2732 113),(R Z6713 u70 70),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3665,(R (R Z7267 u18 18) u82 82),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,Z7295,(R u65 Z25 65)⟩,⟨(R u22 Z1096 22),(R Z4750 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1941,(R Z5301 u84 84),Z1941,Z1941⟩,⟨(R u63 Z2820 63),(R (R Z6756 u18 18) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4024 u106 106),(R Z7689 u94 94),(R u22 Z261 22)⟩,⟨Z1381,Z4878,Z1381,Z1381⟩,⟨Z2151,Z5599,Z2151,Z2151⟩,⟨Z3071,(R (R (R Z6909 u18 18) u70 70) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z519 15),(R Z4206 u84 84),(R Z7841 u116 116),(R u15 Z519 15)⟩,⟨Z1512,(R (R Z5022 u76 76) u106 106),Z1512,Z1512⟩,⟨Z2328,(R Z5801 u106 106),Z2328,Z2328⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7056,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4480,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1814,Z5171,Z1814,Z1814⟩,⟨(R u113 Z2532 113),(R (R Z6212 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3467,(R (R (R Z7199 u18 18) u82 82) u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3797,Z7424,(R u65 Z63 65)⟩,⟨(R u120 (R u88 Z1228 88) 120),(R Z4773 u84 84),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨(R u40 Z1980 40),(R Z5488 u106 106),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u49 Z2921 49),(R Z6818 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4070 u76 76),(R Z7723 u94 94),(R u79 Z344 79)⟩,⟨Z1401,(R (R Z4923 u76 76) u84 84),Z1401,Z1401⟩,⟨Z2218,Z5663,Z2218,Z2218⟩,⟨Z3113,(R Z6978 u70 70),Z3113,Z3113⟩⟩,⟨⟨Z586,Z4318,Z586,Z586⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5056 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u48 Z2351 48),Z5922,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3265 63),(R Z7118 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4522,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1832,(R Z5226 u84 84),Z1832,Z1832⟩,⟨(R u113 Z2572 113),Z6454,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3578,(R (R Z7233 u18 18) u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R Z7637 u94 94),(R u65 Z128 65)⟩,⟨Z1287,(R Z4819 u106 106),Z1287,Z1287⟩,⟨(R u48 (R u40 Z2041 40) 48),Z5532,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨Z2981,Z6843,Z2981,Z2981⟩⟩,⟨⟨(R u1 Z424 1),(R Z4118 u76 76),Z7754,(R u1 Z424 1)⟩,⟨Z1427,(R Z4969 u76 76),Z1427,Z1427⟩,⟨(R u48 Z2248 48),Z5724,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3154 127),(R Z6997 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4368,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5108 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2367,(R Z6064 u70 70),Z2367,Z2367⟩,⟨Z3324,Z7147,Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4594 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,(R (R Z5251 u84 84) u106 106),Z1871,Z1871⟩,⟨Z2667,Z6612,Z2667,Z2667⟩,⟨Z3635,(R (R Z7251 u18 18) u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z3984 u84 84),Z7662,(R Z190 u84 84)⟩,⟨(R (R Z1335 u82 82) u94 94),Z4857,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2134 u106 106),Z5554,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3016 u106 106),(R (R (R Z6884 u18 18) u70 70) u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z478,Z4156,Z7786,Z478⟩,⟨(R Z1494 u94 94),(R Z5001 u76 76),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5766,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3208,(R (R Z7034 u70 70) u116 116),Z3208,Z3208⟩⟩,⟨⟨Z697,Z4424,Z697,Z697⟩,⟨(R Z1763 u106 106),Z5143,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u48 (R u40 Z2468 40) 48),Z6152,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨Z3418,(R (R Z7178 u18 18) u82 82),Z3418,Z3418⟩⟩,⟨⟨Z979,(R Z4672 u106 106),Z979,Z979⟩,⟨(R u40 Z1925 40),(R Z5272 u84 84),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2743 113),(R Z6726 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3691,(R (R Z7271 u18 18) u82 82),Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36595 ok36595)
