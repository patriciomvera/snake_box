import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s33182 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 801722100888141844) (lf 57349)) (node (lf 100617059360903) (lf 7896071233846752313360) (lf 8707746011679214305340) (lf 100617059360903)) (node (lf 12027664488512300269574) (lf 1080963973643681844) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943819) (lf 107764957872176) (lf 16040943819) (lf 16040943819))) (node (node (lf 11342520455) (lf 3539327) (lf 1062930883168501780) (lf 11342520455)) (node (lf 11068532865974057386020) (lf 117653515960344) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 102158438020455122562727954) (lf 1080977168588996686) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867061) (lf 990900782491205702) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1204243) (lf 107213659013160) (lf 990902974870536228) (lf 1204243)) (node (lf 93091568025198314593222676) (lf 105557411659804) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8120885273) (lf 1062954524547579912) (lf 8120885273) (lf 8120885273)) (node (lf 1056891) (lf 8117333079141820743688) (lf 1056891) (lf 1056891))) (node (node (lf 18143888187405) (lf 123158389555296) (lf 107759119401008) (lf 18143888187405)) (node (lf 9224227823600260169882) (lf 7896071247040891846696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 105015708942372) (lf 843877) (lf 843877)) (node (lf 3440925) (lf 7453250294686092181516) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3539291) (lf 7231889370199221420052) (lf 1335435)) (node (lf 57727112241161) (lf 8265123208911926280208) (lf 9002902928456405270596) (lf 57727112241161)) (node (lf 58829979639883) (lf 1080980466318344244) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957302051044) (lf 1004410480989077554) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13624369291) (lf 1008913528579162128) (lf 93465468026916) (lf 13624369291)) (node (lf 4362477615) (lf 963875879145439256) (lf 4362477615) (lf 4362477615)) (node (lf 5704933397) (lf 9150566962934502342742) (lf 5704933397) (lf 5704933397)) (node (lf 8121147447) (lf 990907379560972370) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944596496389) (lf 136347495333923) (lf 1062940778772693030) (lf 15944596496389)) (node (lf 9076653868811560468630) (lf 113258019799068) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139083) (lf 1004410478438940684) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023615) (lf 9002812823478508863496) (lf 2023615) (lf 2023615))) (node (node (lf 1319067) (lf 1080943082922508304) (lf 1098999263142838320) (lf 1319067)) (node (lf 68723570810909) (lf 954855488301465640) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892515) (lf 134155384815652) (lf 1892515) (lf 1892515)) (node (lf 3227943) (lf 1098955282677366796) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3260777) (lf 6789203541226405904404) (lf 10000343173)) (node (lf 12349415560) (lf 116553869918232) (lf 990902975675990090) (lf 12349415560)) (node (lf 6241689613) (lf 864791192335286326) (lf 6241689613) (lf 6241689613)) (node (lf 16040714415) (lf 945860937456959544) (lf 16040714415) (lf 16040714415))) (node (node (lf 9664831626) (lf 107214597963800) (lf 891810587452260388) (lf 9664831626)) (node (lf 32439284441139) (lf 981902372551442456) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 1117024657305698416) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 1099008064269221996) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14228299908) (lf 927848738507571264) (lf 6936804527508742930474) (lf 14228299908)) (node (lf 66524279119897) (lf 131949717749788) (lf 66524279119897) (lf 66524279119897)) (node (lf 6241869853) (lf 105013292859412) (lf 6241869853) (lf 6241869853)) (node (lf 17249018097) (lf 6272559594774731063308) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214830105) (lf 6420223621556246741008) (lf 891810589734125618) (lf 2214830105)) (node (lf 1564847) (lf 819750793317351470) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 945860936248999974) (lf 6778560549) (lf 6778560549)) (node (lf 3408183) (lf 9002839847275296391180) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208302727) (lf 3424633) (lf 7305793440084505690132) (lf 11208302727)) (node (lf 4093992997) (lf 1080956277062172696) (lf 4093992997) (lf 4093992997)) (node (lf 1695889) (lf 8855419045659984740416) (lf 1695889) (lf 1695889)) (node (lf 7718199347) (lf 1099000917242314812) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892968591) (lf 13087244312) (lf 990895278289027108) (lf 13892968591)) (node (lf 64325524299827) (lf 92362466721820) (lf 64325524299827) (lf 64325524299827)) (node (lf 1761367) (lf 860285394489851912) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 765686706262540296) (lf 8389615707) (lf 8389615707))) (node (node (lf 2214797321) (lf 1008922877850550356) (lf 909824986230177840) (lf 2214797321)) (node (lf 1531963) (lf 981877083783725096) (lf 1531963) (lf 1531963)) (node (lf 15034196186) (lf 945860935041040404) (lf 15034196186) (lf 15034196186)) (node (lf 3260681) (lf 909804095509135372) (lf 3260681) (lf 3260681))) (node (node (lf 352291) (lf 9150368766067990708240) (lf 9002857885863061717048) (lf 352291)) (node (lf 581699) (lf 8265096203806836424750) (lf 581699) (lf 581699)) (node (lf 1108016365720617126) (lf 1004410480452206634) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522881) (lf 9002902897670079692812) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155655) (lf 3539279) (lf 891794094777729044) (lf 155655)) (node (lf 8486285992611741450374) (lf 864770301614358544) (lf 8707755018878469062716) (lf 8486285992611741450374)) (node (lf 15503909063) (lf 954868679756480564) (lf 15503909063) (lf 15503909063)) (node (lf 15772246187) (lf 122609103093808) (lf 15772246187) (lf 15772246187))) (node (node (lf 11342585993) (lf 756694357259911184) (lf 91262686642212) (lf 11342585993)) (node (lf 26941189349415) (lf 8321925144) (lf 26941189349415) (lf 26941189349415)) (node (lf 133605361361107) (lf 9150548947436481200212) (lf 133605361361107) (lf 133605361361107)) (node (lf 112434676557187077582389332) (lf 1062958376529264710) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10134659219) (lf 954870335063883822) (lf 1062964968028782628) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 131948911951900) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120967193) (lf 860268902083624972) (lf 8120967193) (lf 8120967193)) (node (lf 115457138689183988937637950) (lf 846751500763267080) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280084) (lf 136352529088632) (lf 945864778902454320) (lf 85837127663781805736280084)) (node (lf 4094124085) (lf 9150449844055423057960) (lf 4094124085) (lf 4094124085)) (node (lf 843811) (lf 108864469516324) (lf 843811) (lf 843811)) (node (lf 3359007) (lf 8707628891700623392780) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3440993) (lf 9002776801278559600660) (lf 1089541)) (node (lf 31338833158153) (lf 8855446040869469945872) (lf 8117513256112264724548) (lf 31338833158153)) (node (lf 1053962173398212802) (lf 1080983764853276724) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 990896933328093234) (lf 1957999) (lf 1957999))) (node (node (lf 15944059559947) (lf 1116982327450206224) (lf 101158828245028) (lf 15944059559947)) (node (lf 35737416622097) (lf 105561438289944) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327135158341) (lf 1008923972597448790) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130775) (lf 1062964973599031378) (lf 16712130775) (lf 16712130775))) (node (node (lf 29139004465157) (lf 954870335600754742) (lf 7231970444888118886438) (lf 29139004465157)) (node (lf 66524279136309) (lf 1117009263874179100) (lf 66524279136309) (lf 66524279136309)) (node (lf 8191345281055680184474) (lf 1004413776973873164) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445859000902036996286) (lf 8117414143935113560072) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826977) (lf 783705503086903312) (lf 7453313365971596410930) (lf 1826977)) (node (lf 12886450362) (lf 9150548923247225389096) (lf 12886450362) (lf 12886450362)) (node (lf 1990851) (lf 860285396503117862) (lf 1990851) (lf 1990851)) (node (lf 3457325) (lf 7748434228663000907788) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3375473) (lf 7748434233061047418900) (lf 13221666949)) (node (lf 102816082649227) (lf 131948911755288) (lf 102816082649227) (lf 102816082649227)) (node (lf 1495254456089477132) (lf 9150666024534118629430) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 62129722695729) (lf 1062954527768805432) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3154255887) (lf 107215269134360) (lf 97863514603556) (lf 3154255887)) (node (lf 133603213631667) (lf 117656066375704) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470319301) (lf 860264503768612872) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445950943288) (lf 630578717843881992) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3691175955) (lf 1080969474624847936) (lf 7305757423382114566186) (lf 3691175955)) (node (lf 66524279021593) (lf 7084333443002902364200) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555767837) (lf 860280997248581652) (lf 53332555767837) (lf 53332555767837)) (node (lf 17248821441) (lf 7453151215494289850380) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214797329) (lf 7822176171160722800656) (lf 909824988243640370) (lf 2214797329)) (node (lf 96718788228421268288241696) (lf 1080959575597154350) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 134156258156740) (lf 105014501376038) (lf 134156258156740) (lf 134156258156740)) (node (lf 3309881) (lf 7748479264659274694668) (lf 3309881) (lf 3309881)))) (node (node (node (lf 11208417415) (lf 3375485) (lf 882786897804951572) (lf 11208417415)) (node (lf 7315365931) (lf 864786790262095896) (lf 7315365931) (lf 7315365931)) (node (lf 1974497) (lf 1008911877969543232) (lf 1974497) (lf 1974497)) (node (lf 16443662515) (lf 1004418178778546244) (lf 16443662515) (lf 16443662515))) (node (node (lf 26939175837705) (lf 107215269134364) (lf 891820483057057828) (lf 26939175837705)) (node (lf 33538930286629) (lf 963862685005709340) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116164759) (lf 882810539452432392) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846315707) (lf 846751500763168776) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269787) (lf 981902379597906006) (lf 1098976173398310960) (lf 1269787)) (node (lf 103916399648939) (lf 92367298658344) (lf 103916399648939) (lf 103916399648939)) (node (lf 794719) (lf 105013293416468) (lf 794719) (lf 794719)) (node (lf 3408145) (lf 1062926485121433612) (lf 3408145) (lf 3408145))) (node (node (lf 1466531) (lf 927820693310439440) (lf 8117450199120411656248) (lf 1466531)) (node (lf 1630403) (lf 8265105211006091182126) (lf 1630403) (lf 1630403)) (node (lf 13282160193960349040680) (lf 1004413778987139114) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260741) (lf 9002920912068589207564) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3293523) (lf 1062930883167944724) (lf 1138821)) (node (lf 26940786663461) (lf 8265096187314162008080) (lf 8707809062073997606972) (lf 26940786663461)) (node (lf 1630345) (lf 1116998268757737524) (lf 1630345) (lf 1630345)) (node (lf 7584194667) (lf 12818645040) (lf 7584194667) (lf 7584194667))) (node (node (lf 5033517067) (lf 878301992559493136) (lf 91266444738596) (lf 5033517067)) (node (lf 131403384971407) (lf 1080963973643681816) (lf 131403384971407) (lf 131403384971407)) (node (lf 8043744303020015894674) (lf 8855446078252865290324) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641320661) (lf 945866985240674378) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12013723795) (lf 1116999921649516590) (lf 129749620686884) (lf 12013723795)) (node (lf 135802102669491) (lf 1080963973643681820) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 860278797688422412) (lf 1794139) (lf 1794139)) (node (lf 2105567) (lf 74773770403848) (lf 2105567) (lf 2105567))) (node (node (lf 270363) (lf 79168327057424) (lf 990902974870536240) (lf 270363)) (node (lf 4362575925) (lf 8855364989270316662824) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 115461539381284) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 846753699786522636) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 882786895388868628) (lf 4630585349)) (node (lf 57728186064937) (lf 1080943083728535568) (lf 8707854102468317904964) (lf 57728186064937)) (node (lf 8634058124478159274122) (lf 123153624596532) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 1062972119552196658) (lf 16175194347) (lf 16175194347))) (node (node (lf 1946296333) (lf 13086457880) (lf 111055640854564) (lf 1946296333)) (node (lf 3288670225) (lf 1080977167783411736) (lf 3288670225) (lf 3288670225)) (node (lf 7852499029) (lf 9150593986731289870426) (lf 7852499029) (lf 7852499029)) (node (lf 16577781975) (lf 120959097700444) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980840614172431630340) (lf 1080971125167358006) (lf 846770192460939306) (lf 83418980840614172431630340)) (node (lf 31339772715033) (lf 1008926169741606940) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810525) (lf 105012756545548) (lf 1810525) (lf 1810525)) (node (lf 8658067553) (lf 882780300735184904) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826971) (lf 927820693310242832) (lf 8707709977384637136946) (lf 1826971)) (node (lf 1564735) (lf 9150566937645734903848) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 860290894061338662) (lf 7852597349) (lf 7852597349)) (node (lf 3244337) (lf 6936804511016068513804) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1543577607) (lf 3506545) (lf 6936804515414115024916) (lf 1543577607)) (node (lf 1053944579064422562) (lf 92362466721816) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12322920488879339913230) (lf 7896161332227578953792) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13577380161132323209264) (lf 1004410481660166204) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 5301985295) (lf 117653515821080) (lf 891813885987192868) (lf 5301985295)) (node (lf 1089973376418857106) (lf 119855089664024) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510330671253) (lf 105012487553032) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058410315284664) (lf 8707493781512778776584) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282159239) (lf 954876383787122766) (lf 9002893906963499352106) (lf 12282159239)) (node (lf 136901614297257) (lf 8855220874082240544808) (lf 136901614297257) (lf 136901614297257)) (node (lf 8389369941) (lf 860285395295158292) (lf 8389369941) (lf 8389369941)) (node (lf 3260675) (lf 747674506507878412) (lf 3260675) (lf 3260675))) (node (node (lf 6509830161) (lf 9150341744470226436112) (lf 9002956961756329164850) (lf 6509830161)) (node (lf 141300197728441) (lf 8043645202929371578414) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274535) (lf 1098983323579875366) (lf 7047274535) (lf 7047274535)) (node (lf 3506491) (lf 9002857861673805905932) (lf 3506491) (lf 3506491)))) (node (node (node (lf 22541666230281) (lf 3473789) (lf 9002902902068126203924) (lf 22541666230281)) (node (lf 7315267621) (lf 981880382318559256) (lf 7315267621) (lf 7315267621)) (node (lf 131956429406352) (lf 8265096221399022469198) (lf 131956429406352) (lf 131956429406352)) (node (lf 16846315699) (lf 1062957277017636932) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035244966473436856328) (lf 119859854393372) (lf 107759119400996) (lf 10035244966473436856328)) (node (lf 64325255864357) (lf 1116985074618007580) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553951382) (lf 909832137216704520) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1130536563082215610) (lf 1062924286098178056) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 6107144219) (lf 117660831416406) (lf 101162049536048) (lf 6107144219)) (node (lf 138001394393259) (lf 8264961092519480180776) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843423) (lf 1099000914557960212) (lf 1843423) (lf 1843423)) (node (lf 3178773) (lf 747674510937079820) (lf 3178773) (lf 3178773))) (node (node (lf 1368103) (lf 1008885487811067920) (lf 8117477220718175928376) (lf 1368103)) (node (lf 11953940565910645915652) (lf 8855446057362144362542) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 122606955855914) (lf 1925227) (lf 1925227)) (node (lf 3211591) (lf 8707854071681992327180) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 6936723450620822208532) (lf 1138823)) (node (lf 31339370061863) (lf 8265105194513416765456) (lf 1098981670956892220) (lf 31339370061863)) (node (lf 6107553867) (lf 1080977167783411764) (lf 6107553867) (lf 6107553867)) (node (lf 925805) (lf 134153237332016) (lf 925805) (lf 925805))) (node (node (lf 13624254603) (lf 927848735286345744) (lf 828755793682972708) (lf 13624254603)) (node (lf 1071961176664260750) (lf 963872580610506776) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 1080980467123880020) (lf 1744981) (lf 1744981)) (node (lf 1117027414004498644) (lf 1062960575552520266) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14161436819) (lf 117660831105076) (lf 8707628905994274553894) (lf 14161436819)) (node (lf 135801968418983) (lf 1116998268757737500) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357895706) (lf 122604942131212) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056415) (lf 7748434226463977652232) (lf 2056415) (lf 2056415))) (node (node (lf 221199) (lf 954842291477086224) (lf 115455700910128) (lf 221199)) (node (lf 8389140541) (lf 8043735271623384268840) (lf 8389140541) (lf 8389140541)) (node (lf 1876131) (lf 12818645028) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 945832893065068556) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 990873288056373268) (lf 2483200005)) (node (lf 101166412513416) (lf 3489890328) (lf 8707773038774536716358) (lf 101166412513416)) (node (lf 7315628107) (lf 7822284278442500816950) (lf 7315628107) (lf 7315628107)) (node (lf 16040943823) (lf 1004410481391730744) (lf 16040943823) (lf 16040943823))) (node (node (lf 237581) (lf 107214061027352) (lf 129749620228132) (lf 237581)) (node (lf 7583703057) (lf 1008922871206674456) (lf 7583703057) (lf 7583703057)) (node (lf 7852433429) (lf 1117012562677792858) (lf 7852433429) (lf 7852433429)) (node (lf 2039929) (lf 1099000919389798492) (lf 2039929) (lf 2039929))) (node (node (lf 116558232961156) (lf 954870335869190202) (lf 1062942977795948586) (lf 116558232961156)) (node (lf 35737953542169) (lf 1080987063388209180) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332555816989) (lf 1062926485121916940) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034753) (lf 990866691792273416) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564815) (lf 1008885487810871312) (lf 9002893911361545863218) (lf 1564815)) (node (lf 516143) (lf 1008898683830009896) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 891817740720455718) (lf 7315693637) (lf 7315693637)) (node (lf 3375413) (lf 7748461250260765179916) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764917767) (lf 3309941) (lf 7748479269057321205780) (lf 4764917767)) (node (lf 3288686629) (lf 954855485616750616) (lf 3288686629) (lf 3288686629)) (node (lf 16040714439) (lf 8265105220901695832128) (lf 16040714439) (lf 16040714439)) (node (lf 1990771) (lf 1004423675799896124) (lf 1990771) (lf 1990771))) (node (node (lf 13892722831) (lf 123158389325848) (lf 882808885621522468) (lf 13892722831)) (node (lf 31339638579221) (lf 1117024657037197336) (lf 31339638579221) (lf 31339638579221)) (node (lf 990909030104334484) (lf 860280996443275272) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140754200461496) (lf 8117233999950018412552) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 2214797333) (lf 1117005970372755534) (lf 1062942977796407338) (lf 2214797333)) (node (lf 136352328261814) (lf 864783491727261736) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709890978005) (lf 1004410478975811604) (lf 123709890978005) (lf 123709890978005)) (node (lf 3326211) (lf 828739301008506892) (lf 3326211) (lf 3326211))) (node (node (lf 15101075617) (lf 7084333429808762830864) (lf 1098976173398753330) (lf 15101075617)) (node (lf 1153027620231151776) (lf 864786794288775214) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040911015) (lf 860285396771553322) (lf 16040911015) (lf 16040911015)) (node (lf 3408193) (lf 8117450174931155845132) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740061028098951421958) (lf 3408255) (lf 8117513229723985657876) (lf 9740061028098951421958)) (node (lf 4093943821) (lf 95665833492504) (lf 4093943821) (lf 4093943821)) (node (lf 50033618214931) (lf 9150566958536455831630) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528306159701) (lf 909835989198389318) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731940489) (lf 13087244316) (lf 108858631045156) (lf 9731940489)) (node (lf 64325524299797) (lf 954858784151683100) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120885333) (lf 990896930509520904) (lf 8120885333) (lf 8120885333)) (node (lf 114852675792889672658288700) (lf 8707610875103090622472) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627467) (lf 119859854671962) (lf 1098981670956531760) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 8264979106917989695528) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843297) (lf 122606955348004) (lf 1843297) (lf 1843297)) (node (lf 3326229) (lf 6789167508031340363788) (lf 3326229) (lf 3326229))) (node (node (lf 100617059377319) (lf 7084369458605781860368) (lf 9003074058645175894072) (lf 100617059377319)) (node (lf 1026937276495052932) (lf 1080959576402952238) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040960235) (lf 105015306240048) (lf 16040960235) (lf 16040960235)) (node (lf 3162443) (lf 9003074034455920082956) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3408207) (lf 828743699055018004) (lf 155653)) (node (lf 127005875364007) (lf 8265006115321614434320) (lf 9002893916859104002108) (lf 127005875364007)) (node (lf 12027736546106338197510) (lf 1116992771199516724) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943787) (lf 122608700391472) (lf 16040943787) (lf 16040943787))) (node (node (lf 92918464454789) (lf 89619861536784) (lf 1098959680724336660) (lf 92918464454789)) (node (lf 11068532865973654683660) (lf 123151745187864) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 120410953392339) (lf 8043744303011894837332) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528305913909) (lf 1004423676470984774) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3422724115) (lf 878301994572759086) (lf 1062960569982205988) (lf 3422724115)) (node (lf 1499191) (lf 116553870114844) (lf 1499191) (lf 1499191)) (node (lf 8120967253) (lf 1062972116733624328) (lf 8120967253) (lf 8120967253)) (node (lf 1056879) (lf 8707628889501600137224) (lf 1056879) (lf 1056879))) (node (node (lf 33537050976269) (lf 1117024659922944112) (lf 1062957271447273520) (lf 33537050976269)) (node (lf 1548349) (lf 8043645199630836695080) (lf 1548349) (lf 1548349)) (node (lf 827459) (lf 105015977410596) (lf 827459) (lf 827459)) (node (lf 3473693) (lf 7748398199865981878284) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597579) (lf 3318163) (lf 7453250299084138692628) (lf 1597579)) (node (lf 31339370061861) (lf 8855419019271705673744) (lf 7748542345840383574084) (lf 31339370061861)) (node (lf 99740291233317385788735498) (lf 116556554731572) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16108069098) (lf 891817741525762098) (lf 16108069098) (lf 16108069098))) (node (node (lf 13624500363) (lf 1080953530431176720) (lf 1062942977795899428) (lf 13624500363)) (node (lf 3288719377) (lf 1008911876090232856) (lf 3288719377) (lf 3288719377)) (node (lf 51132995625029) (lf 981902374833176662) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 1004423677276291154) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004497941) (lf 136347495456820) (lf 1098969576328527910) (lf 29139004497941)) (node (lf 1515577) (lf 981901273039798300) (lf 1515577) (lf 1515577)) (node (lf 121510733373595) (lf 891817738975625228) (lf 121510733373595) (lf 121510733373595)) (node (lf 1958111) (lf 828737105206640648) (lf 1958111) (lf 1958111))) (node (node (lf 1319063) (lf 1116971880478343184) (lf 129749620686896) (lf 1319063)) (node (lf 8389107741) (lf 8043744278822639026216) (lf 8389107741) (lf 8389107741)) (node (lf 1990891) (lf 1004396186532397094) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 6789203536828359393292) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3309929) (lf 6936777493816350752788) (lf 13221568645)) (node (lf 1400875) (lf 117653515763736) (lf 8707854105766852788298) (lf 1400875)) (node (lf 7315431437) (lf 8855392018564662329398) (lf 7315431437) (lf 7315431437)) (node (lf 8855513644349823500462) (lf 1004418177973239864) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9463480452) (lf 102259078152216) (lf 909824986230177828) (lf 9463480452)) (node (lf 92487031301390908245950482) (lf 1008923970718318616) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510330785989) (lf 14965792804) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121131065) (lf 1099008066416705644) (lf 8121131065) (lf 8121131065))) (node (node (lf 1237015) (lf 954870336271843392) (lf 8707691958588081111082) (lf 1237015)) (node (lf 35737953443865) (lf 136347764326428) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718605853) (lf 122605478903828) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018081) (lf 666609713886167052) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214830097) (lf 756683905725431824) (lf 9002902918560800620594) (lf 2214830097)) (node (lf 1581121) (lf 864786790262145070) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 1004418176765280294) (lf 16443613413) (lf 16443613413)) (node (lf 3424567) (lf 7231970430594467725324) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 7453367392674450538516) (lf 13355786375)) (node (lf 2885984269) (lf 1116985074618007576) (lf 2885984269) (lf 2885984269)) (node (lf 16175079631) (lf 981890280205271104) (lf 16175079631) (lf 16175079631)) (node (lf 16577896691) (lf 891820491177246788) (lf 16577896691) (lf 16577896691))) (node (node (lf 7600842263877932630150) (lf 107213658325020) (lf 103361072824356) (lf 7600842263877932630150)) (node (lf 29140480991253) (lf 864783491727163420) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839151175) (lf 1004400582565707784) (lf 5839151175) (lf 5839151175)) (node (lf 8389615675) (lf 74770012209160) (lf 8389615675) (lf 8389615675))) (node (node (lf 3825475609) (lf 1080980471888609364) (lf 945853783786012720) (lf 3825475609)) (node (lf 94905178124558541550665770) (lf 1008898681950601256) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832845012) (lf 1004418175557320724) (lf 14832845012) (lf 14832845012)) (node (lf 3293449) (lf 945832893064970252) (lf 3293449) (lf 3293449))) (node (node (lf 417827) (lf 783705508321542160) (lf 7305793459875714990136) (lf 417827)) (node (lf 614467) (lf 8855392014166615818286) (lf 614467) (lf 614467)) (node (lf 62129454243881) (lf 891817740988891178) (lf 62129454243881) (lf 62129454243881)) (node (lf 3547567) (lf 7748542315054057996300) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3162451) (lf 945837291111481364) (lf 286739)) (node (lf 8486322021408760414342) (lf 9150512881256066826256) (lf 7748542341442337062972) (lf 8486322021408760414342)) (node (lf 8486466157489704943750) (lf 963875879145439284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023324234301610) (lf 115461539381296) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 756683911430455428) (lf 878294295977984016) (lf 828753594659684388) (lf 756683911430455428)) (node (lf 91277957943850287122169870) (lf 864791188308672536) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 120410819158163) (lf 963886876812034132) (lf 120410819158163) (lf 120410819158163)) (node (lf 112434528969722038816768052) (lf 1062972120894373958) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10403094675) (lf 963877534318641198) (lf 120953259130916) (lf 10403094675)) (node (lf 93696104730988573316399126) (lf 136347495333916) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549304248956272724) (lf 1004384090159480844) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2105595) (lf 882780298319101960) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280076) (lf 79166716444688) (lf 990900775847247920) (lf 85837127663781805736280076)) (node (lf 68723570860085) (lf 864783495753891880) (lf 68723570860085) (lf 68723570860085)) (node (lf 942147) (lf 122608834625572) (lf 942147) (lf 942147)) (node (lf 3408159) (lf 9002776796880513089548) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3473761) (lf 801722100888240148) (lf 872488965)) (node (lf 57728185999397) (lf 9150593946049359642640) (lf 8707809066472044118084) (lf 57728185999397)) (node (lf 981897982089117834) (lf 1117012562409111604) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211023) (lf 1004423675128807474) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140957195) (lf 1116971880478695440) (lf 103358119936036) (lf 1140957195)) (node (lf 62126769446959) (lf 954876376337989656) (lf 62126769446959) (lf 62126769446959)) (node (lf 46734814781461) (lf 9150666042126304673878) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 1062972121699680338) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801187861) (lf 963877534855512118) (lf 8707709970787567370278) (lf 46732801187861)) (node (lf 35737953558569) (lf 116556554731548) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675162) (lf 945860934504169484) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105473) (lf 846751503716155400) (lf 2105473) (lf 2105473))) (node (node (lf 1269911) (lf 79168327090192) (lf 7231970451485188653106) (lf 1269911)) (node (lf 12886450362) (lf 963862687556223016) (lf 12886450362) (lf 12886450362)) (node (lf 8929278100447367282850) (lf 1004400584578973734) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506477) (lf 8117369110137863028748) (lf 3506477) (lf 3506477)))) (node (node (node (lf 882786900221427845) (lf 3408241) (lf 801722104512135188) (lf 882786900221427845)) (node (lf 129205167055019) (lf 136347495137304) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 1080963974449463350) (lf 1695823) (lf 1695823)) (node (lf 70926084153393) (lf 1098983324787834936) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 5301739535) (lf 113262784528408) (lf 1062947375842476068) (lf 5301739535)) (node (lf 837769598262853778) (lf 1008926169741606936) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 117112149942421) (lf 1004379691844468744) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775554745) (lf 6936606350433440595976) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838921751) (lf 1080971125838446656) (lf 846770195413827626) (lf 5838921751)) (node (lf 94298575369917379513745432) (lf 7822203205952626606120) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 8389402717) (lf 1004396185324437524) (lf 8389402717) (lf 8389402717)) (node (lf 3162371) (lf 7748299120674179547148) (lf 3162371) (lf 3162371))) (node (node (lf 4362346521) (lf 7895963147455695224848) (lf 9002920932959310135346) (lf 4362346521)) (node (lf 96718788228421268288176160) (lf 1116988373152989230) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1892455) (lf 122606687420454) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 8117414146134136815628) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355901063) (lf 3391869) (lf 8707745989688981749780) (lf 13355901063)) (node (lf 7315218445) (lf 927837185984806936) (lf 7315218445) (lf 7315218445)) (node (lf 1843345) (lf 9150666030031676768320) (lf 1843345) (lf 1843345)) (node (lf 16577880275) (lf 1004423676336767044) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035172900632860393480) (lf 113262784528412) (lf 909834881834975268) (lf 10035172900632860393480)) (node (lf 33538930286613) (lf 981877083783626780) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116066455) (lf 1004410478170505224) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250203) (lf 882780298319003656) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946378259) (lf 1008923977362178134) (lf 846777889042399280) (lf 1946378259)) (node (lf 103916399648923) (lf 7084369471799921393704) (lf 103916399648923) (lf 103916399648923)) (node (lf 778331) (lf 122605479460884) (lf 778331) (lf 778331)) (node (lf 3457297) (lf 1098955282677268492) (lf 3457297) (lf 3457297))) (node (node (lf 3557105701) (lf 954842291477315600) (lf 8707746009480191049784) (lf 3557105701)) (node (lf 1663171) (lf 9150548926545760272430) (lf 1663171) (lf 1663171)) (node (lf 13282196222757368004648) (lf 945860936517435434) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293509) (lf 8707809035685718540300) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3342675) (lf 1098959680723779604) (lf 1204357)) (node (lf 31338833174565) (lf 8855391997673941401616) (lf 990895279094595644) (lf 31338833174565)) (node (lf 1613961) (lf 105561438289972) (lf 1613961) (lf 1613961)) (node (lf 8389501035) (lf 14966128688) (lf 8389501035) (lf 8389501035))) (node (node (lf 9597722763) (lf 878304191582781456) (lf 1062940778772611108) (lf 9597722763)) (node (lf 131403384938639) (lf 1116992771199516696) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 9150593983432754987092) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641205973) (lf 1004418179181199434) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14161207443) (lf 107214061666350) (lf 134148204068900) (lf 14161207443)) (node (lf 101717107859607) (lf 954868679756480540) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 1004393985764278284) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105535) (lf 1062924286098276360) (lf 2105535) (lf 2105535))) (node (node (lf 270359) (lf 819734300642705424) (lf 111057654333488) (lf 270359)) (node (lf 35738221977629) (lf 9150512894450206359592) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925349) (lf 122609640030244) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 882782497342357516) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 891794094777827348) (lf 1409392645)) (node (lf 57727649128457) (lf 1116971880747565072) (lf 9003002007648207601732) (lf 57727649128457)) (node (lf 6241738821) (lf 1117024657037197364) (lf 6241738821) (lf 6241738821)) (node (lf 16175194343) (lf 1098983324385181746) (lf 16175194343) (lf 16175194343))) (node (node (lf 139277) (lf 107213658325016) (lf 115454224236580) (lf 139277)) (node (lf 7583703081) (lf 1117005965339246616) (lf 7583703081) (lf 7583703081)) (node (lf 6241820693) (lf 1008926171620704346) (lf 6241820693) (lf 6241820693)) (node (lf 16577781943) (lf 122610311299164) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980840616371454885892) (lf 1116999922186387510) (lf 882798990016774186) (lf 83418980840616371454885892)) (node (lf 66524279136297) (lf 1080983764853276700) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555817045) (lf 122604942589964) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067521) (lf 8707745983091911983112) (lf 8658067521) (lf 8658067521))) (node (node (lf 1237135) (lf 954842291477118992) (lf 9002857882564526833714) (lf 1237135)) (node (lf 532543) (lf 981877086065737768) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 1004406082137194534) (lf 7047258181) (lf 7047258181)) (node (lf 3309873) (lf 7231952416195958210572) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2617319431) (lf 3539313) (lf 8707691946493453205524) (lf 2617319431)) (node (lf 1053937981793255562) (lf 819747494782369816) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13893198023) (lf 8265096213702441074752) (lf 13893198023) (lf 13893198023)) (node (lf 16175194349) (lf 891817742196850748) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956875) (lf 117658683621400) (lf 101162049536036) (lf 9731956875)) (node (lf 8929061901273685835922) (lf 1080987063388209176) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134705007206549) (lf 122604673597448) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153058410315284664) (lf 666607514057605128) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429642887) (lf 963883583041880142) (lf 8707755008982864412714) (lf 14429642887)) (node (lf 136902151184553) (lf 9150368779262130241576) (lf 136902151184553) (lf 136902151184553)) (node (lf 6241820701) (lf 1004400583371014164) (lf 6241820701) (lf 6241820701)) (node (lf 3285391) (lf 765688905285795852) (lf 3285391) (lf 3285391))) (node (node (lf 6510092321) (lf 756683910557270032) (lf 990889781536456754) (lf 6510092321)) (node (lf 869299194305118368) (lf 8265006131814288850990) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7449927751) (lf 1099000915765919782) (lf 7449927751) (lf 7449927751)) (node (lf 3522875) (lf 7305793435686459179020) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9739988966106397196292) (lf 3506557) (lf 7748542319452104507412) (lf 9739988966106397196292)) (node (lf 4094042125) (lf 1008901980485435416) (lf 4094042125) (lf 4094042125)) (node (lf 1728595) (lf 954876379022393422) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 1062972120760156228) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956877) (lf 123158389325852) (lf 1062957271447273508) (lf 9731956877)) (node (lf 64325255864341) (lf 92367298560028) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553853078) (lf 1004413776705437704) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727732084845) (lf 1098953083654012936) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107389979) (lf 1008926176385433690) (lf 1062950674377408560) (lf 6107389979)) (node (lf 138001394393243) (lf 8855256902879259574312) (lf 138001394393243) (lf 138001394393243)) (node (lf 1827035) (lf 105014500835364) (lf 1827035) (lf 1827035)) (node (lf 3195157) (lf 8707610877302113878028) (lf 3195157) (lf 3195157))) (node (node (lf 30239724216359) (lf 1080943082922737680) (lf 8707773031077955321912) (lf 30239724216359)) (node (lf 15369674949) (lf 9150593962542034059310) (lf 15369674949) (lf 15369674949)) (node (lf 7315742795) (lf 1062972119015325738) (lf 7315742795) (lf 7315742795)) (node (lf 3260743) (lf 9003001976861882023948) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 8707610881700160389140) (lf 1204359)) (node (lf 26940786663433) (lf 8855401004873196158992) (lf 9003074060844199149628) (lf 26940786663433)) (node (lf 7181295691) (lf 1117005965339246644) (lf 7181295691) (lf 7181295691)) (node (lf 1024109) (lf 134155384815664) (lf 1024109) (lf 1024109))) (node (node (lf 11476787339) (lf 954870333050617872) (lf 846770192460890148) (lf 11476787339)) (node (lf 1071961176664227982) (lf 1116994970222805016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820755) (lf 1117009264142909524) (lf 6241820755) (lf 6241820755)) (node (lf 134706416615636) (lf 1062972121162809418) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 7748434236364146507923) (lf 119859854393396) (lf 828753594659766310) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 105561438289948) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 860285394758287372) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056383) (lf 8117369107938839773192) (lf 2056383) (lf 2056383))) (node (node (lf 188431) (lf 963849490866044944) (lf 1062964968028782640) (lf 188431)) (node (lf 68723839311901) (lf 8265096200508301541416) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 129755190755364) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 990868890009862156) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 81370840170516) (lf 4630683653)) (node (lf 12349415590) (lf 100059182235672) (lf 9002920943954426413126) (lf 12349415590)) (node (lf 6241738765) (lf 8265006136212335362102) (lf 6241738765) (lf 6241738765)) (node (lf 16040943791) (lf 891817741928415288) (lf 16040943791) (lf 16040943791))) (node (node (lf 79174300680324) (lf 13086654488) (lf 134148203610148) (lf 79174300680324)) (node (lf 62126769446929) (lf 1080980466318344216) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327672045637) (lf 9150666047623862812768) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147497) (lf 129755190755432) (lf 8121147497) (lf 8121147497))) (node (node (lf 14228299922) (lf 963877535123947578) (lf 1098971775351783466) (lf 14228299922)) (node (lf 66524816023605) (lf 1117015860944044060) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718605909) (lf 1062972117002059788) (lf 68725718605909) (lf 68725718605909)) (node (lf 8657969249) (lf 9003001974662858768392) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826959) (lf 1080943082922541072) (lf 7453376416366379712562) (lf 1826959)) (node (lf 1581247) (lf 9150666016837537234984) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 1004411579695415334) (lf 7315693605) (lf 7315693605)) (node (lf 3391797) (lf 8117396131735627300876) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4765048839) (lf 3342709) (lf 8117414150532183326740) (lf 4765048839)) (node (lf 4094042155) (lf 963862685005709336) (lf 4094042155) (lf 4094042155)) (node (lf 8781650092016033906830) (lf 8855401031261475225664) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 105015977771068) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222795) (lf 131952334995480) (lf 891816085010481188) (lf 11745222795)) (node (lf 64325255864371) (lf 131949717749784) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653364884) (lf 1004396184519131144) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056315) (lf 8707529810309797806088) (lf 2056315) (lf 2056315))) (node (node (lf 31337759285257) (lf 113262784905294) (lf 9003074050948594499626) (lf 31337759285257)) (node (lf 136351858475176) (lf 927833887449972776) (lf 136351858475176) (lf 136351858475176)) (node (lf 123160135155924) (lf 891817739512496148) (lf 123160135155924) (lf 123160135155924)) (node (lf 3350935) (lf 846753699786424332) (lf 3350935) (lf 3350935))) (node (node (lf 123158188531856) (lf 7822203192758487072784) (lf 9003074055346641010738) (lf 123158188531856)) (node (lf 1153027620231119008) (lf 7822347324439237607470) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781959) (lf 860288695306485802) (lf 16577781959) (lf 16577781959)) (node (lf 3440961) (lf 8707745985290935238668) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740061028098951421956) (lf 3441023) (lf 8707809040083765051412) (lf 9740061028098951421956)) (node (lf 7315365925) (lf 100059182432280) (lf 7315365925) (lf 7315365925)) (node (lf 63227757748243) (lf 981897976786665550) (lf 63227757748243) (lf 63227757748243)) (node (lf 66528306159669) (lf 1004413780866187334) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10805715085) (lf 963877533915988008) (lf 1062958370958917668) (lf 10805715085)) (node (lf 64324987297813) (lf 1008901980485435420) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167513) (lf 1004423672310235144) (lf 5839167513) (lf 5839167513)) (node (lf 114852675792889672121417788) (lf 765686706665242632) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111115) (lf 1080987066810892384) (lf 891820483057057840) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 8855274917277769089064) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321697) (lf 12818186276) (lf 6510321697) (lf 6510321697)) (node (lf 3424537) (lf 6936741460621285212172) (lf 3424537) (lf 3424537))) (node (node (lf 96218610196615) (lf 8855256889685120040976) (lf 7305793462074738245692) (lf 96218610196615)) (node (lf 1630279) (lf 1116988373421981742) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 105015708942384) (lf 16846266603) (lf 16846266603)) (node (lf 3375437) (lf 747678904554389524) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 286725) (lf 3457359) (lf 846758097832935444) (lf 286725)) (node (lf 6715398561535624495238) (lf 8855301925681393827856) (lf 7453376421863937851452) (lf 6715398561535624495238)) (node (lf 12027736550504384708614) (lf 100063880069172) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250187) (lf 108864469516336) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731907717) (lf 107212047581200) (lf 9003074038853966594068) (lf 9731907717)) (node (lf 11068532865974057336844) (lf 131948911951896) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 133605092925651) (lf 8265105231896812109908) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727329300533) (lf 108864469794886) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5570207763) (lf 878307492130979886) (lf 990907372917112868) (lf 5570207763)) (node (lf 93696104730989123407855654) (lf 119852807651356) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510256153) (lf 1098983321566609416) (lf 6510256153) (lf 6510256153)) (node (lf 1007735) (lf 801715503818473480) (lf 1007735) (lf 1007735))) (node (node (lf 51129237020685) (lf 1117024662070427760) (lf 1098986069003108400) (lf 51129237020685)) (node (lf 35738222026781) (lf 8265006128515753967656) (lf 35738222026781) (lf 35738222026781)) (node (lf 942183) (lf 107764957872164) (lf 942183) (lf 942183)) (node (lf 3490077) (lf 8117333081340843999244) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3375457) (lf 8117333085738890510356) (lf 1597587)) (node (lf 26940786647049) (lf 9150566924451595370512) (lf 8117477227315245695044) (lf 26940786647049)) (node (lf 129207314800843) (lf 1008923970718318644) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906717924) (lf 1004411580500721714) (lf 15906717924) (lf 15906717924))) (node (node (lf 7453250302387237781643) (lf 1080971122617221136) (lf 1098971775351734308) (lf 7453250302387237781643)) (node (lf 7583703087) (lf 1080969471201902616) (lf 7583703087) (lf 7583703087)) (node (lf 64327672045651) (lf 8855446079352376918102) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130803) (lf 115461539561554) (lf 16712130803) (lf 16712130803))) (node (node (lf 46731190542357) (lf 13087244340) (lf 8707664934791293583398) (lf 46731190542357)) (node (lf 35737953558581) (lf 1008922871206674460) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003407855819) (lf 1004411577950584844) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958079) (lf 8707691939896383438856) (lf 1958079) (lf 1958079))) (node (node (lf 1319055) (lf 79173158895632) (lf 134148204068912) (lf 1319055)) (node (lf 12886450362) (lf 8265105207707556298792) (lf 12886450362) (lf 12886450362)) (node (lf 1925315) (lf 105014500917286) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 6936777489418304241676) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3342697) (lf 7231925398996240449556) (lf 10000375941)) (node (lf 3959808043) (lf 119852807454744) (lf 9003002015344788996178) (lf 3959808043)) (node (lf 7315628045) (lf 8855446061760190873654) (lf 7315628045) (lf 7315628045)) (node (lf 1974385) (lf 990896933730746424) (lf 1974385) (lf 1974385))) (node (node (lf 9664831620) (lf 107214866432024) (lf 945853783786012708) (lf 9664831620)) (node (lf 92487031319405306755432466) (lf 1080981565829988376) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134705007206611) (lf 14965792816) (lf 134705007206611) (lf 134705007206611)) (node (lf 8658034793) (lf 5460866824533992112136) (lf 8658034793) (lf 8658034793))) (node (node (lf 3691192343) (lf 981891934036115520) (lf 9002839863767970807850) (lf 3691192343)) (node (lf 66524816023593) (lf 783718697629237288) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510321749) (lf 860278798225293332) (lf 6510321749) (lf 6510321749)) (node (lf 17249018049) (lf 7231790286609372577804) (lf 17249018049) (lf 17249018049))) (node (node (lf 4362346525) (lf 6715371526736136437776) (lf 7748542335944778924082) (lf 4362346525)) (node (lf 35738222010417) (lf 954858784151732270) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906676933) (lf 990896932522786854) (lf 15906676933) (lf 15906676933)) (node (lf 3506487) (lf 7305757406889440149516) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 7748515297854340235284) (lf 11208351879)) (node (lf 7315218469) (lf 92367298560024) (lf 7315218469) (lf 7315218469)) (node (lf 15101190289) (lf 8855446067257749012544) (lf 15101190289) (lf 15101190289)) (node (lf 16846332147) (lf 1004411581708681284) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 13086654492) (lf 1062952873400696868) (lf 1187857)) (node (lf 64324987412517) (lf 927833887449874460) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 860288693024784392) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255135803) (lf 801715503818375176) (lf 8255135803) (lf 8255135803))) (node (node (lf 3825410057) (lf 1117009268907638868) (lf 990889780730806320) (lf 3825410057)) (node (lf 94905178124558541550665754) (lf 1080956277062271016) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15034196180) (lf 990896931314827284) (lf 15034196180) (lf 15034196180)) (node (lf 3326217) (lf 990868890009763852) (lf 3326217) (lf 3326217))) (node (node (lf 1368227) (lf 819734300642934800) (lf 7453367412465659838520) (lf 1368227)) (node (lf 680003) (lf 9150539919346505515054) (lf 680003) (lf 680003)) (node (lf 66528037642281) (lf 1004411579963850794) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178821) (lf 8117477196528920117260) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195219) (lf 990873288056274964) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 927820696397660176) (lf 8707773033276978577468) (lf 8486322024707295297670)) (node (lf 1630405) (lf 1008911876090232884) (lf 1630405) (lf 1630405)) (node (lf 1941613) (lf 122609640030256) (lf 1941613) (lf 1941613))) (node (node (lf 2885787659) (lf 878297594512916496) (lf 846767993437601828) (lf 2885787659)) (node (lf 96218744414351) (lf 954863182198259736) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605092909203) (lf 8265123246295321624660) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676543674628493180980) (lf 1098987173548294214) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013707411) (lf 981891932828155950) (lf 1062970465587003428) (lf 12013707411)) (node (lf 101717107957927) (lf 8321925148) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549291054145634328) (lf 105012755988492) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2105591) (lf 909801896485978120) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663780156267462668) (lf 756683904919994384) (lf 108858631045168) (lf 85837127663780156267462668)) (node (lf 4094124061) (lf 7822347321140702724136) (lf 4094124061) (lf 4094124061)) (node (lf 942115) (lf 111063492804644) (lf 942115) (lf 942115)) (node (lf 3440927) (lf 801717702841729036) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 828743699055116308) (lf 1409359877)) (node (lf 57727112224777) (lf 1008885489690476560) (lf 9002956971651933814852) (lf 57727112224777)) (node (lf 1053955576127045770) (lf 1080987063388209204) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584210991) (lf 105015306682418) (lf 7584210991) (lf 7584210991))) (node (node (lf 1946263563) (lf 1116999919636250640) (lf 107756703318052) (lf 1946263563)) (node (lf 62125695688721) (lf 963883575726948376) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327135158293) (lf 1080981566635507798) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 1098993770618060882) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980732527781374738436) (lf 981891933365026870) (lf 1062940778773151782) (lf 83418980732527781374738436)) (node (lf 35737953558553) (lf 981902372551442460) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029609626) (lf 1004418175020449804) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067577) (lf 8707709954294892953608) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269903) (lf 819734300642738192) (lf 7453331380370105925682) (lf 1269903)) (node (lf 1548474) (lf 8265123222106065813544) (lf 1548474) (lf 1548474)) (node (lf 1876069) (lf 860288695038050342) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 8707664920497642422284) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1105927) (lf 3457393) (lf 8707664924895688933396) (lf 1105927)) (node (lf 129205167022219) (lf 8321728536) (lf 129205167022219) (lf 129205167022219)) (node (lf 12322920488879339946054) (lf 864793391358541882) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13577380161132323242088) (lf 1099000916973879352) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301723147) (lf 116559171977240) (lf 1098976173398310948) (lf 5301723147)) (node (lf 1089973376620322978) (lf 1080983764853276696) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134704470319253) (lf 860268901815189512) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303956283577) (lf 7231754255613330292744) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159251) (lf 1116999922857476160) (lf 8707709972986590625834) (lf 12282159251)) (node (lf 106115288719529) (lf 8043564134837543878696) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321693) (lf 105013292957716) (lf 6510321693) (lf 6510321693)) (node (lf 3187075) (lf 8117234002149041668108) (lf 3187075) (lf 3187075))) (node (node (lf 6509830169) (lf 8264898028930557345808) (lf 8117513246216660074546) (lf 6509830169)) (node (lf 96718788228421268019740704) (lf 95665833541678) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7449944167) (lf 1062954526560845862) (lf 7449944167) (lf 7449944167)) (node (lf 3391803) (lf 846753702739410956) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13356032135) (lf 3416479) (lf 9002893894868871446548) (lf 13356032135)) (node (lf 4094042149) (lf 954858784151683096) (lf 4094042149) (lf 4094042149)) (node (lf 1974417) (lf 1080969472007602240) (lf 1974417) (lf 1974417)) (node (lf 16577880243) (lf 107764958167108) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035244966473436872716) (lf 116561319460892) (lf 945863679390810148) (lf 10035244966473436872716)) (node (lf 64325524332597) (lf 1008898681950502940) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553951430) (lf 891817738707189768) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250171) (lf 990866690986508296) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946378251) (lf 1080981571400237142) (lf 882806686598234160) (lf 1946378251)) (node (lf 138001394393267) (lf 7822239234749645635624) (lf 138001394393267) (lf 138001394393267)) (node (lf 778327) (lf 1062972117538930708) (lf 778327) (lf 778327)) (node (lf 3490065) (lf 747674507178983436) (lf 3490065) (lf 3490065))) (node (node (lf 3557072901) (lf 963849490866274320) (lf 7453376419664914595896) (lf 3557072901)) (node (lf 1728707) (lf 8265123225404600696878) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044840) (lf 1004418177033715754) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3342661) (lf 9002956940865608237068) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 747678905225494548) (lf 1335429)) (node (lf 22542605918217) (lf 9150539902853831098384) (lf 9003002003250161090620) (lf 22542605918217)) (node (lf 13289160840) (lf 981897974504865844) (lf 13289160840) (lf 13289160840)) (node (lf 8389533805) (lf 129755190755376) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403029131) (lf 864780748316999696) (lf 93461709930532) (lf 10403029131)) (node (lf 855780147877691534) (lf 100063880069144) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206032956583854226) (lf 1008922873085821012) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136355885498596) (lf 1004423676739420234) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 12013756563) (lf 107215269134388) (lf 1099008059235991588) (lf 12013756563)) (node (lf 135802102669479) (lf 1008911876090232860) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626206978075) (lf 860280996711710732) (lf 67626206978075) (lf 67626206978075)) (node (lf 2056439) (lf 7305712368694143107080) (lf 2056439) (lf 2056439))) (node (node (lf 270351) (lf 864770297587499024) (lf 1062960569982206000) (lf 270351)) (node (lf 68723839311925) (lf 927833890537193512) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990885) (lf 120959097602084) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 891789696731316236) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3195235) (lf 909808493555744788) (lf 2483134469)) (node (lf 57728185999369) (lf 92361661317144) (lf 1062957271447568452) (lf 57728185999369)) (node (lf 7315480645) (lf 131949717749812) (lf 7315480645) (lf 7315480645)) (node (lf 16175194319) (lf 1099000916571226162) (lf 16175194319) (lf 16175194319))) (node (node (lf 1946263557) (lf 95660598911000) (lf 120952453464100) (lf 1946263557)) (node (lf 4362477585) (lf 963886874261880856) (lf 4362477585) (lf 4362477585)) (node (lf 7852433477) (lf 9150666044325327929434) (lf 7852433477) (lf 7852433477)) (node (lf 16577650871) (lf 1062970471157170268) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840616371656237060) (lf 107214598537270) (lf 990885382684278826) (lf 83418980840616371656237060)) (node (lf 66524279136281) (lf 1117012562409111580) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321755) (lf 1062926485121654796) (lf 6510321755) (lf 6510321755)) (node (lf 8658034801) (lf 8117477194329896861704) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564823) (lf 963849490866077712) (lf 7305793456577180106802) (lf 1564823)) (node (lf 516155) (lf 8855446054063609479208) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 882810541465698342) (lf 7047258149) (lf 7047258149)) (node (lf 3162419) (lf 7305739392490930634764) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764803079) (lf 3178869) (lf 9002839851673342902292) (lf 4764803079)) (node (lf 1053944578863022218) (lf 864783491727163416) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16040714443) (lf 8855392024062220468288) (lf 16040714443) (lf 16040714443)) (node (lf 17248952557) (lf 1004411581171810364) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731956871) (lf 117660831105048) (lf 1062950674377408548) (lf 9731956871)) (node (lf 33538930286643) (lf 1117015860944044056) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704470204565) (lf 860278797419986952) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905708437688) (lf 666607514862911496) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14429905047) (lf 1008919579315667022) (lf 8707809052178392956970) (lf 14429905047)) (node (lf 105565532897448) (lf 783718702461075496) (lf 105565532897448) (lf 105565532897448)) (node (lf 68725718556701) (lf 860288693830090772) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293443) (lf 76969035464716) (lf 3293443) (lf 3293443))) (node (node (lf 12953329809) (lf 783705503489703952) (lf 9003001997752602951730) (lf 12953329809)) (node (lf 1153027620231151800) (lf 8855301942174068244526) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 105014769352746) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 7453367388276404027404) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740061023700435124228) (lf 3539325) (lf 8117477200926966628372) (lf 9740061023700435124228)) (node (lf 7315365937) (lf 1080959575597105176) (lf 7315365937) (lf 7315365937)) (node (lf 50033618231379) (lf 8265105228598277226574) (lf 50033618231379) (lf 50033618231379)) (node (lf 9224480056519836713138) (lf 1098986074036666436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956873) (lf 131954482479132) (lf 1098986069003108388) (lf 9731956873)) (node (lf 33538661720085) (lf 95661001654300) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798001593970114710) (lf 945860934235734024) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 747672308155727880) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627475) (lf 1080983770423492698) (lf 1098979471933243440) (lf 12550627475)) (node (lf 102816351084699) (lf 9150404808059149271080) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827031) (lf 122606686879780) (lf 1827031) (lf 1827031)) (node (lf 3277077) (lf 765688905688498188) (lf 3277077) (lf 3277077))) (node (node (lf 88859811084653856798556166) (lf 1116971880478572560) (lf 8707854095871248138296) (lf 88859811084653856798556166)) (node (lf 14295801989) (lf 1008901982364893230) (lf 14295801989) (lf 14295801989)) (node (lf 7315742763) (lf 1098983323848310826) (lf 7315742763) (lf 7315742763)) (node (lf 3293511) (lf 1062926485121990668) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 765693303735009300) (lf 1597575)) (node (lf 57727649128487) (lf 9150548910053085855760) (lf 7453376426261984362564) (lf 57727649128487)) (node (lf 5302214667) (lf 963886874261880884) (lf 5302214667) (lf 5302214667)) (node (lf 131957302051044) (lf 860288695843356722) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13624270987) (lf 963877532305375248) (lf 882798990016725028) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 927847081589604376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933445) (lf 8265123247394833252438) (lf 5704933445) (lf 5704933445)) (node (lf 136355885383892) (lf 1098989372571549770) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 1220629) (lf 123158389325876) (lf 882796790993518630) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1008919572671741980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139091) (lf 1004400582834143244) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023663) (lf 801715507442368520) (lf 2023663) (lf 2023663))) (node (node (lf 778263) (lf 981863889643962384) (lf 120953259130928) (lf 778263)) (node (lf 4094074909) (lf 8855392010868080934952) (lf 4094074909) (lf 4094074909)) (node (lf 1990887) (lf 129757338239012) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 76972793659404) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3178857) (lf 1062930883168043028) (lf 4630814725)) (node (lf 11342758024) (lf 105557411463192) (lf 8707809069770579001418) (lf 11342758024)) (node (lf 7315480589) (lf 8855301946572114755638) (lf 7315480589) (lf 7315480589)) (node (lf 16040911055) (lf 1004411580903374904) (lf 16040911055) (lf 16040911055))) (node (node (lf 79174300680324) (lf 100059182293016) (lf 846774590507466788) (lf 79174300680324)) (node (lf 91882494649641645491159056) (lf 1117009263874179096) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 51132995510293) (lf 1080987064193646688) (lf 51132995510293) (lf 51132995510293)) (node (lf 8658034805) (lf 129757338239080) (lf 8658034805) (lf 8658034805))) (node (node (lf 116558232961156) (lf 1008913531397734458) (lf 8117369126630537445418) (lf 116558232961156)) (node (lf 31339638497305) (lf 123153624596508) (lf 31339638497305) (lf 31339638497305)) (node (lf 51133398294557) (lf 1098983321835044876) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657969217) (lf 1062924286098735112) (lf 8657969217) (lf 8657969217))) (node (node (lf 8191210140627507527822) (lf 1116971880478375952) (lf 7748524321546269409330) (lf 8191210140627507527822)) (node (lf 1564859) (lf 1080956277868068904) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 909832139229970470) (lf 7852564549) (lf 7852564549)) (node (lf 3424565) (lf 828739304229896204) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 8707709960891962720276) (lf 9597689991)) (node (lf 3288686605) (lf 981877083783626776) (lf 3288686605) (lf 3288686605)) (node (lf 1843407) (lf 9150548936441364922432) (lf 1843407) (lf 1843407)) (node (lf 7852679219) (lf 1062954528037240892) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706443) (lf 131954482479128) (lf 909830483788398628) (lf 13892706443)) (node (lf 33538661834789) (lf 136347764326424) (lf 33538661834789) (lf 33538661834789)) (node (lf 1098995421161226388) (lf 105012487651336) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389615731) (lf 9002677715489687502856) (lf 8389615731) (lf 8389615731))) (node (node (lf 1677893641) (lf 963886881576763476) (lf 846774590507466800) (lf 1677893641)) (node (lf 1116998273120780456) (lf 954855485616848936) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 123160135155924) (lf 1004411578487455764) (lf 123160135155924) (lf 123160135155924)) (node (lf 3178761) (lf 882782497342259212) (lf 3178761) (lf 3178761))) (node (node (lf 303139) (lf 8264925050528321617936) (lf 846777891995222072) (lf 303139)) (node (lf 1597507) (lf 9150512897748741242926) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 860290894329774122) (lf 16577781927) (lf 16577781927)) (node (lf 3473729) (lf 7453376395475658784780) (lf 3473729) (lf 3473729)))) (node (node (node (lf 92918464454791) (lf 3473791) (lf 9002956945263654748180) (lf 92918464454791)) (node (lf 7315169293) (lf 105557411659800) (lf 7315169293) (lf 7315169293)) (node (lf 102157552558725185994768402) (lf 9150593980134220103758) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727329415221) (lf 945864786217418822) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10805715081) (lf 1080971124227833896) (lf 1098987168514752548) (lf 10805715081)) (node (lf 93091568025198314593337380) (lf 1080959575597105180) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120967255) (lf 105012488110088) (lf 8120967255) (lf 8120967255)) (node (lf 114852565098911132447113276) (lf 6567806576947399835656) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698373275) (lf 1080987068958376032) (lf 909834881834975280) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 7600923341861002149928) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450695200) (lf 14965669924) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3375389) (lf 7231889365801174908940) (lf 3375389) (lf 3375389))) (node (node (lf 127005338443943) (lf 9150404794865009737744) (lf 7748515319844572790844) (lf 127005338443943)) (node (lf 56630151012359) (lf 864791188308672564) (lf 56630151012359) (lf 56630151012359)) (node (lf 15906726091) (lf 122607894986800) (lf 15906726091) (lf 15906726091)) (node (lf 3391821) (lf 765693303332306964) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 548869) (lf 3490127) (lf 882786895388770324) (lf 548869)) (node (lf 8486322024707362447522) (lf 9150449830861283524624) (lf 8117459208518689669180) (lf 8486322024707362447522)) (node (lf 14430101703) (lf 1116994970222805044) (lf 14430101703) (lf 14430101703)) (node (lf 16846250155) (lf 122608834625584) (lf 16846250155) (lf 16846250155))) (node (node (lf 11342520453) (lf 107212047613968) (lf 765703198936973348) (lf 11342520453)) (node (lf 1433647) (lf 136347495333912) (lf 1433647) (lf 1433647)) (node (lf 118211795902611) (lf 8855401042256591503444) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727329169461) (lf 122608834904134) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5570453523) (lf 927848737299611694) (lf 115455700910116) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 123151745187868) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120868889) (lf 1099000913752653832) (lf 8120868889) (lf 8120868889)) (node (lf 1007727) (lf 828737101985349640) (lf 1007727) (lf 1007727))) (node (node (lf 85837127537679366701088780) (lf 131954482577520) (lf 909835981346619440) (lf 85837127537679366701088780)) (node (lf 68723839311931) (lf 8855301938875533361192) (lf 68723839311931) (lf 68723839311931)) (node (lf 843843) (lf 122608700391460) (lf 843843) (lf 843843)) (node (lf 3522845) (lf 765688909446594572) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 8707628896098669903892) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 981863891926204432) (lf 8707773037675025088580) (lf 57727649128485)) (node (lf 129207314768011) (lf 1008926169741606964) (lf 129207314768011) (lf 129207314768011)) (node (lf 16108069092) (lf 945860937054306354) (lf 16108069092) (lf 16108069092))) (node (node (lf 1155085) (lf 1116971880478433296) (lf 97859890708516) (lf 1155085)) (node (lf 35737416622121) (lf 1116998268757737496) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995624981) (lf 9150593984532266614870) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130791) (lf 122609640210514) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801155093) (lf 878307492667850806) (lf 828753597881057318) (lf 46732801155093)) (node (lf 31339772813337) (lf 1080980466318344220) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029675210) (lf 909832137485139980) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1827007) (lf 7231970428395444469768) (lf 1827007) (lf 1827007))) (node (node (lf 1564833) (lf 756683904920027152) (lf 1099008059235991600) (lf 1564833)) (node (lf 12886450362) (lf 8855401018067335692328) (lf 12886450362) (lf 12886450362)) (node (lf 1925283) (lf 122606686961702) (lf 1925283) (lf 1925283)) (node (lf 3391789) (lf 7305712370893166362636) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 7305712375291212873748) (lf 13221601413)) (node (lf 32438747488267) (lf 123151744991256) (lf 1099008059235991656) (lf 32438747488267)) (node (lf 1495254456089526284) (lf 9150593966940080570422) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 62129856946281) (lf 105015709335608) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171471) (lf 105557411520536) (lf 990889780730806308) (lf 1171471)) (node (lf 102816619585683) (lf 1117010363385823256) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510330785941) (lf 122607895044152) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121032761) (lf 630578717038575624) (lf 8121032761) (lf 8121032761))) (node (node (lf 5838675991) (lf 1008913531800387648) (lf 7231970447087142141994) (lf 5838675991)) (node (lf 66524816023577) (lf 6862972514117985091624) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057749) (lf 1004393986301149204) (lf 68725987057749) (lf 68725987057749)) (node (lf 17248952513) (lf 7305577262904345001996) (lf 17248952513) (lf 17248952513))) (node (node (lf 6509830173) (lf 7084306408210998558736) (lf 8117477217419641045042) (lf 6509830173)) (node (lf 96718788228421268288241712) (lf 1008901980485484590) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443547845) (lf 1004423674323501094) (lf 16443547845) (lf 16443547845)) (node (lf 3522871) (lf 7453331359479384997900) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 8117450179329202356244) (lf 13355835527)) (node (lf 4093992973) (lf 95661001654296) (lf 4093992973) (lf 4093992973)) (node (lf 16174932113) (lf 9150593972437638709312) (lf 16174932113) (lf 16174932113)) (node (lf 16443662547) (lf 1004413780731969604) (lf 16443662547) (lf 16443662547))) (node (node (lf 26939175854089) (lf 107214597963804) (lf 1098981670956531748) (lf 26939175854089)) (node (lf 64324987412501) (lf 954855485616750620) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 860290892048072712) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315739) (lf 828737101985251336) (lf 16846315739) (lf 16846315739))) (node (node (lf 84626873552489231146975240) (lf 116561319788628) (lf 1062947375842476080) (lf 84626873552489231146975240)) (node (lf 94905178124558541550600218) (lf 1116985074618105896) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 1004423673115541524) (lf 1826911) (lf 1826911)) (node (lf 3375377) (lf 76972793561100) (lf 3375377) (lf 3375377))) (node (node (lf 1400995) (lf 864770297587728400) (lf 7748515317645549535288) (lf 1400995)) (node (lf 1614019) (lf 8043744282121173909550) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860044900) (lf 909832139498405930) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195205) (lf 8707773006888699510796) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3277139) (lf 81370840072212) (lf 1106053)) (node (lf 1384489) (lf 7896161305839299887120) (lf 9002920938456868274236) (lf 1384489)) (node (lf 13356277897) (lf 1080969471201902644) (lf 13356277897) (lf 13356277897)) (node (lf 68727060930667) (lf 122610311200816) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5033271307) (lf 107212047810576) (lf 882796790993436708) (lf 5033271307)) (node (lf 131403384971431) (lf 1008906378532012056) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056162730178) (lf 981901275321548884) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 112434676557187076642734132) (lf 1099000917913403462) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14161191059) (lf 1008913530592428078) (lf 1098999263142838308) (lf 14161191059)) (node (lf 101717107957911) (lf 1008906378532012060) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549304248285167640) (lf 122604942032908) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2105583) (lf 990866690986606600) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736230924) (lf 783705503086870544) (lf 1062958370958917680) (lf 85837127663781805736230924)) (node (lf 68723570860061) (lf 8265069178910537269288) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 122609103093796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 828739301008605196) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 846758097833033748) (lf 2483101701)) (node (lf 31339370061833) (lf 9150666003643397701648) (lf 990899677141106756) (lf 31339370061833)) (node (lf 1053962173196812426) (lf 1117015860944044084) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449731119) (lf 1062954527366152242) (lf 7449731119) (lf 7449731119))) (node (node (lf 1946296333) (lf 107212048400400) (lf 108856349163556) (lf 1946296333)) (node (lf 4362477609) (lf 1008919572671741976) (lf 4362477609) (lf 4362477609)) (node (lf 6241820741) (lf 1117010363654537302) (lf 6241820741) (lf 6241820741)) (node (lf 16577880247) (lf 1099000918718709842) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980840616371656237074) (lf 1008913531129298998) (lf 828755793683021866) (lf 83418980840616371656237074)) (node (lf 66524816023607) (lf 1008923970718318620) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956382669815962) (lf 1004423672578670604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067569) (lf 7453367386077380771848) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564827) (lf 864770297587531792) (lf 8117414167024857743410) (lf 1564827)) (node (lf 1573053) (lf 8855419032465845207080) (lf 1573053) (lf 1573053)) (node (lf 7315726437) (lf 1004403883113906214) (lf 7315726437) (lf 7315726437)) (node (lf 3506479) (lf 9002812825677532119052) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 9002812830075578630164) (lf 1006706695)) (node (lf 837765199679471754) (lf 783718697226534936) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12322920488879339945998) (lf 8265069192104676802624) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577380161132323242032) (lf 882810542942093372) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 5301723143) (lf 116561319460888) (lf 846777889042399268) (lf 5301723143)) (node (lf 1089971177395601554) (lf 1117012562409111576) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134705007206597) (lf 1004384089891045384) (lf 134705007206597) (lf 134705007206597)) (node (lf 140754200477940) (lf 7453115184498247565320) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14429642899) (lf 107215269625920) (lf 8117450191423830261802) (lf 14429642899)) (node (lf 136902151184567) (lf 8264925063722461151272) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725987057693) (lf 122605479002132) (lf 68725987057693) (lf 68725987057693)) (node (lf 3219847) (lf 8707529812508821061644) (lf 3219847) (lf 3219847))) (node (node (lf 4362346513) (lf 8855193839290336739344) (lf 945853785262669874) (lf 4362346513)) (node (lf 106115557171361) (lf 8855256906177794457646) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047274567) (lf 1062972118746890278) (lf 7047274567) (lf 7047274567)) (node (lf 3440955) (lf 8707709956493916209164) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122313) (lf 3441021) (lf 7453376399873705295892) (lf 1122313)) (node (lf 3288637453) (lf 963865983540641816) (lf 3288637453) (lf 3288637453)) (node (lf 16175079569) (lf 1116998269026631744) (lf 16175079569) (lf 16175079569)) (node (lf 16846315731) (lf 122608700686404) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035244966473436872712) (lf 117660831105052) (lf 990899676335603748) (lf 10035244966473436872712)) (node (lf 31339638464533) (lf 1080956277062172700) (lf 31339638464533) (lf 31339638464533)) (node (lf 999917328870719638) (lf 1004411577682149384) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846119099) (lf 74773770305544) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959660571) (lf 1117010368419266646) (lf 909828284765110320) (lf 3959660571)) (node (lf 103916399583387) (lf 7896026211044618059816) (lf 103916399583387) (lf 103916399583387)) (node (lf 778319) (lf 1098983322371915796) (lf 778319) (lf 778319)) (node (lf 3522833) (lf 6936723446222775697420) (lf 3522833) (lf 3522833))) (node (node (lf 88255274414891845003001860) (lf 981863889644191760) (lf 7748542339243313807416) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 9150566940944269787182) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860028456) (lf 1004423674591936554) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3162439) (lf 990868890815528972) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 6567788569145960087572) (lf 1597573)) (node (lf 57727112241189) (lf 954842294161932304) (lf 1062952873401057340) (lf 57727112241189)) (node (lf 1663051) (lf 1008919572671742004) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 129757338239024) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476770955) (lf 878307490117713936) (lf 801734195516096548) (lf 11476770955)) (node (lf 1071961176664260774) (lf 954865381221548056) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056095482002) (lf 9150666041026793046100) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136355885498580) (lf 122609103339594) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 14161240211) (lf 116561319460916) (lf 6936741474914936373286) (lf 14161240211)) (node (lf 135802102669463) (lf 1080969471201902620) (lf 135802102669463) (lf 135802102669463)) (node (lf 104575551798932480008470554) (lf 105012756086796) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056431) (lf 7453286321284087955464) (lf 2056431) (lf 2056431))) (node (node (lf 221207) (lf 927820693310210064) (lf 1098989367538040880) (lf 221207)) (node (lf 4362575901) (lf 7896161319033439420456) (lf 4362575901) (lf 4362575901)) (node (lf 1876163) (lf 122610311200804) (lf 1876163) (lf 1876163)) (node (lf 3260709) (lf 909804095509233676) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630618117) (lf 3260771) (lf 945837291111579668) (lf 4630618117)) (node (lf 101716168335497) (lf 95660598853656) (lf 1098986069003403332) (lf 101716168335497)) (node (lf 5033730061) (lf 136347764326452) (lf 5033730061) (lf 5033730061)) (node (lf 16175194287) (lf 860290895269298232) (lf 16175194287) (lf 16175194287))) (node (node (lf 106501) (lf 95662008287256) (lf 6979715108) (lf 106501)) (node (lf 7583834161) (lf 981901273039798296) (lf 7583834161) (lf 7583834161)) (node (lf 5704818709) (lf 1080983765658763354) (lf 5704818709) (lf 5704818709)) (node (lf 9150697582724241866934) (lf 1062972122370768988) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10000416900) (lf 878307492936286266) (lf 93465468076074) (lf 10000416900)) (node (lf 35737953542185) (lf 119855089664028) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725987057755) (lf 1062954524816015372) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034785) (lf 8707773004689676255240) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826967) (lf 981863889643995152) (lf 7748515314347014651954) (lf 1826967)) (node (lf 516151) (lf 9150593959243499175976) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 1004410480183771174) (lf 7852630117) (lf 7852630117)) (node (lf 3309875) (lf 7453313345080875483148) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4764852231) (lf 3277173) (lf 7231970434992514236436) (lf 4764852231)) (node (lf 8633913991695749628042) (lf 927833887449874456) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893197967) (lf 954868682440998976) (lf 13893197967) (lf 13893197967)) (node (lf 140753663541484) (lf 945860937725395004) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745239183) (lf 119859854393368) (lf 1098979471933243428) (lf 11745239183)) (node (lf 31339638579237) (lf 123153624596504) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653364932) (lf 1004393985495842824) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140754200477880) (lf 6567707497755597504520) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 963870385950048390) (lf 1080977173353726030) (lf 9003001993354556440618) (lf 963870385950048390)) (node (lf 1116998273120780456) (lf 819747494782468136) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8389369885) (lf 1004406080929234964) (lf 8389369885) (lf 8389369885)) (node (lf 3318163) (lf 801717702841630732) (lf 3318163) (lf 3318163))) (node (node (lf 15100813457) (lf 6715398548333900709904) (lf 1062947375842918450) (lf 15100813457)) (node (lf 9445602264933595545760) (lf 9150449847353957941294) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040911047) (lf 122606955397162) (lf 16040911047) (lf 16040911047)) (node (lf 3375425) (lf 7748515293456293724172) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740061028098481635332) (lf 3383707) (lf 8707773011286746021908) (lf 9740061028098481635332)) (node (lf 7315267597) (lf 1116988373152940056) (lf 7315267597) (lf 7315267597)) (node (lf 63228026216531) (lf 9150548944137946316878) (lf 63228026216531) (lf 63228026216531)) (node (lf 2007157) (lf 1099000917779185732) (lf 2007157) (lf 2007157))) (node (node (lf 88520417976457) (lf 136352529055772) (lf 909835981346619428) (lf 88520417976457)) (node (lf 64325524299813) (lf 864786790262095900) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510272597) (lf 1004418174752014344) (lf 6510272597) (lf 6510272597)) (node (lf 114852675792889672658419772) (lf 747672311913824264) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111123) (lf 1117012567442522202) (lf 1062952873400696880) (lf 14698111123)) (node (lf 138001260109995) (lf 819747499480105000) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 105014769303588) (lf 1827023) (lf 1827023)) (node (lf 3293461) (lf 6567806579146423091212) (lf 3293461) (lf 3293461))) (node (node (lf 88859811120682653817520134) (lf 79173159125008) (lf 1062950674377801784) (lf 88859811120682653817520134)) (node (lf 15369543813) (lf 9150666020136072118318) (lf 15369543813) (lf 15369543813)) (node (lf 7181262891) (lf 1099000916034355242) (lf 7181262891) (lf 7181262891)) (node (lf 3342663) (lf 1098955282677825548) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 6936741465019331723284) (lf 1204363)) (node (lf 57728185999399) (lf 963849493416689680) (lf 8707755023276515573828) (lf 57728185999399)) (node (lf 7181393995) (lf 1008922871206674484) (lf 7181393995) (lf 7181393995)) (node (lf 131957302051044) (lf 882810542271004722) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 11476885643) (lf 981891930814890000) (lf 891806189405683748) (lf 11476885643)) (node (lf 3288719401) (lf 954868679756480536) (lf 3288719401) (lf 3288719401)) (node (lf 7852433491) (lf 8855419057754612645974) (lf 7852433491) (lf 7852433491)) (node (lf 2023543) (lf 1099000918181838922) (lf 2023543) (lf 2023543))) (node (node (lf 29139004465171) (lf 131954482479156) (lf 91266444820518) (lf 29139004465171)) (node (lf 9076653869361651826838) (lf 1080977167783411740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439131) (lf 1004403881369075724) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023647) (lf 8707664918298619166728) (lf 2023647) (lf 2023647))) (node (node (lf 86441664369572614215221262) (lf 1008885487810838544) (lf 1062970465587003440) (lf 86441664369572614215221262)) (node (lf 8389107765) (lf 9150539916047970631720) (lf 8389107765) (lf 8389107765)) (node (lf 1892547) (lf 134153237332004) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 1062926485121531916) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3211625) (lf 1098959680723877908) (lf 9463472261)) (node (lf 101166412513416) (lf 113254932381720) (lf 9002956974950468698186) (lf 101166412513416)) (node (lf 7315628101) (lf 9150449851752004452406) (lf 7315628101) (lf 7315628101)) (node (lf 16040911023) (lf 909832140437930040) (lf 16040911023) (lf 16040911023))) (node (node (lf 79174300680324) (lf 100060054863896) (lf 882803388063301668) (lf 79174300680324)) (node (lf 1466419) (lf 116556554731544) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 1117015861212676192) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121131113) (lf 134153237332072) (lf 8121131113) (lf 8121131113))) (node (node (lf 116558232961156) (lf 1080971125435793466) (lf 8707664936990316838954) (lf 116558232961156)) (node (lf 66524279119913) (lf 1117024657037197340) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389369947) (lf 1099000914021089292) (lf 8389369947) (lf 8389369947)) (node (lf 8657838145) (lf 666609713080860684) (lf 8657838145) (lf 8657838145))) (node (node (lf 1318945) (lf 79173158928400) (lf 8117459203021131530290) (lf 1318945)) (node (lf 1564855) (lf 1116985074887098408) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 1004413778718703654) (lf 7852564517) (lf 7852564517)) (node (lf 3359031) (lf 8707691942095406694412) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134560903) (lf 3375481) (lf 9002857866071852417044) (lf 10134560903)) (node (lf 7315267627) (lf 1008898681950502936) (lf 7315267627) (lf 7315267627)) (node (lf 1974479) (lf 963875881695756352) (lf 1974479) (lf 1974479)) (node (lf 8255332403) (lf 1098983325056270396) (lf 8255332403) (lf 8255332403))) (node (node (lf 11745222791) (lf 136352529055768) (lf 945859281344233508) (lf 11745222791)) (node (lf 33538661834773) (lf 783718697226534940) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098999269653250196) (lf 122604673695752) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389615723) (lf 747672307484622856) (lf 8389615723) (lf 8389615723))) (node (node (lf 3825410069) (lf 981901280086278228) (lf 882803388063301680) (lf 3825410069)) (node (lf 136352328261800) (lf 963862685005807656) (lf 136352328261800) (lf 136352328261800)) (node (lf 123160135155924) (lf 1004413777510744084) (lf 123160135155924) (lf 123160135155924)) (node (lf 3211529) (lf 891789696731217932) (lf 3211529) (lf 3211529))) (node (node (lf 319523) (lf 8855220860888101011472) (lf 8707709980683172020280) (lf 319523)) (node (lf 565315) (lf 927837189072076846) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 882810541734133802) (lf 15503777959) (lf 15503777959)) (node (lf 3506497) (lf 8707754992490189996044) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9731907719) (lf 3506559) (lf 990873288862040084) (lf 9731907719)) (node (lf 7315365901) (lf 116553870114840) (lf 7315365901) (lf 7315365901)) (node (lf 102158438002440724053245970) (lf 9150666037728258162766) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867093) (lf 1004418178912763974) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 720655664502898824) (lf 1116999921246863400) (lf 945866977925742628) (lf 720655664502898824)) (node (lf 93091568025198314593337364) (lf 1116988373152940060) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510272537) (lf 122604674154504) (lf 6510272537) (lf 6510272537)) (node (lf 114852675792886373586534460) (lf 6936741458422261956616) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 15944730714125) (lf 1117015865977405536) (lf 990899676335603760) (lf 15944730714125)) (node (lf 9224227824150619963546) (lf 7822284270745919422504) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564941984) (lf 105015306240036) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391773) (lf 7305676342096147333132) (lf 3391773) (lf 3391773))) (node (node (lf 100616656707719) (lf 819734305340571664) (lf 882808888037507132) (lf 100616656707719)) (node (lf 12027736550504854511682) (lf 1008906378532012084) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906726059) (lf 105015977410608) (lf 15906726059) (lf 15906726059)) (node (lf 3457357) (lf 81367081975828) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p33182 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13c62ba84f0863b0efc18e42d383d20b4a166c1e905990b460f482d084af079c12b440b87d2102a216c3eb085910be1f5842e892b0fb424a44ed8aea13b2277c57509dd0f561dd83d487af0eec1eb43d387760f4a2bfc5710afd14be2b9852e8a5715cc29545298ae614a2296c5730a594d2e1f4934aa63f0fb498f531383ce4c4a950c57525414aee0f492baa5470efc9515277809249da9b1c06504111dee431877a8533081410585d905314d869338414a6bf0a5406f80d701151e2e3c5819ea6bb00ec1f8535ba5ee0fc23e1c8630f854d6603281bca51f4a3c16153578c6e195a9aac68b26a70fc43f58858a6a31ddc42c534f8b8a0fe29a6c06100da1052149c729052606f29a5c06d0bbe102a9a4c0df01b6009a1f8c3df07e14d1e2cf801d04114d1615882b314094d0e24f84b9096a4192249c3ed09254d061e080d702810e160e2838502de062299fc17b01a606f299ec1c7106206243c3c7e30f0d12ae25590ed200e129c877533b8a0e140c27c8ac2a67318cc31885aa90c3218c4304a8b95164ce452a832f14a54ce61a3833516d52a2e1a48333068a2a2a99bc0610082022a99ac7b50fc94cce83684a124594cae1ef803b02624bdc1f844938ce6124a61fcc3f26554cc61f683e709b9124e08c8492a65f0fac30485aa86fb0ef41be532d80c2022a61fcc3f06860cb45ba4c3f97120cc461f532b9526298c1958aa6a653043c24a5327802e00740455325a63a4c82991c01b01154c86030820aa63f15cc2ba848ea63b17742ec87288587078c161510584ea09fc7aa500b87da043c24944ab8956402c251900c895712f42559104a6370fb424953198b9e015498bc5eb00ee4c56421876390461d8a1bfc3bd06fd4c4e30480a304a94c4639686810df10a6e1e0829aa61f16cc2f5530d8c7e18ec2d5530b89c6143a22cc41508b2102a983ca4b260b02bc4d143db8e920f6a7ecd305260e3f6421a8ff0a60f4c1498384331fb54c262d983f0a60f10e4982cfe71fca10fc7ea5303a05a05747835301a4c24c049818bfd068e300a981c32d066a3042980d261150e29ec1978a7ca5ff1c5438586d6a5fb3be4789821d1e794bee1de86650cd20e02918c43b086e48c23f5c8230fd51dde4118776a5f3170c34a52f78fda1de63ea8778a5eb10fc2208ed0a5e7166c2ce86f0a5e3164c2ca86f0a4cf177c93352ef87761d240ec83d6a5db1d240ec83d8a5d721ac436884a87971cc41d981d307320f2a974c73307914b9e2b4873b0af94b960ea83d8a5c7197425c810302620b0c3da8770a5c30fa42bb857508154b7e0ae84b902611ed643287b4a5bb046424b4307876e0c1a96dc75f0fcd4b661f4806701c2102a96bc30d24cd4b5627b84ff157d4b4e04c842a8f5b21dc3d652d19ffe085480a41878ad215f40c387f9904e1946436877e818b1cec2b4862b08a219443fc88008183030400880c48413079410452cf813210b2933c1e524cd4b361dd8745069e0f6a965c3bb07b54b260cc80eca58f05c428c52c5813210ba961c6e7091214aa960c56903a64b042be87df105b20bc41652c183a60f3295fc0452522009a95ec573077a1bbc39452bb8ce6046416752b981ae4ade0ea80fea56b0b9c260810302654ace2da81eea563175402d8404a55f01d4433c7950ebf219c3af52ad821a4aae02281368db307743c987e5107a07bc1f886830bd51b5636c870d0da94aa607280bea54f017c02e800f01ee4a961b781bc81ef03dc05d52a38d6a055418e52a18d6a0554278529f82664a763cb8775908e1dd294dc1a503460a6c38e831e828318dc14d413b8282004c09d5299a53209c41378ed0a5333b1c13b8ef0a52f025c05d529387d64a4a94ad291026d4a4e30480a308594a46085810903794a3e3da886510a94a0e2e892870bd61e76941879ca51b0f0414c528b8aee190422d51f183d247c2424c83d0bd51e968bf843922f91d6e3ad87a48feb208c3fa47f990ee21223f7c8650ff11d363a687eea5131afc2f55287800a00042e881f4a50b1fbc941c86510791ffe42787fea4ef0f9c93b47578fea17ac3ab8842901f10e48bf47538ea6203a003c00700024a062e78402907f17ac3a7c74f107d49fe2f585850d111fc63a787f0a4fb1afc7b5527b881a3e5293cc6bf1f411e7e433879ea4ef171c26a83f8852b0f0414a52758f52213c3c1527390ca1e72938c5d10bd549be0e6856900e215f4078c0f10ed720ac313c84f0ed5054e0a78153004d188e31385930c4549b60a8814d004d0f661dd83d8a4d7186c934c0b3088d499e036820aa4cb1f2c43b8868a4c70ecc1e5469d821a0b3a041c07d0106009a34bc69d0b2a1a5a930d26124c60d041948a8aa4c7498461f8327154d498619d832506722a4a92fcf891eea09f489c4f8984e209bc12c8f88a4bb3d5485c826b2129496e88a90bb04ee3daa92cc27d04e23e8292bc5050a0613dc56351f1821a19a416751e5a3ca47a421b91f0a3cb10ec22091e4a3e7495c8f9844323c9495e21e843723d5495618683589f4b3e947ad82e51fa1494e92982ed05d242ea929d0a905ee45d2928c06500d206f2927c04707f14936022813ea0f3127425790789d8b4934762802b005e3cfa762d24d1da600d4762524d805a00cc01c8ec684d309fc13a82691ee9492e134827504f64252924c1d30791) (ReplayFast.packedGroup 6 0x1854064862d0edd27d64fa8b0b180e30442348c32982330ac09092ed072e3042937d37901d930ae09092ed273e3042603cc0716ce2c2c617854d13ea02c454382b124de1cc461b4c07961630bc2a689f52796301c60882b503860e5c9c34c07961627d409083bb0e8e0f641ea8a87034a06a4191834d18064e3c1518bcb0c6e05040f893570c1a30dc0a2854d0162070c39893c91052209c3e187fd10ae117c184844718361a7c38284190e521bec61586ef071e301a9c7cb0b13ea02c49c781c301da189c41593c9186d4f2e5858c2f13ea30cc61b854d25ce20ac31388270ca202c415c81c307464b229e4c54f0e6215f29e3c71706fd4f160b783678dc60d9a9e1c5ff04a14f060e693a2a77f1ccc93186fb277b215c3ec53bb856e30429dcc00d0fee10129dbc1f104794ed614a829b0c7609529d9c19927551eb63cd87ec8ecf1eb43b353b18dca106428c53a9a4da0c7a9cfc2bb0e7a071405893ab01964e7a491c1710f15048661b8b0b275230bc9d88c33150e048423689f492431bbc29743fd83e20c22090c383015e153c39881c7124624842be88270ca21ff442b818f0242186c22483fd0b7a1bfa9d8c3830a9e185c39881c7124624842be8827105619443fe8857109a1bec37f87070c9a16c405c844907fa00ec0c7416b82d606229c5c1c7057202bc973938b1056066431380eca75f14bc29684830ac94eb60fc9300a75311a49d453aba4c64e4407653998c5a0aac9cc53a9986e30cc30a862308d62c2c05c89f501820ae47cf5399a7324e9e429864ea73b1854397855702e21b8420c86fb273a14623c5c6510f151fbe37d84238f0e21d21fec731038e153c2be882710ae1ff43288825100202e430d93a30892062c0c784470dfe1c1c36f86e10dba06640b5816d09821a2c42a87ef10661d2c21183fd08a14e960308208a7471cc42a5861b26df4dbc2be52c9a592062a9d0c62b089d4e7e22e8c1aa73b1f54439538b838e4e2a9cdc17d0dde14b29ccc1c527294e5e0e68a86a72b1cf493153938df61c1c32753918eda1f7a9c7c0cb08be306a9c6c0d725194e2e97387f903151ebe41687aea713035c9bb53878e7e4d14931538582de062a9c1c09901854e063fc857c90a71f84429537f81721864142537d8c4a4d5a9bdc57d105a21429bcc8010ecd4dde31b928ca6eb190494653738ea61fa29b8c85710754dbe37d936d90ae209a9b5c221216d4da61dd83daa6cf0f249a2c7df105a15f299fc7eb0f1d4cce8b9916d08863e3a078c1d1016603c42be405f80ba017c0de53258eaa1e3a3b7c0ed0c9e1dbc429530981764ba600c808aa5c716f49aa52df8dc22172963d0ad0b7a42ea960cf9d234609ac89b52b5909a193a959c637052d4a9e3e98830a537046433982d08db316f436c429387820a4a940c045017549fe2e1861ca493006495352318b6249fa14cc1e5053144160f29324987f078c9714187838e061a545d3432665220601692de90ff0ecc960487d855e4d1243dc573267d21de21e923090db00c4984486b84f64412432ca8b187d218e1d992e890bb15ac963484f834e4a6a417c3e12501208e0ee92b281ef00fc07b481f80764ad21e6c6a70d9d0ee61d983cc85170ee4145442387c6108a2bec5690af90ffe1f083fe880b0f842024309876e0c220fbc1df03ed07d60ef81f486170edc1854305876e0c121b1c3b506c507be0ee81ee858b078c16247e3876649221e4c3b307910f1e1d983c688ff0f9423f440187c21002201c3e1080511f61f2847c8a2f15ac28b45198ad61462227c56f089d1e363f1878c8fc31f8c3f047d38fc61f4a3e3c7e30f8d1dbe3f1876e833f20bc0cf4785905e1e12403c82f100d1f56417881e8edb20bc3b6400d8faa00323cdc7d50f351d963ea87648eab208c3aa481190462042426c84f1099201642788048f53213c3d447bd90c61ef242bc86d10d5206643688188ffb21b43fe47cd90da1f323ddc86d0f751e9e43687a68eb321dc3ac481790ee205a400c87710011f2e43b87ca8f7f21dc3df4847908e215a40ac84710291ec642e87b090672194419474b90ca1d2a405c86510151c2643e870890f32204384483b90f21c2241cc87f0e1120de43d87088b1f20dc2c74835906a163a419c8330b1d1e4641d858e8f1f20e42c7419f8f1e067a3c6c791033d1e263c6819e8eb31e240cf400d8eb200323aac75500191d463a8800c8e971d2c006477f838e15a42be882710da1dfc0b7818910d61b8c37c882510ee1f2c1738364a6cb012426883f886cb0ed41b24367876a0d9a226c56f089911462b7845089030f942405079896e41e29a7c3e7269d0f6e0ec83daa6430794990524f87ce493a997c1e7265d4ca61f69328a5af177c96b52e783a24b9a969c3eb25a54b7633992dca58b0fac96252cf87d64b3a958c3e125614b0e2b992c282830f040a0429787820a5a14ec3c10539116e2bb845a849f079c127425383ce094a128c1e704a1149e2b9852687f30f9c1fc443187d610c2215c3eb085510a61f584288d3b07a434e431b877e0c6a18fc3bf063d0c861df8320891f0fb42474381877a0e021bdc3bd06f50de61de837884170794105420783ca081a106c1e5041909560f38254859707a416542cf83d20b3a24bc3ed092d12461f68490840b079410244f58aea13d2279c57509e5)) (q (ReplayFast.packedGroup 6 0xefc1dd849929023514a34803910461e643ca87770e9e04c41ac86b90bd6173c0ae8db9081e3352a40cdc90e261c8426a8dd128ff1b3ca3ec6bf024151ee04b824ea53b04c494e8822a8f31ae41ac54778b9e01542025475807251ce098929d03dd51c638987210dad51be2e7930ea8d71984a2fc10708fd516e087813c9b5b08ec1534bfd854e083c1de83bf07760b3495d93f70cd237046a28dd1095a0bec01c85bf03de1e5c423946b0d720d649808dac854f2ff46d4945b054d5176423879697fb35cc1df83bb28ba0a9e1df945f07762ff45ab83c1054d2f06a318356854f0a9c5e0545f877e0eec1aa945ea8db010c1fc546b877a0efc16686590cd21a2c6e85469877a0efc0808103059636a2a2fd45f077636b4a33d46706560cc453e546794a20cb45ac5465877e0eec1aa54638e261c84367545fa8be35caa30c6cf06ad517ea2d8da9077e0eeca2ec2d706aa36b2153c2a71b49516e1de83bf059a4fdc3348d451ba20bec6b95459877e0f04a2bc061040951561ca8862a8a71efc3eb53ab8e7a073c15d93aaa8a3079c0f28296a89f1d0432b466d8ce219b2a26c6e30df5512e2ff861ca79703449e5458f8ea6163aa24c70d0e3a195a9f9c82d0faa15f40c88518a79314dc3708731038e4f241d093f290cf01dc43381eea88f05f4377852aa88b034c06a8026a7234e441dc416d815a05b40c5544382de1b8c1b254418e6214dc2be49f583a227d2a1fc6a302960c229e2c1d51e470d4c7914245874609149e2543da1ca3cb411291769e7b468c79e8225222150ee532861714c150e611490b6a86f17041f8536da6da1bfa791c74525951fbe1c787ee9e0f3c1c118822322213c1e85c822b23453b9e7738f0721a608948b84f07846608b48544ee79e0e3c8c1138ee6995f142427f8caea86b054c27952bf812e079c95f5433812e030aa18c5430a7a3252a17c335028a1a84184542da85a09f413b90b6a85b3e741388f66a85750ac7c782711eb150ae13e8277215150a67df826f21a9509e88891a304de3fd2a12c6190c3632f2a11c4c50a5d491ea1191f70d86491aa11c6bf0d8e47e2a10c0b91f3d507e28085071909507630b86fe89eb055427a541b8a6e2932912c6e126dd045e7ec8877244a110c9214113822e044c0de541989161582a0bc54b0a9a14d459b54158c36186456d541384ee4432a08c48309d9503e2a5854d149950362a5854d0a8a2caaa05c0b9167d502657682b31671501e00794058032030aa01c1cb072a1ccc19c83c8a7ff1cec30b86e10a6e1bea9f3c2631af54f968558f9104c644c29ebc14b27c94c9604b92c98bfe094a34cc6690d314ad62ab86150e5e071c9e492b526dd301e0e1872f0162301a69cc1c30eda1e149644b1981622c62615c0cb1633070c9e4876b01d9067e0a586a3033e1f1418348ab81be080414d48a7807e02ea36fc48309e107de02981f68dbb19049f34685852a06cc190464d8e9215fa073c60704a902d605a8a0718d60ae45038b1918d602c430a8c2a816b0484073872f1a7226f430a8557016a28ac060862301723fc44d181230382063c7a78785027621cc2ac93d70df502d64de85570c2a229c455872f038e4fec9b78829104e20ac38287070dba1b7c3bd87c30ca2215c426864f0c9a1bfc34293ff0646500c4fe89a3023e048c0a2818f02ce0c2405a80ad2649500e191834d134627440918233280306240cb8166a7ff26f406086230172063c1798fbea7fb048c0e08188a7f7071c9e44d3981ce030431182b91a714f6637086fa9a7318540598f9e985703046154d35a7b206221edc54b0aae2cea073c3bb024228bc59f81c30162155c9fd8cbb07b60c8c06086230c3634e469a8f9f05622eec1a68ad91892048c0a2818f1e9e1e043be813b0ef6059c07387591fe215640b88cb4a7f728bc59f85570162070c9e488270ca2063c0918ad8a7f3201441553f7821a0b2a9fac15509e54fce9b686f8a7e31f1c43c53ef819603245ee536f8e624dba9f6c29b03f608041ad53eba6920a6a9f4c3ed07d614a29f3c0e105354f963518306a7c720942be53e1803604da9efc78d10114f760bb81bca7770d34965870d0e1e4eea9edc42303154f663c287d08fdf05bc37187ef03154ad6415870725694f5e3708a24a64b014c2e89324a7ab011494b477f8a9e1dfa9e9c74f10694e7e0fc8297052a1c749cf53bb83f20a6c9cfc1b3063d4dd624192a082d703849ba411f823e05aa9ccc74f0fcd4e5e023934ea70f0ef49cf526f8082017e02f808aa4c7074c9c34c37821a04f2619c7330c2a4e62617d26f089d306e936835a979720644134b67a4c6062c585c7850fbd27d606580ec8f5b1eb41f8412193ea11b40904a878e8e4b92090c9f508d630cc54393bb185e4e5c61789f5150e30dc2a58c330e7615f441488270f86215c0908b0a86cf05bc1b34a87985e4e5c6198c2f13ea1cec61b854b0c2a15f4415884d0c9e18ac2308c1a824304840ea83d90e1e30dc1e982b3054a0e8c30b8b6717961bec06b8705150e0a6a1b3c38f06cd4f467cd8f9308663e5a9e7c43723054f3620c93cb8c5e113a9cfc6e906fa19b63368728a71f1d1c1ec428b8c5e0a2a9bcc6191857188c7cf4c038bd61d3c3ca4a87864607c40fc8c03150e05141844c119822110421d917c982345fc21b9190980f) (ReplayFast.packedGroup 6 0x138c08284050b0a11fa50ec5cf105e101422584e328d23a8474883ab083213f456541b980aa083c3909481036a13cc1df83bb1ad235842e784e3080a1d3441e81b90d8e0d646aa458380aa083c24c83bd0e260efc39086b90d9e1a4426482cd0b0635a46b08d510b9e138c08386611433101423f88d18ea61fca3abc5b51806208a2c1c02d00aa057403b8761102a4c2c7528e27199236421c3c499054e520438981a71d0a33b46ad802d070e133c2bf85830d2234546c44583a902133c740948302ba0efc1dd83ab0d8e0d6471d43ab959e14d456a4387854e520474287210e261b3c6ad815d07763a3435f8aa7077a2a6c56e83bd07760e1c1d58e5283031d54209849929021c6c38981a7035e1c8493b936509961b3c295857f0eae06047428e8d1d0239f42d886bf0cb6160c107948110b61e6c6c483bd077e00bc41182e527ee388a463c5b10bd6210442385838d12152c29f8cb08303069c389857f035e1c6c29587210d9e52040da84f3118e3ac475284e30b061c4c39086cf077e0eec0c048c780aa1c4c39086cf041e52040da84f3077e0eec2e788c71d5a138c202874d107a06040dcc3c1077617b45f58c5d055606e2463c5cf0b621afc2f5883d0e9a20bc202844b09c651a4748841911872b3c45fc4ff19611d5e0d387130afe06bc38d852b0e421b3c0da84f30ead22f62df82e503dd067e02a80770eba1d342e780ad080a138c75640ab854e02ac2098755099606bc38d93650a5649dc38983bf0e420f041dd86cf033e081410380190b3610bc432835d1c8a10ec71f419fa4ee1d5426593650e261c8436781a70afe06bc38d852b290206d4279819f0eaf33b467e8d0519f233d435f858b89c6160e65385351941067e107819e876338ec2718e4083732b1c6538c5d1942059439f853510fd067e05394810372069c07f819f01d238147088e0b1c3201542e784e30b621afc3ab8404833f1c4c39086cf034e15fca4081b509e60efc1dd813303030d64a3c417f8a02142450c4133943a268c27f8a2a81570a9c3aa80ab1a8209bc6a640ad8b621afc98c40ab882602ac668826f19b902ae0da80330e420a9ca4084f309320ef41df813302ba02ac107858b00aa01dc3ae87610eea160c0568101059635fa056c74d07c200cc1d883bf07820eec0968131030205fc056874b0b1222d446888bd118e100c068856d064a067a2c1c03300ee1d843ba81030b0602b4096458ba90236222c1c10303c60ef41df80770eba1d843a58775117e230c1608130815752041de83bf07820eec1028207009a006400d859b0b3a095c16980ab06aa35fc16c8d8081570574019849901563a146f18e2303c2023408181310ee21ddc3a5885907ca160c2c58e7d1b82132474640ab82ba00cc24c83e11bce078c08181310ee21dcc3a5875f015601ca6f3c3e10b9600cc7168dd903c202346f38e2709c604149dc4de78e26130c2648e29079a38cc0c286bf1495346e4c9832f132904ce24c9481077e0f0468d8207041a083c0268019003604cc0ae8033077a0efc1e08cc904c60b2c6a4c24f1bb104ce01983bd077e3a140ae813300ee16043af879503de0b8c1658e2c9a370efc1dd85cb1a363a14099820f045234ae1aa8e468267057402a83e10066126403b875d0e9a10142718ea51b7213240998e2c9a3716742cd803309320ef41e0822d1a2a346c695879910460b8c1318d3184a23762695c05500661d8c691c15d00ed346e1de83bf0599345611683bd077e057466482cd1c45332608182e32539283e32e8dc08267077417181030266208c0f785bf1d7d04ce3c987990e961ddc05681328eab52040da83bd077e1c841e083f9001e004400980290092010c0238205041a083c2cd859d0b96095c3aa842d08c213cc98d8a0f1a1234ac6918cc902ba138c2508ab4941f1c840da84f31bce34c41f08a0f011a346c1318cd0941f0f8498d8cd91bd6346c27184a10156283a408c8110f311d561de83bf05a61d5468a83e3011e34c46a48d1b1bcf378c1318d889a9333441318cd89a6335041318d489a3701541de83bf05a6346c6bb8d7f03c2040c3a5815d0eba01da68dc055077a0efc16981dd1a361d343a58405020a040c270931b1c4d346e3ae80b300e934566f382631b191d566988d091a46346c6938cc91a1a34541f081e305c6040c02a809110461d543cc54838e3606bc26484cf0a5552061df83c128f7177c036820ca8f351e436386c31d7d51e672386bf1c9551b601c82ef02b64a72a34c3bf078210a421593c38b364b1600c820c9ba317f49624dcd8d7e1a2a6e4c0190179371622992929b831afc25c868a9b7b171c267924e9b730ef41df81190ce60b4a6daca0705462f5a6d8c3bd078251ea6d6c3bd07824f0a6d4d351026135ce33482cc854f0a9c6b94da589a604ea5fec01f02790a9e5fe8da9054e0b746d88d45877a0eec1d44d118c12095a66ac3bf07760d62153c2a7041e37242da8cd51b6a00f441187990fd60fc424c84b7093a12bc25a8d451b8237146e8810f0cce4ca428d8dbd086e49346884cd59b9236b41538725077e0f041dd94691b9a36e466a808906b23694a278649181e2f2415489f29b7337242da8dad054e083c1df83bb005e208c3ca874f28f217ac2e7840d1b7151a6a3482a7047a1714a3654699b9216d46d682a7041e))) (q (q (ReplayFast.packedGroup 6 0xeeca2c82370cae35ec6c086d10c921b045fb8c6b01120aa451745838cba0ef41df83c10cf2083c1168205040e51643c880190b3617d412b8cd8830306e42c18d991c5a00f46dc81811d4a083c672458387be52042c18d891c463a240ee803d1b72060473e820f0cb612a40f787930f321e5c3f5884710da1a3466686131065160e6788db90302083c2c18d9b1d5200f4672c4a90db31eb40f745838302083c6dc85cf07be0ef41df83c10cf2364432d84a90b0608342cd859d05a6007c08682571a8235dc01d81e10bea4cfc1f8458387be0ef41df83c1009a006400d806105a633442d1886d04ae1f946bb81e10b0506061de83bf07820814103801b030119e601e81dd0b9e0f7c0f786d90f321e543f5874f07e251bc2f486790c2220ca0dcc1b919c933c6a4083bf0782387c7118d7f1c5e00f46788205041e33d44114ce5877a0f046708d7f1c5e33942cd82651a6133d610785cf0f2a1d3c2f486491bf133c6672859b077a0f0400c825704ca3762672c3bd077e0f04106801904ca3522670c3bd077e0f0416682cb0b3a300e00d820c837306e4305cd991d7609c470843b18896100a0dcc1b90762182c417ce7104e23802305d481007a182c6808e8928b208dc1078e4905ae208c3ca874f0d8e51ba305c60b141e20bc1328cd8905f0efc1e08061041a166c6014791886a00f41ef8ccd03c60ef441a87910fe21e6c417820f10460b5c132860b2626376c11b8cd8905f52041df83c1040a081ca2c804d0032166c6768cf1085a112c4174ccda9020efc1e085cb0b9e08340308cec8c171c6c1de8725077e0f04601859b0c16083400c824e98070ef41e0827104ca09446ea43b1837252041df83c11b0a33446c48d9f1b36516403085cf041e35ec10686490b3a17a441e83b1086a36321d8c3df03c6283c6bb85f5180620ca0dcc1e329020ef41df83c10372083c1168205040e36146c48d9f1b36013400c859b0b3a172c1ef82571aee17d421a8d8d085a112c41787f1180620d20dcd481076206e47318c2f9b123a2461784351cf130bea408a0f04ca378a0dcc1b91b0a366c21a8d8d0b9e0f840f18a0f1aee17d45f5878f0cb2300e3308d91077e0f0421f84431b2a3434262851b01321254217801b0b3608325f5c0310b9e01543fa87630fd6101403b838789f60fc20dcc5cf00aa00bc0dc8387077a0eec4118a9985ba0e947274811805e173c02a83bf07761fb43f387650f361d3c03a88230bd217ac16b82b90d720d646fd41b9805e173c02a83e1102221b43f287ed0fce1d343b281b894df0ae43b74811805e0ef41dd881114de110c21a8a9910460b7413283a51bb92a662e780550f261e643ca874d0ec61d3c417807700ea17a40e480cb0c92191c6174a6f805e173c02a8a6f0f321e543b1874f00ee141c2f54a6f877a0eec41182dd074a397250ec02f0b9e01541df83bb0eba1e4c41e8077104617ac1a086b906b23922408c811141e3a6421b8db11a6d283e1de83c10c12028c12b4811888610d440880970146349a408c3bd0782093a3bac6490bd10ec61de83c11cea367c76082651bea110c21a8d3d1d3a026468843878f261e643ca874d0ec606e63a7840500ee14042f540ab854e52041de83bf078202ac2c885ad0b2616542e385c5040e0834107804d0032006c030825705a60ec41f981b91b3e3b041328df483730ef41df82d30782095c0dc8d7f1bb2099471741b9877a0efc16981b50e261c840f1865d09e61b3c98d877503720e1c24f8e7c83731afc1de83c104ae173c0dc85eb1aee160c41e47758cba3a146cc8ea5005e0b94271849f020e07bc408847e8eab00bc17288228b07173c1f0874d106620bc2fb85f5089610b474c43b19a0a34046768cfd19a2336467085f507c2173c35f81dd0cba4f4c2f541b98b9e17ac422879b077e0eec01793191046059417281b8870f3a146c48e231d1a00bc32e82e50d7e1a2ca2e8822848f004c1fc41b986b238720d3c15d199106062ce82d281570a9ca4081b5077a1c4c1df872107820eec3aa841309e602ac102820728ca013400c801b0b3616742e586d704ae0b4c4328ddb1c3a38ec7238ce5034e39041d886610301069e26584c91aaa392c08182e7035e067e9a8888083030f8424c84050fee1fcc3a981811aaa132ca2f8e40830307841de83c1005a040c0ae800d1532091c53740ab854e1d5420980ab0e4252040da84f309320ef438981a7077e083c0c08387033e333467e85cf0372341426484cf290633d42bf84e3020a160c35c8691059a338466886610b6a11fc2f5874f1019160e666810509c633e42e7858319c2198423f880d0fe20ffc225946919e2144c5608ca10ec3142464e4583877a0efc6b941b98b9e16c435f85eb107a21044058847035e33846dc8cf509c6041432d847e835f16c41738a0e833f0f843aa8181041e126438d8713034e06bc02a85830372067c6b48d091ade173c2d886bf0bd620f43a6882f080a112c2718d611b72130c6a8857f1aca078c32e88c7106614b42f892ce833f01541078499077e0eec016815d00ee1d843ba8815033e0d6475f815d077e0eeca3c8e472616498475288811b72040c716419f841e00b40ae80ad033e36e47198cc91b3d06e62c1820f09321c4c0d384c9099e520c2bf81b9005a01540ae80770eba1d344058a1d1d4a) (ReplayFast.packedGroup 6 0x39bc6dc8e97086634ce7598cff8ae215cc2b047538ae615dc3a98d3325a63a5c7228ebd08723acc6b78e47082633fa722c5770ae61d4c69992d31d2e4e5c2098cff1c8a391c75947539c3e1d4c74b843d08763af47598e371c9735ac724c41302ba33fa3a9ce231ae63af422284131d66391c67f47518ea61d42722ce1f1c8a05742898d6b1c663a9a723ce1f09a205746b54e459c3e1c442b885750e3e15cc3678761117e32823b0c5710aea15cc28087609c83018c9704e3f899236523c7c5910f1d38ee2b8857309a6156a71bc5c526c938ce2658d909c5f15d42b98577085610a400f85a3092d38b6268855c9c5315cc2bb80a30c1210c2713c66905a1387e2b98e1f0ae21582708c5710ae6291420c8e10948b15c42bb8a449c4715cc2bb842b085200442c983f88e071c0c2be4a45955e13f45594a3f8ae615dc5228419147d387e7598e1d8ae215cc7024e138512384a6fdc5710ae637ea70cc5750ae63632708cacb09fa2b3a705cad715061a0456a4e059aa23814565854f15a1381629c854315ad37ee55b8ab90a7229026fccdb91d2d0a2e068828a9beb15d455a4deba5ee04b26f3c7230e22195a6dcc5730aee4b4c6b98d3308863af26bbd3bd0df135a66bb8d690d7236262e192f90b4618926b4cdb91bc6362469985b31ad1378e24c849d1b2234b26c4cd891a6535de6998d3f096a1afc6bb4ddd8aea15cc32c865b1a5a376e08784969aef16cc6c48d699ad2210c3f58d7707e136e669987110e3e342c6dc8d3f0d9e1afc09082fb1a1d36e66858d33096e36e435c803b0b660fc43f3874f1b1235a26ecc5e70c8a187a6dccd0b1b7237640904db99a1600ec2d984b707e21fb43bc8d0b1b3e36e46ecd2f90cd234741718d0e9b7315c42ba81310a1230962808c249b3f15d42b98101020a040c6968d1d0ce6125a6ccc289250536462ba85731b213656333931e9b23043c2484d8d87da4b726c4cd0f044e34626c2c3030585360617d81ee99c317a467080749aff34949a58d129aef00f46874d738ae615dc2fe84289adf15c42b9855a9ad316cc2ba857728de34949a592711a25359621984411a51358639886fe96cf155c05881c30e5e0e6c15d93b316cd2c8e59585371645356e377817d06fd304660893d09aab3d0c81a84372061197e32f86e305893546522941b148d35363a086d68eeb08cc3ba4d4982fe04ca6a0c5b11b8134f61b082549a6f016c0fa47cd8f9a0d92698cd3105ca0b9c7694d319dae0bec7724d2b86d24c4a693c009080934562ff86249a2317f42164d0d8d1218542f34d098c1210ba682d2a1059d34063cb88471b8133f62e78055080533e6186820a83ef17440fb4cf58b9e17aa678c30d059d13d635a84f48f6300d40178ecc8f431ec43d04ced803e030a3cfc79f0f2933a601f80c299cf170c34d4ce58bfa1892670c2ad03e9337628d842a99b34b6c03b4cd58eb61fb2668c7e524e607d2666c013185f007c05e4beb87e24dcc23f4bc1877a0efc9fb476f8c2a1dba411c6c10d151eb63d688229533057c0984a1d85460ad45ea4a0f8b9e17a2433c667263520be01883f125b601d2408c5bd05e21b6601e86d88f1f166c31242a7877a0efc1e082512786093a0c0c7630cf102ae0558181054e16d42d98d84854f39b42e08d98830302ac0c082a68f131f0c3c446138b361872305c6450bd106e62fe92ce830352040c08613082906060c0947103710ec6a338b5683730efc1dd930106b236020c0c18103720ec438987210c161b3c66a467980aa01da305c7130e421b44a3c81208b071b443608120845300e40ad822910cd0ec60c081b9076201bca4084148763170ca408583076219e467645838b8619e467e43b18c160ec41158582876300f41d881ee8c1739b4a408e630b8619e4674802f0c1519e638983bf0e420f040308613041a167436b86948c17173c2e1822d03de1e543a785e90bd6191435c82d58c3a0aa62d1869483730ef41dd8ce10372361454c8e1e837333840dc8d7f0552367c1708d451b050aa60dc8ce11afe0b546c083bd0776182c6a082df0551182e2e194811b12184c6688055006236642e788110f1e1f94266874d1b22138c20242d5877a0eec16a82a9874e360a0dcc3bd07760aa40dc82dd05ae160c30585c3074e19e2408c78f0f2312641f8478f877e0f0434d859d041a003c00d813c8cf300f4a408e5b1ca638dc3098ce710220fc424c849d0d36199c72b4613846e5162305c3bd07760ea472f4583841e516410783bf077634ac113822d19b906e667081b887631e643ca87eb0e9e0fc4a37849905b71ae434b42a999c20b940dccdf904b236b46ec41818372060467083b1055236641728e2c8553338433b9481077e0eec2c18d891b3635fc32e82db055236046688613041e2f022c1cce105ca38bc1388df8876336141728e1e8303060412bc82f1b0906060dc9481030230bc30582571b3600f41d88d0128b208dc1078e4903de1b043ca874f28dd0ec601e85cf0cba078c1ef8055045a2874408874d10660fc420184bb0952112c20d8eb51d523a6428d946884af182c2e7865d03c60f7c1de83bf0782160c1548cd100aa184c1078205040e00642cd82571aee17d421a878f1b1a1fd41d8842c8c27173c0f183df086a36345078d770bea2fac3c742a98cee1c9438987210782)) (q (ReplayFast.packedGroup 6 0x179c3228622997312a404785731972343c6e892771c76363c6c384331b2d357e04b82529abb1c4438f8d5e997312a465c8d5c9abf1b5c97c4d5d9c76170c70782591a2a37ba6a7c4a9011e3a246974cb98952023c6678d431a9e32e42b98dd10b86382412c8d151bd1353e2b98dd10a62352c6a78e689ab304349264d57844e08b466f4cb9811e333c6a185130ea616d425485710aee355c03780f9082211c43228d591aba083c1138cb89abb126c3a9843318ee39942f484e3107a349e642874d1a4d35662da8d59086631dc6db8e651d1a17a26abc7530ae215d42b98577082a4d2c11e8d59174610cc5d684fd09fe355a6acc227042e369a6abc5b518ee380c6758db7044e00bc02993169aa71d943fb4c258ae215d4540ca81184a2a0a540c4fd0a122a02650c4e31941353e75184331d25305660a88329a9713346c84d439ad23482667d277095132e666f876181f24cda254c08f0ea6342c6a18cb91ada1d842544849861a0b323b0c5b50ec2356401e88490fce1d3c2e18d571a9609646a748498ae637447488d5e8ec315cc6e88d5f0b6a162c2ba93971b7a13246b38d630a26104c2068ccf1aba08b402a84e3080a2b043a68761109112a66b88d8d0ae6023c6858cb91ada37446af83e30ea6350c2da81dd0b16384c6ac803d1c8a164c2ca84a907e21f943f688330f36354a254c49909524c7c6b14e459a8600f46b88d8d0ae637446af85b51c8a3a461f88433093235bc6b34c158ae615dc20f841b182939162b98dd11abe0f8c2da81dd0b161f943f388330e9e17dc6ab8d4a9c27023c6858cb91ada35c46c685731ba2357c6a187530b161c442b8871f272e104c24c86cf199e103435f822d1aba231c7098d669aaf16d42c585ff1c8a182c3104d538bee352c04b82551c8a07bc17282f71aae354a65cc08f1a1615cc2bb8e971a86077474c8cb91ae236343a9858b0b6a0f8c41a874f011e342c74887531a8616d42c585710aee11c435f86450bcd02662b98577013210c274cc5f30bea357c7148d4a9d23162c07c8ccf0eea353a65cc08f1a163a446ac8dbd1ace34cc65c4e918ae615dc7484e97a5a6357a6abc3691aad3a4696984351abd36362ba85730cb619746b18d8d1aa53a3e35f86889a1b21546864e8d89c620f43a692b09d1335a471b8d209d0f0b3c1c04e859d36144c7554cb98872357a45fc5351971023e0478d73117d37ce2628d94917f22fc0478e291be63a141358de08c1f183c2f34e85888622fa725d399261d37ce05387110e46195c0dd8571035215dc2098e4a9b3b1a0c64c48bf9b3a023c45f8df29cf315d42bb85d10b9e398a6f9ce291be539d600f81369be709f41318df2917f35cc047ce7504de023c45f8e751cf2382421e8e169cf338dc1378e789cfb043409b4df19be22af273ace751b3a023c45f8e7d086e363a740d39907e139f671b8d869ceb39d46b7808e9cf3380c21b8e089c3f387c3f34e75811e22fc268843d0886399a738c041264604f2737c5d100a608840fa4e6d8aea15dc02a80531cc73a2c9a58dce9cbf17fc12a4e57898e3642723c5f7106538c62e885cf1a8f35d49a58d8a917f023c6af8d47117e1d4c388871f1bf235c46b786cf0d7e384e2618e5d09c6358a6fcc5710ae6133c2ad4d479aba351c2068d589a8f10dc6af48bf886e3562047c08f1c8d162e2ba85770ba2173c6a3934b1ab9023e0478df9117e10ec3a98e9f1c261afc2c54e138e221c7c367458b9c663a4c2b885750ae610342c58e7a9bb715d42bb85d10b9e36fc9a58e7a9bb34f7c2274c778aea15dc2e885cf148b36dc9a58e649187089c70148bf811e37e43a987110e3e1b3c5228e671cee1afc63b8db7118617440ef86bf0b620f8c2898e690dea22fc32c88350e9e17ac10b8d8698ef39dc35f84b10b620f8c2ba85730aee4d2c73285cf1186144c73483ed25ba1bd471088bf0cb2078c41988550d160b946c348c38ae215d42b988c319412916220808e943315d42bb8dd326963a3a45fc5710aea15dc2108c7d18ee13fc52246f58aea15cc6ed4479897616cc2ba857307da4b7408784970cb2168c2ca86890d161bd423c82e51bb238c223cc5b31bb23672047cdf90ea63a5475c808f1cae286470987531d7216c4388871f1c663a8c36786bf1c920f8c2b885750ae615dc72e84e31d064d2c2078dc719f6077c02982210bd620f4421874b0ec611e445f80769cbb15d42b985771942106463b4a19893239240008003006e00ac7358cfb1c66103c7518e830cb6138c50c4e579d2a395c7098e5b80924d3a72bc43d1d6d394e1378e0e9c9315d42bb85d10b9e371c9a58e829bf3391c93b8df91c92384a725c0ff08e1392621d8df99bf23a52723cd670876357a722c2271a9d387e3a785e69c2710dc7354df98882399a699c5730aee4b4a642c74d101611fc23e858508320ffa3a9cd330ea639bc2198df88ea732143a98e1f09aa392a6f8cdcb0ae215d464484ff1925372e2b885751ad71424a0f4c858ea632147378dcb24ee35aa6e5cc851cde392470f4c858ea63654753849d190936e602d85d5080532166dc85710aea1d4c6ca8ea7190a138c2b887530aee15d4743934b1b9615cc6468d951d4e1c8c0dd8d6f1d66144c74b8e291be20a747098be09b73387c2b885750ae613fc6418c8b0a6e156c75947538ea6) (q (ReplayFast.packedGroup 6 0xb941788cef1b5e0c3434e41b79c82362c0db8cef0f2236bc7208dbb0b06162c17884a9143219a434c8e3b1aba3994741843f1d15160e0db8cef0f2236bc72087110e3e182c732858709521a642c18a188d331c4438f85c709aa1b5c34c460b836e33bc3c88daf045616d4720803d03de1e543a7860b1afe10dc2218e7b1ae63a2a305c1b719de1e446d7822b0b6a06c42b8857701f2182c2384587836e33bc70c8e890f2236bc01c822b0b6a07bc3cc8777020a128454c41b79c8236ec03081b10e4606ec0db871f03c60afc2c38daf063a082c106820f1b164a342da82d71c5239ec1f187611432216c081803903de1e4c3cc877718ee3a243308c14984b38a473d83e3012e309263bcd9509322a62612c7b503c620cc16285f11a79216e0478d7f0f6f025c67447619b5e1c4438f86770b05161e7208d8b0b0e0b8c2da84131cca12dc3d68589844e381a2c3cdbb046e023c25487611afd06c62e585d10b9e161c71e8e411b7606c404784a91afe1edc67785891b5e08dc3b047b78b9617442e785871c7a39040d884a90f2236bc6128ccf14321354269866918ee39246ae843f1cf11e4672087b6836317442e785871c7a06c42e58dbb1ae2162e17182ef19de162c6d745878b0e08b46b845878ba2173c2c38cef0b1236bc0d88d7105c60b942548791143239e471d8e4924ee10fc63b458983620b5c6b8458790b601bc2e785d10b961c442b885750e3e15cc2bb85871b5e1b5c0b28c250d8e2af450c86690b124d2c20a84cf075639222c4c1b70e3e36ec18f92e100360b3a2c3c1b10b9e17446ac858714320bec6b845879ab206c4334858705ea35c22c3c5d10b9e38647448d59020a057401685870b12172c2ba85771b524d2c9708e451b0a36cc026801b0eba35fc3a582d1011a0da46d14da98e4606ec6dd8e55061a0b3c166801b06d24a341064d858ba2173c70c8e89020a057401685870b12172c2ba857726964b847228db3009a006c3ae874b05a20da46d180911a66376a6acc7911ae239e42e885cf0b9609c46e84cef8aea15dc6d44ccf8362173c2e8808f095235fc6b882d71ab23892612c1b105e235c2563c22d03dd208e50c8d951d111ede6dd858b846e018467c41b18ba2173c0d88e13143106c642d88230b9e17442c085850b9615d42b981b11d120fb496e8d4b1b2a1324333858b18ee125c01d810100360fc499592e10fca05746dd8cef1c4a1ed46c241b190b6208c2e785d10b9615c42ba8ac70f6e35c40d884a909aa307c27f8c1c836330940908473036e06c408e815d1c7a103c6dd8ddd061a0d3c08d83af1c591ede563885b0f6e333c6b847738ebe1dca667c5d10b9e38f442d8581005e08b40f787990eee1d8c03b8009199d1ede41185cf0ba216142e5840f1b76377411b806119f20c0c7128d71020e0b0c3db8777199f333c01c81309b0b36146ee4e2d87ce1c8c0dd815d1c7a103c0218dbb1caa079411b8061274a09e40138d7f012e4a32563ccff158d370672a934b1b652b1e5638c7708e6208c2e785d109b204746e04ac798ee216c41185cf0ba22b1c6e0c08f0f2235fc7188e78958f16042c28571020a00ec99583f10fca202c23f84ff183d216e2e785d109322b1c50c8d9510b63a2424e8c76958f173c2e8849f096212e47448e491cae12a242dc4990b9e17446ca8e890942126c0478e491b7a35fa411c5cf0ba22b1c0478d7f1b823a24411849b093a127c7248c771b7a2862411c5d10b9e37047448daf158e35c411584a9011e35fc363871f0e221b5c2c085850ae215cc3d68c771a66376c7468a191046215442d880b0f3607bc00184810a2638b47244e8d89aa37c23d6c03d0f5937065638d71095217442e78daf0d8e16042c28d4b1c66364450c8c77093200f49aa4ac78ba2173c6d786c70e3e1c4436b85750ae615dc0af88df158e04140818e8925ba36a6712934b1b552b1e2e785d11b5e057c38f87110dae1b1c2b88ad50aea2b1c27b8573159e16042c28577265631dc70885351bb639249698df91afe28640198da91b813a262ba85771b864d2c73f48238b0216144114e45a5c2013403b4e3d8aea15dc677934b19ad38c62b98577086a4b4c6ed4e138cee1c4438f947e9ba312a40478d7f1c0e0114a0292e09b5f15d42bb8e3d269636ba463c22d0ea91e462528cb90952023c3a985730b9616242c385810ba2173c6b88a191afe37446ed8e131b7636ac970804d00c6231c66b802f0eaa1e4c3cc87630fd601d407293d51b4602443a581071b8638cc6c8879118ed384e02287530aea15dc9a594330b9e1c640d883811bca0eb41308e549aff15d42bb8d7e894b023c3a985750aee12942e885cf1afe4ab42544d63a55201d2252c4a9021a32e404784a5255634fa252cd630949377611b93209ac712a4186869d0b2a168c6b186211ad311b40604d638952023c6b48d21009239f26a7d2730eb9231e10b822d19ad12966b18e1909524ab465c84a9011e1d4c38885710e3e15cc6968d4f1bba344c25282170d9e1afc4634d798b4616543124d63895232e404787530e4606ec6878da11ae2358c2ff93251af20a6a6c6c79d03e935e604b825506d2011408681e90e2206a438f830d0d3a0f642d4802703f651826b8c5750aee38c26b1c5731ba2363c6bc85f703c216c470c8d930cb60f94419883d0d7e) (ReplayFast.packedGroup 6 0x15c42ba85730aee0ffc0ac8c9d0a1605fc65285e908da083c0458419002200fc2158d291b1e09bc704417f8e2215c42ba81a90bca2e9411b80891bfa4b2c0bf82bb18b105662d9803b07e21f9c3a781590fca1d340d883ff080a015c00485090bce18ac39d857d104a200422786451016163c07c841908fa10dc696458f8ae215dc238458b836e026403185b300760fc43f3874f0fd2205408e85750ae614c426c8dcb28de162c28585351905162e03184e308ed162603183fb0829161e3348cf0836f018c1fd84150b0e15d42b9858b1cd237cc33384971b0e04040098e6b013216d401c81b70b1206dc2da81a700c202640af8e39046e022c07c8e031a42089c0c284ac8b17161c04c8063034e15d42718d87036e162c0af8e39046e230c5af458b8b6a041401c8589918651ca2c3c0630e461c442ba8573011e12a465c8d211a9639cc73484e30b0e134c7358d331cce144c70186570c92327a2c3ce730e461c442b885751c06195c3248ca5158a141464345838cd21a52256c039253e07ba252cb231649128e6a18d3a88f30da418e44779b26089c7064247825a4c2c3628171038e1d649f141a78aea15cc2518dbf08ee36dc2d984ad0932069c1f692dd1b56160c1f887e90fce211c3a78247095206bc6e98df30949091e0d88e57099a371c6e9824708f1160e01e8d74834f370c2c181a71a25160e03184e3095a126423b8db70b660fec20a84a31b7e06c42b8857701f210d42388dcf0c8a349c3f2883d07e2179c01d8cb9048d12b623b8db7094636fc6b784a58866371a0d3c4771b6e128c0d34477894636fc03187110e3e129468984ad1b8e36f423b44ad894a344c2518dbf095a4e5c21c8dce895b128c6df80630e221c7c20984ad1c6613546e186cf048e138c72e44ad99ae018c2ba85730952057425684c91b86138c2898ac0895b1c442b8871f0ae61b3c12383aa894b128c6df808f094a371c209818519ae057451f44a5894636fc03187110e3e37e423bcd6f0d9e091c26184771cb9128e03183e1036238a46d181e11a66344c0478099094635cc6e785af0bea129471184cf0986374c6e1810509c6196c253c58f08fd12966b98dcf1a66344c2218db6894734cc689808f1b8e128c6db8d330882344a251cdc70ae215cc6998d13030a104c66b849182ba354223bc4e31b851086081865d251e06ba123c6bf1ba506de39381bb05f60bd417782e3036e374c7308e4d1c6a018411b830d19f216742c341b785c60bbc17a84131b6e394471c8e21046e19a439181bb00c20c3410282cd06d24a3204cc099036e12dc25c8e76836f128404c84991b2a12dc7344099813212642ca931f0b8e35bc0db40998826126403185750ae602649278421048e1242210c42119ee12b46fc8d068843047476284210942364a210c055036216d4116815d0cf24c643ae874d09f210120dbc1b71d7212b475141b7897e129c7574099893202646ca84b309723ae204cc4b309423a8a031c0630131069e21b8dbe813315d42bb8d4680c7026450c842100c638f401785b504e2069c0db8ac7118e0bec1788cef094a36ba0dbc0991432018c71e822d0b6a06c43ca874f2511069e2ba85771cc5026621081a71d120f940318e3d005e08b42da81b1013212a42518cb9036e1354305886d0fda1f9c3b2874f0bd21dd415c8e6d00e910862ba85771c0e4d2c6d341b78132018c71e822d0952128c65c85750aee06dc9a59277082906de39187110cae08f46e78649173902660db80631c7a08b42c1946d1b5e069c74483e5005e16d40ee81b10ae215d42b9857702ba3324a398cef05ea19a42c4934b1b4e08f41378a5d14ae297c52d8d7f09fa11dc2f5883d106617c421080988b1316246dd858b1c0d069e0318e3d005e08b42ba857307da4b746778699143236546a58499034e12a234cc5750ae60fb496e8cef00c638f411687550f2e211c0d780631c7a08b42ba857307da4b7467787550f2e211c172865d0b6a128c6e64099813236fa305c5750aee2912251c4a90ae215d42b9857709323644744860b26961a6473284a30aba3a0a34cc4a90932364474492770d31182e25484991b223a243058699893e2862305c4a909323644744808f1afe15c42b9860b1b6e128c2ae8dc68c1712642e3924e8b07041408185831d1219cc67745898aea15dc6e04229845a16d4177946d001208a20dbc4990972128441140638822381c20884131cca362c03181b70b3609bc6bf80991cf6162465c84351d1516262088d8b044e104c73285891caa16d46dd81b70b3a12dc3d682ef05c636bc677858b84b20c3416683691bc916262088d8b04da381a2c3c2cd06d20a622c1c5750ae6040408284971d11018e0db85a10b3e166c0d887110aea1c7c2bb8a190b62161c2c1934b081e018c3678db70d7e12d46f8858b023a16246ba8cef007a0b949aa458b943212d42c385750ae612a426e803b25ba4d541738cee8b130f7c04784a91afe35d4020810d0132077401e80271b7e0fc404b87e51c8e368a2c3c5750ae6196c32e8e8925ba33ba2c1cd8b03ba36ec0308a190b6206dc2d0859f0b3a166c0d885870b12023c2548d7f00821bd42c180991d1239ec1f288330bee379404b8027020204346128cee8b13362c50c82fb007216c470382271a0207ba2c3c83d0b1216c40d892888b07))))) (q (q (q (ReplayFast.packedGroup 6 0x420a6e7c1270d06420c32490849b9b049c3418300955b1c3c38e86d690b7216c556405d8e4a1c8c01f808b00ba4d7a6e4c00f1b91372e1b484a2985f01146174dc78f461fd49584dc38626082a6e0c43d089d36fe04a80c29b77444484985d10822104c87d90f300b61eb43d192730fea20f49588501261d36de02a882e9b6750bca2983c89b5f435432490d28587197408182c3266a0fc26d5c36f013e4ed26d4c36f04a9369e3928723059e0b341b58111037935c66b88d649b47025c14a4d958e4a1c8c94a4d659aca36460d980fe9b0b4c5403a4d7f83aa4b2a6bac64108e135c62c985911a2650cc6a54c2f985e04da6b7c41924853576387871d0d9d353e11992fc998b33146ae8d4e9acb164c2c887251a0203fc3aa80d70c85357613a90e29ab33564877843921d5356621a843f2201354615a82b1170d353e66291109a97035c14a4d478c3630d269ecc6d18d61a046074d33856e0a945eb4d1f97760adc5c44d1d851e190a662c593198a347c13a825f198e347484d4d279a4e43ac21e8f5c9a4f110c21a8f609a3f33142c990e5198e096c8518d1d812e094c147823d007e022405f4d1388c2190a680c1a1035a03fa67dc37f02f2030a662ccc50c92335c10e827504be4234651909a998b3314872821d2126328c12d90a299df00c4670c0531cde353c03a4cc5998a439266bc61b1779332622a92ce998b33243878cc4999f19749714cc999920e7c1d18b08999330d41ce8b40998f331c13a82731ed1331e7ad827721c9328e2c985911945331615b82b919860f640ea89d30746269a661cb8b07462b8a653c0530fca1fb43f392730eca1d3c6704ca3851e082400c8252993f0a3c1284c9d81be4fb2641c537244931de01c8cc8987f50b4a134c258e5e50723bfc38b0efd3056a2c910497d70b9c61f4ba3896a29722c7d33b0b1d11de29c8476958f16d45634b2f8b664d72210c2e708412cb629c9430964703449e6417382e64ec243fc747259505460a8887e83ef08840fb47b1807a1ec2561c38f288521b61ef886c8fc71cfc3f14aad9dce088c1188eee953312dc1f84a5d8b7a0fc2522c51b085d017604b805d00c249249da824e947f1ad49fa4a198d420c1a46ac09701264a32469c57d27f21142463c73b0c2a4db49fd48c38e3a1c5c33a933880cf019c0de487f83fe0c7a42dc06f1dce08be11782352871208e25d84c120fd12b608184ac8f5b17440fa47918f220b9417190708f23411c17d91c28eeb1dd48ec82fb20951dd617282e321051d8633682d08eab15dc06c81bc8d33234c46a85aa8c9b07140e781cb131518e652581271651182e30586391812048c54f46398256049453e460b947a2c040938b128beb07240e68a2a8b1f495c56a925709f6329a2c5c2c105fd162631c85aa8acf1cfc43f450f8c2e1cbc327450d83b21932251c09704a912462b993dc88ef05c4123c1c7031506de197832d15a905663a68833083633f202cce9f1c5237da02bc0571c7e056402c8df91d4501660ac806300b2015c0d884e30aea37e493b84a9036e104c67d815d148506de6978033016206dc2098cfa836f01540ae84051aa601ca0d4c15d1585056603185710aea15cc0ac84e3034e15342a08c9c834f15c42ba8573165a14d4597415980b2015c71f8d2d011e06142b885730826124467b405980ae104c02b80631c7e36f493b84a902b233dc016815d00b2069c6998e931c221ae46c984770b6a4c620d3c4a90ae215d42b98413034e33da0acce3f1b7a49dc02c84a91a66138c20985710aea15cc0ac8cf3034f05745608535158505662b885750ae6144c04ccc9d0a96328a02cc4a91a6615d42b985771d463a54271841319f6057456084191559015e04c80570952352c04781b70b66018c02c8d1d1a5a343c6f18661020e138c01e8bea8203138ca35409980ae12a404781b7034e47c418680590b6606c46878d1f1bc600f411586c71c960fc202cc06307f6015c65c841501f21c8c38885710aee195c238405782b206dc04c80630b6600ec1f887e9102a1fb43bc87e510161d340d88567020214c46f981a9080a143c286800900b2015c362812d038e15f4412824708ee11f40b887591986089c66242478a6206dc04c80630b6600ec1f887e9102a0564287850d0fda1de40d887e50e9a1014004812d26561b1c02b80591be616240d385750ace15cc2518e43198e091c56044a38cee15d42b9823717464f245d541a9820237cc0ac8589036e026403185b300760fc43f3874f034e06c42b884e308ee4c3c36384fd1c8608dc52f410182b206dc04c80630b6600ec1f887e70e9e04742b885750202128c26c8ab51572138c27e81a8894715d42b9817f8cce125a080c159036e026403185b3023a15d4080932b02fe386426c8ab51bf6138c751417f9c3a38ac1718d9682b3069c2c481b7013216cc01d83f10fce1d3c2ba857302b237cc33384970026057c0bf84a301f238bc608417f80c216cc0d8808b041e4c3c2f485090a0205fa251c1b7013215d42d9803b07e21f9c3a781b10ae2128c2f385090a0211b465244a38b1203e40db81591be61924251826f1c5e35946cb4159836e026403185b300760fc43f3874f02b2140427181a988ee51ba0acc58b02be069c2c48061036e026403185b300760fc43f3874f0fd220543f2874d0362) (ReplayFast.packedGroup 6 0x36e6a1590d48f7721f46b281d707ee05a4651884f0f7536be02e870f1caa36366bf80c09a9f26a44c7812313a9347e68f812118020cd45424d1f9a3e0d041948a909a3f31241938ad899a30ae415989c8940b281415b82b9054a27623ddccd11a9e216c3dd4cd1856e0acc6d78b6b14aa0c9c5ac4c1b80d2082a3ddca61170e0cb45b943879a3e0abc1598c6a82d338b4721405d82d2017404483868f431e8415e475b80b61eb2248d0fd20120b9c860438782d2017411b820f198a164c2d6859108220e1c61f8a1b0b9e393402d8491079e1eec321844b1b721fdc3a6875b107a07d41528a0e8f77016c61f85cf0b2a16b43928723050e07d43d192730fea20f495885eb141e1384271850109fa13e415c8e450c9244244cf89990522044c24b85590a19124602d85cf0b5a12445028a0f050e3632248c2b705720a943248dbb13290e1e0b4805d0826021c2088237041e164c2d68591185e4a5c60d87bb1bb6173c6688a0f107a210c3a687eb0922190c70e844b07fe001c1c34cd19bb6173c1528e571c8200ec25b909307e2016c66847bb8f7643ca60dd09f04be43ea5eacbf9054628c25d3c095017512465ea829481fb28bc15a8c6a81eb3994879405d998a05a439287230822017407e80f901ea30fc72a8e63010a11ac03f841308c20d6c51f8e69174e08742488c1b037a0c4c7264c1b82f20eb2248c5970b261c9460d8027085a12447244e69987e391432492931cc1399613b8f5c9cc703e461f80f50b26164438b87230e1e0d3c60a846b082611846ae86430d260a549498e631cba08748498f510886423a731c6491cc343cc7b48437220539465308bbd19ae2ed45d781cd1905286e7af827721f501760b48411198a104c2e4805d1435393684982771ea1286e4ef828706b628fc7288d51174e0ac450d89a10a0228ba5d3ca61177614045d34d51987e0ae41598e450c9226346518dba80bb277c43e87170e461c3c1a78693182a39c402e8c3f0d26354473089cf16ca2bbc72680af1e7d3986158821d13e6284c4dd812b1ff539765308b9d0a0a2ed26a8c2b90566395c4e1898d0246269a4efc9df05720a9415989c090fb354443e82b70572271a728c03f265a01725eac0db017d1eee12f909c87ef2f5415b82a505662d220b4c7bb198a164c2c8816908c2190c1fb8d59a5720eba1fbc23d0b2616441fb84610c860a3c0fc80d708d6165407d92cf075e0d4c6d38d5907e638e67128ad9192e141465d43f7847a16542c9859108d6118432180d703f20a3c7228e4101f64b3c88883af06a6369c8658d590b8e0fdc88a8d950d7e395c17381209ab31c5c6ac83ad0ac237e60be838088b3011c6df41698f76164c2c88d1302d21eec1918cc50b2e164c2c887250e2e1c8c32080d708d6353c1e792b9259e38e46fc8ca31b5635c40de800f008e116420a84e70a5e39262b08d589c7319042c980d7064611ac6a792b9259e0f3c07285970b221c943918bb51c7236ac6b881bd001e011c22c85c91ab215940aa869306b538e614383c3057a1ecc3b183cf0b221c5c391870f0e3a328c6e18e39052636fc0078029041601ec1a78e478a122eea6a7c3831c7a0abc6fc8ca31a9e186c6364e3d970e2ed43f1873f03a61f7c416857d0a962ef26accd59220643cc219910c9a9f353c8884df99c7208cc6edce3d22212f565ea8b8705422d42255c06d0411061e76f821d1ddd05a63dd80e5198a0e0c2cb85930b221c9438b8723056611ac230864301ae05a41e792b9259e061c6d58d71037a003c023804508b2172420a84e702aa14bc1ad85610d2612ac5cccb99171a2e849ce8ae6830f0acc2d685910e4a1c8c6518dc31c7239040de8dbf0052011c02290f31cae057454c92db00f505a615982a5056e03942d68b850c32444477881692126174473780530f4649cc3b1883d00f214242f54169856e0acc30c8ef10e76164438b87230e1e1c746518dc31c8a029c07d829302d22b8c2a6818702ba29526e1c0691b85373602380c28f7733146ed8323070637e4723823d03e239541a6835313e626844fd8a2f285e1f043dd8dcd14260fcc2e486770602048c4dd4e479bb6273c0608e469bf3376c2c985911ca208f472a83531bf21174060864325320a3c0748e489bf335d46fc4e55875e3312728c2b11bb603040598cd71ed139363498a61024e2e726edc5930b22393411e8e5506a6376c22e8e510c85395e80786492021395615282b9056e2764728c28f01823912726c2b30572030430c8f690172269a724cf5304be3da2723cc3f04664a62722cc3f0c92390e851825d1ed139063248e3d84be42826d1c0db1b4538ee5ce82b114251e762e88e6f0f3a17a271ccef11c63097c7704e2d84ee097c7a94e299a623bca6d9c739039636ca62dcc65154a13fc62d4e259c4a2b4c2818aba9c4b14242838c909b3b1a046ce4dab835a36ac14a40b5816a3302710c17d0759277e71089cf053e277a710c2a305622d4270ec9a1054629d2709c9f305462f22708c36b05a137f63de87809bf7303c1508bc89bf30a8c50ecbf714ea14245f84a05943a281415089de9bef14244d04bd5855e0a7c5ea4d519aa221f44e74df3944e186405c8df188323f9a6f1d39d144927be9ce89ee9bb70a9415c8d7513c2263c28489dc9ba714240904dd18a122f4a411d0691046)) (q (ReplayFast.packedGroup 6 0x1e4424841f5a052096480940dd8246063202ec59903ea0374044805c8ebf365415282b714d101763d0859900ba0964138826d01ba03940fa820f0b2a08f40f88d1301ae0a3c0fc8b7d1f1245348ac802f00f61d7c3ca8ac7194607546d38ce1118d328e651823c9b2b2a941508a74993f36ac0de47a18b32017412c827101ba07d4044823d03e2344c06b828f16fa3e2464f81d519c21e8264fc59900ba09c40fa80dd011208f412c8c9f1a2536362e787569a27166406e85930b22344a643c4ff190d35c66d180c28feb1fd45074d6f80aa35966c28a0e9a6f4a440ab4ce1808a3652651c25904e2327e136828f075e45323adc3c306b111e608a81bc881f47cc7df8fb3086a3eda06ec1f500ba1c3c0608f891b86327c06e823b08f20a3c0d192cb14090376138826f041e1d6c6e18c3f1f12327c04385930b5a16443928723046e3dcc2e885e9107a210c93987eb081e0a1c1518643140a094c70e83cf01ba384c94a89bb02463d3a207c26f04e20a4c9438fdf081e3f6c1f88499096e04ec7a74c9f8b26164411e8241051e2814129834d25891fd641e927305251e8e01e80351fb50c7e0aa831e8eb7164c2c8826d04e23e2413782a505721d6c1478643131e11744d489d513c627740e08e488eb730fc10785ad047a3dcc20884130ba23f7c7ed875b00b600f43d192730fea1fac41e8e4308092e463f583f109f64ac2463c8c7204d2df6781828f1df1231e171913e8f430574813476b8ed603aa149c5d51a6d07d602e85ad1b960a4c46381d51aca10441388f8904de328c7ef8f730baa016c10887a1054a07d420987a324e630fc7ed87f50fd620f42f5803d07e213e495847a184de09c47c48ca31ee608440ea8d6508223f7c02d85d50e1e0f641c183c301ca164c2c887a1050e190c128846506d22ed45de8aef16ca3eb40e382e319891e863d081f4918f0a4c6e5805d0e2e09b41388f8904de370c1fb8ca30c8236ac7b9929304223f9c4638b87172210645d7852d0a6211ac5da8e3d03a61cfc2be882710ae2df46ae8ff90d862eea5bec5310cee35845de48c784de09c47c483f70c824a4c7f38211050e1c5c15b8b7d08322e0c297852d187e08442358b8501ca231c94c841314aa172428284c516fd231e0178ce08cbf07141cd88628527372c02e859104e2096446382930422089472a8c9f0b2616446af93a522310a4e6e5846b118e372c02e85930b220a4c689870f03aa0f646bf83c304b209c407285930b221c5c1438641057a4b3c5c88b650f6607b43b18aef1c9a01146c68d6f193e197a6b7caef09460dbc6b785652846158232fcf03204e048c03d4293918e017412c827104da372c2c98591054a344c2c88c9f0e1e07541ec8d7f01ca164c2d682931a9635c42518369005201147328e691db6197c78f4e698b5a014c03a875d0ebe49cc3ca87ad03de475c17190809ccb406c892865f85c6040c5b181ef15c22da43c981c727461ed432f42938b2207c465182931caa36fc007804519f2409c89f82e302ba2942463cdcb08d6231a6b7c52d1ade2eba731c17127b64f626b7c5411add39460ae905c918f01744638e51055e07ac6074e559e06328c77c4e5180ba231c13680a7170e2ed457781d30e7e15342be8e3d104e19440c682ef16c9231e138826d014e0adc1598b8515c61cec0e3854d0afa209c3fe844907de172433b88c7171539360618dbf012e0a4c6a54d319a623b741718f20993f1c3c0ea8d7f007e030c6df809705264d7a439ce210a5906360c68191031d2186340872f0f021e14430887326221bfc3828c9e9c93048c6624e4590e64f626e5c05d0182372c10882711f1209bc6518f729b97277c43e8dcb1c8a09b41388f8904de370c6518dab0f762bbc38b8a6102463d3c09d84cd09a614ac2868e509c8b372c2e389df050e16b41388f8904de0ae461f8fdb194600f47b98cef0ba24a642088fdf00b61eb43d192730fea1fac41e92b11c870fc427c930e9bb7070c2a793fb198a20a441380e90ef61944a004dcb9b861eec1388f8904de372c1b48ff905ca3eb26e5c5950b2609c47c4826f04aa3fe400f82e505a23eb23ddc7bb16c9370e136827104de3f3a149c7170e461c3c38e8dc3052536ee2a788c69b1b363417d82e322b6372c8ed4d8da10a409c17284a306d24132662c54f27f61fe40c74c9f8c921b2250dc2b113e51eee15c89c28eff0acc15c89a681ef1cc43bf405d8e1e331402e87bb01ee286c96581a31b1a05a411d84798b26164438e8061051e327c23c820c9b7332ec56c8cab89fe32aa68fcdbb0572347a6c6c70f1b19286e07b87bb0112017407b8a050e1e1c7411d828f1bb6286c36b86c71b5f03f46a8c2b70572281a50dd0d50463097c84c408382ea020a07bc7bb00ba1c3c07b8a1b26d235fc4ef8db9050e1c3c38e8c3f1aa208c45308bb50a121b5c5dd4a1b87ee190414385ad0e1e1c740b48c3f1b72328c1188e4d0ba2104450d805b0f5a49cc41e8daf0b8e1b4492d86c1070d36be61f8e690bd103de3dd805d0e1e36bc01f92cb1afe4ba407b4daf8f7603e443e42198462086484847bb80ba33146d782410f7539065fb82a3145d36ee6dd8e4113220ca44c94e41866a0d044f24dbb93fa048419389a28f7736ec3dd4e2d93a20ae45dd4dbb8e1e35fc4ef864126d211c23ddc2410f75) (ReplayFast.packedGroup 6 0x14246e148a9856e0ae46ca48a38c6e228c45489a105622982454c6370a1238b2451c6371c5a1424752488391920cd449346858d0a220c02e9071261a0f9c1f480890829220e31b805d11064c3445188a891b7224419a8884914718dc45148a9930a0ae445648a39146142446e48a3857214244424883910622a244ac89511460ad44a44895856e0ae444a48a993060ae445448839106142446d48838572142444148ff91fe252c15a88a491ff0adc15c88968d0b18dc02e868520e24c3450d8985056623fa50dc63714351a1602e86371c5a1a14668930d1437142450d4cd18c6e21f438781e703ca0a540d2835b25951a1631b871d19a21a149868a1b09fe227415c896c8d0b079c0f281e90d09286e46e82b311651eee3dd82b314351dfe3bf8e829c5b38b47344cd18e3a055466884f507d24c340f281e90641334631d863f0e3a0fb4847930d03ca0c8240cce9d05660ae44e946e599a238ea321c59d0b46190a0b9c56f02e61b9440c51d9834613c289fc7170e3a0b2489f8320a3af1214278515b8a9a15f27b4c5551ed1456627684c9082944fe0d58380884705c421193d8a24b15642bf431b83ca07a418d51198c06357a41dc3ef0829206640c883a9a6b2b0c1c7816f1a6944362fc86208c7b0d346bf45898c7a16223dec7db0f7a0bfa83dd07b093a41aa882c0170046030a881c1f902aa4a843398320a1f707e487d50fd87da0fa427650fb82aa0c84950908f83d20fb433985aaa1070d349dd884f83f2213a3c8c7911a6142061aa86d2a0ff102c20a507183ce07946a55069890a13b2826c48525413b7e76f82a317a5231e0e98393118d412e82582b1053e2782825cb5305462742814c61b1d69406e20c8dd8a02f38842974ffb867204827fbc09b04a53f9e2848bbe95cf049c5734fad83e6405a57ac127024a2bd27c4c67f0d0229fa7bcc6e102e23da637c84238846062277ccef917ca3cc634381209e3f1a1c8424f038d0219fc5ae4ef98d0219fc5e24ef787320d1c4314ef38b861b3a06ec0b901b935865f9872d0d023b7457d418f844e084477b405d831e11b402e421b8466086c112909093ab33a40b448b784b23c0a180c0b90746049476041699f1205a20c7c18f08d201720c7c05d0c6e0c0445b818f054227520c7c18f0602279c45bc301031e017431b8edf13b2358415088b713c535860e68a090e1e1c741cf87310c36152c2be882710ae04a46b08a070cee1b3a76fca0315ef0a844ee49d9931e0a844ca48b78e7e072c2a5934528050c060c7805d0c6e0c0415a82a317850c060c7805d0c6e0ad41518a6917a62f644e38af6831f0c044ec88b70242017423488b7031e264428489f0916f017418089d9031e22dc2348a2b134617d44de80b9169228ca45bc05d08d222da4d6c9ad1dbb02e40918ec0916f063c45b899f13163b6e39b81c70a9a15f441388570252269245bc18f116d29ae1b48250916f14244dc80b902463b5c51648b582463b5a0c7c2a300ba0c0431b818f116a276453b48b58546017431b818f14ce0c04107811f02db11a4539411f8c6a18dc53588b5116e18a439b8a3703a2032c059839d0a9a234c2be882710561944313816d023e03aa0c7c2a3060201740c78edb08d218dc4ec8bf29db7063c151805d0c6e3b6c2348bc69db7063c15180b300ba18dc76d846915f53b6e0918ed708d22fd276bc39d0e5a1a04760c61b0aae063421186fe831f0a8c180805d0a123b040c789d90241063e0e482a3015e2d240c74ec18c6e276457f4b4982463b5a0c7c63713b22fea094c737073e186c340854b0dfd047e02a818f023e04a43a5875d0cf12766387871d06a61b5a4e3c1c9024602c476b49c196922704157829f13b127065a489c10542271a5a4c2b1056a0a8c5a44e4982aa0c82180c05d0c6e11a476986371c920ac40f5829f131e277419e89a9039a1c3c38e839d024602e42a6818f0f0219443de8827060215f433b87371d81392631b8edb139a39244e94edb85462d3c7248b549daf0e846624ed39da60ac414f89d49da7270c1518b449d831b3c4f04e49873e39244c689a7039a048c05c8cc49c930e7c15181d1149e2b7c0598e489d7f2d5415189d29d7b14244c64ebb8166269a75ac7370d023aa2759ca75053e2982758c46b15a53ab615982a5149d3a861ce8ea09d53153c9fd83a126d93a9e6d193b49d4b0acc15c898c9d431a046dd4e839d062bba74ecbbd056228c274cce9d1d322c2274ec123024a308274cc127164d3a5e28089ca9d2b09bc7fb4e91a67a15f2746c2a505722752368c34f0da13a26852825d1ed53a0e15889ba975f2ed45d78bbc9cf30ae44e64e71839a07244e64e2d856638b23c8c233044a1e42735c50916491dd63ba87918f22390c8894e2989fe2ea26a9c05528ee354c03a4d319a6238a2734cbbb056228ba50dca1b0f7539967328f5904b23de2732c26f04ba42625f8ca2905462fc272ac9bb05462bf2726c25d1eb9390e17382fb219138f615282b913c1275e15282b913ad372e15c82a513b9371e6e382928d470edc35193f1287d18e609186389b872a9415a89a098930d1c1968c4880bb188c02e4da786b208ea6cac50913292ebe6418bae9a2743c41128f309947051450c4b7d9712142452a438d838e0e349c248c78a9a4d9a3d0c73f26cd1e463ba900e8923))) (q (q (ReplayFast.packedGroup 6 0x190455783830c761c5c04492b919924e743848aca870f065405a830100ba18dc886846b1506291c705838715710c0631b8301016a0654569864100ba18ec8868adb07fa29244d080af1562143406085590c362b342148df087fb2b645428adb0d0201748868a4915760e1e09583fc860302d40ca805d0572267c97683830c82265c4c58637221a269430b83010a1a15649ce899c8603268c4c889a50d02262c4cc813b0d2e04ac84240b58c6e0654180838719764bb405a8637032a11ac65d48a99982048464b868707f902d61c183c301690e1e454846b11520c0409082b3032a2edc59d81230c6e017488681d501ae022495c823d19c20e1a454c2b90602065402e8a2b25da0e0c4de8121024619045058637221a28cc30b88a90a1a15646f148a99466048450a813b0d2e3c7a439c0b91dad0c06439846b032a21cc31b8301185a2ce438781d507b20e0c4048cbc90e721cc18081950c6e22a4491850d0182156458486410c7610a431b830100ba44344f98c19186a30a405789829247141c61048a98c6e30b2445c27104de3d3a439c87321060c040ca86370c76190402e910d11164bb41c188a90a1a03042988559085225241db814512461cb44c9492394622d046408cb7019607242b7892301b9264e3408edd13762c7c59980b31307186c6f849499622202462548a980ba443474c8d9d07f9222e31b8b39197a28a4444c123073a1cb434080af1d8121ce18086371d060e7440c88098e5a22221fec13b0d2e404c138908486031c3c1fe81d51afe035c0ca888b06b6022495c8ce100ba41c404492b9220a4c3431b910d0c763324235870f03aa0f641c186410e2e50941808809160e305c618939d0e12309a404d2b90c76332438781d507b20e0c39a86410e2e18a411e81f1051e20240918b3d161e2c7434083b70d4250bc2b787c10f86215c41b86ff0dc214c44398b30860318dc02e910d0e6a1a5c4548c1f160e30c433f8300915308f46e7828f164a048c404488b87fa0654235888a914704945ae488b8e1e18f40ea83d9070618dca0482b316c61cd44448bb887fb0ff484181951116228c1db86a125da0e0c31b8735057218ec32086290a0e14343118531018222a44d589b1136626fc2b785590c321a044db86ff0dc24dc2454c2b9115227a44fb89eb0ab227ba454c2b9024622a42ac8429124e37cc50649278e6a2222454ca1702761a5c30b86812109228e97683830572279439a89ff0d0226b2445c735057227c44dc839d145a22263408edc8dcb02fc0b443fd85720acc0ca863700ba222c4448e79261a4da41ad82b90566141c28086e5209a272a1c3c28f1011065631b83fd032a0e1c56c47e389fa2b121c3c637150a292439b81c70a9a15f4413885702522b6a0cac3fd0c6e18ec31f805d0e3a06542848c6b070e228c62481210e7e0e443f187df105a07342be854b1981228e87d8caa8d0b50aca14419587fa065431b870f1afe1424342808906b6104451f8caa8d0b0654284812107fa18dc95c80a7198215ee0e68b49167d0ff60ca86850c76190438b870f05660adc1fe857b14c62acc553808903aa4ae409083d91992292c56e83831b764e741d68687159e05f455e84890a5d15ee15b857b07fa1c7402e863f0c7618dc1c388a318de443430b8c6f06b24c04090839f075e477a451d0fb09fe3172404ce57100709c412c90268af718ec0ca870f1afe1a141fe857b06b6022495c8cc903aa0f641c181210e7619d41c181cd0e2e2d0c282861719062ca459a87098912405a33ac1cd0a9a4e0406e457b8e1e0acc31e850509fe2e7c8268ba887fb0adc28483fd155229f47508a3c87fb14242bd81950d0a1c3c6bf83fd06b512160e3857d1052209c3e186510612065c12343fd81124ae4053870f03aa0f641c18d7f06461c7433a87090a0613f435080890e76503c51c8a4d1482290c34086170dfe121443784f1047a1f0c0a183fc8e131a841c1873b038e503c2be8829104e1f0c328818b032e4edc184467594f62a547508a3a8af70adc15981950d0a18ec31f805d0e3a14242bd8a5521f613f4550457b8e1e18f428184fd14b2413452d41958c6e15ec0ca8b3f145e02bc56c81d102422d2466041958af6065434286370e1e1c7428489a1056a2a9496581a30af213f471291d7158915ee0ca86850e1e1c7415c857b1aa24b2c0d189a30af2141450a91d7026515ee15c85091316264428acea11349065631b8323032a14545178ad902422cfc1ce81231bb6330228ac1950c6e37dc39b819511461a142bc85690c6e1904314871d03a214245488ab1076e1a8406584fd1c4a2b14834848507f613c422888d3028606ac40488050a621e3438492c30a2a2b320cac6850af2190438b870f0c521c7415c873b032a35444d18a0b039a04cc2828a15090a41a427883fb0356068c1ec857b0afa14c49618a25288228ca2bdc383104a209c4008857089a105c2978a2527fe28ca0cac2b9056e365439d82b911460c8c34286410e1e18a438e85091322264c4cb850309fa26644cd848520d213c41fd81430356068c1ec83830cea22a40ca857b08a2200c42b89a50d023092454c57d0a624b0c4ce9441134919d638b86290e3a20a441287c31002286422682bf082e19d42978677133a26949e4898a9147228c31b90831b5e228c84186371152) (ReplayFast.packedGroup 6 0x447a566cf1104563b8a565d0af1b6e42b255ad035207210cc8184aaf802633b253dc22d042e3bd253ac65b0d1929a67898ee304ca3bea526c0531479290e147811e947b00bc95781ee947700ec26092e2924728344914a39a16e44dc13291a2941b492c89c8261217122565068894924744c48bb826521552256491889492933f3c8a6826321c9220e00a8021018506de0db8949068e2a3a3e9c8830fa524f6497895511e624f44b986a10a8205ca4d7c73d0771220e4d78347110528de39e864e9453322427f8abc944735ac99d857b8af62ae250dc3e907ce1052506c923039607145234a0b82321372500c3ed002e0f9c01289ff826e13624fec7fd104d27e69fd92a706cd253636f8560929306dc623487982ee25223e9c94d11bd122624485648f9b180422a84288f8f1f3450c43b5876a1a8419482c110f21f1c3e9887794320d960cb8364822f3f6408b8877088a110491349f38d2a13724f7d29b09e91f363e687c093d31de4422499d8e722672493c7250e46249c9ac820c918f1cfc463476b8ed615f24f3c407147d26564f389e9140e0d044ca49e986720cec4d149e78242279c1a3899093c3278468d8347066a27e24f0ca0713460cb44fe49dd890615824edca3f06b12766284850117d126ee08784d6936315bc80d49af91060cbc46049ad858234d24cec72d18d125364a6832d126511e639287230e3a0c840de8e110e4a1c8c0888478810705e404143db933a0f6a4d4c73907910f6e1ed8cbe933b0f6c45f47e39b7226743f18ad2933b14242808ca4932f175c2054993886e41aa4a4c9490a5d260e30a936e92f719a416749498a5a122c2b2492780d203f2491c1d3038e073451e48b78346364245ac6831f122afa454d0fd2869225655181c1162922260e38cc481fb1c9438b87230e1e03f204ac6010859024e04a809303790a463928723051e0a4464f43fd87fa0a8c4e443878e4a1c8c1c38ff7254918f6007801101c5065608a836b059505b645b8ef0823f180c12940fda63a083205ac0b501fa05b408f8ead1d65047e08f846b01fa02d40b6819515b20a9453b419582da1c3c08f80fd016a1d7c31e81d507b20e0c6bf8323032a29d45338a7914e617d67508a36832b0a945488a8515a62b6c0ca8a488af713f455a41958a96186c39881c727f602e47548cc52746209c17d87050f4e0a0c144848481fb05b42fa82a101fa02d40ca8dfb18da0e7c635872d1a7a3b7458b41958e1e047c0ea83d9070601740b6910d0bea03f40ca8cc1167e048409188a9111232eca05857a9113155c06e91250efa32d44008465164631fa0cac11f08d606523e8c34116b117d605a816d01fa2bf407e80b502da2fe407e80b502da2fdc05c88b5179105b6236811f823e17d415182a51342262c0b68469133d05b62fa811f054605b44d142458a9e091449187d104ee1e141c6416d9db6264208fc0b50bea29dc4c782b914ea05b44c782b1057229d408f8a668e13276415182b514d117d605a80fd11121c247208469016a22243848895054617d45194923874623fe1229265289917d64de8a2b0bea02e45a48120912b02d407e88890e1239044f08469016a2fcc05a8bfb0e6218d45ee81c927de18a42a5861b016615f4469882710560fec3fe8627089203ac1f7806f08292226502880911120a8c150850908d2280a444c809111214244ee84691409222650282b5111211a45e948898a12202640489e1056a2f5a404c2a30542281a384c19501fa02d438484691c251c260ca84690e120a8c0ca92ed070603f451886810e5a02d476e8e548e1302d407e81950e1211a45e44709832a03f405a846925da0e0c5fc88091ca9065638481950a1211b41518a2d13e21a041cf872d1dba26e2384c50901fa02d43878bf103aa0f641c18c2d01fa32f4340872d1dba2ce233ac0a71a010ff64ed82b116950c067fe825f2021065605a83010e1e06540ea83d9070602d42848bf510122f1a0cac0b5032a0c062848afa832b14244ee8bf511122f1a07ec0b501fa0a94322805d0e1e44340ca8d3317f607541ec86170e5e0e0c09083fd17e60c0457f855701ba44943c28e4517dd0c0605a8bfb17ca3be434b830087fb04840ea83d907062fec397867515fd06560ca80b508d603f21c3c60304a10c0609d8af52109065605a82a5056e374407e82a50e1e07541ec83830a122fd46b08bc681fb38f415282b90c8a28142848dcb1d1a4bb41c189e3124e26a205ac637032a02d407e8301154a2b4c15a846b13410c0607e80b5032a0adc15c8aa308d6265207ec38708d60e1c02e8637221a0c0405a80fd07fa0ad451881cb1dee1f7c3c283990a0e284c06089bb0aae02e40c5861b02e23fc42ac8a2287fb18dc05a830100ba44346368b1701820e8c05c861b075e3f3a1c3c301016a065431b805d197625f44bd8cbd18ca4c341cc82b5055e0d1c5148bb51c4a02242808ca5209a31146d981f106b208fa180c2b7056602d40ca805d060241c42358637221a1c7458a8947170a31a41d1930d0c2e319c60683af068214048ef8c5922060d62180c05d0c6e443415c82b7016a1c746a8887d11fe225450489af261a185c1d189e7075e0d048ef850106b2440c50040b5816a065431b83011d620c041c3805d032a02d4159846b0e1e07541ec907111b2291c52f930d15ae)) (q (ReplayFast.packedGroup 6 0x1c1436d8ab70ae605f41c082bf13d229b40f983050f821e9c9bf41938c5a0acc438884d0a1d05260ea8149259a064a0cbc7471afd064e55e8697157e3e2453f81d51482064c96593690e8e2ae47508aba832729fc0c98a6d157e0524520834d14b20a7c0f5838b0f5e2aea0c9cabf0292075484192cd157a1a5c7c48a5914fe07ac55f884b07162aec88784690ac9052e2368aba82932afc425846d15761cbc54681d514820eec46688cf0746185c14082b3054a296453693c501ae2af405a8a7f0d420ca40a4868105362a5c0f888610dfe21bc3e183090326065c0a5818b010619d2425c55714810a0653f8a8d08da2aec5888a590c2e29041d1872f03d60a043d487a710e2212c2ab9392962329041d193c5157a2c4409d8a7f0d2e3e240a49179207e44ec54b82e306d245a2588cabd14fe1a0434b90ba8f5f119c2378aab15720a2c3d793fa8297050c0a58df5037927a606b8d4b251a06f431f8c1a90ef16442ce869a87170acc85d414987160522431c34f0d561b5a42fcd3703791f3e2d385990c491f1e0b391b905c641b23dcc5b316211ed630c861b19311e4e30c861b19811b262d285970c390c7e51f84ab063d191e3a083510dad0ed699c865684af095c70083b51b5a096c6ef458b88a610b21dacd451c9d0d9683d84b7094248aa0f7c1ef1b2d0d8e0748c1686c315c42bb80f908e10b16271947683df162c16281ef05fb170c68a41ef83de0b166f782591c1d07be0f78e531a5d07be75c864705f60bf41da8363012e1ee471581ef0f6a0b141b086c883df0bec01c85bf0f260d940f747b9812e0da4364ce5f0b15191e6b38e0f04de34bc04b80450185162e75b82711c1d0ed672c826d1c1d0bf6082810305f90d963a982271c1d0d8e32e865b05fb38ac70c8ea285831ccc15b8617190e04ba0ceca6115de048c5b2414986520b04371872d0d0221dc3dc886905fa1bdc0a487cf04ca0d8a0a4c6810dc61cb4160832910ee21a437b860d0df214c4350885f0d9216bc3dc858b05fa00e41b287c710c60c0c35c87c3060a2fe450c82170ba206740a483b50c52191c4f48db71b4e2a8c6ca8ad29b4f07c42868da69b6f36dc2868a5493d312cc2a7812d13d217a26dbcbb5170a36563a386568f8f0ca416087c690ef1efc3e588769b231aa4276417b8d261a442d5417782f605da6bbc7450dad35ae2d1869a9acb07541e94d61834a21fa6a8c17d0dde0df21e4cd77079134ce1f585c31a65198e65186670cc606d4278417782ee009a5fbc0111ce9109e2418bf7282213bc38a86b10356054c2d584270a5d24860be89208dcf1b9c37585aa9a7b23442004bfd80222ff2699c5fd0b5534763a08c809a370bec5634d09898e4ca2677c02d00a6348a676c10f004d33863a6883d0c32283a3d0c1d30f411e0e1df86ab0e511dee34f871d061207c414d468381463422010ce8904de09647c54015802a008405f419ba4a208320b3c68305f60b9482240eb8392048c058818d0f021e0c3bd862702ce066c0754cd1816602e44d54ccf9eca0b947d54cc98d6213ca662c3ed090e4d22073c37101cd1a0e80382e7217d19fe33f896713121a0c492467f8cfe2594340891699770a5c94680df041519fe33f8f308cd719bc3358728996f12ec260900c996b51dc9428a0e9957344494980db2519328e33286630e51327e0e183a3015e062a644c6a70d4a16aa643c7070ded03be0e780ee99031aa436740efa72203ba4d7c2bb135d2fbe3a28d7e843f3cfc1738f5680f71aa4279407980f6000403c421397de084c115821f211131fe315812e98bb176c3944c4b8e8615fa624d451004e4d24030829a84470844111912682ff137c0bf84d8891f199c24746138b22184a5f7d17117de42a2623c1c3074602bc7314c45872a1ccc6bb94029853181421447db8bf6187a3e3c19303221f1a1b2c7db0fae1f0c3e58365060d306638b870b0cad04d638587150d9d015e02b8752825f1cf49d383c6800704d4001812e982f015432485af04663592603cf9d04c644da5fdd1811f3a10dc8c94a99805a2a62156c2ad180d2bd60b48af49667180c59945b98b8216e24cec73713392fe619a8ca297ef1ab48344ba380622e8a563c02f158d0c7e35a831e8957177c2554bf38c0233225f8c56f1bb1084e88f8213216d2fbe10b911a963f1b0c36391a4945328a4649457b9ad615ea4a4c26912912bd692e8b1f24be098c7cf427f95ea12d425b903e84d309a413f8f5b04ca3dea13fc27d04fd2fa65db8ba50a02297a545ca8b268612dc24e907c96872d0c6484421a33a46848b2842120712c260308b0897bb063c7ad468f8b7a00ec26093530d1d2f5e7ce82171ed92f2606b80fe975317641034b4396862aec562c4f715892d0e2828c8694f71cec9bd864e830f061c53d4b3b9676298c27e8a5a96771424714421b843626ba59ac4fb17492cce2ec8d1c947b16d402a8a3c963f4974132925e963b2c5c79e427f84d609fc84d4b179e2608b485c4a3784364e52429c6bf199d086e4298a36831f436421b90dc830f086c0c78186962316f488945b98b7216cc8884b0f8b6a16ec2e09234961317641044affa34e130481e4afd842e1d5a57dd2c70b7e17048c24a4d844233ba10ac21514992bd68c284b9206129ee57a8f1114f63b8a57acaf526d6422257ac22d042a) (q (ReplayFast.packedGroup 6 0x458a046c47d0902111404684a68153057408283e5006602a2253c15d020a0f9424c8033081a162c054c05509c6129c2c68585080a1fdc3bc8765001a04b405480728b1746fc26791c2811b11f408283ff09021264019843d0cb609f4206808c894f0574082803300aa138c23f88b51025023686190c10c12425c0f0808d07ca0154271800d102611fa23ec481088a0ffc23e84c3099e17c424c843d08263c6478b8f2107ca041430485b70cb6103477e8f1503c23c7427185cf094d11f62098f1a87ff0ffc240847d0986111421e880f04de458a23ec44504fa431a1ffc481093210f4222810507fe471c217842d0826144422584531e3646fc02a84e308f90ffe0828481093210f4267858b082610347908f171e3a3c5432d842d0b9e138c22583ff08fd162e240849904fa10f443090c30b164302430c105087a015413e90c3085e10b42718511089611f669e847c901f218486243ff87fe2032240c43d088a1204009801f07f2164c407827d10c3431c52290c2901f203c20689fd09422182240c8d10902203c20689fd919a09f486449ef8b8e1a6a466c03302ba09f486090c500aa138ca3b81050fee22d63bc8765025a02c40394481916a1204407843d26361eac27088cc916b1204407844513de473498d84e1116927be45a84e310e310348df486f8b5e4c6c270886f0f5621c4863486f8b5e21bc86148d18902203c21e84450942218498d84e1116a1eac466d0c30b7610348e4886f90de46ea45ad0c70b7610348e98871a37e21be1168ce128ed218613e90c4830306043cc4481901e10f422285a30b2a0fe4008848109721284206886f085e21848e9851b239d21be8e28667239521862d1842d085e112c43086670a364752430c5af218a46f41168ce119f9212e2258cfc890316541fc80110b461964407843d088a212c20691d323924704522842d085e01548e7844b0a2204142718d3d0901212e407859507f200442d18659087a111413e90c7218610bc20685112182212c52290c49097041424088d10589203e209880e87ff1fc41ff480f84fa3b923fcc6670f57146c24a47a985ca0bdc17d90428f131e2417182f523651e2682f82dd209d1dbe0fc829a8e0b05143c48bf882df05bc1c7818a8df727bc95144178b2635aa1b3c991011229420ebc2891cdd065e02b8ca2831b06345538197056a268a0cbcadd03ae2b542a5818d154e0e640eb8ad5031a2a9c06b876f05361e8415793ad14c506360eb818d15ba1ea456a418d9496209c42b88250f9620a43e1876f082e268c06b928d0486048456e81d715aa1cc42a7836707422a6c30d93d90df62b3c0be818d0ede035c14d81f103aa0f0438286e1159e15cc0de814306162a4c9dd831314c635fc159874715b1063656e876f082e268c06b81210742075c56a854f104e194414d81d50e620f043d587050dc22b3c2b981bd032e02e40c641978286209c42b88290f8607c416c82e7061230945498ad90626065a3d5c3a110ae194437d86f904ee0b9c0c6441783ae2b5415c82b115b2298c5258add27f61fe456e8a4b0746153c072930721061d1c3b78477071a06345678a9b257a04840958abd0f56105c35b87af8f1e4d5a20bc5730a9e1dbc1e0866b082d1eae2a78483082f248420b93fb13fa49aa169c66d05a5075e0eb89a3057211a456c41d788de2b640eb92ed0f55075e0eb87ab856e2a9a0ebc46915b21dbc9b48c9d0e92035c946829b03ae15c41e082b314c6420c11b92b908ca2354559929301ce1ca41c18add14960eb4557939d06de2b3c0de852f09d2055a3b7c7ab0c822acc4d180cb0c6e2b643148a4b038602d49828add0e5e1dba3d5c7ab08d62b5230ec5950c391eae56e80b50c6e2b64314850f10a220b43d4d3fb14951dae30a8a7a8d430f0c090930128a919d626f8a4509b9189e267857b8b8e0fe2275c4eb08150dae1b582d288930eb41ec4447808233b21c5c0cb27550c1629a84190afa2f2c28c4193886a203a053c0a71332064c52c82b1148202bc1828ab9157e153c06085651f350a060f58ee283270a0455d8193157a1d141a98f23034a0e2c536935726ee34542e186d487170c1455c8a41014e266406482a316322afa182c28108d22aea142c0c11d910a065208193157a0a0455c81d914fe0e747918a5903d607640538999057229040578193157a1d149bf87ab0afe14c469c4281814e26641408a40818b032c06242818a9a4e2c1ce8a7e8327029c06081931576029c4cc82b9148202bc9bc419388d2029c4cc8a41038602bc55c81931056189c1408a6d0c6e15344138651071a2a5c3fe87370e8e15ec9ab860d08be111c2248aab19560fbc06584190ed62adc0378921257a139420a42818546032407641938e6e456a0a5c74707a9052617390ba814f07540a581490486035c946870f25960f6405380b514fe05ac55e8abf0d2e22d41d6884b2342064c85d414b94da029c55e8abf0d2e3e24236814a832704ec81f8a7f04c607ac1718fa114b245a4557834d2576158c16789210b464b3a0a5cabf1576185c1528623234d029e55f814b278a296453f81eb14820e840a482430776185c1598bef069e0a0443887a9050a029c0c98a6d01ae352c95c806105310a06546832314b20acc30b872f14fe07ac52083a11096052412181d50776513437d93d9152e) (ReplayFast.packedGroup 6 0x4dc28389f311d9062e123818b11ea2394298936911e64b9c41487c326d223cc4478f2311ee1424458488fa6d223cc0d288b1028a0c9c284877b1aee23da3ffd327030d0a0605d844f1be60a04458478b862a082a140c2812106239a140c8e5048e4c9c140807111c50a0647182b1050102ee22780bb1be51df62808120889305141db878b27f9070e2b788ca817702ec0c5c7470b2e16949be40bb848e02bc0118017017614c407085970b4a187c3ff908303160ae430c8f9e831702bc1f583ed12ae261c49883a3031625d44908449127e25f43718c2b101e097c4fc418b876e032c2b781c302e2062c3be8759028a23723ffc2470046005c05d85970b4a187c05787ff05723d547cf8617120207ac49247ff91fa1ffc48f4247848e228423480e11132221c457801725da0e0c45285a9004a165c2d286171126187c44d888f027e1a6c0958f1e88931d240ec8448912715649ce889e848f091c452874700461694449825526ee069422448938af20fac1f6838d92421582123c24711261cec2988887038e15f4413865101720e32123c88707da0fac490889f02e21cec29881c70afa209c328888f0a620e7405c82469bef37dc4bf873b130937de39a873712f937d62d4859707ce0fb434a84d69be7165c01185a5002e02fc31287669be31c2c1ec48c989fe22c2415d16523420b9485a47ff856202bc0f58f548ffb165c2d286248ff71d1c9ab472b9fe63cec07491a0889f113c4a3846911911c0e058816e889f113c398894e889f225c6f9853103a21c0c22789450afa209c328894f07da0fac49089370a6205bc47447039be2225a227cdf30a62225c0e880e11282032c20c872b0c1a49a43fd87ff100220ac381844e8e5703844a084191be614c444b81d111921cac2be88270ffa49ac4a7472b8e564d5a6f9c8971192008c00b80bf01c225041f58df3128a14d420c80b31fc937ce1f583ed12424fa449b88e9035a4ddc4a7824313f137be09586871ed111de4a28915074211da464c94b112e0ae40708941129618ac44b8def119237cc428864f0c2a253a6f9c0cb0eda03b46f8c0b111d137be397894e9bc70e3ca2648c983922322070c64107d20fac070845a9bbf1aa487e490987d20fac314862b08b625423b3c3e707d6045a145c9f50ece0a2a064c3e907d6032406589089bb7142427f8ddb12ca1aa44ae4ddb89fe43f44ae4dd981c24a2a484c951251624226e8c34f0d560c740d192cc9b9f16442ce83b4950f2a1c4e64dcb8e8e4e3c64392ca9a4f349c7304dc3a0ba439417d921a9b7736ec17b87889b7736ec80982e1200136ee16f82f9219925364a685649b73170c69c4db783aa4b326d3c4531a21365e710837325e52e869d78560901f153c0e3936e84471d0c36b4035806a3d8401b90ea806b00d401e8fd48433088c10c880e8de31474378486f97420846108886e97433dc41138f5088fb152c2a28ba082cf059c23e4b6b86720c9c5b54d6b8a0a27322fcc5f90bf61ca2543c2b51709265e543862290d721ac1ec448d891a265a6b3c6670d3534f674b898c9a734c342d585ff2519281e50382af13a133862818ce09a6f3a64524812b150934be3f182b3153d34362fc85ff271933b652f8bb70a0e2e6a670ca590a122e7a652cfe714c92c4636e809516210aa62c982a8990f039c1e88728987b129c614c11925412c46949829695372a6c588832d064e303a60dc505194930061778be9896e1b62587c4870ddb053c37645b9961e16e487985af21e12f2e20387e29677235445348638e8a218a588ca85064a2a92567cacf20ae12d482f4acf896e12e49014ab78dba4a4a559ccad197a13fc56d4aab8e1e4e3254fcb3b17d12a6e6008a91067230f254bc5db0d52102a549caad0169292e376835a9483290410e8227212529068888211225927f628d84dc91a350642b248cd90f2158245ac29b028221c602e910c8f8f17fc3e3486f843a3d9a435c1a50535218606c80d3085912361f48409029e13c424685aa906b3af44e6480f8446422c10e90d28447089c11147f991aa030a3fbd0d30d7e435a3f9c0a7153d1f1e72f825101360a6a36cc5c10db11de635486d68ddb1aa42784689838e14e42be460f8a1229f22c6c5ff0945162e0bd8c8080074d6c0014521870614841368cc68a4321ac85c82791f3d129e35a8e48890345a4171903e88fb1f1c87a447b8dda0e021f2c05507ca1d343a5847b28ed02a625080a8811b0234221827722bd11ce26287f888af1814290842e87ff1a0c0b5842a813b027422b842a86c7138c8da426b8a4230a2046c26b011a09f4800426b882609ac1fd843d088a49dc024836323aa3c6c8e985b700164734265810f07f21654437436389a204ea005c4e30b9e0f8435f849f0cb611f40058009080a1fcc3a687f1108e20f441a860f0d1109ae206827d21810236046826b081a4702135c4450902023413584730932104c20688cd1e2909ae25384c310e10236240849900660234261826b07fe162c20983631e31162e082847d8cb6173c2db84e30d7e11fc406880b0e9e34321ffd1cf0152104c78e426b8902023426184cf0932474405484131e410236222808d087a471c051826a811b120421e844507fe023426191c70c1209ae135913c811b023423e84a7881a46f223ec08d08fa00cc8e7836386c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xccc1b1865f25da02f21b1c95b164625e2199c913120e2434185c41925bd0c161f483ed1bbe13d446089330a1224bc234846b12622244473893516ce0ab405d890285030c8c22740d185020fa41f684ef03660fac87e871d08b606ac38a852f09ea1424479892f12e625540e08171076e2fe419a856b0e0a1efc06887d7121e0bfe05d839713510a061f483ed09de06cc1f590fd0e3a116c0d587150a5e050c34f8ddf09ea138446b88c111be232c45888d9038e05c439b84190afa0c1441488250e0e1f0c4008a1906162c8c22683331b8d071629883e907d60fb41c1846f038a13d487e84ef1bbe1c540d583d30a5e16a42cb83e707da1a5426e892912ca233c4af89670cfe2fe4370872d0df2215c3e041c588de0714467846f038a0f246ed896108d6226c0e488ed12ce14c41f583ed024634d42b18921127107160128017026e0a020c4c3eb07da0e140c4893b124225a20c4c1c502e20622140c28106460f242d4859707d60fb499886770d2a0d8c17f846707520d4c3de87890c8e25a23dec3eb07da235c323c92107590ea605e83a912d225e449693d70f7e1f5c32f88f088cf0f2414093310cee16a42cb869506c60c8c1c185a50b3e1ef434c84670c8e02f41a981eb11651ef61e48281266219dc2d485970d2a0d8c17f8323070600742cf8647017602f410683530f1223bc47d892b12161ea60918fac8f131c0c27f812311e6286c23593268ecf23e44b881230e050bfe19183830a620d3c05e82ff07530fac1f689210751191e298851105fd0d8e99885a90b2e1a5433b8323070614c401283eb07da0b3c168834f124202f417fc36311f223844bc812302e20bfc6fe93fc86c70d8c37088f111ae048c3de865e86c71ccc62286f9116221d43f0865e85030f242d485970b4a167c1b1869907d21e2414086470f521d9c3e984371f6a0bbc7a347d387d20fac83782ef23d91d9e1f383e923c60bbc83046478b2e16941f383ed09c6191c3b383e707d60fb41778f4b20ca10dc839478987ce0fac1f687890fa6138c91f8fed086e48b23e9c3e707d20fac91d8fe1086e48823c4c3e707d20fac3c487a905e247b47da843723c51ea61f383e907d643a487b84371ebd1e262cb85a507ce0fb4271864705e21d9e8768f6308861894884464787ce0fac1f691ef1f7210dc8f3455fa3963ebc21b91b888cf0fa41f690c509c643021b1c3c90b52165c1e993310cee1a542af84ff07a6191c1b184670e070fa41f6904909c6411a233c3eb02be119a323c3d3266216a433b8531004a0fac1f682d112421c0c09188f111f223cc3708c450c8d1c0e1f683eb0b520094168892107a64cc42cb8695059e1aac33b83830a621c0c4798973130207047bc8d4d0e5e25f2381c3d3266216a42cb8695004a0b3c111c6ab0445191e9b480bc8abf0f241c185310b5200941f583ed0abe0b44490897112d21b8462280bd11de048c0e08f790e624da44b5455f879223bc0128017024604dc8208339064e02f4431892a87930f4c1e444679f4610dc8d4436387ce0fa41f68363236d0f261e4846f08cd11de280896487930e0c29885a9004a165c1f583ed0cee0a0434a892508ee0b3c168892106d2246c370855f06460d3c45d80bd0e66072c1e4455f9bbe24641f4855f09c61c0c868864720111c0e6ef891909c60fa43818fb50c8e3d1a381c6ab07d23534131827d0c46454a2afc3ed07ce157c8f390650c8f057c45d455f8d560fac1f6855f1ec610dc87f455f9a9a165c2d283ed0abe3e0c30f82651fd5157e2cb85a507da3534131827d0c3e455223bc5a90b2e0f9c1f583ed0d2a377c48c847709c646dc7d48437238911de1f383e907d646ec8da84371f4d11be24c802507ce005c1f6846f02722a2a237c4990b52165c34d4467a662245a140c4d30501113e1eb87d287a7009400b81368503009400b8138843302ec12942138e8a0f520c5c6ab0c8d05be10c8212817b253c47480bd0d9211a405e86c90c1a155c1f583ed128e05bc39881c708ce225c05887ef0afa24dc41389210ca211da05ec18b017a05bc1408467129505be4a381c70e62155c05d890507d60fb44a0857d104a209c400865110ae2c8c9e58945124224dc0b7843d1bc502f60c58947038e1cc42ab802307ce005c1f583ed112e02f408b857d0ac2209c49086510e0624da140c0bb120a0ab423088968317062c234894a831702ec48282ad08d6225a05dc0bb0316245405d818b11d20fb41f58281124225140b8894f0dc20f4c4a387310742071c6f789430a863a449e4811d0cee4cc21e9c0bb08de02ec0c583ed07d60a04490894511d2253c1d080e112824e744a542818176062c474894f0742165c01185a5075209549c4861f220a25220c5c1d50316420c3d4938d089e035c1e0828107a60dbc2af42818316035c3d482810535157e01281d5003a4b2c38687110f1206f20c5c025002e04dc22787a907da0fac490801d01ae0a6c2cf820b1b6e16a42cb86950316165c2d2846d08d6187c1f383ed09ba03e42af87668f530fb41f5844f1242165c1f38637221a44142358561022d1e2687e8156889f075401185a5075a095455583d8850308dc0c5d105257102ee2278df30176062c14042478f521e220c5c303003a167c0c5820b0ffe238a0c5c5a9004a165c1f3801707da062c1a988f71162) (ReplayFast.packedGroup 6 0x138c7f1401d9bb62582006c3e9004643f438e83eb07da13bc0d9845b03561c542978305076e050c6ef84f5003a14c41ee83e7019a02ec6fb80cf01c2070c0e080f712fe25dc4ac86890832209401a8817001903de0e083eb07da14bc15f83dd07ce14244b9895512fa05c420c862b006a003449e882106fa1e1c1c193fd1239033e1f483ed09de06ac1f590fd0e2a14bc07b40bb819a008c05d90fd07d20fb4277871d07d606cc22d81ab0e2a14bc18283b70d3e11ac47888eb11ea23e4443856b08321cbc31586e1019620e440393a08177008c00e82bf019a041c0b990fd07d20fb427781ab07d61c542978143060a377c27a85310306033c4bc897508d6227c1568b67017624320c1c3e921fa1c741f583ed09de06cc22d895712b611ac44c82ad16ce02ec48340cf83820edc23580ce82e70fa41f684ef03560fac87e87150a5e12642b1410787d243f438e83eb07da13bc0d9845b03561c542978305076e1a7c6ef853111be235c46588dd0e6a18ac0b988c506fa0e0c9ce88e0819b11a406640cf87ce0fac20c803502e215ac1ee800d103a208440287e10f1a4f2c065888d115a236c17f40cd803a008c0c183e921fa1c741f583ed09de06cc22d81ab0e2a14bc18283b70286377c29883dd07ce157424c81c3038203344bf897712b2106401a800d103a205c4028825279615f4488873f017503360a183e707d614244b98955083200d40b8856b03820edc1ee800d1036207441087c3100a1e34a1793cb019607c44879341114100360b881e310ba145c383810728d62fc440980cd019e00320e1c1e307ba0f9c1f588d911be235c46581c30e6e071c0b884190d1200d441288170eb2145c06680cf020e1d44a35418388d2038207bc4990ab503861f490fd0e3a0fac1f684ef0366116c0d587150a5e0c141db81430d3e377c29880e111b2237c46b88cb03861cdc20c88e10dc24fcc3e288390c5e22e405d832f0ef50386070850911e503861f490fd0e3a0fac1f684ef0366116c0d587150a5e377c27a897f12ee25640e6830b08322624412883110021f849e589110d4202ea011c8ef0046060c4b54023804625742d485970b4a167c1c24023804625c41c180f712d6156447780e112d103de0118971070616a42cb85a50b3e1a641e98919266219dc47781cd0e6214c41f583ed02463de44b4892101ee24ea011c971004623bc00e82bf12de16a42cb83e707d6246434a83a10d023e949018189886e483a011c8ef0a62008c05e89710b52165c2d2859f0736246434c812328062c2c0c4402391de16a401285970b4a167c00b83c30e8a02ec34c890b12e2071401181a107ae0d4c1a78919026e23ec9a3892b0742048c0f99018838b1cc4397833312d5008e47783c312e202ec485801d057e14c401185a504a60e8c1bc826911fe24ea068c74507b10076068801d11de00740e288c911e508663168a7a838b071410c88b083230fa41f583ed0321086627d88ec838b0fa41f583ed0ab223c447c846908ba23d436488eb0c2a10640c8d23d09c648e200ec01d0322071200ec281003a07142808219016211ac44241c5803a03442d485970b4a167c0c1896b0a121a620c1c971030611ac44e418388d225b41568b670176242a00ec0d1038a0a040c1896f003a25742ac897112d20c1c070c0e112a64e74199c46912d90386070846508c6242c44e82ad12d90c1e1d08918803b16a4012801d0b2e16942cf801709320c1c1cb80bb017a242c9778353069e1a6409c88fb0416246449582cf0f510c1e24c802507ce005c1b1838f027e415a0c1c191050203440e28397017602f4977874903b20c1c0c18911271e4b944c282ad1159060e2d48025002e0d3c09b82cf0e06060c10c43078b52009400b8989069e23844928137059e1d9a0c8c1c503220ccc183438f804a005c1f6849908990a06068828107520e3a226c363093a04fc82c43a9875225841e4cddb119d0ea627b84fb11b10e3e2d485970b4a167c4ae896b070b141434c436387ce0fb425084b723f90a06068853107d60fb4140836312d625a40e38921127625c43718ac30e620e3c69a87cb023a21a499886770df10d8e0e28363060e086601185a507da08642718f63072e098405d82531f05086601185a507d23d7c130839704323dfa1b1c363070a09e41d443b9a446138c90e43a987d20fac1f690f709c643fa1c2c18307d20e1427183a909a609e480443a987ce0fb41e984dc870b0f9c1f6843704f243b21b1c191066710dc1f383e907da47f427191fa860f0fa41f68fc509c63f22140c5110ac106461f483eb07da4814271920a81a307141f483ed09ea43f42778ddf0e1a068c14080d11bbe0fa41f684ef03660fac87e871d08b625640d587150a5e25dc46f869f02860c1418387bf0fae1f1440387d5105a14c4185897f13122c8c37084191222146405d819108d611a41e187331b5e0ee2185c1cd28822622068c1c5061614c4068430ba1fa1a7c1f483ed09ea377c38684ef03460a040a18305060e1f0c1db81b307d61c7422d81ab0e2a14bc18588f111d623e42b586e10e5a20dc234862b11e90c2e87e870d07d20fb427781a30d3e13d46ef828102860c1418387bf0fae1f1440387d503660fac38e845b03561c5429785310666235c470830b11950cce1f483eb08b60fb429781c105fe)) (q (ReplayFast.packedGroup 6 0x1c9c39187190e221c7c1fd85e10c8e1bd46758cd3008e4a5c12c8cda8deb1d4c0d887670bd221143cd88430ec620f43a686f51b0e39dc68d876e8deb011c94b80550ea60b142cf84a90dea364c12c8dec8f731d4c0d887270e461c64388871f1a32350c665840d04661784692864700aa34fc2d885e9107a210c3a68763058a167c69687a99c6612a223ec7530362005421d81d70c8a11f468c8d430b8a104c206849b1996349432c82331a1e05661f181dd0b6a17a40ac883c88fb10cc23e84130f1b00fc7018d87252e09646f0447d8ea600543c6806303e2075c2b88575030e08f43d48cb909662a7c0bd847d17351ea62b885750e3e033454f478d83ae0fec3c4c415076b171431241d7876a17f40eb87878bfe37a4704875984b2363a0ebc3b50ea615c438f85730876075c6a1840d1a4a02646968e3f1a7e033435f83da813315c42ba85730131075e1da85ff0b4615c42ba85730eb211b4666840d092e1e1c0eb8e07013238323c3c5710aea15cc6f280991bd9075e2d185730aea0ed43ac846d199a125c2099397081a1d4c0dd85ff26ee15c40eb8e7f00c6144c1448be714e213fc5f641d78b4615cc2ba8ccd092e15c40eb8cf70133144c271809883af15cc2ba8ccd092e1d4c298805504661dbc08e859f09b61d7402b927303ad1dbe61784a88ecf16c42da8da08eb310cc1da85ff1bc2380c2dbc2591b0d0ed638883b48b4f10fc21c8e66876b164c2d385a3076906a60d48d3b08763a6a0d4c445087234a20d3c59b0ae615dc71792d308561d9c00c8e2325c2069c0d484451a4a34fc69685b700161d4a0d4c5311a76023c08e84da834f1d9c26a81a91ada3aac69d8e8b09c606140d341a98ae215d42228d251a1634b420984e319961d640d447678ece39cc2228d208ecf10fc2208d3a8eb315340d347518a96159a39bc01125d11c1601f805e8e07152c3d047018e0229b42848be48e03140c2828a768dff33b46708b9f0a0a298a37ec5070a0a31f237cc4cb1cb5176e2ed814f09dd1bde3f487e7108e1d3c91846e782fa1bbc6ad837d0cbe1b8695d89208d9311148c146ad9eaa3e341728fa08d47185410d46a1890613ba34cd03f20560b947ff46898ca2327a145c0b305150ab62a59262802b079c00a82ac80d7288c2c78a2880cf01ac033467f8a86311a331c2b7146d197e051860904a5193631582b70c3228da323c1f100ae4c72317d0e705ce42f22f7d40701fd17b61c081bd051a4d8a2edc4ed147e1ab416745d7a59e24822d5c4c7201516a6024810f0b4b132c09e45818bde16042f6459f805a348a2cbc5d718b900360068d388b1700346dc4589801a373a2bfc00d27d515f6006858a888f0034223417b801a05ea2b5c00d0dcd109e0068426876b00341da4177801a05da2aec00d189115560068c888a9300349d44083801a020a29ec00d0b11146600688c28a2f0034a224511801a4afa27cc00d261913ae0069338896300349364153801a054a013c00d004d126e00685aa88ef38f4720444f889e496a23ac1eb08df2a0409044679e820bec7c5421f843e3daa232c66f0a3a125a231c26f04e23f6a227c26f04e23fe20a4c149214d11361ae886500390fb63548d4c876f0e8c1db4139896204e21f5c3831b75065e055819687d315d4331429185220e1a1f3c5db09d50dae08a836a87bb17043dc43d7839e26ba1e9c09701cd0f2600682bf26910ee61cf8edc876f02e476043878c060e1a122c73104890ece0e08b4887531cc475443a18ada1a8a1cdc22d14790e4e2ec8926871f0cb46d943859eea09847aa40ef819603ba1bcd07103ca079c959837886c7169c2cc862106c50de62d385990c42079c00a8af486c7079c57a43339eb6097484d432f84b209bc7bd430ba42a438417291ae860f153493143058e5e185c37b42ff86f206846f8837a857f079c44182ad8f9e2bd2140c0cd0daa1aac1aa42698dfe1c0437e4217956e352a0e2c37d06f2070e3038d5e83272a1430b8a888323194c32a8ca2830717442da82170bd505ce2e085b3216d050e01d8142828f1a9c2f041439bd60fc209cc4b5093e48a2083c4b1095e126c91640f78a7a15542a48cb281c303841ca839316550386611839b160503767cb917d08864652067c5450acd03363a086ce819347947dd40bda33e064c8c840bb873a037200ece65003900d689790a904ca45ca012c33d0692048200ed12f2152098c7c7401781ae1dba006c00d003a005c23783c91bbe37d200ec00d07da0f9c00b83e909de068c87e870d0afe23646ef897f0a0e007426b85a90b2e1a5200bc00d004a0f9c00b83ed13fe00d447785a50b3e165c2d48699001a00941f3801707da257409c812520f2419c24d9064806b00340128017017628041d481390a1a1d0c235846908ba02f42bf864d076606840d293e9006a13ec0a388ed12c6257c44d8951121203240b889b0806b235c4678035119502ee00683e707da02ec46f84f9019a233a05dc00d07ce0fb405d80cd87a6136205dc4fb08ed00d61f583ed08ea106405d84b720e50036882800c80470d4c11d400d801a1ff41f383e907da00d401180bb087a03347eb403587d20fb401a8191086e3fac2718fde819b138c7e940bb87ce0fa41f583ed0771008e2218435004500d61f383e907da48ac271921e80470fa41f583ed1fba) (ReplayFast.packedGroup 6 0x1f6311807c849b01f42ff824d078a207e15f87c99a9a1b542e18554878b09340a5807d0bfe4c941398481078a09b46da8f670d820d2e7b582c78b861892126c07d0bfe4c94139826d090228141ea87450c3e11dc2e18f670d823daa03ec07d047320740e2cd6502eb11b41fb407d8a42025c6af859b2232120413682751e0e0f1440f882101ca359403e82391de205d40078045041a404418182eb02b60d2c3e4876300f105d6061852081070afc013820d02ea0b1c0e2407d812e093c6af82bf007e01f404181c5049a4c02410c521012e09d413684812502229c8088ef105d6056c4c882a314cd207ea27881f0426281240fc52101f2090240ec9c10296277a240c48104da096c13a8273213243549928f58903704340134481a19e0964138826f2282477c9928fb0829312040a441278b8e13246b34125903604944c8812b1315049609281271355206e4cc89eb024626ca40bc2ef05e642ea126c2c7049a009a409d0bb24b2469a402cf65282642d2400c11102ad120617d848084cb42d489a8265233d1ff634287fc8fff16fc01c8d808ffb50ac8b9415382a613ba3f7c2591e81169e0bd85a68fc319b4167452d8ad614b23ebc2f505ee40fa3eac175004d1f4e3a785808f9f0ebc1bd462f848e18bc80247cb849205e49e3928c8ce7114c9a5406980d201940de4119823219cc678448f898a123a3dfc5b124e11ef68729209242e45dc3de826f04b23f3c8a680970f7e210c3b184130f83011c9048f2d005e01546b147bf84de3f3c02385c70f7a283c15c84131e5a0fe40178d530992138c90847bd844e43922f3c5b30b9e51bc15985e68f730dd40de47a9a73250da3c6d21b1b86130436c47878982207c97b8a5c8f07010437a477387760c54189876f013e06f2368c6ab0da114ae216842b0c0a14aa2f6c0fb0a21015e02b85ec80cf015c033405f80ae017a382c0570e09165e02b85968323015c0c845f980ae17e23b7c057190d1d9e02b8dca8ec3015c42f42d380ae0b4a3acc05713d11d4e02b87608127015c049466b80ae19aa394c0571945066e02b819a8e4f015c3c1466d80ae19b2288c0570a21044e02b81128e47015c937471f80ae4e1a38cc05726391c4602b8c148deb015c94a46d380ae4a42323c0570e5106f602b81bc845f0c8c117885b1599187679a8f2f08823b3a2f2caa309ee2a822dbc5b70bca2e6c27f8b968bcb141459a45b794b2296c27b8a5e8b4f1554369400b8b62002a2bbc74f141d15d601787568ae71d942cf4571843a329c4364513803e095226dc99f133613f44d141ef801e4f8202bc05719fe07ba25dc327187512a6020813688fb0c341ad412d80ee1dcc09640038076000a20fc4e325610eae51682b117710d864df89b70a6e26e20ddce6b165106c6065862b0c2e29ba0d3c03915f905661558a3681331e3c105408f8c56018e0e9866280b3168c30e405782b20164047843b0866026402b8d4306c2380c39181bb0aea15dc20a934b05364c942db8de080af02640ac808f0876015c3a9806303e21c8c0dd840d1a4a0a6c70393251bca09646c5405781320564047843b0e4606ec2ba8573034e104c6658cdf0362015c71f81f119ee0a6c28984e3264a2f9c1448cda83630f8c3a981b10e221c7c2b985771a0e1b3c2d886bf075633dc7198e190952338c0f1865d035e2154419841b083e31e21d5c5750ae611f20d3c09902b2023c21d875300b2069c02b8cb91c7e00b411081df00aa0f8c2b8857708e2039403a875d0e9a49cc67e87ad083a0a1c3a58d9f020a4c9470682891bd9069e04c8159011e1d4c02c87110ae21c7c2bb81a709521be43b386cf08e203941d585750ae636846c986bf08fb144c65043ab80aa01bc6ab802f00ea354c3b284e3108a3abc0d4c6bf19e9069e0ac808f00b200b408e875300aa0f8c29887110ae215d438f857302ba1b3c03587e30756136c35f85e51c32167c71a875d03c6040c3a6874b083a33f204cc159011e10cc21c875300b206a47398361081a340c7458e6d1c2e08cc0d38ec3013216c435f8eab19ea38cc42184a90ec6167a0d3cd030aea15cc93b8e3f09523aac742815d09c62b020acc5730aee35cc0d38428811f1d4c02c85710aee023c2d38e671d3611042d98d2908e20d840728cf31c1208cc3ac8de90bfe4c941438621149a170c0318e9f00aa12ec417408f82b21e1c3a9805903523a6c1b0840d19e639ec70486490466023a0acc75300b205640eb8e9b0c9238220acc159082633ca0acc75300b2363c116815903af17143104159811e103473d408f8ea63a6c2d7808e80b31c8c38880590cad023e02a8753036217a441e88430e9a1d8c162859f0f523a4a02cc1590aee15cc0eb84291c120164733846d082633cc23e8d29011e03a40c2815d131511f62bb85730852011c94b8d8f04b237a202cc15903ae1d4c2d985770ae610a470481b10c8a363c113803d0bd2210c3f583f104b212f425d8cb900b105666f3846d086610ec322847d02b2104c3c68d2082b31d4c3dc81591aae35f41198cd282b31d4c0d887270e461c64388871f0dea380c66f8d7d008e10340ee85b5005e4a5c2f08e070bd2375c3238159107a21140488e1b07ca1e6c68d87a91c191bd63a9872303761c7c37a806303e2178414d840d264a33ac6c38de10b6a0a243ce46f58b3a))) (q (q (ReplayFast.packedGroup 6 0x8f41a68215a80e0832036c1dd00b6331c872825f2136357c2c9865f21ba438c0d78ee902ea08f406080e508da03cc07d846100da436c21a8439182e4364870802d26ca40120d7c1dd00b6331c03e803f035e03e42788353016a365423b821504b609d485191111abe1afc2c985a30d2a4452144d297214508560ee805b198e06e6872825f252e426a0d7c1dd00b6331c01f807d022603e44e08645252e06bc12d8275214506be87182152135044e502808907ed02a611b93a480db07c405581dd00fa0afc03685df081651ec950831302261d7c049802702ba0114802405b8c3e016a048c33304b609cc7a9405b83ba01f4048825b04e6016c0608f671ea64b2400c80a9035e0d3433d41af812209cc0ee805b01823d9c12d8f5301523b1c11985ff04a24b2404f801925da0afc4ef8645271e1d1c32981a30e3e207c7a881af03723d742e2849b028e332454f41b980a6174411980310b661e720d7c5d1081a3d7401885b30ae2126425b8bfd1e7d02a62ff82512592027c00f801101820eec0ee807d0826104439b8f5d1ebe083c1a9834d0b66173c05a80a90c8a1d1c2f4871f0fc204dc42092f91eae3cfc42381af1ed502a6a2584770b8649f202dc09104e6096c0ee807d057e2704502846900b608f40549325214206e441d8481213906e60f880ab140a194c22f86551382177ca3d934b06a20c5495088090bf219ac35f849b0b864292054c9c100fa0774048825b04e6016c11e8a050ca61954322820f057e3d9c7a98ec70cbe4b242ff8f61003e027c128871f01523d7c0dc83b51eb906e62e78055006216cc507883d10861d343b187eb0806101403a886d09c20ad4151841909322f4498d8920815327042ef947b09360d442e1927d1011016e50284690c8a27041078413046e104438480a9264a4284843909d00b6427a054ca050c8a27041078f671ea23d747af805b8b66016c507883d0e9a49cc95887ad09fe0a8476f4091815220a40ee80a9264a426c0f090e300fa2704502820f0c8a117c2348ccd037243741f185f701220854774823d0512436c1f290d90903011c05f80190f1e08341a88a3f0902202438482a313b112064e08351147e352438443e58b9e015401885b3141e20f4421874d10661fac202865907ca21b427090df09324c6a144ca050ca6117c32a89c103ba360c03e806d0bbe51ec20583512542202433586bf25f2439a10ac20f082608dc20890d9211a436c2d982890fe902a60ee8f5b04ba426c96480110cbe437410a8ee90876063c870840d0b8a0fe49b284c321b6401405490de842b104c0c741dd890209c412c826d00fa07741a68215104a08f4414914d1abe025c2cd820d001e030a10ac07d090207741a6826f04e209b41978fcf2592006410a867b847a1e3c1064215890201f40ee834d04da0cbc138826f1f9e17fc12886e70cbe3f1c97684131f8615842198fca83bb1204138825904da07743608821105245347969217287a197c88c8d5f005e16d49068d950be2166c2c985a307c6277c07281d507b21d14416912b0ba2014c10a80750eba1d9434a8833108a486c33d85ea905b501c1044829932e0302410c26f04e209b41978fcf1f9a3b2c964809b10424adc4ef482184da0cbc138826f1f9e4b2400c802f0b6a089c322881f1ede1744029879d8f3a17a41518d84903f1e3c10446c18d82207607c84f08d8309bc138826d065e3f3c96489970e6d13c601f9308890305d4107827104da01f424086c1047a0304072846b09e24c947969217005e16d440f881d2411207e99280f308da07c4055827104da01b42f68e510ebd13c606080f301f611ac230846d01ca1b040ba820f04b209b48a58eff0b6a00bc2789149103b01542e78d5300ea1d9442285eb141e0adc15284fd17a513c60f880ab04b209b415f947b00da4d2c189831509e21d7c049811302ba009c022901e8d8305d4107825904da00fc07c8411082608dc50287090c8a4a5c8a591172292451c2da8a0f007a08e2240c26f04e209b47e784810c3f11b4311448184da09bc7e684811d9600bc0ba823d0b6a083c502864508d2187c7e280550b9e283c41e88430e9a1d8c2028075056a3b7c27f86788c3f09b4197827104de3f3c964809f0bfe094450286530caa1c7c0ba807d057e177ca3d849b06a2170c40486bf1fa112062da8175041e09bc136807d0822104c04482371f8a3f0c5028f6f0e12173c01e86450bd208e641e88430e9a2e420bac1751381071601f929680fb01f46b281c5048208e20e2c08902e901f640e807d0481020e17990e680fb207404080870c3e208403e848121c608ec0418cc7038a052c1ea8745289611dc2e186c121cd0716410861f103a021c040823b0106331c2ff807d21c612040e28a048c3f2074120881d0102021c1378271104201f4240823b01063f347e7881f0bfe052c1ea87450c3e11dc2e186c11fa1020e6af80970b36020c127481f940a2084137827100fa12047e68fcf0bfe071640f81c4904308e41e2882900fa08e424090e3048208ec04088210d8e052c1ea874508ed2086502807d1052360c4108238905301f419782390482209604480c09043120412681c58d8e202203ec1c5078a01f20e2c1c500f909363a092ff03161c64106407d84e6096c136807d01823d4a03ec24d08da01f21e2c0890481) (ReplayFast.packedGroup 6 0xfdc2b9825b093208f40b4828d253230fc0fe81f106a602d464e83232106083c1e080010b7203d420a80310aee0fc43f687e70eca1d3c285844b02ba167c0c6807900a2013c35d82b90bd22a442e683090f8a201c2288ab108ba2f2a285c3cf06a61bd4008876f0a161adc3b085a31b51142e203850a8bcf3bb412c8f0084b7096c09d844a8aef0154436882f0fce0ae42bb430190060c022efc2bf0c7e18ec2c6c17b1ab9161e30286468ae703042b8c0890ae1118e12583ac81eb118c07a457187ee4f1495c80b511aa373411e81fb07ee4ae41e081d5278a02d49c68001048223543b780b5271a035c1e0800108c2142e0eb81bd06de0eb2278c12114fe12362848c1e89031afc0ae818c8897222c79f82772021106e46a8dcc88071b2c366864687ef0ebc00043e58f8e0a5a1b3c5ff09350d2e00f8156866b3f0413790d68667096413786d91ef90af6850825d1ecd0a8615086c70d863a5488942a18fee09bc7de86bf1f810a4e1b382b915090a2686b8259228909d612c826f08cd065e0cb92f884e728cc515880f137909b632383810cda1ada12fc36f013e397a12dc12505723a6469b80a6848f0cd45514215842a1b1c3619218848b1c4c3928656842f2dec5a88aef176a09145de4215a3c21afc8ee41dd8bf218920ebc3e7082906e66df8d00831f17743c540bfa04240942199022812317e424d407da8f6105202dc01b0ab9000600080c108da000402d82bf031e368c03e8047017e035c6a58ea70536092c38e870f00ba02d431f86cf02f60fe203ec0010182188c02d818f012201f414380e5042e06e413a81dd21b106e68798ef121262934888418f8122000403e805b0782091c07280d7031e075c12d8ee921ca097c84d8215081a06e487190db005a305a12dc001008e01f412d82752866428a0ebcd0d03ad063e123807d0c46063c87290d904be426c230929303b9063e311805b048e035c0728091000201f41e0828704b609d48518ef1031e08540dc827521e616e4888826d04660e5c15e87b30fd62a62136d0f30b7244441198142842b03ec10a418f80fa188c13a80911de2000412d90a3012e091c07280c3008a06e415990f30b7205740c78a98848f03040004143896e057454c81430fda00242b941dd886a43720dcc07d202209d4802418fa5b601e2048c00100b6063c048827504b6000401f807d01f2188c14440918002016c048818f8c6e2354674409180fa000407c803f0c4606e2002ccc3072e0e64579400180fa331c048818f04e63d9c0008ec7046609cc2ff80051eba171420686211ebe19142e780070bd216c41a5400780aa20f4421874d0ec60b142cf8f630df23cfa002c23304e617fc3118645058e0adc7b5400180fa331c04885ff031e09cc7b384131eba10447af80010b66112c22f86210b863dac25a86bf0bce20f4421874d0fd6001c1f8400180fa063c1398f6708223d7c2e784131eba16cc1ef8cc7012217fc94982c71ec23dac25a86bf0bce20f4421874d0fd60fc45978433000a00040038f3f1eca101420d84e109c620cc7b186590b5506be2bc850a831f01f40488f5b198e17fc87181af1dd208cc074802b031e43642e286210c8a0b1c87385b11ade103486d418f9dd203a48718233031e077486d418f87de00ac02a80750eba063c3a6884b252507761f78dc5031d06be03e81af082643620d7c07d198e02447ad83ef031e4a4c22f862283530bbca3a407d84e209b412c807d229a09bc7e7809700b60a1c90b822703521b7489581dd01ae0a6c02e80b50c061ae40d79273107a060a0d7c71d057e39bc3d682931e5a0134904803f091a009a0d4c27104da096403e914d242e089c1378fcf012e1edc0d79201242e16d420692090f821ef43b2921b108a06a20d7d217044e06ba10ac045042906be04b81ae842b17b46df8068835f030c5578045035d0776138826d00fa09bc0608fce835f41740ee81af17d107763c6905c835f0bbc17191df0b0e46c203ec1af03ba025c2c686230bfe09b402d828719d20a8403e82472682333494b8045058e085489491ff1e4e480c82b8e6f0f3e1ffa10ac5ff058e050413682a10bfe189432a8637035a1c7c1e08591042a0ddc32382cf0d6a4b6420a407d88da01f2123c1af0bfe188c0ee82c704da025c67482a1048e47fc901864508da4a5c02290570ffe1e543a786bf0b01091e0d785ff0c4a187c2e186230b2a06bc02d826d03ba025c67482a10caa18dc1e08ccd252e01142c6821506ee191c18c82ce842b091c10a432fa3c20bec82841dd84da09bc7e682270c4619140d785ff04de09b431285c30b8a3f447e181dd1d960ade5d186bf0fa61f9a150c227044a3caa10acacf0db107fe35f84b50dee2e8a0eec03d04de09b42088fc50d7e12d43d485e6835f09b4197805b0c4605d69c480c080fb011c05f406d8e6e4b2202dc1dd00b6331c03e81af00da096c13a90a31de2444488c8d5f0b3605d46ca82a1046607fc1528b5507462b7a0ffc233177a0e8c577417583ba016c663806d04b609d48518d5f0b36366c0d7807d02ea08f4060846d01e608540ff830d066617b486582b7054a404416f8bc2866703cc13a8d9b04b6428c0ff830d1bf617b486582df202101b60d781dd00b6331c03e90e31dd24394324823304be426c88c8d5f0b3601b46ca8cd70543)) (q (ReplayFast.packedGroup 6 0x30c02383f708c200040ea836501ae36dc05a829b0ee6080c45583ad06d24a8c83f438f88a2191a1b2c0c100020e3c6d586dd07a6025c1fb80eb009e0afc1e0838301ae07549a0829b037a061c02e80b50c7e18ec27c8bf30e1e11ac55780c3280e07440ab80470afa4ebc6ae8e5d0cce18641b28b988757048c3dd438f812e373402793608283050415782b114110a0e30c8cd684e711840429293022e2334013421180020e0c1398b5914a22d5c090934103e20e3a0e8caaf2555051606080010706051410883db03a22edc2b98af08423270c5b18ae116c21cc433f41458ac203045798b690756274c5ca8bb3015e153420c8ccf1fd103ae02783f70c4618dc23685ff0c4a170c2ca85ad0e8e11a4000848f0f1e183412183c107060eb41b483710c8e1a7c07582b1028a1c9c35483b3042207ac24289b9133e155c05c80bb24ea0a0a242c2b100020e0c242898b09fe26d2242c1eb27f6209c3d380b90505084615880c100020e0c4f88991135627942a5873101720cc4108848487670eac4d284ff143d0516158804f028a1ad4028414586b6216c990816e81d7188c31b87470782191c027846d08d21834000838309821c9c35484db0aba0ecc4e68aed14be2dc42ab8327028a02ec075878100de1f0c3bd846308290ece06083b30ae628d427f8ae88ae702bc44483a9023a0bec10f43b3931a269c05c83b28abb29445b184ff16bd136e1d58a6509fe2eaa260c6230c6e1d1c1e08647009e11a43c784bf09b6130219ac681066a0d0452f8eb51469136e35a8a9e898318dc3a383c10c8e19141ad86b710fe13840d288b50e22499c0fe81ef1a621dd465a8490897f29446e98b62897b32941d541d18e5a0744576867f1759074675a81d119062baa1edc9cd134e3ad44e8438d931a0ae4530427396b20ad44e1426d856a3af450341fd8e32082a0a0cb8b056a274a05fc9cd05722ed2027c04f028205ac31b83f708d24ddc06d8d951a2200049598747034a3c8c0fc81fd035a0f0405f83ad0ac21bbc9d7826c817f09cc0278141271205ac31b83f708d24ddc06d8d951a2215cc00092b303e21d1c0d28f23032e07e40fe81ad057e0f041d680bf0b8a10340df838104da0cce95d85da817f137c01080bf0666029c15e848d0d7e1572199c25904de3e047c284331ef909ce027814126ee036c0b5863707ee36546888469256607f40d682bf00020eb409d833304e6131c1c643338b8a01240df8e7d070109ce027814126ee036c0b5863707ee365468881a510fe00041d6939b027612649c48469256607c43a38f23032e15cc01082370c1a07e40d6820f0706135c95d838106661b6c15e86bf02420f6c13985e701d2333a25dce4d21390cce12c826f06660b947bb41f59ebe097484f40bf817e07d412c84bb229e12fc8a844bb897a13048ab41f583ea43bc25f90f483eb12f4260910e817f07d405f8259196e401a223c7ef1e7d075e60684bb1545071638a8ef3037f17ec374849a80b7003c02d41678eea059c0c6ce810b010506027863707ee36542ff83b50e8e11a484181d7057e0f0400080890102021c26d841108be16442ca85c3252606fc0a080230f8e15fc0d281b301b60dc443c8767119a1adc2778447198a063405381c5024215765948c9b1926271c50a41c58a122c9464a8c1f024621ca0c6c1c51046063428385030d7e1b1452383b715ad06fe02783f70e8e117c00084db252618dc6ca85c30b2a16440eb80870bfe022494b841101020ed4306846921060afc1e08ddd10fe1f240df81a3075a09241b8855d0c8e233443c86b709de111c24385e50bee029c24682a11652326c4e38c928bef0a840e2818d831a0f6c28286fd20ea106465845e580020e0c1508a2b1466320c51245cd8b4609522bbc57718a2314c27f87f28aef179428284fb18b115c61b883a6848f30ec1238c6689b734549ab448b9812308c3818c1e83af090411e81fb009e18dc00084db1b2a0f3c22f848b03ad123624681208a2b34c43ba8d6f0921075e12f83c1051a06f43a386370c8e123c0eb44db847a07e4120804f09b60d62285c41508be4d2a26dc637289e17fc22f82c71a3a4d2c3c4448f8b8a3452245c371075912069c6870f1afd118e1e0859725b1114654b84148847264c83b43099e8a3d3c21a8f488527266450a85091421071625b84b9096648ca099c6b30d5e126a03cc17b0b91013e027823b03fa0fdc2b88623057e000403c81690266096c36a846302f504ce027862300f21a141fb90830ae2347a03cc04f048215c45498b3a80a3352426d404f809e104c311857107ee0d4c027823700a2096c24c8c3f0b7203d403c844b00760fc43f3874f04b60d4c05a82370536021c1e4800107820a5c06d876f036636ac1e89083041e0afc1d68369023619ac662848b02661adc28685cb091e4c3c35f844e80f30fdc1a980b5193a0afc02782370536036c223811d0c4615c4107800100a2096c61f81b300de0c8c1c18079026614342988da50ab2113c35f818d0242071459f80eb145d071600083830572192432589bd146628940e0842282671f8c15c8d4902660a4c4c58515133d01e620884ee80a302d40e28296809f08f4311857302d20a3494c8c3f07ee0d4c05a8001079e0f442b883c104b6013c1f983f50dea112c240844f0e521a52027c6230ae2) (q (ReplayFast.packedGroup 6 0x27ac50a887313650ace0df834d0f1e013c11e934d04190ac63c785fb0c4a08f40cd83731c424bc2157c4bb04b209bc7be425186e20942152c2bd04b209bc7c341bf848208f40428015009e00041d3878f054a17142478625037e168c3e78cf1061a300a152c04f010a090411e807d08d209b420a947b06a20a7e40482898a121c22136cedf056a2bda042c46d00fb0fdc03e804f05120fdc03e8db7009e02140cbc46b032d02161fb808500f907664eb82ae80fb013c03e89df0482013c03e8001075a188c4ef83f7079e0f44158416197aa0ae415289e280fb01f41fb804f02c24da45f781d9032f09b4159829f143905d674c8d3715750586027807d07ee075407f80d5063a081415f8001075a188c06988b707760e0c235835d02d24a640c3865f070e0dc43b78175032e1aa412d85b702c20fd428b887906ca335c5d7436580020e0c152861916aa2d3c6418b4c86bb01f402783f703aa03fc06a831d040a01f4235862307ee075407f80d301aa34041dd88b70eaa013c0008169030e0e1c3b7817508a2065a18ec04f07ee01f40ec43199c3a0ae4152898e85933a3470942a7854e384c70e81231ca90ac603e83f70776013c000823d02d20dbc1b8816c855f27ec1518bce854f0ae41528d4e83b3075407f80d51a0208f410680570c262bd203ec3f7009e01f40ec8289810a277a13bc3bb2596068c0dc864706320e02139c7450da1076623583f700fa02146db804f03b2216c13641d9a80e11ac1fb807d010a36dc05a83bb009e00041e881d9030e09b60cb817483b3063c10483130c8e365c03c4085869a090203ec0c107ee075403e80470776501c55780c30126055c20680850e8a1aa436791590af5021603e8047018611ac04b81d1009e188c042830102ba076456d8ad9150a29248148ad283b30a9453c8a7314ee17d453340e3803e038a03ec07d018106760078ba700d101f603e846b033a076212dcead14c1085e034820483b3013c0008383280e08140c38217054a2d1c56f8b4f16aa1b8c0e393a2833b188c03e804f280e08140c3817503b20744180819d054a3ab40918ade832f065c5778bbb177a2ed466b8eb483b3013c00083f702ea501c07981d50776025c1e98d5f22320dbc288859b037a105432f846108d60eec000840b07ce139c9d7876f0ac22fbc26c8e5d032f0a945a98adf169e3a845aa4175968a0a945b2407d809e01f411e416d8e32066a0a2c52b022d03ae950840a813307c4055831506a202d4323408582da09c47184057854e069402b407981f603cc0de40579fee166c0cd404f809e01e42088057010a18dc23492b327124ddc02d81a5036603ac04c887f031e13cc3c79321259a2a7c158805081d7015c042937701b6275403c4099809e021431b846900ae4e2407592b3057e000404c814504060e9c0ba835f003a265415a82b116f905d63a081c50e4d0516027807900ae0214959878f2641026602b808526ee036c03c9389114d021602b8079010a0264027814510e205a401f808b00c24d7a0a2c05700f20214311928d01b60264453816881334e346a581d5090202d431f92cd1bb9021603c8057009e0afc1e0800110fa035c9c68d4b00fe1c5c02e8099053101e602b816b009e0f0403c83f7010a18dc23487471b2a4acc9c493770c1a07c40d280db1a224b3443f8315061a065c32386db02ea07640a2821183d60af41198ec704ba3b820a2c001075a4af40a241d980020e0c10881d9056227dc9e089f0842326441588a5082eb021402b817483b32d8c73893a316d102161fb807910c6013c02b80b5271a021405a8057251a013c9c687bb01b6188c0b492810602048c3bf41338266191a0dcc71506da0c72075ca87055e0ac4501409989f20e9c16487ce80f3015c027807902d2026402b804f01d605a20a0c3c1052e4a3403281fc81d7184c4388cba817f01941054099a5664ddc032809880f3013c02b807901820f0406b8d4b03aa0a643ac800f037101e602b804f00f221f4959937700ca082c2c8859b017e1d049be40bf809e01e443e805725664ddc032820b028221941ae859d0b2211a442d8a8704221a5413682890d022e2203cc057009e0afc1e0800101ae4e346a582990e3a1c3c02e80b5001e13e41d281b925f6420202bc04f017e0fdc075800100f20ee405a8d9500b6015c05a8d95011600fc020844b010a0eac3bf4085871a0ac415989a080af02d4208800101ae0754042829b03b20ecc6bf870b00ae1bec697405784060afc1e0836904920dbc258805680b7006402d424b90de09dc520407986ca013c05f841107ee03ac000827307b61d149ab825b0bbe0eb415f83c1049609241b8805b0e22191c04581470aaa010c03c43db84e60d9407583f7009e0f6a139c36501d602fc000846b082601fc15f83ad04920dc413943658f6e02fe1fb80eb000202fc1dc80b51b2a00041fb80bf06ca0ee66e8836907590d9602783f706ca4ae40758c3f253208cc1c6877f1c5a206439687bb0d020ee205fc0eb07ee013c1b292b907b64a6402780eb07ee1d149ab8c3f04660e340008819083202fc9b4850d075a096c0ae824b04920dc422584d10bbe0afc1e0876f080617242aa44198efe0e34000838302ba02e444443db816a365468f835b0d090d961b280c087670f3c3b941d983b21dcc9b44365812e) (ReplayFast.packedGroup 6 0x32521a4c43b0c390d1624580e118110cfea3d823c866b0cd476784351da10cd622184371e6d0c761dd835683db07b426f4319844a442a18bc54b0a8a31ca180c3471ff50b563a08588829304740a442c98c6e2ea215ec36d05990286050842a85730db43a942b5a4a645ac40b902e856314742ad42af8bf20b1a153c1f1040e02ae0558718854b129c25584f4854706fc580839916190a8629a854d15d5099e2a58266853f23341674289a02a447451d912284df170c6a2826e84ef320c5c1427596fe0cb45b64085810a2e12138cbab14ca13fc5dc426f8316100a136c4df09ba147c2b0422f845e3b9a133c55715d9097e012825f066e0cfc553425f84be0482130c6b10bc102a60a780a884bf0d241a28a7c84bb18dc584425b9f4242ec131913a84b30e041d6425197ae3d52126c3bd0379092e0008f93215a098c89942458a662cda11cc59b081508c60008d171c2a09f46bd421d877e087210fca5114aa0cec531421d82aa1ee49514211a27e11e20fac00114d107b623284dc83bf40bc17d917883b300046ea82611af506fe1c8839d073e2c6a0cec001033a06fc13c8267212906fe000838482d336b40b4419d80024f920cbc0010a4242ac7c8827d22ed062e2fd8624806b000401a4169800237549f38d1682cf16cc2d7918282c31ad41ac408d9f1a02348b34125813e36a2089c369059a168c25140f989ca191a054c48709dd021652a84ff170101fe244856080fb137454580a680db1ca433584dc80bb30a4951404f8aaa1b3a01fc23b00c208ec6a687210499008e3038250804304443f040078dde37e2000c007009e000403f80150042008c03689df1382104412287411b2a11a42c4871d00ba09cc2758b09155a357433383cf09da00fc12585b680db008c010800100da513c5568353075d01b60118007009e044c1a9807f06320084000806d05920eb400081690d0a0da41938dd103b1008e010807f009e02d401189df1b2a2702011c0b50042008c6ca846900f9008e0038087004201fc027831908ee008c16483410ffa4a5c042914304b24352042c271046101b603f80c08047001c0278113077601fc23b8161010e008400083cf05921a04153802315ea113c22582a91fee1e0a011cc2f252e0c02010c07f002a001c02786230c8a008435c878f082611a401193a500da1f240b785ff01820a9405482ae80db00840038623009e01fc01189c107761e3c9d2846908261ae43228001079e00fc03682a5055e0214054c58110861fac05440b78b86064434d40a9854a16cc027807f000e07d41f88029016e00ec04581ef088d008e3118021000e1e3c02780010102062c1068023075d0086311860d00fe001c02780b508d219543c7802100fa0eec04c80a9274a05bc10840a98002188c05a846900fa195401092cb075a01fc06081a107760264003878f0822104c322804f041e021c040823b041a09dc51f92c90bfe29ac68a801f0b5a04dc150812100a2163c059816703da087a010c6230caa02d4234807f000201f41dd83cf01320084027904b000e000405a835b007e06742ff8274807f00fc5d38704804302d4311865508d201f41dd809900020f3c027878f000e02a4209864500fe083c0438081069a030407c82a5033a008415781210b0212d42d888430fd60fc40f680b71ea236647a940f9816a0eec04c800104be4b242ff8ff7003e09440de81370c8e055c274812480fb01fc027807c81eb170c16a407f88da187c0038089082201fc0278113032e1ae46db820501f22bd41258c3f0cbe096c20985b901ea349c138826f0f463dcc7ef82390305065e003804f0112065a07cc0f9000d024e04980c281331ca497c4085854a21bc113821d04ba421a03ec29f04d9001e0df804f010a01f43a08007002a162432b87170c62077c04c8209030e09cc1fe846903e909ce318858c813308f412080990419077e007801904a61b920dfc04f010a01f400380b51b2a2024234828904d9001e0ef85c3009e021400389c1037e01f43a383bb1a2a189432984690bf6100c393885b1d7e030400e8ed304e60a8c56f8b4f138e293a139c9c5064e26320fac1e105462d3c2828a4e83c335ac4c641df856a01f40278085000e27040df82730f1e081c35c8645030e0ac41528581107a210c42287eb0f363afc01085b11da619f434382b9076a10342f885a303be096413781ed117a119c34e8f7683bf07d41f085cf1066077c0f0908685730abc52e886d0f6202dc76342b580fa06fc0278085000e270422f86530e8e0eec00092c90bfe123c1288019071d0ace00c834a837f01f40278085000e27041dd81bf03224be20dfc07d009e021400381bf08d2183442d82118182412c7698335097906fe003807d009e02144e0874720960eec76981bf0422345431285f9062a061c15882b28423013c0428007138206fc7698001079e02d403e874720960eec2c9827505620844159c0210d023afa158c085018109d612f8ff704a206f418b8646837f001c1ad419d854a1afc010412589ba2a2c0924007848201f40df86530f1e1d1c1dd820f010a19140278001079e0d341a982b10c8e0acc24783b5081a08f42d182a90336083435b836b0356067427782a500421be435f85b11d8a04842c08515092234c413a80e9000d049609282a30e022f82092c125142e))))) (q (q (q (ReplayFast.packedGroup 6 0x18448c7408ba1660b8c81b405f882601642088a3f0326218c02f806b08ba01b606e929315e9017e02c8411147e064c20983bb038a016c26f808b0e92017c2ac806d0f9a0372045c47109de037202cc19310c6016c07a8411147e064c4318413038a016c02c806b08ba34446aa808b06d6119c5fd405987ce01646aa808b08620daa02cc05900bd09d61018f930d9245fa101c203087e11047cf4203a33e110c7cd419383260714254419389d213ac21786d5155a4bfc20981930e861b5c39386a70e86005413a86930b4e2bd430480dc832713a421784110826016c101819304eb4ccc1618274832728fc99985b70aee3c1c19b83430325080e27484eb085e1b540e286910656080c1678af50d064c4c1d78d50840710bc19584e909d61b54348869300b611c457a865f265e080c36e448595ea0da40cb445585c64572217c4e909d60d543558411147e0efc20981c500b60cac2178355077e117404a8484885f0c8c238845509161b3425e842f257a4c4c57a448b84fe13bc5a186190766148422790b905f6122a277c67509ba168c2128496865713a420980dd86560372275c41306be087c99944e980b6188a218c2fb08dd105e7238a60803f11cc28d84c5003e105c21844db93fa137a260c4c10d3513666ae87e1089113063218728897b18042c344bb8a4a136223ac475216d010e0218626806700cc01d80371e8512c60f58ffe8947205c7ff82f1207d097e17c90ba843f097c10f83010fa22e220efc1df215512561d1839718251246858916105ca465a247c10f095112260868a0a80ff01fc26e44878c0e180c20144859aba1d0c36a813508f31c9c1aa4477866e0cf43f9446785f651f2226c3bf0d5617e2128c6cd04a111260a48698887747947d9440f8e0e4efa1c0c6c702be298a099c3bf02650dae7aa90ad086e42c2195c32b279e3e7a198cd510ac10cae21a832a812b0254216842b0dd6100a0c5c18b187d0cae21e8f92858f05ac9898dd8851300f414442c3877212dc1d942af855e2b1456942af89f6306a0c5c27f0766113c1dc8a3b0b0a0ecc1dc803b0766113c1dc818b25c61a3c32e861722cd0a7e32f8af484eb09d41958c3906621fca14ccb1f22e21afc8ba40339f2600cc8184289806e3d5212ec449214d0716009932280bf137c26e8559092d016e236873700be016c0e287471b2a4d5c08f41c588da016c22f805f2526104c23484110e6e07143a09357023e195a0e2c35f081e219412f836a834f32143b8408ba30a465c21b8fa080b7017c2ff86530caa11b422f92930826104439b80150c8a4b246d68e5f00b6022c00980290082097435c87c9055e11340a381c508061f8400081a7029235520d3c27f17f60a240c5911d215a069c81842898b0a1744144425d8ca6017c6d68655013211b4209805f08be4a4c39b86532592016c045804104ba000414c8d55163e205c090425d88da194c39b805f2592016c0458041002636b42ff8655082611a4208835b147e0b0c18a82c704ba191a0c5c5b31c3e0fc20b7c16f031643bc21d8f5c831710cc21b8f6482df3d8487584412201017e57a818b0e8211b422f841308d21cdc00a8d1100be0fb43e486d70daa4bfc2d186ab0e2205bc1f092cb07aa06842db83ad07024aec14f91f109b10f861d7819c80bf017c0ce42518d9617e40bd405f831611b4209845f0e6e344432982af089a0d541dd87410d7209bc1e7805f07c2000413f824b17f635540a4803b04a23db40d38f5480bf1f840ca801300bd11363a0945900c207f40c785fb058e1b3a157c741077e218c35582af0501094621b919710a645820c5c467031611b422f841308d2104439b847704a205bc000844d15ea1d1c96586ff1a22068c60886a10ac111de1ad846783160b0a128c46d04a10b0e2368411147e11a4128c00100a22a7c0598250853345bc7c7843722d909760f6806a831711b422f87370316344457a418b80c251640c58299034a0d6c43f844c8317018412e84670e8e365416192cb034a4a341048591031602aa161c25d1b2a1d1ca2c8315061a17e4163800108262bec161446788da104451f841308d20d7c000801d00a22a7c5fd80b304563d52161c46d082228fc1818061011600a499b841308d209fc02880b30496098c7c682c31f41113e227881284cb0004132446581e617b21bcc22d0ae900361bc800c88a30de42c5444b800228e2146c001258103c600080f084e718cc1394021836a008202bc28d00ad112601d8786888f51442bf4419800228321fec00112450f2e000850e857b19c415e40db81b61f2a173c51b0986164c217801f0b2a1252013c0870102022400a802683e300041e540ab83e202aa161c2e705850fde0e0844887cf17f433a42c187320b02131cfff203a098c7a141a78ba2069a1f0c4a902161c8a1a5d40d06962c921edc2f505ee41521dcd0ad230609f47c943b380023ffc81e83ab84fa3d0a1d2d031215a0b8c8af438f85ee0b848634387870e2a8c606833d17090e3619b833d15510e1e1c38339066e297a1c3ca8306862d8a1c2c99d0e6231ba1b5ca3f153d0d962808ca886bb14bc2d5852c86370c6c2a442478a5e130c29641b7836e091a0ebc1d706ba2a0c1928a8e86bb0cb419c8bfe86af04540de427584ea2962195c34306562a320bcc01f02f23a1a1a5c5530aae) (ReplayFast.packedGroup 6 0x61a21bcb6316ba270c5b48f030a8e1caa074c0e9207110c65df8bb70a9e2bc2217c233044e3bb2212c48d014d0cfe1a6833e8847061c54f40f98cd603e220bd2d905350ffe11982271dd503a676c80e91e990fb611e835128f50fae8569181045a3c2a16fc2df00be429a084cc2f0212042c03c43e783f208f20fbccd503ed0f7e2b083b687ab12ac20a43b7a16a46741168f0e864312241904065895608145d4806508b506265ee8fa5075210dc0c482e523590ec6316812e831306247e843818cde1bc207ccd090a3a03e41c043a9a1b246ac1729202874b0b3416c439587ba16fc2da9236871f006c67c43818cd6402a09cc5530aa22bca083c10702710df63158c72827304e4919849d24890dee9178fef086e49021b4cb3d0a762cc2185c369061505fe365817e86d7137495d82d886d30e3c88782dd23a9022e04582ce86cb4bd479984451d990d1e0f58f9a85a7181c1bb851305a50cf62b5852e866f006472f410d821a1d4a194c0070cbe2482184cb85072a2ee2168ca970032344213bc27716d10ad61688309056a2a8a184c3410672319a111c2230612110422191f486133efc21f8fba860b20043dc42d1824230341a38a82856b0cec56a427787462b8211fc23f004909365648ad709fa2b720dcc4dd09ce06e2111d1eb23d211147d9421f9a7a27420c5c1210a06141c5414035890613940a340258316009401a822f26d2088c126821f0ff9093623580c0843f09341d841f5817202cc4d94035806a062e10e8024806b00d4000822f0ffa30fc363818a806b09dc117844b03ea087c01a428b8866465213bc001012e00942358469250208bc14191a322e60e0481e421f8d8e0594531421d88d2188a0f8d25306120cdc8bc41eb81723aea0dcc4dd09be13944a641938db23b8a0c5ca6302ca0232094ca4f14be0a2c52b40c98c8e165c35b40c5818a1052046cf131dc609f4764405d86ca32fa012c0c900ba11b4012845f011a08bc00084bf131a297c52b80b313ea1da442b812914c9050e0f58142811b08bc531402580ba03240c5821f004a0eec3a38a9f097e023435a831f02aa4a8495186372536191c0dc83d4831708bc0c985090002017423689cd01660174236818a832708bc064805d08da274400080b303174c0c6178f8e82c718648b9405d845e0172062c4610815017600080c9153e1bfc25f8163043e02340c589e7063e4a8c02e8a3f26ea413420b82d107f6064c0f88a6314ae263436380c483e31cec0e6850917262ec44e8862b0196234c29b8bbe8327075406b821d0901058e0648193082e058c25f86ff000203d40f88a65073e4ad451a41f18a122efc30b8f2502ba414c269854b23e9064e0b180c9176a2edc39a8a5f0cee2ee407a86171e4a05741db8aec82c703240c9841702c612fa0c9c0c900020a645db41638c46058c5df86170569062e5db834114bd02360468a630652294a046c3410119058e2848a6114ca1a0430b91f881931b5411780c916d22d8c528850509fe2d745af83ed0ef21aa45b2874522b2185c5ac84070732023c5ad40c9845e1b5433b816307da353413886ab01920da40c540c9845e1b540b183ed04e219dc064818b94be296c30d8192819308bc36a816307da09c433b80c909fe186c0c540c9845e0fb4138846d139a032430d80b31e4a3efc0ae8c2f20a50326236822f0daa0fb42db80151a9a1a9c35280011a664c0c26984d5185e03220b1c22f0daa19dc1b5833d02c6297c5308a5514ca07c43ec87dd10ae21341824163849a058c19c8085170e2e145c58505073e185c5bf937504ed0cf636a86770e8a218c3bc833d06d209c452d819314bd0dae117862305060ad60009172849b093415a4369864e2dc427f8b6e86af150c5104305873e0f2c3838304867b0cf4193943a867b2dcc30b8b76865f0cbc867433785e242aa195c11105a10c26929916a84930dec1be82490fa9091607b8547048903be0778c7085c30b8417b82dd23710b8687a82e1217d0b661f5862e85af325496a8c8a858705dc2974033903a00ca12fc25f1ffd04460888356827b1b4c09e42b594a60c9452a42af890e05ea064d1e5019210ec2198fb6849b0cf45b542038612108c21e844320c507161578b42832713fc1d48a3483172e941d48ae8820327c44c884ff13d900ce00080330e6e1184209810082ff17e493f4147897a10a2019c4130065045652285a30f5500ce0198461020313a4036409592f619a4045c11502220934166405b855210b202cc4a3215240b417d9174806707142548413006613a402c805b01ba022c588829e811721dc990405b80b20714019897b09d2064c1dd84110826005402d808b0e8a1a4c06e809526d21de436b84710aaa10942b0817e812b1a4c34886cb012a12f429e817b0806051ca2b8dd907fe115c25d408b86b6022a046c025064e2dd2045c08d2666022c16c82d71ffd022e09086c7187d016620984e90066064c0e283bb00b2022c35c87451aba1f840c5408b877601643a284d880bf0bd422a405986b60a6409084a308920ad41658369003900ce02f819310c61a5c02f8059082228fc0c98863082600cc22e850d0ab210ac06e40338822104c0e2805b153e1f8c23785b908ea178c01984851c4d00ce24c8033011a0e940f183df04060fc426287e51016022c33081011066)) (q (ReplayFast.packedGroup 6 0x2a435f809080a3301c85b403580a2019c01a8237002a104432a865304c201ac03b89da815342dc36c91808123461436c90ba80ef000400a8051006a104432a865300ce08dc130806b08d2021c1dd809900ee0bb4040844917fa516c0a94081947e0cca03bc03500a202a41dd80990952137c4ee84dc80d7347403d86a90b860fa40da809080a3188c033805106a608746bc803500de117c0358ce7010201dc000827e81030c8c16b857707321ccc000870301de284203bcce720161594083406b88be194c32a806700a20d4c1a8821d006a021c0408237041e005424c806b02f209bc1de825700ee0be40008dfe80ef000436c8d7a80d7518c09a8249075e0e5400a807700d6038c1b5406b802a01dc24c8001020201ac07180f880d702bc06081db1f210146311821d1af200d4033808701021954329845f021a01ac028834d075d0536000844880a34be43c786b706b209241dd8647029a30bc23784e500a1053626f84dd11a207b2086c06b25f2194c32a8237002a08c41df834d029a043438a831100ee038a086c23725f20d340a683bf0c8e06240868377018206720c4c46f03120bfc26b8d510a4a0c2c11282f90866128a0c4c0c104d611bc02881890166000417b8f54829b11d41df864703da05341904231a5f21e3c3298655046e1adc1ac8249077621ac32380c104622fdc964819c8463137c26e8331046107660ec8dfe84bb0b74815424989120322112c2e10751076e24a82a2837706ec0918ab4806b00d4311416f874e0e9206fc54b061100d60338015006a037c6bc831d19ce347206fc4150e821e3c18e8c8104a20f041f6405fa05e017c85540c9882e1f8203bc29b01be05ba01ac0671af2032420a821d0caa194c97c8035047a0c74a40835906061ad495083e7061a191c158807717fa03049948da725924e6c1d3819c80ef0004210844900ed058624e8344806b019c3298655082a032401a823d063a52040b08646806b35e497c8067082a117c32a871b063a076c26b8035018213620edc067063a1c5410e80c906b205544a6419383263c2a07cc0f9215a40c4256915e81f31b6412e90ba8193019c22f8001043a194c20a80c9027635e497c834d04fe029c11e833f19561094149844919e20b34666855b0696111c07440c9882a1d1c22f8d7925f20d34322820f063a0cfc65580c901f2135c2418381233a468478782b722fd03e63a383bb03b603e438a822481930eec064422587b206845d041db877603e426391d907b103ae295852880cf35e403385c30d3603ac033801528ca05e63c7825080cf188ca32803308be194c23480eb1a3a1d043c78415026a0a04066850b05a2102c0bc80191b924b240ce83cf00ce38842b084d8817f4ddc05f829682f3118c14d416f84920f92099c39d073e2bca075c35f002a03ac97c82a9026603d207ccd7901f20eb42b089210bfa4a4c2148d110dde05e2075c62302de08741ad803307a20eec22f8653082a076c3c780eb185e00cc1d681ef17ee04ec2058da726ea0dec25f40eb81f207bc07541db8066105422f816f043a0f3c3c781db0aca0304329845f00661bfc3c78415030e4b5c9a68209195608920edc3bb04da019c0dc840a82df188c1dd86550ca602640198415271e068c22f92ed06b6076c09d81ef17ee369c060878f08161ad436f894d070205bc1a341db818200cc025835b082a194c22f92ed0f1e0b942b282f103b632ac96b822508110bc6976803309560bc2172c033082a4bb40dc850b084503260dc84df0192137212ec6d904ba3ffa112c4e70692089417244e780ee05ba272c00101661ab226cc001182112fe9cd8347870200041a342e59dda3cec1728f1a897715a42b6856f18e90c6618c8f38894b2a0c544870314f910de2098240863b142c11e43098a6a318a0c8c30916c504ce33285c30caa194c0c881330639099e133843715e50e061c09417167a14fc598437b8ac20dea03fc07f0ac90dee1a4816f982205bc113837a88af152c2ab8b068193158428e80c8886f15345dc440985b210dc090407780ee307c2a88c3080ef15142a58c2280131d8c004807684c7000413143b980020ee20d8c72f03610f6e0008b188703153422b42b98e160ae21b4c6b1081108c62fd838082d305a41184057835a015a16ac5a105a907a60f4881a86cf079c1b3435d8ad60d72123c56b048d0ae638b82b8848b1294122836883c307844e443898a0a2632197c39b1e510be61c88389073e3132178c1870dfd0bb60c584f085d713e494642e98a6a2b42041c2f105d20bac041900485d70bb4175901285e30cbc1ed90d705f2400a09cc13906950bbe019822e85d30bbc17482f120bd03e626380f88223044416544578aae115a204c40909d9128e8d6920f05ca437224ed05b21c20bec90a44978a6a15345824065a4ce3764032448d857a06540b6448b82ba3b22243c40d147d0f7693c8f9c872b0e541ee90f50b6243c2223c1231cd618e220bc3bd05950cf60bb833c85ef0bdc16e855e83b7111c61e841681c7076c25480e30de902260448032890308dc01942ff89ae115424b42cf85fe0dfc37482ce88eb0c4416c846e88af150465942cd8dc20b321a4c2250c3a0d242198ecc844b3044112816e88ab26ec26f4441830e0c34220444b87760d340cd823c88831e44224443b8956) (ReplayFast.packedGroup 6 0x77e000903e83b7014435f825a83b3153c1ab41c3887e0a2a0e0c54b05d106fe0008db11a8a07620dec001100a3e6c13e919e837730b423689f08337020424941938e821b3c35386a5289200d41b3417f899e27ba09bc5350a7e2ee2085c10b026d05c6010835e82db00841204083810604820abc15715ce2b820abc1231145052e38a870d0156055a0a2c02d09c6354a07ac5c30fb6443420180f4823b146c341400382ba12dc001411783be1f5c12f410f847600ca076c20f05dd03ae3fb86c70d86444a033c62300ce04ec23480350b861b54075814b036a0854090800103e103ae01a80d500ce01042e285c30b320eb409b81ef17ee123c22a856108be1bbc68882c280cf00d42e185c501aa00cc10780010daa0164033403588da171401a40d98b2a16441c78cf081ab090401240b588da02d2068c2570201031e1a7831e818b18ac35140b984361f7c3b688071b8203b204ec0330049008e01181d50066074407f88b72572034c06a81e90172043c04e82a5149502e601981d501fe11b41b18516813b031c2bc8a9f018a00cc0ea81d101fe03640878d0101a60274063852b01d6008c06a81e907a204ec08b84d501a20a8400080b910562b8208bc3bb08da11540bf811681a30a840008f9a818b008c0ea83bb0dea0afc06385790046075406980d501ae145c0f4810f07b21d14062835a818f02742868023023a07541dd8a5f01a22edc3a283d9027604dc37a8e7d15da043c58780c701ae036425d8bb903820e0c1a78b7116c6155c4d683f716f205c41948bac81a3008c35c835b0d7207541dd81370dea39f408780d7018b0a9454f409d804611ac0b6809d069e064a04ec023013a04dc09d81ef09a236941e8835b161e00cc1e680c4813b075404e802302da4a841a792ed153d0276068835a804702740ea874507b2187c02280410776340445b87552572003c0a28a9700462bd20a2c0410092105204ec61f028a0eec02080451a02075445b8755257211ac022813b06b6010407f8049013a131c0f68193a5422a7a04ec04100920114008800f022e027421693750b3603120a2c61f077601040228d0103aa22dc3aa80490022008409d84cd09a605120c5c3bb278a1a5c010416f95ea121428982ca82db131ca2d416188da05b40b089d082db11b4234883482c311b423489cd02c2272c00a874105aa195c318857d071227220b0c16108da1d0432b801508d2273413984f71391058623684e1043d027e04f8f1082af0c5410341559eaa3b241168f9c81f3186c07c4153a4ce085c0d5807a829b2bfc8c1411381aa17ba04fc15d207501d603a931519e9015e04f8a8303963032010c61f00ae00840cb4057847a008445b8d01075e07541a68057037900860e880208223175c2b0410d9dde0574807402380460a4432340f98c3231b2054c4c307f1027e0e681d314f9008630f802081270c3c0494097894e0554049c09f0379022e284942480ff11b4a0a4021841e08f404981d51e460d34010833f01ae11ac05483d90e1e4e3420680f90232022c6e2807f012e137403e8a8b088e000455a40f9881a0b6404b40a9804208f4235809303aa0cfc5e4834d1e46083c2068097029a044c08c938d09ba01f4545800117e615940dd40978002019e13f80668043024c1a681d5047a008407f805780ae2bd2010c4150126075401083d90e161c3497680f3069a3c8c11e81e5008e025c16c811102a633ea04bc3fd012e22a4237402181260d340ea823d041e03941e8816100420e54246814d0151008623580471b7e043403c806903360e4c0b683f90bba00840e18aaf02ae0da4a0884c3029a03e4132416182c21052054c0010151058611e81fb01260d340238dbf00f20584040880082c3011c6df82570ff20a3c12c40a984fe02a40c98acb0db20e6c8bd410d8b22172422c819a8187002c859409388d6095419183af03160d4409a8d5d01f608f42308093081a4d2c0da81b9159e15941018160812708f420a804703ca024c3fc81b5280e030c0d5810d041a025c1bf859d02dd062e1d7823d041e0d6492a82d9000211bc0c5848700cd0436086841482a706fc088808100d20c12086c46d01ca054c0ed82490ac21594252810d07e6109c27f87a11815095e38b83d3271909561d781968493303c3d08c2c847311b462d423181aa036411c886084072b3c1a540918122057410142259b0a17aa108cc210c2a308a0f6c43b0829024619a809081c7038c1f541dba40e484c19790e0813f027c1ba85cd065506fe1ba8110836b06fc0ed415388ae054a0c4cf0722e647dc11390d4826704cc13b40a18a4602820bcc5b11d1d05ce217831882a72c342a68c30821b30346188bc718662c1a07cc49701f1041ea23931304aa1bac29341018776340495c821681f32c1c2a08c26819b460c36c90b8816b02d41d78106816b03e405a8489020e01dc06683cf0e8e2f0415c8e7d095204041ad847d06220c3c32386310c6a18dc31e8a6b04220eb205ac107075e01dc06680f91b2a30bc05a8275002a131c2e48518820f03e403b8107008a4a5c1fe410780ee065a080c747069a36541e79357032a18cc22540f989be11a42b0807709b60304077c00101b90336a2480cc80db000403640e387fe344a048cf331e5e10f47664077806a188a035c173215a16d48c040678242))) (q (q (ReplayFast.packedGroup 6 0xb1a025c20f00660094107801b00021d141e78069019606b4064804b0891032e107874500360f3c06d80330002025c3778135009636940734069857a065404b404b841e1d1400d83cf01b6052c01980010196025c034871706e21bbc068820b251a21dc073836d0095039e1db8c4b0701012e0d984c5099e046c1e480c10095032e36583cf041e00cc000874506e605f407b85df0ac60edc62580ca81b70eb400d40c983de2fdc0fe80e703c9006e109820f034e1d1415f801b0d9603242e1825901b609243c7849a81b7170c164910c81931d141ec81d50191006e3a283d903aa006c064c0c1032d006e10781a700361d14038c6cf1aba04d409f401b8e8a0f640d0820f034e01c410382050b36006400d8253059d01c610781a70e8a0f640ea81a125da00cc00080db024a082c00d82cf148603246a8807107bd049610781a70e8a0f640ea81a525da00cc00086a70bb202ac95e928d040601c40fd83b680e3083c0198e0503b201c47848ee304f20a12032c065024a05ac0a5c207042e365c15341258c1204941b88096806f00dc018803d1d8d04f638a814b031e003c09e425d87960e7c9758c2484b71e948c140098b6208b400440398d7e00e417d87ff0eae1e5c2c288471a8108462a58bac83b30d840ec8a270a7228b2046c001011908361b28ed8841302ac10441f98af6004c43341ed9ffe40f413d819a83bf459c85c82e32079017e02f820d04ba3ffa0abc25f08290526034820a827f0a9c2ee820b066e0502070c00104b502de2d983f0812716f452e92e30fce161441f408f8c32351a02cc0b7009d010602c8041011e024c1c88b5c812729640e5846d173a19342308b8c811f0104070846b0126023c64a839908c204fa047c04101c211ac30c809308c2023a07ac3990559023e047839906fa03d2047c00124c6023c18b40f580020e6455f83430c32086a070c46b08da010455d8343000232443a88c988127074c0e58ab880b3010402c8093000211b40a483c501c2190459983c301ea055a070c3c308da4e340f681df04c203842b887b522ed077e0fc875a82af0ebc1fe4149811208f209fc64d18e1048e044802080b301642368be3008229b40e5864d08c22f6a02cc04107222f12020c04100b21a5c049c08902d9016613993c5008301045e287f315f2048c09d8b4b000212c2020c27303aa1fcc06b804100b2024c0ea80d7278a00cc07f874507b2095c966813d9ae236fc04bc06903f9024e0ea80d7278a00cc07f874507b2095c966804108da003c0fe8295000207b4049818702ad024e76a903d25a20a0a020c13d0082011407f405984e61fcc09f869701ae0754044805903160d6c0ef82950002024c04b81490efa30720efc46d0c460c340008149042205747894059a6d210940008058827f11b434b81df04ee188c000813e84ef30846ce8c9684e73024589813b0c160e741d7819a84db00043b54181958e00bc0c04131861a0af2039c13100e504f6098813c82db04c40b64171826205c2010c1310041024e0988092812f04c404b41538262054a135c131055d080e098820284cb04c425e41478262051a128c13104a102de09880b6813304c404c4079826201e20fec13103f909860988402842f04c410b4069826201a20eec13103b9097e098859684b304c42fc424982621ca2122c1310ea9073e098887a81ef04c432340cb848a2cb407b8c8f0a9e323205cc1cf057618ac06580b907ad0896789815b2079078e0338624837f04c426040f5826203d20d3c20f0066061a0cfd47b25424d2a0cdc001205d01de30f807682ff02bc57741698b7616d48d1413f8c3240f2095c6371ae9029e0ab80a7146a04ac528400985f60022098c1bf02d104b602980310b66174411241158cd205fa086c02d02ba04b2084c46d14c1040e0b089ce81d708843df40d982ba3c2203ac05500e901ce189821680230b9c26183f90022004c08a40478c1a30fc1248435008e00048c0400980721ffca3a80090f31011e0758dbd008e00048d24047882603642068073097203ac02380010c320304236809f2332130c55d407380e6040c27180012319040e25c82fb0b76041432d847f1016186c42a825881b303ac02380012075011e02380d881d7092421c8001233901ce12484392216092421a90f100e6104c7774073849210f47b3804700e6036626881bf021204fa039c249201e01cc20690f881531bb46824073887a3d9c6de8073222616b41fd80a9220e130c06c865d0336432206cc06f021a444c25c80d9064601541fd802d0be60f8c07586bd0336390c86481e302062fac44087710eee1d34419874b10b217542e9841d0d1a100437983a081d7066c25c8e4321921a2c081819e81b31b540758abc8153444c25c802d020a196c098877505e6434c037810d09c6321423f875d101a19e43f8820f083e03648484073805a01bc21e8f67008e36f41fc80a9081a1264883911321f204342718131020a196c02a8c8508fe1dd4179875d101a434c33c80730fe2083c072841f080a372484885cb19f104c6082802d02ba138c0d3813084b3127c53a42498002464a101c70b040508ee0df846483db11b40f641e5841616740f2859105d6081210fc33f048108361c182de84071c5c16941fba5da0cc20f8c5c519c907b6033944a83d308d436381652631) (ReplayFast.packedGroup 6 0x31e0ea808901fe034c45b8d01048a10ac0288065009611ac01084db0dfd031624c805100ca187c025808908da062c34b80010506053205ec03107e1027e044804b0829014605e81a701da083c032835b0626118430f804b08d602242368001163a038c21a809f087e014409c409f813e011a05ec1a7041e012c04492b907a901969e281d5259a0224025841524ce069c9e286b90c3e012c044846d01ca00041418064815f012c29880a6811718ac54e407981ea11b45a08079060d021623680370432010203dc1d30172152c53c4065a3463c4c890812d2305012e0448065009605b2032c08500ca012c206861f08d6022403d808901620d6c0ac40858c3e012c0328085081a022405880af0115021630f804b00ca1b5405e8323011202c404240a188d60284062821b0396074c56b40c58c5618b45ef40a188da2aca042c46108d611b4084808504e20004002856714be02845c740bd8daa022405880230117000401cd0b9234e468c01c903c80f728fc0588a9e80cb0194235807388da01fc045879280cb012c36a812300ca11b41414065834e103405e806500f6068c0258d5d0daa083c0448073083622da032c0bd090e083c044806480bb0934657805c817b01fc235846d284a186430d80bc815f012403d8d91029e169204fd0b1045a3c32025c001018e171c230861f0112012c927819708da1a5c6ac80c48097031c93b840d08c2187c04480e5099e132406580d9009602c478991a3207a466c0a2918e809711ac044846d01ca509403f808f013e14242d787930d2236440258fff1daa40cc017822d00e9012e36686cb08d602240ae8f0f1dc60b8c78283af079e0d3c9e2801b015e0b3402540d9a2ee066c06c807e8197187c1c1819707ea50cc20c40c781120352062c6cd037d02f627f8cac8163052c79e40af828e099421682b3039d02860e580c48133032c78940978396040203cc46d16820e5c6364077981a06ec05c8bc680d70ecc0ae808c80a311c40508078806f2c9c01b8a13015e000409d817502f900de55d806b00a200dc62a405180d6308455d847706820142035c46b00d631540ea8041050e38e40e293c5018e04240a98c43000207cc0ba813b202901ae593846b1922231c610405182124f1464b403786723082003c623006e01442348747069a0d4c03b846d018217142068d79076a34543c78d8904b21adc040806b075a03a400383810ac2000413180e1233a119c85a406b80ee188c2e28d15012d014603b862308da03042e28d1507c100de10e8623006e000432a8645006601dc2068051000a467485a8f0f231600bc2da8d6f016602c47cd4051834e01440a0835a80a30c5402840378ca600dc71b8076806f195401b835f06aa11340f1403780661e3c30f8001002a030401b81550ac21594668806b022e09446c4406b834e1e3c1e780bd1c4204dc0a4405184b2078a01bc03701b601dc00086550132171468a81da806f00cc3c7861f0002191400a86b900d607ac2b0813300a2126401b8f910b8a07c47108246827305cc1db41358002185c1124125814e4b3c13a409b8136028c22d410b8446057c0b2820c817b09bc6c440a7817a070c12d406b814e01aa074c049076a042c23d406b821205fc019813908da35a42b280e903c10146234813505fa35a4019874105aa195c0b08d5d024a029c09d81390aca03a201bc03704960144035818c82ff11a4084417d81823d0a084c109139e05fc00080c10c460a0c7cf410995de2ef4084846b176a153c9fd88270ca202ec5b2400f801e0064100831a82f70b1c127416b85321e4a0acd2470daa036a05cc62d02b102c66b48622800b099c23582670a6200142868ae3146a02c419c8ae08163269c2348aef01721174572400584ce14c42ab89d3016214340028b8b13a611745ca838b08d22ef20a5cb170466089c778414180360d5209fc73f070900fe01f8240825b08840964073835601ca02cc73d00b104f626481f8826f1104117413583261b5201fc00d007d0146000805082570aac1d8412583ce09aa08dd42d1fe9036e06d8bb708d22eec5df846b13a202cc53181c9036211745c94101881e28da06dc57908622efc57880db177611b44e883db27f60664344882681b72efc06d8af081cf152c4c140db8746071c2a7861704da1c1c40740d186022b7419d8a88806f00dc3d88eeb00563d72005c00b1f29032e0ae903c8107085436a80828193057c0d4400982ba12e400440bf816e1afc725407183ee21b202cc7390e663302027c209034d012e09b8211176500d62098c10801b1d0431b93571ad200d402c859b0b26168c2ff844d001a02fc0d28f2307c100d631b874126ae11b400a8071009e218c064803506a6012a064c04f00e21d049ab86370daa21fc12481a508a1013e027874126ae11b400a87c90bfe0ebc04bcd690339013e038874126ae35a42368015006a094402785ff07c101c63a087ae80b311b400a87410f9200d402c40698bfa078a032c35b0049012e3a08657017e17fc0bd804e8037083c01981870036083c019874501da0f3c0a5804b00ca1c5c0fe8097001e36fc95c812a80cb012c1078745003603b41e78065029600cc034935708e2040412b813d01ed01a6137813500e2025c1b781408097083c0258033000211a4311808f163901960a5926700ca)) (q (ReplayFast.packedGroup 6 0x60c35c82a9003a12140b7834d074d000e8c190b9000a40f4001801d2841001600291a70032007c6d280a6803f01149c14019800a469c007cda504e900168c18ba3096a1f943f487e70e9a20543a781d11f3e037413a8005001e466a002c4c70009003e8d1800d0d7e01741629121231e19cc22984e1035e00da006c025003e0164006870f0e8e011a006c4690042016407b863500b60034000801d001e191457a8243023e0064011804b0252016c010805901ee18c4015800f003a065c57a8a6b023e01ac93b8bfd09960fcc020402b801e0004015801d01b9007e012801e808f00341af874108f20d7a015c02b003a003c57a402b88be4a4a012c00d0065007e012800d9ad2117c02f8437003e003420983e7009e0d6200fc047041e003c32280610002007c02a8f131f3e00ac206918f217216d4507883d10861d343b182c50cf2466c2d4806a80ab018c00f8001008e01542e7927b008e173c206843d230d015602385af00c6007c0008061041e19142f4840d107a210c3a6876300aa09f421e90b080ab3b247ca82c500aa3e642cf85a91e85018e007829e803f0184000806508be018c234800f082a08f40cf801f04e90196000800f01b9018e12080618826003c22f806c80bf003c036401f88be146c00f80b50ab5011e00e845f001e000402f9293008e468a02fc00f0519017635f80ea80b7003c9ab4059801e306202bc22d030100c67c98f8f1f423e5476485bd02ca015405e803119b1014632080fc809f003c3fd4005800a07d2025c0050205010615f8518807f00145184037800a11c201ac0a3020e1a0a013c5b504560322011c00f1832013a010c00f2891007600280c0800717040a18002802f171c2c140158c46003e23680c10046005c0348067000e0274087803f1a2a35e432a81dd0e2a02ac030853100de003c2368015010e08742b2801d119a15840138177067a02942628d61002a008451f83af06ba06d4041402380d2000400b8d690069005e0038017004900864f081b7027e03c2007c007001e10440124017800e0902007c00708220902002c61f08da001400b8001011e45cc2368017011e008c2358057000200140078c13186a2a240688343065a2da460286ab02a200845e681b50171008630f808901ae4e7c42780370449003e2368017011e008c00080050c3e11ac044802101ae01041cc82ad070e075c15a8a83185a1aac9cf800f109e04d401bc23b01fd0086011846b00ae11b40728021181a303c5e1854b0c5a09b2010c399055a01da00bc001000a187c00b80210c3645ca010c017000a008c30f846d004203e48b9402188d611b4010805b1979008600b80050c3e058a00bc02308d611b4010838d002e0ce4192839100fe299456b8adb152a498c031805d00f5005e011838d08d611b407c8c69171631b455481cd064e310400b84ff14f6317c02c937501bd005e2368c6d0c5218b400b8bd88043008c235846d00420ce401b838703ae319402586290c5a005c5e9404b80420ce4236802308d600dc632872f0c36193c4288785162a155c05d403780420ce41cf861b004611ac236854b039a14149d18c83010a1c1c1368a9b18c24dd411c4021800a008c235846d00422a9402f8aa30a96097433b86c30daa2a9a010c39f0c36008c235846d055a0e1c0eb8ad30042225433140218c5218b400b8a72800b0014011861f04a90016000861f08da11ac01b942500a2012c8c190b901123c4c07d80f30046468c058800506a2008404a9167075e07440f6815d096e31da002c02308d611b40c88b8514be2ee400280970211016662b8505155100de01b804188da008c07c80010c3e0ebc0da9176806f00040118059036a0c8c067846d00ca0104095803680cb0c8c2b3854d0a6a187c057875100a2016c0978c7f0c520194038846118f501c6354941108a62c82032c04b0112118420a80a125264d2c118829c80b7008c03c40598002008c30c807880a311ac03980010112008c0b886970cee0d641af832308d611b4028805b00ca0e6402c83c70fb2215c16082690aae2ce2032c3230c3e022401181710cee0d7c1ac869700a2016c00082a9009611ac2368c0d18ca1184627862b04ba14c4092405b8002008c3a8805b0c1e00043a8805b0a96008c2368509154a097402fc4610115016e2a5802308da04845538c6b073e073412e870701cd0146000802308d6017c02d8c6f0ace014445f405f8002008c235846d197a31a46188391025604bc5fa805d8c52005a02dc02308d614240008aa90ace0704028d37500b9008e000808908d6187c011806500e63c4a011c08901aa008c0258089082a014402d808908c2012c20a83d104ae055c000828703a2031402081d503a2019430f804b08d6022408983ad081606e41548125098a0442028c0890096008c0e8805100ca187c23580c5000203640998aaf00420d344bd807300be033202dc02303a2031402880650c3e012c044846d043e0d6c00084ab05060c0c8c191a300e24482011c0510096022495c805b082a035410f802280b70754044809101fe340445b80650c3e012c03e80ef01a60754122805a80fb075404480ff01a622dc68082450c3e012c03e800101ba337413a409183aa022407f80d3116e340412292b900ca187c025809f012210b421582a9018e08fc085851b033d) (q (ReplayFast.packedGroup 5 0x186c00140118002004200bc619002d00660088274801b00343da4017801a2b6a003c007000204ec26a84d304e9004e0038197090a0eb2004cf9d1d92006400480130eca1fb44368016803312dc00bc0111f2500267ce8ec9091600247cc8f5502aa08a463b8f8f02323e32004c1051f3a3b242458f5502aa009c0048c771f1e3e8400a8f8d0cd20062009c1a719de3db2008c0170026006c00e8011003e3d5400e83dd0042104c76440219f4208b4004802f1e8601242688c37081a1ab46c68f94802309f421e80130036007400f80112176030c20690ae802300448584013a4ee007400983ab1ffd004e00d84cf0c4e00a4021801d003e00840098023087a183413e8af52166047485840238b5e3b240aa815d05b64c62009c01d24f6006c3138013087a10348c48473230d0086006801b099e12843da401f9f3a09f485b401b803a183400d8f5502363e6c21c8f97003e49dc7a1819708263b240aa84b302ba31dc57a8d2b1f19007e00d8f9b08723e5c2068f950c1a046c2098ec907ba173c7aa837915ea065c69586ac8037183422281bc80173e640058f9c800b0054002801d04a9001600a80010006186c00680150002000c30c803f001a001400a800100064da400d8793003a02cc1ee4005801a007c0008005002a000ca128323006e00741dc80230042101c04084430d59008e00680150772000c07c843f0acd008600694250c36006c3c984fd0c3232b200dc00d069e0d4c00d8282800b0034000801d000a0054001840d10262bd4a1686bf0f26357404d817b090a112426884cb105600d421c8490803f0004006801500061b540b54017802a000a007c443000500160068036800700148c1800308263c4a002c017234e0fbc00281d1001d005e85c803d00063c4c25a8017224200cc10791a30ba202fa00bc4b52172000c789848122e606244084003800a07447cf8005000649dc8d390b902d200bc03780b123461afc206918f016601d2002c017000a000c7894019890a212200bc019207a0014789802d2172468c0b480b10042007c17d82f503be469c8bb8669002e171c34d81270d7212648cd80a9263204148c78023021a01340299121061a04c49a5805104c1008e85c903d003e0bec8d381df022a467c0c2801d1f3d007e01080052172468c7898057003d008600280988033001478980030032007e206918e8033468c81e80051e2645cc0ad802d03d208d433c80ad02ce1d748d3874d28ee0b14270813d23350016209903d0066083c8c184b7007240f4019820f000a45cc60090b8800b00cc107903d00760fbc11b91a32172033489080b705ea077c3f391770e9e) (ReplayFast.packedGroup 3 0x3a005400080031eaa004400783b88007001400883b90002000c13e8007096a12bc25b844f1f3636941d940078002000c13e809d041e1ff457a80070766003400c80dd0012134c6e2803080130004001800d0032134c26384110016113a003c15f0c36005a002c011077200040018005000e0ecc25b801b04fa00240198013041e3e3417186d8803700441dc80010006110c7aa4005803600441dc844f000a0ee40468ba30fd2211c25a8001187e10540ff8179041e069c116865d25ae429a002c44f096a000414480030066083c61f86bf01260014006401b8002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33182 : (runProg 6 (evenMask 217) (s33182,get4 s33182 0) p33182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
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
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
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
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h38 h44 h76 h78 h82 h86 h88 h90 h100 h102 h104 h108 h116 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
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
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33182 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R Z7040 u82 82),(R u1 Z3 1)⟩,⟨Z960,Z4853,Z7695,Z960⟩,⟨(R Z1787 u36 36),(R Z5518 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2738 113),(R Z6362 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3886,(R Z7170 u116 116),(R u100 Z177 100)⟩,⟨(R u22 Z1098 22),(R (R Z4973 u76 76) u90 90),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2108,(R Z5836 u126 126),Z2108,Z2108⟩,⟨Z2978,Z6586,Z2978,Z2978⟩⟩,⟨⟨Z406,(R Z4252 u126 126),(R Z7268 u82 82),Z406⟩,⟨Z1314,(R (R Z5104 u78 78) u90 90),Z1314,Z1314⟩,⟨(R u44 Z2252 44),Z6022,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3232 63),Z6789,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z682,(R Z4720 u126 126),(R (R Z7528 u88 88) u116 116),Z682⟩,⟨Z1499,Z5262,Z1499,Z1499⟩,⟨(R u49 Z2509 49),(R Z6186 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3454,Z6938,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,Z7072,(R u65 Z29 65)⟩,⟨Z980,Z4894,Z7740,Z980⟩,⟨Z1885,(R Z5569 u90 90),Z1885,Z1885⟩,⟨(R (R Z2802 u86 86) u102 102),Z6412,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z238 65),Z4036,(R (R Z7199 u82 82) u116 116),(R u65 Z238 65)⟩,⟨(R u22 Z1184 22),(R Z5006 u76 76),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u44 Z2140 44),Z5855,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3025 63),Z6658,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z470,(R Z4413 u90 90),(R Z7318 u88 88),Z470⟩,⟨Z1393,(R (R Z5171 u78 78) u126 126),Z1393,Z1393⟩,⟨Z2329,Z6064,Z2329,Z2329⟩,⟨(R u127 Z3259 127),Z6817,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4748 u76 76),(R Z7563 u88 88),(R u79 Z742 79)⟩,⟨Z1519,(R Z5297 u126 126),Z1519,Z1519⟩,⟨(R u113 Z2533 113),(R Z6232 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3501,(R Z6958 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3797,Z7095,(R u65 Z63 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R Z4914 u76 76) u78 78),(R Z7812 u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R u38 Z1942 38),(R Z5607 u126 126),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2852 127),Z6470,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R Z4072 u76 76),(R Z7218 u82 82),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨Z1236,(R Z5042 u76 76),Z1236,Z1236⟩,⟨Z2156,(R Z5872 u126 126),Z2156,Z2156⟩,⟨Z3086,Z6710,Z3086,Z3086⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4524,Z7423,(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1410,(R (R Z5191 u78 78) u126 126),Z1410,Z1410⟩,⟨(R u38 Z2357 38),(R Z6102 u82 82),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3295 127),Z6886,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4769,(R Z7602 u116 116),(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5418 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),Z6270,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3574,Z6981,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,Z7128,(R u65 Z117 65)⟩,⟨(R u22 Z1081 22),(R Z4934 u76 76),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5744,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u49 Z2932 49),Z6532,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4120 u76 76) u126 126),(R Z7244 u82 82),(R u79 Z346 79)⟩,⟨Z1295,(R (R Z5059 u78 78) u90 90),Z1295,Z1295⟩,⟨Z2189,Z5978,Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R Z6749 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u44 Z583 44),Z4660,(R Z7493 u88 88),(R u44 Z583 44)⟩,⟨Z1447,(R Z5230 u90 90),Z1447,Z1447⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),Z6146,(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨Z3355,(R Z6909 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4811,Z7642,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5490,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2645 u116 116),Z6312,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3619,Z7008,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3688,(R Z7044 u82 82),(R u1 Z9 1)⟩,⟨Z966,(R Z4858 u126 126),Z7703,Z966⟩,⟨(R u100 Z1799 100),(R Z5535 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2745 113),(R Z6372 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3982,(R (R Z7174 u82 82) u88 88),(R u100 Z186 100)⟩,⟨Z1130,(R (R (R Z4978 u76 76) u90 90) u126 126),Z1130,Z1130⟩,⟨Z2115,Z5841,Z2115,Z2115⟩,⟨Z2986,Z6594,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z434 65),Z4344,(R Z7281 u82 82),(R u65 Z434 65)⟩,⟨Z1366,(R (R Z5112 u78 78) u90 90),Z1366,Z1366⟩,⟨(R u44 Z2261 44),Z6030,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3247 63),(R Z6795 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z694,(R Z4732 u126 126),(R Z7533 u88 88),Z694⟩,⟨(R u22 Z1505 22),Z5266,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2517 49),(R Z6198 u82 82),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3460,Z6944,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3760,Z7081,Z35⟩,⟨Z984,Z4898,Z7755,Z984⟩,⟨(R Z1918 u102 102),(R Z5578 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,Z6434,Z2806,Z2806⟩⟩,⟨⟨Z249,Z4042,(R (R Z7203 u82 82) u88 88),Z249⟩,⟨Z1190,(R (R Z5011 u76 76) u126 126),Z1190,Z1190⟩,⟨Z2144,(R Z5859 u126 126),Z2144,Z2144⟩,⟨(R u127 Z3050 127),Z6666,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z476,Z4444,Z7343,Z476⟩,⟨Z1398,(R Z5176 u78 78),Z1398,Z1398⟩,⟨Z2343,Z6072,Z2343,Z2343⟩,⟨(R u127 Z3263 127),Z6835,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4753 u78 78),Z7570,(R u79 Z746 79)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u126 126),Z5301,(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R (R Z1549 u78 78) u90 90) u126 126)⟩,⟨(R u113 Z2537 113),Z6242,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3531,Z6965,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,Z7101,(R u65 Z70 65)⟩,⟨Z1063,(R (R Z4918 u76 76) u78 78),Z1063,Z1063⟩,⟨(R (R u38 Z1950 38) u40 40),Z5650,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z2872,Z6486,Z2872,Z2872⟩⟩,⟨⟨(R u15 Z308 15),(R Z4080 u76 76),(R (R Z7224 u82 82) u116 116),(R u15 Z308 15)⟩,⟨Z1274,(R (R Z5046 u76 76) u126 126),Z1274,Z1274⟩,⟨Z2170,Z5954,Z2170,Z2170⟩,⟨Z3093,(R Z6717 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z524 15),Z4542,Z7435,(R u15 Z524 15)⟩,⟨Z1414,Z5211,Z1414,Z1414⟩,⟨Z2361,Z6110,Z2361,Z2361⟩,⟨(R u127 Z3300 127),Z6893,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4777,(R Z7609 u116 116),(R u15 Z763 15)⟩,⟨Z1629,(R Z5428 u90 90),Z1629,Z1629⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6282 u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3586,Z6986,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R Z7134 u116 116),(R u65 Z128 65)⟩,⟨(R u22 Z1085 22),(R Z4955 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5749 u126 126),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u113 Z2947 113),Z6548,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z365,(R Z4148 u78 78),(R Z7248 u82 82),Z365⟩,⟨Z1299,(R Z5067 u78 78),Z1299,Z1299⟩,⟨Z2231,Z5990,Z2231,Z2231⟩,⟨(R u127 Z3163 127),(R Z6753 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z618,Z4676,(R Z7500 u88 88),Z618⟩,⟨Z1478,(R (R Z5234 u90 90) u126 126),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6158 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3393,(R Z6915 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4818 u90 90),Z7648,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5495,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2670 u36 36),Z6320,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3637,Z7015,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3704,(R Z7051 u82 82),(R u65 Z20 65)⟩,⟨Z971,Z4885,Z7721,Z971⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5540 u90 90),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u38 Z2756 38),(R (R Z6390 u88 88) u116 116),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u1 Z213 1),Z4000,(R (R Z7185 u82 82) u116 116),(R u1 Z213 1)⟩,⟨Z1171,(R Z4988 u76 76),Z1171,Z1171⟩,⟨Z2131,Z5847,Z2131,Z2131⟩,⟨Z2994,Z6606,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z446 65),Z4364,(R (R Z7290 u82 82) u116 116),(R u65 Z446 65)⟩,⟨Z1371,(R Z5124 u78 78),Z1371,Z1371⟩,⟨Z2295,Z6038,Z2295,Z2295⟩,⟨(R u127 Z3251 127),(R (R Z6803 u88 88) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4737 u76 76) u90 90),(R Z7542 u88 88),(R u15 Z726 15)⟩,⟨(R u22 Z1511 22),Z5289,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2525 113),(R Z6210 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3467,(R Z6948 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R Z7085 u88 88),(R u1 Z39 1)⟩,⟨Z988,(R Z4902 u126 126),Z7764,Z988⟩,⟨Z1923,(R (R Z5583 u90 90) u126 126),Z1923,Z1923⟩,⟨(R u127 Z2834 127),Z6444,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4052 u76 76) u78 78),(R (R Z7207 u82 82) u88 88),(R u38 Z262 38)⟩,⟨(R u22 Z1194 22),(R Z5033 u76 76),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R u44 Z2148 44),Z5864,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3061 127),(R Z6690 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z483,Z4460,(R Z7400 u88 88),Z483⟩,⟨Z1402,(R Z5183 u78 78),Z1402,Z1402⟩,⟨Z2348,(R Z6090 u116 116),Z2348,Z2348⟩,⟨(R u63 Z3267 63),(R Z6845 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4760 u78 78),Z7586,(R u79 Z750 79)⟩,⟨Z1553,Z5305,Z1553,Z1553⟩,⟨(R u49 Z2543 49),Z6250,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3547,Z6971,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3831,Z7107,(R u1 Z90 1)⟩,⟨(R Z1071 u86 86),(R (R Z4923 u76 76) u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2002 u40 40),Z5732,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2884 u40 40),Z6496,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4097 u76 76),(R Z7229 u82 82),(R u15 Z320 15)⟩,⟨(R Z1286 u90 90),(R (R Z5050 u76 76) u126 126),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2180,(R Z5962 u82 82),Z2180,Z2180⟩,⟨(R Z3119 u116 116),Z6729,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z555 79),Z4624,Z7452,(R u79 Z555 79)⟩,⟨Z1429,Z5219,Z1429,Z1429⟩,⟨(R u38 Z2365 38),Z6118,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3323,(R Z6901 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z767 15),Z4782,Z7622,(R u15 Z767 15)⟩,⟨Z1645,Z5459,Z1645,Z1645⟩,⟨(R u49 Z2598 49),Z6290,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3595,Z6991,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z158,Z3877,Z7144,Z158⟩,⟨(R u22 Z1089 22),(R Z4961 u76 76),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5819,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2956 113),Z6562,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4172 u78 78),(R (R Z7254 u82 82) u116 116),(R Z379 u40 40)⟩,⟨Z1303,(R Z5071 u78 78),Z1303,Z1303⟩,⟨(R Z2238 u108 108),Z5998,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3175 u126 126),(R Z6762 u82 82),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4692 u126 126),(R (R Z7509 u88 88) u116 116),(R u15 Z622 15)⟩,⟨Z1482,Z5243,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6168,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3412,(R Z6929 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z917,(R Z4822 u90 90),Z7663,Z917⟩,⟨(R Z1736 u36 36),Z5503,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2700,(R Z6340 u116 116),Z2700,Z2700⟩,⟨Z3644,Z7032,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,Z7057,(R u65 Z24 65)⟩,⟨Z975,Z4890,(R Z7731 u116 116),Z975⟩,⟨(R u38 Z1873 38),(R Z5563 u90 90),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 (R u22 Z2769 22) 38),(R Z6398 u88 88),(R u38 (R u22 Z2769 22) 38),(R u38 (R u22 Z2769 22) 38)⟩⟩,⟨⟨(R u65 Z227 65),Z4020,(R Z7190 u82 82),(R u65 Z227 65)⟩,⟨(R Z1179 u88 88),(R Z4996 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2136,(R Z5851 u126 126),Z2136,Z2136⟩,⟨(R Z3015 u90 90),Z6622,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4400 u90 90),Z7305,(R u65 Z452 65)⟩,⟨Z1382,(R Z5146 u78 78),Z1382,Z1382⟩,⟨Z2319,(R Z6048 u88 88),Z2319,Z2319⟩,⟨(R u127 Z3255 127),Z6812,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4744 u76 76),(R (R Z7554 u88 88) u116 116),(R u15 Z732 15)⟩,⟨(R u22 Z1515 22),Z5293,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2529 113),(R (R Z6222 u82 82) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3495,(R Z6953 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R Z7091 u88 88),(R u1 Z43 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z4907 u76 76) u78 78) u90 90),Z7774,(R (R Z1017 u82 82) u88 88)⟩,⟨(R u38 Z1932 38),Z5601,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2846 127),Z6456,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u38 (R u22 Z267 22) 38),(R Z4064 u76 76),(R (R Z7213 u82 82) u88 88),(R u38 (R u22 Z267 22) 38)⟩,⟨(R u22 Z1198 22),(R Z5038 u76 76),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R u44 Z2152 44),(R Z5868 u126 126),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3071,Z6700,Z3071,Z3071⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4488,(R Z7409 u88 88),(R (R Z507 u76 76) u78 78)⟩,⟨Z1406,(R Z5187 u78 78),Z1406,Z1406⟩,⟨Z2352,Z6095,Z2352,Z2352⟩,⟨(R u63 Z3271 63),(R Z6878 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4764 u78 78),Z7596,(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5309 u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),Z6258,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3563,Z6976,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3848,Z7122,(R u1 Z103 1)⟩,⟨(R u22 Z1077 22),(R Z4930 u76 76),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u104 Z2009 104),Z5739,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2912,Z6520,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z335 79),(R Z4108 u76 76),(R Z7238 u82 82),(R u79 Z335 79)⟩,⟨Z1291,(R Z5054 u76 76),Z1291,Z1291⟩,⟨(R Z2184 u108 108),Z5970,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6744,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u44 Z578 44),Z4644,(R Z7486 u116 116),(R u44 Z578 44)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5224 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2375,Z6132,Z2375,Z2375⟩,⟨Z3327,(R Z6905 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z794 79),Z4802,(R Z7631 u116 116),(R u79 Z794 79)⟩,⟨(R Z1656 u88 88),(R Z5463 u126 126),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2633 113),Z6298,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3615,Z6997,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3882,Z7159,(R Z166 u36 36)⟩,⟨(R u22 Z1093 22),(R (R Z4965 u76 76) u126 126),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2096,Z5830,Z2096,Z2096⟩,⟨Z2968,Z6570,Z2968,Z2968⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4188 u78 78) u126 126),(R (R Z7262 u82 82) u116 116),(R u104 Z392 104)⟩,⟨Z1307,(R Z5095 u78 78),Z1307,Z1307⟩,⟨(R u44 Z2245 44),Z6014,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3200,Z6777,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z658 79),(R Z4708 u126 126),(R Z7521 u88 88),(R u79 Z658 79)⟩,⟨Z1494,Z5254,Z1494,Z1494⟩,⟨Z2454,(R Z6176 u82 82),Z2454,Z2454⟩,⟨Z3420,Z6934,Z3420,Z3420⟩⟩,⟨⟨Z948,Z4827,Z7687,Z948⟩,⟨(R Z1763 u102 102),(R Z5507 u126 126),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2727 113),(R Z6350 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3661,Z7036,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3682,(R Z7041 u82 82),(R u1 Z5 1)⟩,⟨Z961,Z4855,Z7696,Z961⟩,⟨(R Z1788 u36 36),(R Z5519 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2739 113),(R Z6364 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z179,(R Z3974 u76 76),(R Z7171 u116 116),Z179⟩,⟨(R u22 Z1101 22),(R (R Z4975 u76 76) u90 90),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2110,Z5838,Z2110,Z2110⟩,⟨Z2981,Z6588,Z2981,Z2981⟩⟩,⟨⟨(R u1 Z414 1),Z4320,(R Z7270 u82 82),(R u1 Z414 1)⟩,⟨Z1341,(R (R Z5108 u78 78) u90 90),Z1341,Z1341⟩,⟨(R u44 Z2254 44),Z6024,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3234 63),Z6791,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z688,Z4722,(R Z7529 u88 88),Z688⟩,⟨Z1500,Z5263,Z1500,Z1500⟩,⟨(R u49 Z2512 49),(R Z6190 u82 82),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3455,Z6940,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,Z7074,(R u65 Z30 65)⟩,⟨Z981,Z4895,Z7742,Z981⟩,⟨Z1897,(R (R Z5571 u90 90) u126 126),Z1897,Z1897⟩,⟨(R (R (R Z2803 u86 86) u102 102) u126 126),Z6414,(R (R (R Z2803 u86 86) u102 102) u126 126),(R (R (R Z2803 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z239 65),Z4038,(R Z7200 u82 82),(R u65 Z239 65)⟩,⟨(R u22 Z1185 22),(R Z5008 u76 76),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2141,(R Z5856 u126 126),Z2141,Z2141⟩,⟨(R u63 Z3037 63),Z6660,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z471,(R Z4415 u90 90),(R Z7319 u88 88),Z471⟩,⟨Z1394,(R Z5173 u78 78),Z1394,Z1394⟩,⟨Z2330,Z6066,Z2330,Z2330⟩,⟨(R u127 Z3260 127),(R Z6826 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4749 u76 76),(R (R Z7564 u88 88) u116 116),(R u79 Z743 79)⟩,⟨(R u22 Z1520 22),Z5298,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2534 113),Z6236,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3505,Z6959,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,Z7096,(R u65 Z65 65)⟩,⟨Z1023,(R (R Z4915 u76 76) u78 78),Z7813,Z1023⟩,⟨(R u38 Z1943 38),Z5635,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2855,Z6472,Z2855,Z2855⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R Z4075 u76 76),(R Z7219 u82 82),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1259,(R Z5043 u76 76),Z1259,Z1259⟩,⟨Z2167,(R Z5886 u82 82),Z2167,Z2167⟩,⟨(R u44 Z3087 44),Z6712,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z512,Z4528,Z7432,Z512⟩,⟨Z1411,(R (R Z5192 u78 78) u126 126),Z1411,Z1411⟩,⟨Z2358,(R Z6104 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3296 127),(R Z6887 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4770 u90 90),Z7604,(R u15 Z760 15)⟩,⟨Z1606,(R Z5420 u90 90),Z1606,Z1606⟩,⟨(R u113 Z2572 113),Z6272,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3575,Z6982,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,Z7129,(R u65 Z118 65)⟩,⟨(R u22 Z1082 22),(R Z4935 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u104 Z2064 104),(R Z5746 u126 126),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2940 113),Z6534,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z349,(R Z4124 u78 78),(R (R Z7245 u82 82) u116 116),Z349⟩,⟨Z1296,(R Z5062 u78 78),Z1296,Z1296⟩,⟨(R u44 Z2191 44),Z5980,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3128 63),(R (R Z6750 u82 82) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u44 Z584 44),Z4664,(R Z7495 u88 88),(R u44 Z584 44)⟩,⟨Z1469,(R Z5231 u90 90),Z1469,Z1469⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),Z6148,(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨Z3357,(R Z6911 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4812 u126 126),Z7643,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5491,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2654,Z6314,Z2654,Z2654⟩,⟨Z3620,Z7010,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3697,(R Z7047 u82 82),(R u1 Z15 1)⟩,⟨Z967,Z4881,Z7706,Z967⟩,⟨Z1817,(R Z5536 u90 90),Z1817,Z1817⟩,⟨Z2750,(R Z6378 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R Z188 u76 76),Z3984,(R Z7176 u82 82),(R Z188 u76 76)⟩,⟨Z1153,(R Z4980 u76 76),Z1153,Z1153⟩,⟨Z2116,(R Z5842 u126 126),Z2116,Z2116⟩,⟨Z2989,Z6596,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z437 65),Z4348,(R (R Z7287 u82 82) u116 116),(R u65 Z437 65)⟩,⟨Z1367,(R (R Z5113 u78 78) u90 90),Z1367,Z1367⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6032,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3248 127),(R Z6796 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z695,(R (R Z4733 u76 76) u78 78),(R Z7535 u88 88),Z695⟩,⟨Z1507,(R Z5267 u126 126),Z1507,Z1507⟩,⟨(R u49 Z2521 49),(R Z6200 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3462,Z6945,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,(R Z7082 u88 88),(R u1 Z36 1)⟩,⟨Z985,Z4899,Z7757,Z985⟩,⟨(R Z1919 u102 102),(R Z5579 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2814 63),Z6436,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u38 Z251 38),Z4043,(R (R Z7204 u82 82) u88 88),(R u38 Z251 38)⟩,⟨Z1191,(R Z5029 u76 76),Z1191,Z1191⟩,⟨Z2145,Z5860,Z2145,Z2145⟩,⟨(R u127 Z3051 127),Z6668,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z478,Z4448,Z7351,Z478⟩,⟨Z1399,(R (R Z5177 u78 78) u126 126),Z1399,Z1399⟩,⟨Z2344,Z6078,Z2344,Z2344⟩,⟨Z3264,(R Z6836 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4754 u78 78) u90 90),Z7578,(R u79 Z747 79)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u126 126),(R Z5302 u126 126),(R (R (R Z1550 u78 78) u86 86) u126 126),(R (R (R Z1550 u78 78) u86 86) u126 126)⟩,⟨(R u113 Z2540 113),Z6244,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3533,Z6967,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3827,(R Z7104 u116 116),(R Z87 u82 82)⟩,⟨Z1064,(R (R Z4919 u76 76) u78 78),Z1064,Z1064⟩,⟨Z1977,(R Z5651 u126 126),Z1977,Z1977⟩,⟨Z2877,Z6490,Z2877,Z2877⟩⟩,⟨⟨(R u15 Z309 15),(R Z4092 u76 76),(R Z7225 u82 82),(R u15 Z309 15)⟩,⟨(R Z1282 u90 90),(R Z5047 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2171,Z5956,Z2171,Z2171⟩,⟨Z3101,Z6720,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z531 15),Z4544,(R Z7441 u116 116),(R u15 Z531 15)⟩,⟨Z1415,Z5215,Z1415,Z1415⟩,⟨(R u38 Z2362 38),Z6112,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3317,Z6895,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z764 15),Z4778,Z7611,(R u15 Z764 15)⟩,⟨Z1630,(R Z5429 u90 90),Z1630,Z1630⟩,⟨Z2594,(R Z6284 u116 116),Z2594,Z2594⟩,⟨Z3589,Z6988,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,Z7135,(R u65 Z129 65)⟩,⟨(R u22 Z1086 22),(R Z4958 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5750,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u113 Z2952 113),Z6556,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4160 u78 78),(R Z7249 u82 82),(R Z375 u40 40)⟩,⟨Z1300,(R Z5068 u78 78),Z1300,Z1300⟩,⟨Z2235,Z5992,Z2235,Z2235⟩,⟨(R u127 Z3164 127),(R Z6754 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4680,(R Z7501 u88 88),(R u15 Z619 15)⟩,⟨Z1479,Z5236,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6160 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3395,(R Z6916 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u22 Z875 22),(R Z4819 u90 90),Z7650,(R u22 Z875 22)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5497,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2671 u36 36),Z6326,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3639,Z7025,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3706,(R Z7052 u82 82),(R u65 Z21 65)⟩,⟨Z972,Z4886,(R Z7727 u116 116),Z972⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z5541 u90 90) u126 126),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u38 Z2761 38),(R (R Z6392 u88 88) u116 116),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u65 Z221 65),Z4004,(R Z7186 u82 82),(R u65 Z221 65)⟩,⟨Z1174,(R Z4989 u76 76),Z1174,Z1174⟩,⟨Z2133,Z5848,Z2133,Z2133⟩,⟨Z3005,Z6608,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z447 65),(R Z4368 u126 126),(R (R Z7291 u82 82) u116 116),(R u65 Z447 65)⟩,⟨Z1375,(R Z5141 u78 78),Z1375,Z1375⟩,⟨Z2300,Z6040,Z2300,Z2300⟩,⟨(R u127 Z3252 127),(R Z6804 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4738 u76 76),(R (R Z7543 u88 88) u116 116),(R u15 Z727 15)⟩,⟨Z1512,Z5290,Z1512,Z1512⟩,⟨(R u113 Z2526 113),(R Z6212 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3488,(R Z6949 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R Z7086 u88 88),(R u1 Z40 1)⟩,⟨Z989,(R Z4903 u126 126),Z7765,Z989⟩,⟨(R u38 Z1929 38),(R Z5584 u90 90),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2837 127),Z6446,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u38 (R u22 Z263 22) 38),(R Z4056 u76 76),(R (R Z7209 u82 82) u88 88),(R u38 (R u22 Z263 22) 38)⟩,⟨(R u22 Z1195 22),(R Z5034 u76 76),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u44 Z2149 44),(R Z5865 u126 126),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3062 127),(R Z6692 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z484,Z4464,(R Z7401 u88 88),Z484⟩,⟨Z1403,(R Z5184 u78 78),Z1403,Z1403⟩,⟨Z2349,(R Z6092 u116 116),Z2349,Z2349⟩,⟨(R u63 Z3268 63),Z6846,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4761 u78 78),Z7587,(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5306 u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),Z6252,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3550,Z6972,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3832,Z7116,(R u1 Z91 1)⟩,⟨(R Z1072 u86 86),(R Z4924 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2004 104),Z5734,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2888 104),Z6498,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4098 u76 76),(R (R Z7235 u82 82) u116 116),(R u79 Z328 79)⟩,⟨Z1287,(R Z5051 u76 76),Z1287,Z1287⟩,⟨Z2181,(R Z5964 u82 82),Z2181,Z2181⟩,⟨(R Z3120 u108 108),(R Z6731 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z556 79),Z4628,Z7459,(R u79 Z556 79)⟩,⟨Z1438,Z5220,Z1438,Z1438⟩,⟨(R u38 Z2366 38),Z6120,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3324,(R Z6902 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z768 15),(R Z4783 u126 126),(R Z7627 u116 116),(R u15 Z768 15)⟩,⟨(R Z1653 u88 88),Z5460,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2606 49),Z6292,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3596,Z6992,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3878,Z7146,(R Z163 u36 36)⟩,⟨(R u22 Z1090 22),(R Z4962 u76 76),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2083,(R Z5822 u126 126),Z2083,Z2083⟩,⟨(R u113 Z2958 113),Z6564,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4176 u78 78),(R Z7255 u82 82),(R u104 Z383 104)⟩,⟨Z1304,(R (R Z5072 u78 78) u126 126),Z1304,Z1304⟩,⟨(R Z2240 u108 108),Z6000,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3182,(R Z6763 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z634 15),Z4696,(R Z7510 u88 88),(R u15 Z634 15)⟩,⟨Z1483,Z5244,Z1483,Z1483⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6170 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3413,Z6930,Z3413,Z3413⟩⟩,⟨⟨Z922,(R Z4823 u90 90),Z7665,Z922⟩,⟨(R u100 Z1752 100),Z5504,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2706 49),Z6344,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3647,Z7033,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,Z7066,(R u65 Z25 65)⟩,⟨Z976,Z4891,Z7732,Z976⟩,⟨(R u38 Z1874 38),(R Z5564 u90 90),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u38 (R u22 Z2773 22) 38),(R Z6400 u88 88),(R u38 (R u22 Z2773 22) 38),(R u38 (R u22 Z2773 22) 38)⟩⟩,⟨⟨(R u65 Z232 65),Z4024,(R Z7191 u82 82),(R u65 Z232 65)⟩,⟨(R Z1180 u88 88),(R Z5000 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2137 44),(R Z5852 u126 126),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R (R Z3016 u90 90) u126 126),Z6624,(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨Z455,(R Z4404 u90 90),(R Z7308 u88 88),Z455⟩,⟨Z1389,(R (R Z5147 u78 78) u126 126),Z1389,Z1389⟩,⟨Z2326,Z6050,Z2326,Z2326⟩,⟨(R u127 Z3256 127),Z6814,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4745 u76 76),(R Z7555 u88 88),(R u15 Z735 15)⟩,⟨Z1516,Z5294,Z1516,Z1516⟩,⟨(R u113 Z2530 113),(R Z6226 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3496,(R Z6955 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,(R (R Z7092 u88 88) u116 116),(R u1 Z44 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z4908 u76 76) u78 78),Z7775,(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u38 Z1933 38),Z5604,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2847 127),Z6458,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4068 u76 76) u90 90),(R (R Z7214 u82 82) u88 88),(R (R Z294 u78 78) u86 86)⟩,⟨Z1202,(R Z5039 u76 76),Z1202,Z1202⟩,⟨Z2153,Z5869,Z2153,Z2153⟩,⟨(R u44 Z3079 44),(R Z6702 u116 116),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4492,(R Z7410 u88 88),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1407,(R Z5188 u78 78),Z1407,Z1407⟩,⟨Z2354,Z6096,Z2354,Z2354⟩,⟨(R u63 Z3272 63),Z6880,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4765 u78 78),Z7597,(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5310,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2548 49),Z6260,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3564,Z6978,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3849,Z7124,(R u1 Z104 1)⟩,⟨(R u22 Z1078 22),(R Z4931 u76 76),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2029,Z5740,Z2029,Z2029⟩,⟨(R u49 Z2920 49),(R Z6522 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4110 u76 76),(R Z7239 u82 82),(R u79 Z340 79)⟩,⟨Z1292,(R (R Z5055 u76 76) u126 126),Z1292,Z1292⟩,⟨(R Z2185 u108 108),Z5972,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3124,Z6746,Z3124,Z3124⟩⟩,⟨⟨Z579,(R Z4648 u126 126),Z7488,Z579⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5227 u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R (R Z2395 u102 102) u126 126),Z6134,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3328,(R Z6906 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z4806,Z7632,(R (R Z810 u76 76) u78 78)⟩,⟨(R Z1657 u88 88),Z5481,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2634 113),Z6302,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3616,Z6999,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3883,Z7161,(R Z167 u36 36)⟩,⟨(R u22 Z1094 22),(R (R Z4966 u76 76) u90 90),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2099,(R Z5831 u126 126),Z2099,Z2099⟩,⟨Z2969,Z6572,Z2969,Z2969⟩⟩,⟨⟨(R u104 Z394 104),Z4232,(R Z7263 u82 82),(R u104 Z394 104)⟩,⟨Z1308,(R Z5098 u78 78),Z1308,Z1308⟩,⟨(R u44 Z2246 44),Z6016,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3201,(R Z6779 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z659 79),Z4710,(R Z7522 u88 88),(R u79 Z659 79)⟩,⟨Z1495,Z5255,Z1495,Z1495⟩,⟨(R u44 Z2467 44),(R (R Z6178 u82 82) u88 88),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3434,Z6935,Z3434,Z3434⟩⟩,⟨⟨Z949,Z4835,Z7688,Z949⟩,⟨Z1765,(R Z5508 u126 126),Z1765,Z1765⟩,⟨(R u113 Z2731 113),(R Z6354 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3671,(R Z7037 u82 82),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3684,(R Z7042 u82 82),(R u1 Z6 1)⟩,⟨Z964,Z4856,Z7697,Z964⟩,⟨(R Z1789 u36 36),(R (R Z5520 u90 90) u126 126),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6366 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u100 Z180 100),(R Z3976 u76 76),Z7172,(R u100 Z180 100)⟩,⟨(R u22 Z1102 22),(R (R Z4976 u76 76) u90 90),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2112,Z5839,Z2112,Z2112⟩,⟨Z2983,(R Z6590 u116 116),Z2983,Z2983⟩⟩,⟨⟨(R u1 Z415 1),Z4328,(R Z7279 u82 82),(R u1 Z415 1)⟩,⟨Z1363,(R (R Z5110 u78 78) u90 90),Z1363,Z1363⟩,⟨(R u44 Z2255 44),Z6026,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3237 63),(R Z6793 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z689,Z4724,(R Z7530 u88 88),Z689⟩,⟨Z1503,Z5264,Z1503,Z1503⟩,⟨(R u49 Z2515 49),(R Z6194 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3456,Z6942,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,Z7078,(R u65 Z32 65)⟩,⟨Z982,Z4896,Z7744,Z982⟩,⟨Z1911,(R Z5573 u90 90),Z1911,Z1911⟩,⟨(R (R (R Z2804 u86 86) u102 102) u126 126),Z6416,(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z2804 u86 86) u102 102) u126 126)⟩⟩,⟨⟨Z244,Z4040,(R Z7201 u82 82),Z244⟩,⟨(R u22 Z1186 22),(R Z5009 u76 76),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2142,Z5857,Z2142,Z2142⟩,⟨(R u127 Z3045 127),(R Z6662 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z472,(R (R Z4420 u90 90) u126 126),Z7330,Z472⟩,⟨Z1395,(R Z5174 u78 78),Z1395,Z1395⟩,⟨Z2338,Z6068,Z2338,Z2338⟩,⟨(R u127 Z3261 127),Z6827,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4750 u76 76) u126 126),(R (R Z7565 u88 88) u116 116),(R u79 Z744 79)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u90 90),Z5299,(R (R (R Z1547 u78 78) u86 86) u90 90),(R (R (R Z1547 u78 78) u86 86) u90 90)⟩,⟨(R u113 Z2535 113),(R Z6238 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3506,Z6960,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,Z7097,(R u65 Z66 65)⟩,⟨(R u22 Z1025 22),(R (R Z4916 u76 76) u78 78),Z7839,(R u22 Z1025 22)⟩,⟨(R u38 Z1944 38),Z5647,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2859,Z6478,Z2859,Z2859⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(R Z4076 u76 76),(R Z7221 u82 82),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨Z1260,(R Z5044 u76 76),Z1260,Z1260⟩,⟨Z2168,(R Z5898 u88 88),Z2168,Z2168⟩,⟨(R u44 Z3088 44),Z6713,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u15 Z518 15),Z4536,Z7433,(R u15 Z518 15)⟩,⟨Z1412,(R Z5208 u90 90),Z1412,Z1412⟩,⟨(R u38 Z2359 38),Z6106,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3297 127),Z6891,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4771,Z7606,(R u15 Z761 15)⟩,⟨Z1617,(R Z5424 u90 90),Z1617,Z1617⟩,⟨(R u113 Z2573 113),Z6278,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3578,Z6983,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,Z7131,(R u65 Z126 65)⟩,⟨(R u22 Z1083 22),(R (R Z4936 u76 76) u126 126),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u104 Z2065 104),Z5747,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2943 113),Z6536,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z353,(R (R Z4136 u78 78) u90 90),(R Z7246 u82 82),Z353⟩,⟨Z1297,(R Z5065 u78 78),Z1297,Z1297⟩,⟨Z2229,Z5982,Z2229,Z2229⟩,⟨(R u63 Z3140 63),(R Z6751 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u44 Z585 44),Z4668,(R Z7497 u88 88),(R u44 Z585 44)⟩,⟨Z1470,(R Z5232 u90 90),Z1470,Z1470⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),Z6154,(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨Z3359,(R Z6913 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4813 u90 90),Z7644,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5492,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2665,Z6316,Z2665,Z2665⟩,⟨Z3632,Z7012,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3699,(R Z7049 u82 82),(R u1 Z18 1)⟩,⟨Z969,(R Z4882 u126 126),Z7710,Z969⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5538 u90 90),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2753,(R Z6380 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z200 1),Z3992,(R Z7177 u82 82),(R u1 Z200 1)⟩,⟨Z1167,(R Z4984 u76 76),Z1167,Z1167⟩,⟨Z2125,Z5843,Z2125,Z2125⟩,⟨Z2990,Z6598,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z440 65),Z4352,(R Z7288 u82 82),(R u65 Z440 65)⟩,⟨Z1369,(R (R (R Z5114 u78 78) u90 90) u126 126),Z1369,Z1369⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6034 u82 82),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3249 127),(R Z6798 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z696,(R Z4734 u76 76),(R (R Z7536 u88 88) u116 116),Z696⟩,⟨(R u22 Z1508 22),Z5285,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2522 49),(R Z6202 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3463,(R Z6946 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R Z7083 u88 88),(R u1 Z37 1)⟩,⟨Z986,(R Z4900 u126 126),Z7758,Z986⟩,⟨(R Z1920 u102 102),(R Z5581 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2815 63),(R Z6438 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u38 Z256 38),Z4044,(R (R Z7205 u82 82) u88 88),(R u38 Z256 38)⟩,⟨Z1192,(R Z5030 u76 76),Z1192,Z1192⟩,⟨Z2146,(R Z5861 u126 126),Z2146,Z2146⟩,⟨(R u127 Z3056 127),Z6670,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z481,Z4452,(R Z7395 u116 116),Z481⟩,⟨Z1400,(R Z5178 u78 78),Z1400,Z1400⟩,⟨Z2345,Z6080,Z2345,Z2345⟩,⟨(R u63 Z3265 63),Z6837,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4755 u78 78),Z7580,(R u79 Z748 79)⟩,⟨(R (R (R (R Z1551 u78 78) u86 86) u90 90) u126 126),Z5303,(R (R (R (R Z1551 u78 78) u86 86) u90 90) u126 126),(R (R (R (R Z1551 u78 78) u86 86) u90 90) u126 126)⟩,⟨Z2541,Z6246,Z2541,Z2541⟩,⟨Z3536,Z6969,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z88,Z3829,Z7105,Z88⟩,⟨Z1069,(R (R (R Z4920 u76 76) u78 78) u126 126),Z1069,Z1069⟩,⟨(R Z1998 u40 40),(R Z5662 u126 126),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2880 u40 40),Z6492,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4094 u76 76),(R Z7226 u82 82),(R u15 Z315 15)⟩,⟨(R Z1283 u90 90),(R Z5048 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2172,Z5958,Z2172,Z2172⟩,⟨Z3110,Z6721,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z550 79),Z4548,Z7442,(R u79 Z550 79)⟩,⟨Z1425,Z5217,Z1425,Z1425⟩,⟨(R u38 Z2363 38),(R Z6114 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3318,Z6897,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z765 15),Z4780,Z7619,(R u15 Z765 15)⟩,⟨Z1631,(R (R Z5430 u90 90) u126 126),Z1631,Z1631⟩,⟨(R u49 Z2595 49),Z6286,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3591,(R Z6989 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,Z7136,(R u65 Z130 65)⟩,⟨(R u22 Z1087 22),(R Z4959 u76 76),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5751 u126 126),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u113 Z2953 113),(R Z6558 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4164 u78 78),(R Z7251 u82 82),(R Z377 u40 40)⟩,⟨Z1301,(R Z5069 u78 78),Z1301,Z1301⟩,⟨(R Z2236 u108 108),Z5994,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3165 127),(R Z6760 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4684,(R Z7502 u88 88),(R u15 Z620 15)⟩,⟨Z1480,Z5240,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6164,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3397,(R Z6918 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u22 Z881 22),(R Z4820 u90 90),Z7652,(R u22 Z881 22)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5499,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2672 u36 36),Z6328,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3641,Z7026,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R Z7054 u88 88),(R u65 Z22 65)⟩,⟨Z973,Z4887,Z7729,Z973⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z5561 u90 90),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u38 Z2767 38),(R Z6394 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z225 65),Z4006,(R (R Z7188 u82 82) u88 88),(R u65 Z225 65)⟩,⟨(R Z1176 u88 88),(R (R Z4990 u76 76) u126 126),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2134,(R Z5849 u126 126),Z2134,Z2134⟩,⟨(R (R Z3013 u90 90) u126 126),Z6616,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4380 u90 90),(R Z7292 u82 82),(R u65 Z449 65)⟩,⟨Z1376,(R Z5144 u78 78),Z1376,Z1376⟩,⟨Z2305,Z6042,Z2305,Z2305⟩,⟨(R u127 Z3253 127),Z6809,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4740 u76 76),(R Z7544 u88 88),(R u15 Z728 15)⟩,⟨Z1513,(R Z5291 u126 126),Z1513,Z1513⟩,⟨(R u113 Z2527 113),(R Z6218 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3489,(R Z6950 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R Z7087 u88 88),(R u1 Z41 1)⟩,⟨Z990,(R (R Z4904 u76 76) u78 78),(R Z7766 u116 116),Z990⟩,⟨(R u38 Z1930 38),(R (R Z5585 u90 90) u126 126),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2840 127),Z6448,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u38 Z265 38),(R Z4061 u76 76),(R (R Z7211 u82 82) u88 88),(R u38 Z265 38)⟩,⟨(R u22 Z1196 22),(R Z5036 u76 76),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u44 Z2150 44),Z5866,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3063 127),Z6694,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z485,(R Z4468 u126 126),(R Z7407 u88 88),Z485⟩,⟨Z1404,(R Z5185 u78 78),Z1404,Z1404⟩,⟨(R u38 Z2350 38),Z6093,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3269 63),Z6859,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4762 u78 78),Z7588,(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5307,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),Z6254,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3553,Z6973,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3842,Z7117,(R u1 Z92 1)⟩,⟨(R Z1074 u86 86),(R Z4926 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2006 104),Z5735,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 Z2899 104),Z6500,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4100 u76 76),(R Z7236 u82 82),(R u79 Z331 79)⟩,⟨Z1289,(R Z5052 u76 76),Z1289,Z1289⟩,⟨Z2182,Z5966,Z2182,Z2182⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6734 u88 88),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z557 79),Z4636,Z7477,(R u79 Z557 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5221 u126 126),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2367,Z6122,Z2367,Z2367⟩,⟨Z3325,(R (R Z6903 u82 82) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z792 79),(R Z4799 u90 90),Z7629,(R u79 Z792 79)⟩,⟨(R Z1654 u88 88),Z5461,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2610 49),(R Z6294 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3613,Z6993,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3879,Z7148,(R Z164 u36 36)⟩,⟨(R u22 Z1091 22),(R Z4963 u76 76),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2084,Z5824,Z2084,Z2084⟩,⟨Z2961,Z6566,Z2961,Z2961⟩⟩,⟨⟨(R u104 Z386 104),(R Z4180 u78 78),(R Z7256 u82 82),(R u104 Z386 104)⟩,⟨Z1305,(R (R Z5088 u78 78) u90 90),Z1305,Z1305⟩,⟨Z2241,Z6006,Z2241,Z2241⟩,⟨Z3194,(R Z6765 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z656 79),Z4700,(R Z7511 u88 88),(R u79 Z656 79)⟩,⟨Z1490,Z5245,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6172 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3417,(R Z6932 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z940,(R Z4824 u90 90),Z7683,Z940⟩,⟨(R u100 Z1753 100),(R Z5505 u126 126),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2707 49),Z6346,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3649,(R Z7034 u116 116),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,(R Z7068 u88 88),(R u65 Z27 65)⟩,⟨Z977,Z4892,Z7733,Z977⟩,⟨(R u38 Z1875 38),(R Z5566 u90 90),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R (R Z2800 u102 102) u126 126),Z6402,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z233 65),Z4028,(R Z7192 u82 82),(R u65 Z233 65)⟩,⟨Z1181,(R Z5004 u76 76),Z1181,Z1181⟩,⟨(R u44 Z2138 44),Z5853,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R Z3017 u90 90) u126 126),Z6626,(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨Z459,(R Z4408 u90 90),(R Z7310 u88 88),Z459⟩,⟨Z1390,(R Z5168 u78 78),Z1390,Z1390⟩,⟨Z2327,Z6052,Z2327,Z2327⟩,⟨(R u127 Z3257 127),(R Z6815 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4746 u76 76),(R (R Z7561 u88 88) u116 116),(R u15 Z737 15)⟩,⟨(R u22 Z1517 22),Z5295,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2531 113),(R Z6228 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3498,(R (R Z6956 u88 88) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R Z7093 u88 88),(R u1 Z45 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z4910 u76 76) u78 78),Z7806,(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u38 Z1934 38),Z5605,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2849 127),Z6460,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4069 u76 76),(R Z7216 u82 82),(R (R Z295 u78 78) u102 102)⟩,⟨Z1207,(R Z5040 u76 76),Z1207,Z1207⟩,⟨Z2154,(R Z5870 u126 126),Z2154,Z2154⟩,⟨(R u44 Z3083 44),(R Z6704 u116 116),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4500,Z7419,(R (R Z509 u76 76) u90 90)⟩,⟨Z1408,(R (R Z5189 u78 78) u126 126),Z1408,Z1408⟩,⟨Z2355,Z6098,Z2355,Z2355⟩,⟨(R u63 Z3273 63),(R Z6881 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4766 u78 78),Z7599,(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5311 u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),Z6262,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3566,(R Z6979 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,Z7126,(R u65 Z115 65)⟩,⟨(R u22 Z1079 22),(R Z4932 u76 76),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5741,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u49 Z2921 49),Z6526,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4112 u76 76),(R Z7240 u82 82),(R u79 Z341 79)⟩,⟨Z1293,(R (R Z5056 u76 76) u126 126),Z1293,Z1293⟩,⟨(R Z2186 u108 108),(R Z5974 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3125 63),Z6747,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u44 Z580 44),Z4652,(R Z7490 u88 88),(R u44 Z580 44)⟩,⟨(R Z1445 u76 76),(R Z5228 u90 90),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R (R Z2396 u78 78) u102 102),Z6136,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3351,(R Z6907 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4809,(R Z7640 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1659,Z5486,Z1659,Z1659⟩,⟨(R u113 Z2635 113),Z6306,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3617,Z7001,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z173,Z3884,Z7162,Z173⟩,⟨(R u22 Z1095 22),(R (R Z4968 u76 76) u90 90),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2105,Z5833,Z2105,Z2105⟩,⟨Z2972,Z6578,Z2972,Z2972⟩⟩,⟨⟨(R u104 Z397 104),Z4244,(R Z7264 u82 82),(R u104 Z397 104)⟩,⟨Z1310,(R Z5099 u78 78),Z1310,Z1310⟩,⟨(R u44 Z2248 44),(R Z6018 u116 116),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3202,Z6780,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z660 79),Z4712,(R Z7523 u88 88),(R u79 Z660 79)⟩,⟨Z1496,Z5260,Z1496,Z1496⟩,⟨(R Z2478 u40 40),(R (R Z6180 u82 82) u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3451,Z6936,Z3451,Z3451⟩⟩,⟨⟨Z950,Z4836,Z7691,Z950⟩,⟨Z1784,(R Z5510 u90 90),Z1784,Z1784⟩,⟨(R u113 Z2732 113),(R Z6356 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3672,(R Z7038 u82 82),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3686,(R Z7043 u82 82),(R u1 Z7 1)⟩,⟨Z965,Z4857,Z7701,Z965⟩,⟨(R u100 Z1796 100),(R Z5530 u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2744 113),(R Z6368 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u100 Z183 100),(R Z3980 u78 78),(R Z7173 u82 82),(R u100 Z183 100)⟩,⟨Z1129,(R (R Z4977 u76 76) u90 90),Z1129,Z1129⟩,⟨Z2113,Z5840,Z2113,Z2113⟩,⟨Z2984,(R Z6592 u116 116),Z2984,Z2984⟩⟩,⟨⟨(R u1 Z426 1),Z4340,(R (R Z7280 u82 82) u116 116),(R u1 Z426 1)⟩,⟨Z1364,(R (R Z5111 u78 78) u90 90),Z1364,Z1364⟩,⟨(R u44 Z2258 44),Z6028,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3238 63),(R Z6794 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z693,(R Z4728 u126 126),(R Z7531 u88 88),Z693⟩,⟨Z1504,Z5265,Z1504,Z1504⟩,⟨(R u49 Z2516 49),(R Z6196 u82 82),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3458,(R Z6943 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,Z7080,(R u65 Z34 65)⟩,⟨Z983,(R Z4897 u126 126),Z7746,Z983⟩,⟨Z1917,(R Z5577 u90 90),Z1917,Z1917⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),Z6426,(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩⟩,⟨⟨Z247,Z4041,(R (R Z7202 u82 82) u88 88),Z247⟩,⟨Z1187,(R Z5010 u76 76),Z1187,Z1187⟩,⟨Z2143,Z5858,Z2143,Z2143⟩,⟨(R u127 Z3049 127),(R Z6664 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z475,Z4428,(R Z7340 u116 116),Z475⟩,⟨Z1397,(R Z5175 u78 78),Z1397,Z1397⟩,⟨Z2342,Z6070,Z2342,Z2342⟩,⟨(R u127 Z3262 127),Z6829,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4751 u78 78),(R Z7566 u88 88),(R u79 Z745 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u126 126),Z5300,(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R (R Z1548 u86 86) u90 90) u126 126)⟩,⟨(R u113 Z2536 113),(R Z6240 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3528,Z6962,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,Z7098,(R u65 Z68 65)⟩,⟨Z1037,(R (R Z4917 u76 76) u78 78),(R Z7852 u116 116),Z1037⟩,⟨(R (R u38 Z1948 38) u40 40),Z5648,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z2860,(R Z6482 u116 116),Z2860,Z2860⟩⟩,⟨⟨Z300,(R Z4077 u76 76),(R Z7223 u82 82),Z300⟩,⟨Z1273,(R Z5045 u76 76),Z1273,Z1273⟩,⟨Z2169,Z5906,Z2169,Z2169⟩,⟨(R u44 Z3091 44),(R Z6714 u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z519 15),Z4540,Z7434,(R u15 Z519 15)⟩,⟨Z1413,Z5210,Z1413,Z1413⟩,⟨Z2360,Z6108,Z2360,Z2360⟩,⟨(R u127 Z3299 127),Z6892,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4773,Z7608,(R u15 Z762 15)⟩,⟨Z1628,(R Z5427 u90 90),Z1628,Z1628⟩,⟨(R u113 Z2575 113),Z6280,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3579,Z6984,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,Z7133,(R u65 Z127 65)⟩,⟨(R u22 Z1084 22),(R (R Z4952 u76 76) u90 90),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u104 Z2066 104),Z5748,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2946 113),Z6540,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z359,(R Z4140 u78 78),(R Z7247 u82 82),Z359⟩,⟨Z1298,(R Z5066 u78 78),Z1298,Z1298⟩,⟨Z2230,Z5986,Z2230,Z2230⟩,⟨(R u127 Z3162 127),(R Z6752 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z586,(R Z4672 u126 126),(R Z7499 u88 88),Z586⟩,⟨Z1471,(R Z5233 u90 90),Z1471,Z1471⟩,⟨Z2401,Z6156,Z2401,Z2401⟩,⟨Z3392,(R (R Z6914 u82 82) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4815 u90 90),Z7646,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5494,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2668 u36 36),Z6318,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3633,Z7014,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3703,(R (R Z7050 u82 82) u116 116),(R u65 Z19 65)⟩,⟨Z970,Z4883,Z7711,Z970⟩,⟨(R u100 Z1848 100),(R Z5539 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2755,(R Z6388 u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z201 1),(R Z3996 u90 90),(R Z7178 u82 82),(R u1 Z201 1)⟩,⟨Z1168,(R Z4987 u76 76),Z1168,Z1168⟩,⟨Z2130,(R Z5846 u126 126),Z2130,Z2130⟩,⟨Z2991,Z6600,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z441 65),Z4356,(R Z7289 u82 82),(R u65 Z441 65)⟩,⟨Z1370,(R Z5123 u78 78),Z1370,Z1370⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6036 u82 82),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3250 127),(R Z6802 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z697,(R Z4736 u76 76),(R Z7537 u88 88),Z697⟩,⟨Z1510,Z5288,Z1510,Z1510⟩,⟨(R u49 Z2524 49),(R Z6204 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,(R Z6947 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R Z7084 u88 88),(R u1 Z38 1)⟩,⟨Z987,Z4901,(R Z7763 u116 116),Z987⟩,⟨(R Z1922 u102 102),(R Z5582 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2826 63),Z6442,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4048 u126 126),(R (R Z7206 u82 82) u88 88),(R u22 Z261 22)⟩,⟨(R u22 Z1193 22),(R Z5032 u76 76),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u44 Z2147 44),(R Z5862 u126 126),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3057 127),Z6672,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z482,Z4456,(R Z7399 u88 88),Z482⟩,⟨Z1401,(R Z5179 u78 78),Z1401,Z1401⟩,⟨Z2347,Z6088,Z2347,Z2347⟩,⟨(R u63 Z3266 63),Z6840,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4757 u78 78),Z7584,(R u79 Z749 79)⟩,⟨(R (R (R (R Z1552 u78 78) u86 86) u90 90) u126 126),Z5304,(R (R (R (R Z1552 u78 78) u86 86) u90 90) u126 126),(R (R (R (R Z1552 u78 78) u86 86) u90 90) u126 126)⟩,⟨(R u49 Z2542 49),Z6248,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3542,Z6970,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,Z7106,(R u1 Z89 1)⟩,⟨(R Z1070 u86 86),(R Z4922 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2001 u40 40),Z5728,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2883 u40 40),Z6494,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4096 u76 76),(R Z7227 u82 82),(R u15 Z318 15)⟩,⟨(R Z1285 u90 90),(R Z5049 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2179,Z5960,Z2179,Z2179⟩,⟨(R (R Z3118 u108 108) u116 116),Z6723,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4552 u126 126),Z7449,(R u79 Z551 79)⟩,⟨Z1427,Z5218,Z1427,Z1427⟩,⟨Z2364,(R Z6116 u88 88),Z2364,Z2364⟩,⟨Z3320,Z6899,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z766 15),Z4781,(R Z7620 u116 116),(R u15 Z766 15)⟩,⟨Z1644,Z5440,Z1644,Z1644⟩,⟨(R u49 Z2597 49),Z6288,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3593,Z6990,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z141,Z3876,Z7137,Z141⟩,⟨(R u22 Z1088 22),(R Z4960 u76 76),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u104 Z2076 104),(R Z5752 u126 126),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2955 113),(R Z6560 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4168 u78 78),(R Z7253 u82 82),(R Z378 u40 40)⟩,⟨Z1302,(R Z5070 u78 78),Z1302,Z1302⟩,⟨(R Z2237 u108 108),Z5996,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3166 127),(R (R Z6761 u82 82) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4688,(R Z7504 u88 88),(R u15 Z621 15)⟩,⟨Z1481,Z5241,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6166,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3399,Z6921,Z3399,Z3399⟩⟩,⟨⟨Z888,(R Z4821 u90 90),Z7661,Z888⟩,⟨Z1712,Z5501,Z1712,Z1712⟩,⟨(R Z2673 u36 36),Z6336,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3642,(R Z7031 u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,Z7055,(R u65 Z23 65)⟩,⟨Z974,(R Z4888 u126 126),(R Z7730 u116 116),Z974⟩,⟨Z1871,(R Z5562 u90 90),Z1871,Z1871⟩,⟨(R u22 Z2768 22),(R Z6396 u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z226 65),Z4008,(R Z7189 u82 82),(R u65 Z226 65)⟩,⟨(R Z1177 u88 88),(R Z4995 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2135,Z5850,Z2135,Z2135⟩,⟨(R (R Z3014 u90 90) u126 126),(R Z6620 u116 116),(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4396 u90 90),Z7296,(R u65 Z450 65)⟩,⟨Z1377,(R Z5145 u78 78),Z1377,Z1377⟩,⟨Z2317,(R Z6046 u88 88),Z2317,Z2317⟩,⟨(R u127 Z3254 127),Z6810,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4743 u76 76),(R Z7545 u88 88),(R u15 Z731 15)⟩,⟨(R u22 Z1514 22),Z5292,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2528 113),(R Z6220 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3493,(R Z6951 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3771,(R Z7089 u88 88),(R u1 Z42 1)⟩,⟨Z1004,(R (R Z4906 u76 76) u78 78),(R Z7767 u116 116),Z1004⟩,⟨(R u38 Z1931 38),(R (R Z5586 u90 90) u126 126),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2841 127),Z6450,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u38 (R u22 Z266 22) 38),(R Z4063 u76 76),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u38 (R u22 Z266 22) 38)⟩,⟨(R u22 Z1197 22),(R Z5037 u76 76),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u44 Z2151 44),(R Z5867 u126 126),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3068,Z6696,Z3068,Z3068⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4472,(R (R Z7408 u88 88) u116 116),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1405,(R (R Z5186 u78 78) u126 126),Z1405,Z1405⟩,⟨Z2351,Z6094,Z2351,Z2351⟩,⟨(R u63 Z3270 63),Z6861,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4763 u78 78),Z7591,(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5308,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),Z6256,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3560,Z6974,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3847,Z7118,(R u1 Z101 1)⟩,⟨Z1075,(R Z4929 u76 76),Z1075,Z1075⟩,⟨(R u104 Z2007 104),(R Z5737 u126 126),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6510,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4104 u76 76),(R Z7237 u82 82),(R u79 Z334 79)⟩,⟨Z1290,(R (R Z5053 u76 76) u126 126),Z1290,Z1290⟩,⟨(R Z2183 u108 108),Z5968,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3122 u108 108) u116 116),Z6735,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R Z562 u76 76),Z4640,Z7485,(R Z562 u76 76)⟩,⟨(R Z1442 u90 90),(R Z5222 u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u38 Z2368 38),Z6128,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3326,(R Z6904 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z793 79),Z4800,(R Z7630 u116 116),(R u79 Z793 79)⟩,⟨Z1655,Z5462,Z1655,Z1655⟩,⟨(R u113 Z2632 113),(R Z6296 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3614,Z6995,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3881,Z7150,(R Z165 u36 36)⟩,⟨(R u22 Z1092 22),(R Z4964 u76 76),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2095,Z5826,Z2095,Z2095⟩,⟨Z2965,Z6568,Z2965,Z2965⟩⟩,⟨⟨Z390,(R Z4184 u78 78),(R Z7257 u82 82),Z390⟩,⟨Z1306,(R Z5091 u78 78),Z1306,Z1306⟩,⟨(R u44 Z2243 44),Z6008,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3199,(R Z6776 u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z657 79),Z4704,(R Z7520 u88 88),(R u79 Z657 79)⟩,⟨Z1491,(R Z5246 u126 126),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6174 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3418,Z6933,Z3418,Z3418⟩⟩,⟨⟨Z941,(R (R Z4825 u90 90) u126 126),(R Z7685 u116 116),Z941⟩,⟨(R u100 Z1754 100),Z5506,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2719 49),Z6348,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3651,(R Z7035 u116 116),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,Z7071,(R u65 Z28 65)⟩,⟨Z979,(R Z4893 u126 126),Z7739,Z979⟩,⟨(R u38 Z1879 38),(R Z5568 u90 90),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R Z2801 u86 86) u126 126),Z6410,(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z237 65),Z4032,(R Z7193 u82 82),(R u65 Z237 65)⟩,⟨(R u22 Z1183 22),(R Z5005 u76 76),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u44 Z2139 44),Z5854,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3018,Z6628,Z3018,Z3018⟩⟩,⟨⟨Z465,(R Z4412 u90 90),(R (R Z7317 u88 88) u116 116),Z465⟩,⟨Z1392,(R Z5169 u78 78),Z1392,Z1392⟩,⟨Z2328,Z6056,Z2328,Z2328⟩,⟨(R u127 Z3258 127),Z6816,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4747 u76 76),(R Z7562 u88 88),(R u15 Z741 15)⟩,⟨(R u22 Z1518 22),Z5296,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2532 113),(R Z6230 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3500,(R Z6957 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,(R Z7094 u88 88),(R u65 Z62 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z4913 u76 76) u78 78),Z7807,(R (R Z1021 u88 88) u116 116)⟩,⟨(R u38 Z1941 38),Z5606,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2850 127),Z6462,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4071 u76 76),(R Z7217 u82 82),(R (R Z296 u86 86) u102 102)⟩,⟨Z1235,(R (R Z5041 u76 76) u126 126),Z1235,Z1235⟩,⟨Z2155,(R Z5871 u126 126),Z2155,Z2155⟩,⟨(R u44 Z3085 44),(R Z6706 u116 116),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4504,Z7421,(R (R Z510 u78 78) u90 90)⟩,⟨Z1409,(R Z5190 u78 78),Z1409,Z1409⟩,⟨(R u38 Z2356 38),Z6100,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3274 63),(R Z6884 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z758,(R (R Z4767 u78 78) u126 126),Z7601,Z758⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5312 u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),Z6264,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3572,Z6980,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,Z7127,(R u65 Z116 65)⟩,⟨(R u22 Z1080 22),(R Z4933 u76 76),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5742 u126 126),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u49 Z2930 49),Z6530,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4116 u76 76),(R Z7242 u82 82),(R u79 Z343 79)⟩,⟨Z1294,(R Z5058 u78 78),Z1294,Z1294⟩,⟨(R Z2188 u108 108),(R Z5976 u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3126 63),(R Z6748 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u44 Z581 44),Z4656,(R Z7491 u88 88),(R u44 Z581 44)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5229 u90 90),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R (R Z2397 u78 78) u126 126),Z6140,(R (R Z2397 u78 78) u126 126),(R (R Z2397 u78 78) u126 126)⟩,⟨Z3352,(R Z6908 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4810,Z7641,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5487 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),Z6310,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3618,Z7007,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3885,(R Z7167 u116 116),(R u100 Z174 100)⟩,⟨(R u22 Z1096 22),(R (R Z4972 u76 76) u90 90),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2107,Z5835,Z2107,Z2107⟩,⟨Z2977,Z6580,Z2977,Z2977⟩⟩,⟨⟨(R Z400 u88 88),Z4248,(R Z7266 u82 82),(R Z400 u88 88)⟩,⟨Z1311,(R Z5100 u78 78),Z1311,Z1311⟩,⟨(R u44 Z2249 44),(R Z6020 u116 116),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3203,Z6782,Z3203,Z3203⟩⟩,⟨⟨Z676,Z4716,(R Z7527 u88 88),Z676⟩,⟨Z1497,Z5261,Z1497,Z1497⟩,⟨(R Z2503 u108 108),(R Z6182 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3452,Z6937,Z3452,Z3452⟩⟩,⟨⟨Z951,(R Z4837 u126 126),(R Z7694 u116 116),Z951⟩,⟨(R Z1786 u36 36),(R Z5517 u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2733 113),(R Z6358 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3675,(R (R Z7039 u82 82) u88 88),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33182 ok33182)
