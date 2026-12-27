import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s35136 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 8707746009480191049784) (lf 57349)) (node (lf 1564815) (lf 131951059927056) (lf 1564815) (lf 1564815)) (node (lf 1614019) (lf 9298167921729048674362) (lf 1614019) (lf 1614019)) (node (lf 16175145189) (lf 1044950575089516626) (lf 16175145189) (lf 16175145189))) (node (node (lf 92918464454791) (lf 3178857) (lf 92918464454791) (lf 92918464454791)) (node (lf 1400875) (lf 7895981168451274506268) (lf 1400875) (lf 1400875)) (node (lf 53331750363153) (lf 1004411577682149384) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419347177) (lf 891787498379329544) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1140957193) (lf 954870333855924252) (lf 1140957193) (lf 1140957193)) (node (lf 925743) (lf 927833887450136616) (lf 925743) (lf 925743)) (node (lf 15101255893) (lf 1099000914557960212) (lf 15101255893) (lf 15101255893)) (node (lf 16980599027) (lf 9002776801278559600660) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269787) (lf 15033172035) (lf 1269787) (lf 1269787)) (node (lf 3825655833) (lf 7896161321232462676012) (lf 3825655833) (lf 3825655833)) (node (lf 843877) (lf 990896933730746424) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 9002893904764476096550) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597575) (lf 3522881) (lf 9002893916859104002108) (lf 1597575)) (node (lf 15100813457) (lf 783720896249823256) (lf 15100813457) (lf 15100813457)) (node (lf 127008023109831) (lf 1080981565829988424) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943787) (lf 1099008066416705644) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 3449251) (lf 13624254603) (lf 13624254603)) (node (lf 8633859947400709554314) (lf 9297996768450533867548) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133604958691475) (lf 860285394758287372) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880243) (lf 7748299120674179547148) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 981877088682983464) (lf 5570207763) (lf 5570207763)) (node (lf 7718002739) (lf 8855392010868080934952) (lf 7718002739) (lf 7718002739)) (node (lf 9224371956933029609626) (lf 1099000915765919782) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329235005) (lf 7231970434992514236436) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51129505521685) (lf 1135030264486920288) (lf 51129505521685) (lf 51129505521685)) (node (lf 103916399583387) (lf 11677532206) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990851) (lf 1044940129527726140) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 7453331375972059414570) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 3359055) (lf 891820483728162884) (lf 9463472261)) (node (lf 127005875314855) (lf 1080963973643681816) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874249) (lf 138552693194836) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104396091621) (lf 6789167505832317108232) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 95118293049483) (lf 774708755769425936) (lf 95118293049483) (lf 95118293049483)) (node (lf 7315365933) (lf 8855364982673246896156) (lf 7315365933) (lf 7315365933)) (node (lf 64327672045637) (lf 1062972117002059788) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023543) (lf 6936804511016068513804) (lf 2023543) (lf 2023543))) (node (node (lf 1946361877) (lf 927848737165393964) (lf 1946361877) (lf 1946361877)) (node (lf 7852236851) (lf 100067101294636) (lf 7852236851) (lf 7852236851)) (node (lf 139103322218715) (lf 1099000916034355242) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527069) (lf 891794095449096212) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88521223348365) (lf 8855193839290336739344) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094124061) (lf 8855392014166615818286) (lf 4094124061) (lf 4094124061)) (node (lf 15638241477) (lf 1062972120760156228) (lf 15638241477) (lf 15638241477)) (node (lf 3375385) (lf 6936804531906789441586) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208351879) (lf 3178845) (lf 1098987168514834502) (lf 11208351879)) (node (lf 466985) (lf 1080981565829988376) (lf 466985) (lf 466985)) (node (lf 100949364644900102929432590) (lf 107764958093380) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194319) (lf 8707691939896383438856) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956875) (lf 107214061027352) (lf 9731956875) (lf 9731956875)) (node (lf 131403384971431) (lf 9297933724652820332584) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443416773) (lf 891817739512496148) (lf 16443416773) (lf 16443416773)) (node (lf 2023609) (lf 9002893890470824935436) (lf 2023609) (lf 2023609))) (node (node (lf 3691192343) (lf 963870386754863158) (lf 3691192343) (lf 3691192343)) (node (lf 11437512781245968695318) (lf 1008900880974020652) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 794719) (lf 1044940128856637490) (lf 794719) (lf 794719)) (node (lf 2105595) (lf 6936741474914936373286) (lf 2105595) (lf 2105595))) (node (node (lf 270351) (lf 7822203192758487072784) (lf 270351) (lf 270351)) (node (lf 103916332482716) (lf 131953610063926) (lf 103916332482716) (lf 103916332482716)) (node (lf 16040911015) (lf 122609103142986) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 9002902918560800620594) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 90119) (lf 3506487) (lf 8560181064089500958776) (lf 90119)) (node (lf 2214830105) (lf 8855401004873196158992) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 14362001480) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461608) (lf 1099000918718709842) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 756683911430455428) (lf 3178861) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10994736874783114616842) (lf 6862972507520915324956) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12396716473473078771728) (lf 1004418174752014344) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140753663541484) (lf 1044909887320621064) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5435957257) (lf 783718705078321192) (lf 5435957257) (lf 5435957257)) (node (lf 7583670313) (lf 1134999473396187176) (lf 7583670313) (lf 7583670313)) (node (lf 15034138836) (lf 860288695038050342) (lf 15034138836) (lf 15034138836)) (node (lf 16846315739) (lf 801722102901522452) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361555) (lf 16912769148) (lf 10537361555) (lf 10537361555)) (node (lf 3825541145) (lf 8265105209906579554348) (lf 3825541145) (lf 3825541145)) (node (lf 13060808272824844976194) (lf 1062954527768805432) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 1056881) (lf 9002956955159259398182) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1597587) (lf 3227973) (lf 8707755018878469062716) (lf 1597587)) (node (lf 368681) (lf 11543085080) (lf 368681) (lf 368681)) (node (lf 1035941177349128326) (lf 1080987063388209224) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9224444023324234301610) (lf 8707493781512778776584) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624500363) (lf 3391869) (lf 13624500363) (lf 13624500363)) (node (lf 368683) (lf 981870486714122268) (lf 368683) (lf 368683)) (node (lf 8929206034056162730178) (lf 1004406080392364044) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9224480056519836713138) (lf 6936723446222775697420) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 1080971124227833896) (lf 10134659219) (lf 10134659219)) (node (lf 133603213631667) (lf 6715398563727063498796) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057755) (lf 860290894329774122) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852565098911132447113276) (lf 7748479269057321205780) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51131384569869) (lf 9663873040) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001260044443) (lf 1135002771931070510) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315726437) (lf 1099000917242314812) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 9002857878166480322602) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3244369) (lf 945863679390908484) (lf 13221601413)) (node (lf 8486322024707362447522) (lf 123151745351704) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12175328519691862294538) (lf 138552827412566) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1135039063399416036) (lf 765686708812726280) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 95118293049477) (lf 10939924496) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125901) (lf 9298239962830412316700) (lf 130303739125901) (lf 130303739125901)) (node (lf 14832804051) (lf 1004393986301149204) (lf 14832804051) (lf 14832804051)) (node (lf 2023639) (lf 8560117989505461846028) (lf 2023639) (lf 2023639))) (node (node (lf 5704491029) (lf 963877534184423468) (lf 5704491029) (lf 5704491029)) (node (lf 499769) (lf 8264961094718503436332) (lf 499769) (lf 499769)) (node (lf 139103053766813) (lf 846774592856358962) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131228) (lf 9002920916466635718676) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 103914386137229) (lf 774698305577123856) (lf 103914386137229) (lf 103914386137229)) (node (lf 499741) (lf 9298239972726016966702) (lf 499741) (lf 499741)) (node (lf 1099008067021611204) (lf 108864469598278) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3522841) (lf 9002839868166017318962) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 1044946171204337738) (lf 13356032135)) (node (lf 7046766601) (lf 6862945485923151052828) (lf 7046766601) (lf 7046766601)) (node (lf 1071978770998051014) (lf 666607518017028104) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911055) (lf 846751502105542664) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222795) (lf 1335320) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664260774) (lf 95668786282536) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134705007206549) (lf 105013293219860) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007273) (lf 1062926485121794060) (lf 2007273) (lf 2007273))) (node (node (lf 12282159251) (lf 107214866546746) (lf 12282159251) (lf 12282159251)) (node (lf 100617327796375) (lf 116559775957036) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843423) (lf 1098983324385181746) (lf 1843423) (lf 1843423)) (node (lf 2105535) (lf 6936804525309719674918) (lf 2105535) (lf 2105535))) (node (node (lf 1319067) (lf 100065222246416) (lf 1319067) (lf 1319067)) (node (lf 1135011022429847708) (lf 8855401025763917086774) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 9076870068535266164902) (lf 1044957722653294666) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326245) (lf 9002956961756329164850) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3440955) (lf 1098979471933440056) (lf 1106053)) (node (lf 2214797329) (lf 954848888546885656) (lf 2214797329) (lf 2214797329)) (node (lf 125358554259650) (lf 16912449608) (lf 125358554259650) (lf 125358554259650)) (node (lf 7315742795) (lf 1062972122370768988) (lf 7315742795) (lf 7315742795))) (node (node (lf 1138699) (lf 3342701) (lf 1138699) (lf 1138699)) (node (lf 129204361732267) (lf 8855220867485170778140) (lf 129204361732267) (lf 129204361732267)) (node (lf 63228026183699) (lf 1062954524547579912) (lf 63228026183699) (lf 63228026183699)) (node (lf 7852679251) (lf 8560280116893024223240) (lf 7852679251) (lf 7852679251))) (node (node (lf 720655664502898824) (lf 837761900606865448) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 335889) (lf 119858042454056) (lf 335889) (lf 335889)) (node (lf 104576584825608357357961242) (lf 1004411579695415334) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 9002812830075578630164) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627475) (lf 1008922877850550356) (lf 12550627475) (lf 12550627475)) (node (lf 33539064487979) (lf 9298140892434703007788) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876163) (lf 882810542942093372) (lf 1876163) (lf 1876163)) (node (lf 17249050849) (lf 6936804527508742930474) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 1044938474622943292) (lf 1409359877)) (node (lf 10846928735012546469894) (lf 981879282806915096) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 57729259987013) (lf 119860592590926) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016824881924623630630956) (lf 7231790284410349322248) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4094009387) (lf 116558702215196) (lf 4094009387) (lf 4094009387)) (node (lf 8929206034056095482002) (lf 1004411577950584844) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549875) (lf 7231889365801174908940) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013723795) (lf 819749701120606252) (lf 12013723795) (lf 12013723795)) (node (lf 1089973376620322978) (lf 7600842279266732589100) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725718605853) (lf 891817740988891178) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245757) (lf 9002857866071852417044) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736280076) (lf 6862891436130552741904) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150619963546) (lf 119858445107246) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852630117) (lf 1004413780731969604) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 8707746001783609655338) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3293523) (lf 8117513256112264724548) (lf 4764803079)) (node (lf 1384489) (lf 14362001432) (lf 1384489) (lf 1384489)) (node (lf 1053962173398212802) (lf 131956428636256) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135037413930598572) (lf 9002812823478508863496) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 774704907479523466) (lf 1008913528579162128) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 129753983303820) (lf 774711499716657192) (lf 129753983303820) (lf 129753983303820)) (node (lf 121510330785989) (lf 801722103908155412) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781975) (lf 7453331359479384997900) (lf 16577781975) (lf 16577781975))) (node (node (lf 85771907383428) (lf 1135001675037114412) (lf 85771907383428) (lf 85771907383428)) (node (lf 499733) (lf 102266124582956) (lf 499733) (lf 499733)) (node (lf 139103053717661) (lf 891817741525762098) (lf 139103053717661) (lf 139103053717661)) (node (lf 9335178535360133824700) (lf 1098959680724140052) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6936696433977169445004) (lf 7895981161854204739600) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8389107741) (lf 963870381587365942) (lf 8389107741) (lf 8389107741)) (node (lf 7047274567) (lf 990900782491205702) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 8560136024794692288562) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 1099005860212703312) (lf 22541666230281)) (node (lf 128105521160359) (lf 8855193845887406506012) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092016033906830) (lf 860285394489851912) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 7305793433487435923464) (lf 1974385) (lf 1974385))) (node (node (lf 13892968591) (lf 756694358065217564) (lf 13892968591) (lf 13892968591)) (node (lf 3154485289) (lf 9297942731852075089960) (lf 3154485289) (lf 3154485289)) (node (lf 65426780905495) (lf 990896931314827284) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248886969) (lf 9003074034455920082956) (lf 17248886969) (lf 17248886969))) (node (node (lf 14429905047) (lf 123158389325896) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 131952938975276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 1004406083345154104) (lf 1843297) (lf 1843297)) (node (lf 2056383) (lf 8560118003799113007142) (lf 2056383) (lf 2056383))) (node (node (lf 1826977) (lf 927820693310603280) (lf 1826977) (lf 1826977)) (node (lf 1564847) (lf 954865381221662778) (lf 1564847) (lf 1564847)) (node (lf 13282160193960349040680) (lf 1099000918181838922) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195179) (lf 9003074055346641010738) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 882808886426894396) (lf 1597573)) (node (lf 6509830161) (lf 92363808899096) (lf 6509830161) (lf 6509830161)) (node (lf 1026937276495052932) (lf 1008922871206674504) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846266603) (lf 1062977070374420584) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033517067) (lf 3195253) (lf 5033517067) (lf 5033517067)) (node (lf 102816082649227) (lf 7600896313666168111132) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020456222074355730) (lf 860268902083624972) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846332147) (lf 6272559594774731063308) (lf 16846332147) (lf 16846332147))) (node (node (lf 87970662170760) (lf 13087604776) (lf 87970662170760) (lf 87970662170760)) (node (lf 11216124825265393434640) (lf 7822347321140702724136) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 121510733373595) (lf 1004423674323501094) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727731888189) (lf 828743700665794580) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 14698373275) (lf 1080981571400237142) (lf 14698373275) (lf 14698373275)) (node (lf 11585104750433446215706) (lf 8855256906177794457646) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1892547) (lf 1004413780195098684) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 8707691958588081111082) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3195211) (lf 9003002003250161090620) (lf 4630618117)) (node (lf 100617059377319) (lf 11677319192) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259986953) (lf 117661971955796) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314358828) (lf 9002677715489687502856) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9887652997285959254020) (lf 89619861536784) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 499757) (lf 131951865233436) (lf 499757) (lf 499757)) (node (lf 51132995624981) (lf 1004423672578670604) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549845) (lf 8707628891700623392780) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161436819) (lf 107213927022636) (lf 14161436819) (lf 14161436819)) (node (lf 466995) (lf 8855220876281263800364) (lf 466995) (lf 466995)) (node (lf 68725718556701) (lf 1044940128319766570) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719085) (lf 7748515297854340235284) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914386186389) (lf 756683907067609104) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094124077) (lf 7896134300734210031662) (lf 4094124077) (lf 4094124077)) (node (lf 958565) (lf 1004423676336767044) (lf 958565) (lf 958565)) (node (lf 3375377) (lf 1044928579018293290) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597689991) (lf 3473751) (lf 8707908145663846449220) (lf 9597689991)) (node (lf 3825541159) (lf 16912449560) (lf 3825541159) (lf 3825541159)) (node (lf 8634058124478159274122) (lf 8855446078252865290324) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960527) (lf 7453313342881852227592) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301739535) (lf 92369915805720) (lf 5301739535) (lf 5301739535)) (node (lf 1433647) (lf 7895981175048344272936) (lf 1433647) (lf 1433647)) (node (lf 134704470319253) (lf 860290892853379092) (lf 134704470319253) (lf 134704470319253)) (node (lf 2023669) (lf 9002857861673805905932) (lf 2023669) (lf 2023669))) (node (node (lf 954848892909928580) (lf 13087653934) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11363716799950966112276) (lf 927836086473392172) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1135030266232520860) (lf 105015306485810) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056863) (lf 8560280123490093989908) (lf 1056863) (lf 1056863))) (node (node (lf 8117414155484147122316) (lf 6715398548333900709904) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 103916399599773) (lf 116560447045686) (lf 103916399599773) (lf 103916399599773)) (node (lf 16577798375) (lf 1062958376529264710) (lf 16577798375) (lf 16577798375)) (node (lf 3440927) (lf 9002893911361545863218) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79790579942186610048679940) (lf 3195235) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127555698237606) (lf 774704902646890524) (lf 127555698237606) (lf 127555698237606)) (node (lf 62128917192783) (lf 1004406080123928584) (lf 62128917192783) (lf 62128917192783)) (node (lf 8657969257) (lf 8560172030501967134728) (lf 8657969257) (lf 8657969257))) (node (node (lf 1140973581) (lf 878301993364799516) (lf 1140973581) (lf 1140973581)) (node (lf 385065) (lf 837761894499958824) (lf 385065) (lf 385065)) (node (lf 14430134423) (lf 1062954525352886292) (lf 14430134423) (lf 14430134423)) (node (lf 2056315) (lf 9002758786880050085908) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345598996) (lf 13826023502) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 466999) (lf 8043708252224643252268) (lf 466999) (lf 466999)) (node (lf 12987084341976450596896) (lf 1004411580903374904) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1958111) (lf 7305793449980110340134) (lf 1958111) (lf 1958111))) (node (node (lf 1826971) (lf 116557896908816) (lf 1826971) (lf 1826971)) (node (lf 565315) (lf 119859250413626) (lf 565315) (lf 565315)) (node (lf 13282160193960214593576) (lf 127558314950736) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3244337) (lf 7305793459875714990136) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 9002893914660080746552) (lf 90117)) (node (lf 1826959) (lf 138548129792016) (lf 1826959) (lf 1826959)) (node (lf 1630403) (lf 9298239979323086733370) (lf 1630403) (lf 1630403)) (node (lf 132506789388457) (lf 1044957723190165586) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 92918464454789) (lf 3211625) (lf 92918464454789) (lf 92918464454789)) (node (lf 32438747504683) (lf 8043555121041219354652) (lf 32438747504683) (lf 32438747504683)) (node (lf 62127843385361) (lf 909832137216704520) (lf 62127843385361) (lf 62127843385361)) (node (lf 1153054011731837160) (lf 8560181037701221892104) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 44531361882121) (lf 963877533110681628) (lf 44531361882121) (lf 44531361882121)) (node (lf 7583686673) (lf 954855485617012776) (lf 7583686673) (lf 7583686673)) (node (lf 1761493) (lf 1004396186532397094) (lf 1761493) (lf 1761493)) (node (lf 16980599019) (lf 6936777493816350752788) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959660571) (lf 15033983072) (lf 3959660571) (lf 3959660571)) (node (lf 466985) (lf 8265096202707324796972) (lf 466985) (lf 466985)) (node (lf 876645) (lf 1004423675531460664) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 891803991053746214) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1204363) (lf 3547567) (lf 891816085681651772) (lf 1204363)) (node (lf 1368227) (lf 819749693805658136) (lf 1368227) (lf 1368227)) (node (lf 127007486173319) (lf 1135024762163740744) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846250187) (lf 5460866824533992112136) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 10469572636) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 133605361377491) (lf 1004400582834143244) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 8707529812508821061644) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570224147) (lf 1008898686447255592) (lf 5570224147) (lf 5570224147)) (node (lf 63225878470707) (lf 8855419032465845207080) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956382669815962) (lf 860285396771553322) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419772) (lf 7305757411287486660628) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51129505521677) (lf 702640708586242064) (lf 51129505521677) (lf 51129505521677)) (node (lf 138001394393259) (lf 954858784151896110) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990819) (lf 1044957721713770556) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 846770193803214890) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3440975) (lf 8560181070686570725444) (lf 10000343173)) (node (lf 100617059360903) (lf 12482723864) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101532530700077023240) (lf 119861129461846) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 132507057823917) (lf 6936741458422261956616) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 86321394720901) (lf 878296495001272336) (lf 86321394720901) (lf 86321394720901)) (node (lf 7315234829) (lf 8855392004271011168284) (lf 7315234829) (lf 7315234829)) (node (lf 51132995510293) (lf 1098983321835044876) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 7231952416195958210572) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190542357) (lf 954857689941966892) (lf 46731190542357) (lf 46731190542357)) (node (lf 417813) (lf 7600878308063751618604) (lf 417813) (lf 417813)) (node (lf 123709890977949) (lf 860288695843356722) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104664527037) (lf 8560181044298291658772) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914654638229) (lf 6420241635954756255760) (lf 103914654638229) (lf 103914654638229)) (node (lf 8389107771) (lf 8855401021365870575662) (lf 8389107771) (lf 8389107771)) (node (lf 16443613413) (lf 1098986074036666436) (lf 16443613413) (lf 16443613413)) (node (lf 3408153) (lf 7305739413381651562546) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355835527) (lf 3244381) (lf 9003002008747719229510) (lf 13355835527)) (node (lf 335881) (lf 1135026961187029016) (lf 335881) (lf 335881)) (node (lf 100949364644899552838074382) (lf 860264503768612872) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194287) (lf 9002839845076273135624) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956871) (lf 100066497314840) (lf 9731956871) (lf 9731956871)) (node (lf 131403384971407) (lf 6715398561528040243240) (lf 131403384971407) (lf 131403384971407)) (node (lf 14295802005) (lf 1004411578487455764) (lf 14295802005) (lf 14295802005)) (node (lf 17248985321) (lf 891789697402585100) (lf 17248985321) (lf 17248985321))) (node (node (lf 5838675991) (lf 963877534855512118) (lf 5838675991) (lf 5838675991)) (node (lf 11437512781245968597014) (lf 1080958476085690412) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 778331) (lf 1044957721042681906) (lf 778331) (lf 778331)) (node (lf 2105591) (lf 6789203551122010554406) (lf 2105591) (lf 2105591))) (node (node (lf 221207) (lf 7895990169053459496976) (lf 221207) (lf 221207)) (node (lf 138551150198956) (lf 138550679928886) (lf 138551150198956) (lf 138551150198956)) (node (lf 16577781959) (lf 1004418179181199434) (lf 16577781959) (lf 16577781959)) (node (lf 3227941) (lf 9002920932959310135346) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155655) (lf 3522871) (lf 9002902921859335503928) (lf 155655)) (node (lf 2214830097) (lf 8855446040869469945872) (lf 2214830097) (lf 2214830097)) (node (lf 11953940559313576148996) (lf 14630469704) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925227) (lf 1044956072647655516) (lf 1925227) (lf 1925227))) (node (node (lf 92368171745412) (lf 3195245) (lf 92368171745412) (lf 92368171745412)) (node (lf 10994736881380184383498) (lf 783712101901647900) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1728595) (lf 1004423672310235144) (lf 1728595) (lf 1728595)) (node (lf 140753663541480) (lf 1062924286098538504) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 82209907356971112272592904) (lf 878297596123529256) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 368657) (lf 113260972589096) (lf 368657) (lf 368657)) (node (lf 1794139) (lf 1004403883113906214) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 7748434233061047418900) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361547) (lf 1008919579315667022) (lf 10537361547) (lf 10537361547)) (node (lf 12416639145) (lf 8855401020266358947884) (lf 12416639145) (lf 12416639145)) (node (lf 1892581) (lf 1062972119954849848) (lf 1892581) (lf 1892581)) (node (lf 1056865) (lf 6789203553321033809962) (lf 1056865) (lf 1056865)))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 9002902924058358759484) (lf 7158066364012550996100)) (node (lf 1315106069726691332) (lf 927836086473162776) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 1035945575395639430) (lf 1135030259721961544) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 6567707497755597504520) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4094009387) (lf 1008892084880998428) (lf 4094009387) (lf 4094009387)) (node (lf 8043744303020015894674) (lf 882810539720867852) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 8707610877302113878028) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 1134999476013858856) (lf 10403094675) (lf 10403094675)) (node (lf 133602945163411) (lf 6862972516317008347180) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332555816989) (lf 1004406082405629994) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792886373586534460) (lf 8117414150532183326740) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85835946946058649289785356) (lf 1008885487810838544) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 7010609527555859234970) (lf 113261375242286) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852597349) (lf 891820491177246788) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 7305793452179133595690) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3293521) (lf 990899676335702084) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 131948912115736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129207314800843) (lf 123159932829786) (lf 129207314800843) (lf 129207314800843)) (node (lf 9298240007368016167084) (lf 8560054936911655288840) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 6346382602072256233604) (lf 927848735286345744) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304812884109) (lf 6420241649148895789096) (lf 130304812884109) (lf 130304812884109)) (node (lf 14295916741) (lf 860280997248581652) (lf 14295916741) (lf 14295916741)) (node (lf 2023607) (lf 8707691942095406694412) (lf 2023607) (lf 2023607))) (node (node (lf 83418980732527781374738436) (lf 1008900885470511148) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7852236857) (lf 8855256905078282829868) (lf 7852236857) (lf 7852236857)) (node (lf 139103322218709) (lf 1004406082942500914) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513900345131196) (lf 945837291111841812) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121506572181645) (lf 94567664025616) (lf 121506572181645) (lf 121506572181645)) (node (lf 1024061) (lf 102266795671606) (lf 1024061) (lf 1024061)) (node (lf 1892455) (lf 122608834707526) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 7231970451485188653106) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 1044950569250865232) (lf 7305658333200028598407)) (node (lf 3825541129) (lf 756690504137375772) (lf 3825541129) (lf 3825541129)) (node (lf 999912930287337614) (lf 1004384089891045384) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911023) (lf 8117414143935113560072) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706443) (lf 1597464) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176664260750) (lf 7600842277067709333544) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470204565) (lf 122605479264276) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443580601) (lf 1098955282677628940) (lf 16443580601) (lf 16443580601))) (node (node (lf 14429642899) (lf 12483584058) (lf 14429642899) (lf 14429642899)) (node (lf 135801968418967) (lf 117659287601196) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827035) (lf 1099000916571226162) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 7231952430489609371686) (lf 2056439) (lf 2056439))) (node (node (lf 1319063) (lf 8855256889685120040976) (lf 1319063) (lf 1319063)) (node (lf 138551150084252) (lf 8855446061760190873654) (lf 138551150084252) (lf 138551150084252)) (node (lf 1908841) (lf 1062960575552520266) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 8560280139982768406578) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 9002956965054864048184) (lf 1138821)) (node (lf 270361) (lf 1008892084880637976) (lf 270361) (lf 270361)) (node (lf 116561454579844) (lf 954876376337989704) (lf 116561454579844) (lf 116561454579844)) (node (lf 7315742763) (lf 1098999268176199772) (lf 7315742763) (lf 7315742763))) (node (node (lf 1006739467) (lf 3285391) (lf 1006739467) (lf 1006739467)) (node (lf 102815948431499) (lf 100066027552796) (lf 102815948431499) (lf 102815948431499)) (node (lf 102158438020456222141603906) (lf 1062972116733624328) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679219) (lf 9003001974662858768392) (lf 7852679219) (lf 7852679219))) (node (node (lf 720655664502898824) (lf 92369916067880) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 925737) (lf 123156577386536) (lf 925737) (lf 925737)) (node (lf 121510733439179) (lf 1004413778718703654) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 6936804515414115024916) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111123) (lf 1080980471888609364) (lf 14698111123) (lf 14698111123)) (node (lf 11584825526706189451290) (lf 8855446056262632734764) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1876131) (lf 1004410481660166204) (lf 1876131) (lf 1876131)) (node (lf 2105585) (lf 7231952432688632627242) (lf 2105585) (lf 2105585)))) (node (node (node (lf 73733) (lf 3211591) (lf 1062952873400860732) (lf 73733)) (node (lf 10847144912193109426215) (lf 1008900880973791256) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 40136939708425) (lf 123159127523406) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429734148749317144620) (lf 7305577260705321746440) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9887580933094851559428) (lf 3383707) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3020251149) (lf 117658213859356) (lf 3020251149) (lf 3020251149)) (node (lf 1744981) (lf 1004413776973873164) (lf 1744981) (lf 1744981)) (node (lf 16443662549) (lf 7305676342096147333132) (lf 16443662549) (lf 16443662549))) (node (node (lf 14161207443) (lf 878301994438541356) (lf 14161207443) (lf 14161207443)) (node (lf 1089971177395601554) (lf 7822203208151649861676) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725987057749) (lf 1004413778987139114) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180253) (lf 7305793440084505690132) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127663780156267462668) (lf 85771570872336) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227823600260169882) (lf 123156980039726) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 107764957970500) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 891806190077001770) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3359063) (lf 8560235113882099269700) (lf 2617368583)) (node (lf 335911) (lf 14630469656) (lf 335911) (lf 335911)) (node (lf 981897982089117834) (lf 138553498501216) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1135039063399366828) (lf 6936804508817045258248) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 774704907278172292) (lf 1080953530431176720) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1062952877763674252) (lf 94569274638376) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134705007206611) (lf 1004400583371014164) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781943) (lf 846753701128798220) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848892909928580) (lf 1135014320024813612) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 958525) (lf 7822257251347178405932) (lf 958525) (lf 958525)) (node (lf 1135030266232520916) (lf 1004411580500721714) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445872510601273245884) (lf 8117513229723985657876) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8117288054694580748428) (lf 8264916043329066860560) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4094009373) (lf 1008906378532159542) (lf 4094009373) (lf 4094009373)) (node (lf 7047274535) (lf 1004423676470984774) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 8707709977384637136946) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 9003002015344788996178) (lf 40133852274697)) (node (lf 128104447402121) (lf 9297915703657241051164) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412361) (lf 1004400582565707784) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722695761) (lf 7453367386077380771848) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7600842263877932630150) (lf 774708756574732316) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 385069) (lf 819747495990444072) (lf 385069) (lf 385069)) (node (lf 12618104422856248672278) (lf 1004423673115541524) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105529) (lf 6936723450620822208532) (lf 2105529) (lf 2105529))) (node (node (lf 963870385950048390) (lf 131952334995528) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 138550008840236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12986944728738600452128) (lf 882810542673657912) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2023663) (lf 9002839861568947552294) (lf 2023663) (lf 2023663))) (node (node (lf 1269911) (lf 954842291477479440) (lf 1269911) (lf 1269911)) (node (lf 499769) (lf 1008908577555415098) (lf 499769) (lf 499769)) (node (lf 108807456308923179341512744) (lf 122609640030288) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309867) (lf 846777890384609336) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 8117450201319434911804) (lf 1138823)) (node (lf 794657) (lf 11274616856) (lf 794657) (lf 794657)) (node (lf 1630279) (lf 1080980466318344264) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 1099005865245966440) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 3277173) (lf 9597722763) (lf 9597722763)) (node (lf 129205167055019) (lf 7896044218846057807900) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410953392339) (lf 1004384090159480844) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662547) (lf 6936642381429482881036) (lf 16443662547) (lf 16443662547))) (node (node (lf 87970662154376) (lf 927833893154439208) (lf 87970662154376) (lf 87970662154376)) (node (lf 1466419) (lf 8265069178910537269288) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 1044957720237375526) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889558109) (lf 7748461254658811691028) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 8043618171440365453450) (lf 1135024766928781398) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399648939) (lf 7600896323561772761134) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892515) (lf 122608163618876) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 9002839863767970807850) (lf 3187075) (lf 3187075)))) (node (node (node (lf 172037) (lf 3260747) (lf 8707908141265799938108) (lf 172037)) (node (lf 96218610196615) (lf 1080959575597105176) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874309) (lf 119860995244116) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104396091627) (lf 6789149491433807593480) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887652997286160605188) (lf 107212047581200) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 368653) (lf 138548935098396) (lf 368653) (lf 368653)) (node (lf 64327135158341) (lf 1044940126306500620) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443547861) (lf 9002776796880513089548) (lf 16443547861) (lf 16443547861))) (node (node (lf 7748434236364146507923) (lf 11544059948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852204083) (lf 9297942734051098345516) (lf 7852204083) (lf 7852204083)) (node (lf 12839366271999406669852) (lf 1044957720505810986) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224653533) (lf 8117450179329202356244) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506572230805) (lf 92368640737296) (lf 121506572230805) (lf 121506572230805)) (node (lf 4094124061) (lf 8043708253324154880046) (lf 4094124061) (lf 4094124061)) (node (lf 827461) (lf 1044942878508122180) (lf 827461) (lf 827461)) (node (lf 3440913) (lf 1062942977796210730) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10134560903) (lf 3539287) (lf 9003056050843736145988) (lf 10134560903)) (node (lf 2751782921) (lf 1080977167783411736) (lf 2751782921) (lf 2751782921)) (node (lf 1695823) (lf 9298239993616737894484) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 828737103596027912) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723147) (lf 107213658325016) (lf 5301723147) (lf 5301723147)) (node (lf 3154468903) (lf 8043555127638289121320) (lf 3154468903) (lf 3154468903)) (node (lf 14832804037) (lf 1004406080929234964) (lf 14832804037) (lf 14832804037)) (node (lf 16577896633) (lf 882782498147827724) (lf 16577896633) (lf 16577896633))) (node (node (lf 116558702747780) (lf 1080971124630487086) (lf 116558702747780) (lf 116558702747780)) (node (lf 1499191) (lf 954857684640268332) (lf 1499191) (lf 1499191)) (node (lf 1135028616763703452) (lf 1004418177570586674) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1007735) (lf 9003001981259928535060) (lf 1007735) (lf 1007735))) (node (node (lf 8117414157133615890572) (lf 6862972500923845558288) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139100906021037) (lf 117659958689846) (lf 139100906021037) (lf 139100906021037)) (node (lf 15638257863) (lf 1062972120894373958) (lf 15638257863) (lf 15638257863)) (node (lf 3490079) (lf 891810588123512882) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760605864921497911300) (lf 3228003) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127554691580040) (lf 94568469331996) (lf 127554691580040) (lf 127554691580040)) (node (lf 53331750412305) (lf 882810539452432392) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584161873) (lf 8707745983091911983112) (lf 7584161873) (lf 7584161873))) (node (node (lf 44531361898509) (lf 837759151358033948) (lf 44531361898509) (lf 44531361898509)) (node (lf 3154452497) (lf 102265856147496) (lf 3154452497) (lf 3154452497)) (node (lf 16577650887) (lf 1062972117538930708) (lf 16577650887) (lf 16577650887)) (node (lf 8389615707) (lf 6936741465019331723284) (lf 8389615707) (lf 8389615707))) (node (node (lf 10330428896601853558792) (lf 14228414548) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825655849) (lf 8265069181109560524844) (lf 3825655849) (lf 3825655849)) (node (lf 17248821469) (lf 1004413779926663224) (lf 17248821469) (lf 17248821469)) (node (lf 1958079) (lf 882796791798988838) (lf 1958079) (lf 1958079))) (node (node (lf 1237135) (lf 117657408552976) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 123157785346106) (lf 581699) (lf 581699)) (node (lf 16175145191) (lf 129757338239056) (lf 16175145191) (lf 16175145191)) (node (lf 3309873) (lf 882806687403638840) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 891813886658396216) (lf 155653)) (node (lf 8191210140627507527822) (lf 8855364976076177129488) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663171) (lf 13825065032) (lf 1663171) (lf 1663171)) (node (lf 15638241449) (lf 1062972121699680338) (lf 15638241449) (lf 15638241449))) (node (node (lf 756683911430455428) (lf 3309929) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10994520702001000833034) (lf 8264916049926136627228) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 62128917192721) (lf 1004413776705437704) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731837160) (lf 8707754990291166740488) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 44532435656717) (lf 774711505823563816) (lf 44532435656717) (lf 44532435656717)) (node (lf 368681) (lf 1008898681950765096) (lf 368681) (lf 368681)) (node (lf 1843415) (lf 860285396503117862) (lf 1843415) (lf 1843415)) (node (lf 16980599003) (lf 7231925398996240449556) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107144219) (lf 16107462768) (lf 6107144219) (lf 6107144219)) (node (lf 466969) (lf 8855392013067104190508) (lf 466969) (lf 466969)) (node (lf 876647) (lf 1044940129259290680) (lf 876647) (lf 876647)) (node (lf 1056893) (lf 8560181054193896308774) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1597579) (lf 3178821) (lf 8117459208518689669180) (lf 1597579)) (node (lf 1400995) (lf 837764092583575576) (lf 1400995) (lf 1400995)) (node (lf 1035945575865442498) (lf 1008926169741606984) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846250155) (lf 6789032397843495747592) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476885643) (lf 3219847) (lf 11476885643) (lf 11476885643)) (node (lf 8633913991695749628042) (lf 927827290380369948) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605092909203) (lf 860288693293219852) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315699) (lf 9002677717688710758412) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570256915) (lf 1008913530189774888) (lf 5570256915) (lf 5570256915)) (node (lf 11289920815357227327506) (lf 8855446054063609479208) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 1810525) (lf 860288695306485802) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 7453331363877431509012) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237020685) (lf 774698303697911824) (lf 51129237020685) (lf 51129237020685)) (node (lf 102816351084699) (lf 1008901980485648430) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 1062954528037240892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 8560136020396645777450) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 3457359) (lf 8707755023276515573828) (lf 13221568645)) (node (lf 127005875364007) (lf 589848) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175256455500754599946) (lf 123159664394326) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091565) (lf 7231889363602151653384) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95117487743109) (lf 837759150552727568) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915460059277) (lf 8043744272225569259548) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327672045589) (lf 1099000914021089292) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023667) (lf 7305739392490930634764) (lf 2023667) (lf 2023667))) (node (node (lf 1677893637) (lf 954870334929666092) (lf 1677893637) (lf 1677893637)) (node (lf 958515) (lf 7822239236948668891180) (lf 958515) (lf 958515)) (node (lf 139103053766869) (lf 1004403883919212594) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664395965) (lf 8707754996888236507156) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914654638221) (lf 6715389541134645952528) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860061) (lf 8855419035764380090414) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906676933) (lf 1099000917779185732) (lf 15906676933) (lf 15906676933)) (node (lf 3424537) (lf 7453313365971596410930) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208417415) (lf 3277149) (lf 8707908146763358076998) (lf 11208417415)) (node (lf 860201) (lf 1080987063388209176) (lf 860201) (lf 860201)) (node (lf 131405532717255) (lf 1004379691844468744) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943823) (lf 7231970428395444469768) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745239183) (lf 107214597963800) (lf 11745239183) (lf 11745239183)) (node (lf 131403384938639) (lf 6862972514117985091624) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443416725) (lf 909832138022010900) (lf 16443416725) (lf 16443416725)) (node (lf 2105589) (lf 8707754992490189996044) (lf 2105589) (lf 2105589))) (node (node (lf 5838659603) (lf 1008913531129298998) (lf 5838659603) (lf 5838659603)) (node (lf 101717107957927) (lf 1135001672419442732) (lf 101717107957927) (lf 101717107957927)) (node (lf 778327) (lf 1062954527366152242) (lf 778327) (lf 778327)) (node (lf 2105583) (lf 6936777503711955402790) (lf 2105583) (lf 2105583))) (node (node (lf 221199) (lf 8264925050528321617936) (lf 221199) (lf 221199)) (node (lf 138551150198940) (lf 8043708257722201391158) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577781927) (lf 1004423676739420234) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 1044932977064804402) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 1044936275599687736) (lf 155659)) (node (lf 270365) (lf 774704900767711256) (lf 270365) (lf 270365)) (node (lf 97926681115941660810297348) (lf 15033172040) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449976939) (lf 1044957723861254236) (lf 7449976939) (lf 7449976939))) (node (node (lf 92368641532038) (lf 3244397) (lf 92368641532038) (lf 92368641532038)) (node (lf 102816082665643) (lf 95667980976156) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033618231379) (lf 1044940126038065160) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663525096) (lf 1098953083654373384) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 79724190736521) (lf 819747502097350696) (lf 79724190736521) (lf 79724190736521)) (node (lf 925741) (lf 116559507521576) (lf 925741) (lf 925741)) (node (lf 51133398278219) (lf 1004406082137194534) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 8560090972305744085012) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550643867) (lf 1080977173353726030) (lf 12550643867) (lf 12550643867)) (node (lf 12416630952) (lf 9298122878036193493036) (lf 12416630952) (lf 12416630952)) (node (lf 1925349) (lf 1098983324787834936) (lf 1925349) (lf 1925349)) (node (lf 2105597) (lf 6936777505910978658346) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1089541) (lf 3293509) (lf 909830484191166524) (lf 1089541)) (node (lf 1368103) (lf 954857684640038936) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 1135039055815114824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930605) (lf 6789068426640514777096) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 3020251149) (lf 1080949679992668188) (lf 3020251149) (lf 3020251149)) (node (lf 8929188018558074372242) (lf 1004410478438940684) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389566549) (lf 6789167508031340363788) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013707411) (lf 783720904101576748) (lf 12013707411) (lf 12013707411)) (node (lf 133603213598867) (lf 783720897994670124) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725718605909) (lf 882810541734133802) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245805) (lf 8560136008302017871892) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127537679366701088780) (lf 1080943082922508304) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9224227824150620029098) (lf 116559910174766) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258181) (lf 1004411581708681284) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 882798990822244394) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3162451) (lf 1044942872669454404) (lf 1105927)) (node (lf 8486322021408760414342) (lf 13825064984) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 120410416439435) (lf 131956025983066) (lf 120410416439435) (lf 120410416439435)) (node (lf 1080994218402152620) (lf 8707628889501600137224) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 702640716170477700) (lf 954870333050617872) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103365704237196) (lf 6715389554328785485864) (lf 103365704237196) (lf 103365704237196)) (node (lf 16443416787) (lf 1004396185324437524) (lf 16443416787) (lf 16443416787)) (node (lf 16577880279) (lf 7231970430594467725324) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525670547) (lf 1008913530458210348) (lf 117108525670547) (lf 117108525670547)) (node (lf 466965) (lf 9297978762848117375020) (lf 466965) (lf 466965)) (node (lf 123709890928797) (lf 882810542271004722) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872513900345000124) (lf 990873288056635412) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121508719730837) (lf 7600833256674315042832) (lf 121508719730837) (lf 121508719730837)) (node (lf 4094009373) (lf 12214403126) (lf 4094009373) (lf 4094009373)) (node (lf 7449944167) (lf 945864786217418822) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 846774591849726002) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3440993) (lf 1098999263142838352) (lf 1122313)) (node (lf 7046766601) (lf 92369446043676) (lf 7046766601) (lf 7046766601)) (node (lf 1071978770998050958) (lf 1004393985495842824) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040714415) (lf 8560136001704948105224) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222791) (lf 123156241842200) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664227982) (lf 7822203205952626606120) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9003002017000365523092) (lf 945860935041040404) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007225) (lf 9002956940865608237068) (lf 2007225) (lf 2007225))) (node (node (lf 12282159239) (lf 1335368) (lf 12282159239) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 119858310889516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827031) (lf 860290895269298232) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 7305739406784581795878) (lf 2056431) (lf 2056431))) (node (node (lf 1319055) (lf 102264245534736) (lf 1319055) (lf 1319055)) (node (lf 1564859) (lf 9298167919530025418806) (lf 1564859) (lf 1564859)) (node (lf 62129453998121) (lf 1062972121162809418) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211559) (lf 9003001997752602951730) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 8707908139066776682552) (lf 1204357)) (node (lf 6509830169) (lf 774711497837576216) (lf 6509830169) (lf 6509830169)) (node (lf 125357547602052) (lf 963886874261880904) (lf 125357547602052) (lf 125357547602052)) (node (lf 7181262891) (lf 1099000919389798492) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885787659) (lf 3457393) (lf 2885787659) (lf 2885787659)) (node (lf 129205167038635) (lf 837755297430192156) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438002440724053245970) (lf 1098983321566609416) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7718199347) (lf 8707908112678497615880) (lf 7718199347) (lf 7718199347))) (node (node (lf 79724123619464) (lf 107213658587176) (lf 79724123619464) (lf 79724123619464)) (node (lf 7583637521) (lf 131952670539816) (lf 7583637521) (lf 7583637521)) (node (lf 121510733439131) (lf 122606687223846) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 7231952420594004721684) (lf 2072701) (lf 2072701))) (node (node (lf 12550627467) (lf 1135023667417153620) (lf 12550627467) (lf 12550627467)) (node (lf 11585104750433446281258) (lf 9298167914032467279916) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1925351) (lf 891817742196850748) (lf 1925351) (lf 1925351)) (node (lf 2105569) (lf 7305739408983605051434) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4630585349) (lf 3424585) (lf 1098981670956695612) (lf 4630585349)) (node (lf 10847144907794660253702) (lf 1080958476085461016) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 57729796874311) (lf 131955220676686) (lf 57729796874311) (lf 57729796874311)) (node (lf 13429788193594314407980) (lf 7748299118475156291592) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9887652990688889487364) (lf 3441023) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7315234859) (lf 119857237147676) (lf 7315234859) (lf 7315234859)) (node (lf 51132995625029) (lf 122604942393356) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664576213) (lf 765688907835981836) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013756563) (lf 837764099630121004) (lf 12013756563) (lf 12013756563)) (node (lf 1089973376418857106) (lf 7895990184446622285868) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332555767837) (lf 1004418177033715754) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067180221) (lf 7453367392674450538516) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85837127663781805736230924) (lf 6346436645261274316816) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548349) (lf 131953073193006) (lf 1548349) (lf 1548349)) (node (lf 893029) (lf 945863686705791044) (lf 893029) (lf 893029)) (node (lf 3293453) (lf 8560181056392919564330) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617434119) (lf 3408215) (lf 9002956971651933814852) (lf 2617434119)) (node (lf 2751782921) (lf 15033171992) (lf 2751782921) (lf 2751782921)) (node (lf 1053955576127045770) (lf 138554572243056) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 7231952413996934955016) (lf 1957999) (lf 1957999))) (node (node (lf 774704907479523460) (lf 1080971122617221136) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1062952877763674252) (lf 7600833269868454576168) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121510330785941) (lf 860288693830090772) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577650871) (lf 8560136003903971360780) (lf 16577650871) (lf 16577650871))) (node (node (lf 116558702747794) (lf 107214061240366) (lf 116558702747794) (lf 116558702747794)) (node (lf 7852236821) (lf 8855274919476792344620) (lf 7852236821) (lf 7852236821)) (node (lf 1008927827197329564) (lf 909832140035276850) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1056891) (lf 8560235087493820203028) (lf 1056891) (lf 1056891))) (node (node (lf 8117414157133615939732) (lf 8855211853688846254096) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8389107757) (lf 1080963973643829302) (lf 8389107757) (lf 8389107757)) (node (lf 6912794663) (lf 1044943978019749958) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 9002857882564526833714) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926016521) (lf 3539297) (lf 9003056058540317540434) (lf 40134926016521)) (node (lf 128105521160329) (lf 6420241642551826022428) (lf 128105521160329) (lf 128105521160329)) (node (lf 62127843434569) (lf 860288693024784392) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584194665) (lf 882780299124572168) (lf 7584194665) (lf 7584194665))) (node (node (lf 1187857) (lf 878296495806578716) (lf 1187857) (lf 1187857)) (node (lf 3154485265) (lf 100066832859176) (lf 3154485265) (lf 3154485265)) (node (lf 12618104422856248573974) (lf 1044940126843371540) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1908921) (lf 7231871355800711905300) (lf 1908921) (lf 1908921))) (node (node (lf 31337759285257) (lf 131954482479176) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 7822347323339725979692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450695200) (lf 1004410481391730744) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023647) (lf 8707709970787567370278) (lf 2023647) (lf 2023647))) (node (node (lf 1269903) (lf 1080943082922901520) (lf 1269903) (lf 1269903)) (node (lf 1056825) (lf 1135009369000837178) (lf 1056825) (lf 1056825)) (node (lf 13282128667113555558440) (lf 122610311200848) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3326251) (lf 8707709980683172020280) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 8560172059089269456956) (lf 1204359)) (node (lf 10805813393) (lf 954855485616750616) (lf 10805813393) (lf 10805813393)) (node (lf 47834058006599) (lf 1135023662652096584) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726059) (lf 1099005867393450088) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403029131) (lf 3309941) (lf 10403029131) (lf 10403029131)) (node (lf 6862972516324592599178) (lf 8264979100320919928860) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 133605361361107) (lf 1004393985764278284) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662515) (lf 7231790286609372577804) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 927848736896958504) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 8855364989270316662824) (lf 3959873587) (lf 3959873587)) (node (lf 8191345281055680184474) (lf 1062972118746890278) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889492573) (lf 8707691946493453205524) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1286173) (lf 1080983770423492698) (lf 1286173) (lf 1286173)) (node (lf 103916399648923) (lf 7822257252446690033710) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990891) (lf 1004418178241675324) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 7231970447087142141994) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3293515) (lf 9003056046445689634876) (lf 4630683653)) (node (lf 127005338443943) (lf 100060390408216) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120437257) (lf 123159530176596) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057873069) (lf 8560036922513145774088) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 86321394720907) (lf 756694357259911184) (lf 86321394720907) (lf 86321394720907)) (node (lf 892973) (lf 8043708243428550230044) (lf 892973) (lf 892973)) (node (lf 46734814781461) (lf 1044957718492545036) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461525) (lf 6936777489418304241676) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1220629) (lf 13087637548) (lf 1220629) (lf 1220629)) (node (lf 499763) (lf 6863008545114027376684) (lf 499763) (lf 499763)) (node (lf 12839492372788973043740) (lf 1062972119015325738) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224653501) (lf 8560172037099036901396) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914386186381) (lf 7600815242275805528080) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107771) (lf 7896161322331974303790) (lf 8389107771) (lf 8389107771)) (node (lf 15906709733) (lf 1044957722250641476) (lf 15906709733) (lf 15906709733)) (node (lf 3457297) (lf 8707908131370195288106) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 1044943972181082182) (lf 11208302727)) (node (lf 7046766631) (lf 981901273039798296) (lf 7046766631) (lf 7046766631)) (node (lf 44535523139655) (lf 9298167937122211463254) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194347) (lf 7748461248061741924360) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301723143) (lf 94568939094040) (lf 5301723143) (lf 5301723143)) (node (lf 3154468879) (lf 8264916056523206393896) (lf 3154468879) (lf 3154468879)) (node (lf 16443482325) (lf 882810540257738772) (lf 16443482325) (lf 16443482325)) (node (lf 2023657) (lf 7748515293456293724172) (lf 2023657) (lf 2023657))) (node (node (lf 1237015) (lf 878304194132918326) (lf 1237015) (lf 1237015)) (node (lf 11437233557518980268054) (lf 963864884029227052) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1135030266232471708) (lf 990896933328093234) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 974959) (lf 9003056024455457079316) (lf 974959) (lf 974959))) (node (node (lf 270363) (lf 783705504831881232) (lf 270363) (lf 270363)) (node (lf 139100906021021) (lf 119858981978166) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638257831) (lf 1098987173548294214) (lf 15638257831) (lf 15638257831)) (node (lf 3522847) (lf 8117459203021131530290) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760605869319544422404) (lf 3309923) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1044936279962468488) (lf 7600833263271384809500) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62127843434513) (lf 1004410478170505224) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279995991999184976) (lf 9002893888271801679880) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1140973577) (lf 107212853280796) (lf 1140973577) (lf 1140973577)) (node (lf 7583686697) (lf 8264979106917989695528) (lf 7583686697) (lf 7583686697)) (node (lf 14430036119) (lf 1098983322371915796) (lf 14430036119) (lf 14430036119)) (node (lf 8389615675) (lf 7231889370199221420052) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330428900450345598984) (lf 14631329882) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3825655833) (lf 8855364991469339918380) (lf 3825655833) (lf 3825655833)) (node (lf 15101304993) (lf 105015709139000) (lf 15101304993) (lf 15101304993)) (node (lf 1827007) (lf 7748515307749944885286) (lf 1827007) (lf 1827007))) (node (node (lf 1564823) (lf 119856431841296) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 131953878499386) (lf 614467) (lf 614467)) (node (lf 132506789404841) (lf 134153237332048) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162419) (lf 7748515317645549535288) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 7748524324844804292664) (lf 548869)) (node (lf 1318945) (lf 8855391997673941401616) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 14227767368) (lf 1728707) (lf 1728707)) (node (lf 16175145129) (lf 1098993770618060882) (lf 16175145129) (lf 16175145129))) (node (node (lf 79174032212100) (lf 3342697) (lf 79174032212100) (lf 79174032212100)) (node (lf 10994736881380318609451) (lf 8855211860285916020764) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 12396716465226540187664) (lf 122604673957896) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507124990184) (lf 8560199052099731406856) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5435957261) (lf 878296496611885096) (lf 5435957261) (lf 5435957261)) (node (lf 3020234769) (lf 1080956277062434856) (lf 3020234769) (lf 3020234769)) (node (lf 1843413) (lf 1004400584578973734) (lf 1843413) (lf 1843413)) (node (lf 16980598971) (lf 7305712375291212873748) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107389979) (lf 16107724912) (lf 6107389979) (lf 6107389979)) (node (lf 3825541145) (lf 9298113870836938735660) (lf 3825541145) (lf 3825541145)) (node (lf 942187) (lf 1044957721445335096) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 1044926379995037734) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1335443) (lf 3195205) (lf 8560181066288524214332) (lf 1335443)) (node (lf 1466531) (lf 94562832187416) (lf 1466531) (lf 1466531)) (node (lf 963883583311200390) (lf 1135026961187029064) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15772246187) (lf 6936606350433440595976) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624369291) (lf 3375485) (lf 13624369291) (lf 13624369291)) (node (lf 1417261) (lf 954848888547246108) (lf 1417261) (lf 1417261)) (node (lf 133605361344659) (lf 1004403881369075724) (lf 133605361344659) (lf 133605361344659)) (node (lf 16309182643) (lf 6789149493632830849036) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 1080956280485314600) (lf 5570453523) (lf 5570453523)) (node (lf 102816619585683) (lf 9298167911833444024360) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555817045) (lf 1004403883382341674) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672121417788) (lf 846758099175309332) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569877) (lf 783705503086870544) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001260109995) (lf 1080959575597318190) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 1062972120223285308) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 8707709972986590625834) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3539279) (lf 9002902928456405270596) (lf 10000375941)) (node (lf 6715398561535624495238) (lf 117653516124184) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175328513094792527882) (lf 131955757547606) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104127590573) (lf 7305676339897124077576) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95118293082253) (lf 107212047974416) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304812884139) (lf 8855446047466539712540) (lf 130304812884139) (lf 130304812884139)) (node (lf 64327135043605) (lf 860278798225293332) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023655) (lf 828739302619283468) (lf 2023655) (lf 2023655))) (node (node (lf 5704458261) (lf 963864889196724268) (lf 5704458261) (lf 5704458261)) (node (lf 7852154901) (lf 7896026213243641315372) (lf 7852154901) (lf 7852154901)) (node (lf 121510733455517) (lf 860290894866645042) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104127525053) (lf 9002902902068126203924) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506840682637) (lf 6862963493724590800912) (lf 121506840682637) (lf 121506840682637)) (node (lf 499757) (lf 8855446057362144362542) (lf 499757) (lf 499757)) (node (lf 16443547845) (lf 1004413780866187334) (lf 16443547845) (lf 16443547845)) (node (lf 3490073) (lf 828760193340211250) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 9003056051943247773766) (lf 13355901063)) (node (lf 7046897705) (lf 6346436651858344083484) (lf 7046897705) (lf 7046897705)) (node (lf 113813078204559) (lf 860268901815189512) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943791) (lf 7305757404690416893960) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892722831) (lf 13086818328) (lf 13892722831) (lf 13892722831)) (node (lf 855780147877691534) (lf 783718698971414568) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510330671253) (lf 1004413777510744084) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248985273) (lf 1044912086343876620) (lf 17248985273) (lf 17248985273))) (node (node (lf 5838921751) (lf 1135014320695902262) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957911) (lf 113261241024556) (lf 101717107957911) (lf 101717107957911)) (node (lf 778319) (lf 1062972119552196658) (lf 778319) (lf 778319)) (node (lf 2105567) (lf 9002812839971183280166) (lf 2105567) (lf 2105567))) (node (node (lf 10551960966120767406094) (lf 8855220860888101011472) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1135011022429847708) (lf 8855364996966898057270) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 15503777959) (lf 1044946177043005514) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 1098976173398556722) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 9518817189505810874372) (lf 3391803) (lf 1062950674377605176) (lf 9518817189505810874372)) (node (lf 6509830173) (lf 10469212184) (lf 6509830173) (lf 6509830173)) (node (lf 11953940565910645915652) (lf 16107044936) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255283307) (lf 1062970471157170268) (lf 8255283307) (lf 8255283307))) (node (node (lf 92368641532036) (lf 3260781) (lf 92368641532036) (lf 92368641532036)) (node (lf 96218878664843) (lf 7822203199355556839452) (lf 96218878664843) (lf 96218878664843)) (node (lf 63228026200147) (lf 1044957718224109576) (lf 63228026200147) (lf 63228026200147)) (node (lf 1990771) (lf 9002956938666584981512) (lf 1990771) (lf 1990771))) (node (node (lf 88520417976457) (lf 878301994170105896) (lf 88520417976457) (lf 88520417976457)) (node (lf 7583670289) (lf 117659019165736) (lf 7583670289) (lf 7583670289)) (node (lf 51133398278171) (lf 1004410480183771174) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846250171) (lf 8707664924895688933396) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698127515) (lf 963886881576763476) (lf 14698127515) (lf 14698127515)) (node (lf 1531963) (lf 8265123224305089069100) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 1099000916973879352) (lf 1990885) (lf 1990885)) (node (lf 17249050865) (lf 9002812842170206535722) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 872488965) (lf 3342661) (lf 8707773033276978577468) (lf 872488965)) (node (lf 30239724216359) (lf 963864884028997656) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453701) (lf 116562057658446) (lf 44535120453701) (lf 44535120453701)) (node (lf 13429788193594314408036) (lf 6936642379230459625480) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 24740957921293) (lf 3539325) (lf 24740957921293) (lf 24740957921293)) (node (lf 7315234859) (lf 113260167282716) (lf 7315234859) (lf 7315234859)) (node (lf 8929206032956583854226) (lf 891817738975625228) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13724936101522781798484) (lf 6936741460621285212172) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161191059) (lf 878297596391964716) (lf 14161191059) (lf 14161191059)) (node (lf 837769598262853778) (lf 95669054717996) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133398294557) (lf 1004410480452206634) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245789) (lf 8707709960891962720276) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736280084) (lf 6346382602065745772560) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227824150620029082) (lf 117659421818926) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 860261) (lf 909834889686761540) (lf 860261) (lf 860261)) (node (lf 3326217) (lf 8560172049193664806954) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3277139) (lf 1098986069003206724) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 14227767320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509461643) (lf 138553095848026) (lf 129206509461643) (lf 129206509461643)) (node (lf 1135039063399415980) (lf 8117369107938839773192) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 774698310208405636) (lf 963877532305375248) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129754989961386) (lf 6862963506918730334248) (lf 129754989961386) (lf 129754989961386)) (node (lf 14295916693) (lf 860285395295158292) (lf 14295916693) (lf 14295916693)) (node (lf 16577880247) (lf 7305757406889440149516) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108525670533) (lf 1080958479508570156) (lf 117108525670533) (lf 117108525670533)) (node (lf 958521) (lf 837764093523214380) (lf 958521) (lf 958521)) (node (lf 139103322218653) (lf 1004410480989077554) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513899808129212) (lf 1044916484390387732) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121508719730829) (lf 7822194185559232315408) (lf 121508719730829) (lf 121508719730829)) (node (lf 8389107757) (lf 954863182198407222) (lf 8389107757) (lf 8389107757)) (node (lf 7986815079) (lf 1004418178912763974) (lf 7986815079) (lf 7986815079)) (node (lf 3440925) (lf 8117414167024857743410) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40133852209159) (lf 3473761) (lf 1062977062656868432) (lf 40133852209159)) (node (lf 101716168335497) (lf 7822176177757792567324) (lf 101716168335497) (lf 101716168335497)) (node (lf 1071978770998018190) (lf 1004396184519131144) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8855513644349823500462) (lf 8707709954294892953608) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706439) (lf 131954482479128) (lf 13892706439) (lf 13892706439)) (node (lf 8781505959233624260750) (lf 8855220874082240544808) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 1004418175557320724) (lf 1761367) (lf 1761367)) (node (lf 2105577) (lf 8707908114877520871436) (lf 2105577) (lf 2105577))) (node (node (lf 14429642887) (lf 1597512) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651925158) (lf 123156845821996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827023) (lf 846777891391242296) (lf 1827023) (lf 1827023)) (node (lf 2056415) (lf 828753596270444582) (lf 2056415) (lf 2056415))) (node (node (lf 1564833) (lf 9664266256) (lf 1564833) (lf 1564833)) (node (lf 1564855) (lf 12482838586) (lf 1564855) (lf 1564855)) (node (lf 13282160193960349040712) (lf 1098989372571549770) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162411) (lf 9003056040948131495986) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 7305793462074738245692) (lf 1335429)) (node (lf 270353) (lf 783718697226534936) (lf 270353) (lf 270353)) (node (lf 1026937276495052932) (lf 981901273039798344) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040960235) (lf 1062977068226936936) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033271307) (lf 3482023) (lf 5033271307) (lf 5033271307)) (node (lf 129204227498123) (lf 102265050841116) (lf 129204227498123) (lf 129204227498123)) (node (lf 102158438020455122562727954) (lf 1099000913752653832) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577896691) (lf 9003056017858387312648) (lf 16577896691) (lf 16577896691))) (node (node (lf 87970662170764) (lf 11275624488) (lf 87970662170764) (lf 87970662170764)) (node (lf 925713) (lf 138549740404776) (lf 925713) (lf 925713)) (node (lf 138003542139083) (lf 1004418176765280294) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084829) (lf 7453313349478921994260) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14698111115) (lf 1008923977362178134) (lf 14698111115) (lf 14698111115)) (node (lf 11585104750433446281242) (lf 7600878309163263246382) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1990887) (lf 1004411581171810364) (lf 1990887) (lf 1990887)) (node (lf 17248952545) (lf 828755795293700138) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 106501) (lf 3162443) (lf 8560280145480326545468) (lf 106501)) (node (lf 10847144912192706764806) (lf 1135001672419213336) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 44535120453641) (lf 138552290541646) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429788191944845590572) (lf 8559955857719852957704) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9887652997286160605194) (lf 3506559) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 59926403964941) (lf 123155772080156) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672045651) (lf 1004418175020449804) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980549861) (lf 8560054939110678544396) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161240211) (lf 94568939323436) (lf 14161240211) (lf 14161240211)) (node (lf 8929061901273685835922) (lf 8264925065921484406828) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057693) (lf 1004423674591936554) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067049149) (lf 882786896194338836) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 86322065875085) (lf 6420223621556246741008) (lf 86322065875085) (lf 86322065875085)) (node (lf 499771) (lf 138550143057966) (lf 499771) (lf 499771)) (node (lf 7852564549) (lf 1004418178778546244) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 8707755008982864412714) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 9003002007648207601732) (lf 4765048839)) (node (lf 7046766631) (lf 16107044888) (lf 7046766631) (lf 7046766631)) (node (lf 1053962173196812426) (lf 8265123246295321624660) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211023) (lf 7305739390291907379208) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171471) (lf 89620666875928) (lf 1171471) (lf 1171471)) (node (lf 129754989961356) (lf 7822194198753371848744) (lf 129754989961356) (lf 129754989961356)) (node (lf 134704470319301) (lf 1004403881905946644) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896681) (lf 8707709956493916209164) (lf 16577896681) (lf 16577896681))) (node (node (lf 116558232961156) (lf 11678277678) (lf 116558232961156) (lf 116558232961156)) (node (lf 958485) (lf 11543314476) (lf 958485) (lf 958485)) (node (lf 9298167940976811344028) (lf 1004413779524010034) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1056887) (lf 9002956945263654748180) (lf 1056887) (lf 1056887))) (node (node (lf 8117414157133615939724) (lf 9297933711458680799248) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8389107741) (lf 1135007169977581622) (lf 8389107741) (lf 8389107741)) (node (lf 16040927463) (lf 1044957722384859206) (lf 16040927463) (lf 16040927463)) (node (lf 3408159) (lf 882803388868755506) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40134926082057) (lf 3162467) (lf 9003056064037875679324) (lf 40134926082057)) (node (lf 101166412513416) (lf 6715389547731715719196) (lf 101166412513416) (lf 101166412513416)) (node (lf 44535523123217) (lf 1004403881100640264) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584194641) (lf 7748515291257270468616) (lf 7584194641) (lf 7584194641))) (node (node (lf 9346855575561) (lf 819744752848519196) (lf 9346855575561) (lf 9346855575561)) (node (lf 7583686701) (lf 7822239234749645635624) (lf 7583686701) (lf 7583686701)) (node (lf 14430134471) (lf 1044957719029415956) (lf 14430134471) (lf 14430134471)) (node (lf 1153056760913526968) (lf 7748380189865518874644) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 84626873552489231146975240) (lf 138551552344136) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1515577) (lf 7896134299634698403884) (lf 1515577) (lf 1515577)) (node (lf 106390194929471084095471648) (lf 891817741928415288) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023615) (lf 9002857875967457067046) (lf 2023615) (lf 2023615))) (node (node (lf 1564827) (lf 113259361976336) (lf 1564827) (lf 1564827)) (node (lf 1441222253529727008) (lf 116560715481146) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 13282160193960348811304) (lf 127556167467088) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3211569) (lf 9002857885863061717048) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 8707746011679214305340) (lf 1335431)) (node (lf 15100813469) (lf 1080956277062172696) (lf 15100813469) (lf 15100813469)) (node (lf 98531217785703672605851654) (lf 1008923970718318664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943819) (lf 1099008064269221996) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 8633913991695816810658) (lf 8855274910680699322396) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 120410819158163) (lf 1004396184787566604) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880275) (lf 7305577262904345001996) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 963877533915988008) (lf 3422724115) (lf 3422724115)) (node (lf 7717969971) (lf 7896161319033439420456) (lf 7717969971) (lf 7717969971)) (node (lf 9224371956933029675162) (lf 1098983323579875366) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 9002839851673342902292) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237069837) (lf 1080987068958376032) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001394393267) (lf 8855274920576303972398) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925283) (lf 1004423675799896124) (lf 1925283) (lf 1925283)) (node (lf 3260675) (lf 7305757423382114566186) (lf 3260675) (lf 3260675)))) (node (node (node (lf 565253) (lf 3342667) (lf 9003074060844199149628) (lf 565253)) (node (lf 100616656707719) (lf 12214255640) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 131955623329876) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639725) (lf 8707610875103090622472) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95117487743115) (lf 878294295977984016) (lf 95117487743115) (lf 95117487743115)) (node (lf 7315234829) (lf 8265069172313467502620) (lf 7315234829) (lf 7315234829)) (node (lf 64327135158293) (lf 1062954524816015372) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135041812513980628) (lf 9002812825677532119052) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1677893651) (lf 927836092177694764) (lf 1677893651) (lf 1677893651)) (node (lf 4094058517) (lf 819749695013699628) (lf 4094058517) (lf 4094058517)) (node (lf 12839492374438441811996) (lf 1098983323848310826) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224522429) (lf 9002893894868871446548) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506572230797) (lf 8264898028930557345808) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094124077) (lf 8265096203806836424750) (lf 4094124077) (lf 4094124077)) (node (lf 16443580645) (lf 1062957277017636932) (lf 16443580645) (lf 16443580645)) (node (lf 3326229) (lf 9003074050948594499626) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 1062958370958999622) (lf 13355786375)) (node (lf 57727112241161) (lf 1008922871206674456) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465358) (lf 9298240000213807661152) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 8560117987306438590472) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301985295) (lf 107213926793240) (lf 5301985295) (lf 5301985295)) (node (lf 96218744414351) (lf 8855211866882985787432) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832803989) (lf 1004410478975811604) (lf 14832803989) (lf 14832803989)) (node (lf 16577798329) (lf 8707745985290935238668) (lf 16577798329) (lf 16577798329))) (node (node (lf 1677910023) (lf 954870335600754742) (lf 1677910023) (lf 1677910023)) (node (lf 11437512781245968695334) (lf 981879282807144492) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1826911) (lf 1004423675128807474) (lf 1826911) (lf 1826911)) (node (lf 14093889000144529899614) (lf 9003074038853966594068) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 270359) (lf 95667175669776) (lf 270359) (lf 270359)) (node (lf 139100905906333) (lf 123157516910646) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040911047) (lf 1099000917913403462) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 8707755013380910923826) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760605869320014209028) (lf 3342691) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 127555698237576) (lf 7822194192156302082076) (lf 127555698237576) (lf 127555698237576)) (node (lf 62128917192777) (lf 891817738707189768) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 7453376393276635529224) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 18143082815497) (lf 10940022812) (lf 18143082815497) (lf 18143082815497)) (node (lf 385041) (lf 11274879016) (lf 385041) (lf 385041)) (node (lf 9076798001593970114710) (lf 1098959680724262932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 8707628896098669903892) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428900450345582600) (lf 15033720928) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3825655849) (lf 9298086849239174463532) (lf 3825655849) (lf 3825655849)) (node (lf 1153045214564941984) (lf 1004418177973239864) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445859000902036996286) (lf 8560172046994641551398) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826967) (lf 123154966773776) (lf 1826967) (lf 1826967)) (node (lf 680003) (lf 138550948364346) (lf 680003) (lf 680003)) (node (lf 15638257833) (lf 1004423677276291154) (lf 15638257833) (lf 15638257833)) (node (lf 3391797) (lf 8560172056890246201400) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p35136 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x115222bc40508ad12be20384ae8a4715ac291451f8ad6147a28ec56b0a3914862b58520a12b101484a457f8ad215fa8d1c403234545fe203917ea2cb08948b241db844e076a86ec3ef21b946fe02490b2907b012c41e51bd8cc61a2a8ddc11900c2092a8dcc179236f21b43e2c8a10f890bae123824d0bc20baa3ebc7d703cd46d601e840ca367012c0a848079142201a8d8c061040946be33186849f0306340e84ef59dea3e028d6c4df02a946ae2f285dd0ded46a62e28418a34f18ec32085a4a34b1dfc1728204a34701a42f3842ca343089c3838701066d45d607680e9005510361fc840c9efb1664010824a9def15843c5857495e73bdc50c838115e53bde1c49174895b101c2564ef59dea3bdc2638f7c9deb12fc25d8ef4a33f0fc40728e28a33b08341dd8183035d414625f9050a0a7131c25f9052a337065c07082048fa7208c3e95199830e1bfc2468510a32f1c1c1d645798ac215e220bc045082d465632f865d0b4941ce2b0820f0a6a15d282bcf5b20ae12f483944ad8d4e12b28c9c18b018207427c4c78f0c8a1d2a7c0cef91f1212f47c051919a02382425e8dc4895b04e4256518f880a189c2d243af87da0eba8c6c05d01091fd640b87f4a31704bc2575189803200840425187a2fa46028c2c01d0109460e19b802b053206541d8518180ba09328bfc56b0ada12a28bec5e50bc21dfa8bdc28d075945e638383aea2171e3c8855177880e12b28bac37f147945ce44287ad90ce1eb28b8c043011545be1b9816d011545b620185db085145ae11185dd04910ec61f683b0a2d30fb438383b0a2cf06340eb51658c4e02a41515163843a031c08b42ed87e20bb28b0c5ad0be90a1604a8284a2bf0ba48aec66b0cce16928adc09505151fbe15b87eea2b310fc2d6840ca2af041c0848e24a2ab313462a852918a1454e1f686990d3a0eca8a8c0392295453e1f686990d3a0eb28a6c0990515452e2d9840e8fdf16cc30983f9012a00e414587ef081d20b6433882c8f7f20bc40b87bea13f179c84f5149829206ba8a3c5bd0bba447a236c56901ce11b28a2c0e5022d450e3c283f68ea7031c060875300c200aa8a0c3f90b66102a89fc09521d544f688f878d0efd44ee201856f0ada10b289cc22101a91bc636f86f10efd44de04c82888ffb228c3fe411b96de18b46294115823607b408a51358b4a1ac43245133827212c2898c7a9104d44be01a840aa25b0d9484f512b8056428c1958370a25302842295127831e062c22951258ada194c01581890409448e242847913ed448643587cd91561f3288fc7030e02169206ac0e502310346068801301a9092e111824aa23b028422a509f8446427a88dc7050a921d3a861c56f01e2430a88cc0a108ad445e384849d0a3d44560728114a227207c438c87310e14446023884f0055443e37f8187072d44361f6870f221719743bf51098ad60fb4388877e882b012c20a50e58d721d320edc6a702720cca0ecc1d903d2076a31bc58921ca18da883c255220b08ac881c07b22031f843d4c8a50f5143fe3318688a1fb1c1c3bf50fb839e034a87cc78f0e9143de15380d2a1eb22343f150f382f243c642988b30f8143be2c8858d08ad43b6134822aa1d700bc08180b4a1d30994154822aa1cf1624872c889114621da871c6110c65438606581b70382081286fc829111b227c44650d9838a043c06547efa1b21fba86ec6d502e20dc286dc22b0bda18ca41bc83721b3228c41250d7834a02e286ac02500261052869c5b7007a131c20750d18d0219fc3bf50cf8dae1b8c3bf50cd89ca0552865c6610d1143260f681eb05da1dcc1b94e298cc60bb20adc7050a3d05560ad801502a9023e15e82bb1c51023604780110119431636e86ef0efd18e620290c48c6b18e42c186348d1b213c0a846878d0e1d9434650c78c2218da862c62701521152427c12b025208123f5c84f0fd5430e336846ca1830fc4175507f8ade19b42384753836e07040608205025241fa3a8c7510ec21d4a83fc223019a00ac0db81c120fd42d6033802aa133089c84c4007800e000c85a50bf8ade11b2418c8a3106d1e6e3cd8830a17b000485dc5d30469213e4518880907b100441e483991461fba419c83310711e863d0884ea173001c00088838ba2107a3cec79d110520ce3ce8832a16f10042718412a16b184422347f38f4a1fca3f6c8a50fd920f62e3883ca16710042e08414907b13ac20b42e787e20b9a3d2c7a5107942c63f688a50fe142be27190ad8802105a855c8a30fd542a62008414a14f174c2fa50a5825e133c0ac47bd912e1ef2329c16b02de00aa327c6530b1a193a851c16d02d200aa850c6890b7a1a2a84fc0690499229e40688b3114d42760968332a1370204041802a9d730af415d82a91d71405633d867720294266096869d0665425e0f581f303ad42560c5818f08ad424e0f681f503ad423e11185970652093a846d08f21264232841d08306920ce47e64ebd9d7a0d1476c5093869e0ce47ea508f8692423a846d08f21194246096802b0b420cd2847c353067a3f224edc301062e276a846cfc1068a3fda845c6770cf640ea842d085210e4226606848513dd421e23f8475186542166288a010902303a841cfc7067a3fca840c06120ff0194102507d8092106283dc04702b1388e019803b006e388a83cc21b07ed) (ReplayFast.packedGroup 6 0x147294fc0f105d94a763618360a537430c8b291a4a53300740a852278d5a05247ad51cda39a06aa423d22710851f663ec8846a297059c361914aa52f1d8c3b2928a8fa71f4c0d852958fa2204a8f9c1830dfa47cc0d852938f8a1f52948c04701954a3e14790c0a51b08b414082e8a51308e417482e70ee64a22922d24508914a2e11c82ed251307ec1b951a581e24692943c5f5250b1e7441352838cc64304940c2c921fd49fe10f9236a4fb01248d4527b909e055a926c3ed249949e60219159005549de8b78574a4eb07d408c5273808a104a938c6450d1106b6104814302fe47340d6526f89d642b2936c18f0a86075a935c12d02ad49a63e8881ea3c31e448f052678eda47e2932c243064e00aa931c1890316426a930c28d22d1497e05e925d8186449291cc1832471496e0c4818b005549660c88204a4730f1491c525782c205f292ac18d22d1494e0c4814d03a946de2bc91b702fd49462728156a49f1b343bf524d8e160ebc925c6a10efd49262fa92478f3a1f8291ec18d247949163d287daa487017c04352418e1e0ec291fc28d23f207d48b4444390da20d422145778a6e1e0c2bb523d851a47e43b683b0a477060c91cc6fd073148de3cb857ea46b187414f4eb585763ad2919c21b0f1615e2918c727245f224c40d522d84720dcc0fd8e28a4570a0c1cc522990fa489e42b84f4a3b7035c0f291daa44b086403992238af246dc0be488b8f3a222a910c0490825487e17382ed0cce0a8a90ec06d0231486e3f4882e8c530a4431452198106031408a521787ee472c0be5215a1460dca909c0df08c148463888522a41f1a1c906c2cb0229482e32185a4a413031405f802aa3ef47dc27f5207883a4816361920382ce13d2900c047019947f638591fca3ff038c08c51fd83220cb41d951fb81ca47e614690c0a3ef076c1d951f58f9e1f140bc51f38e4e1f4e3e988aea3e308848f7c0e7023147b60c386ff073147ae15282d0a3d303948b151e780ba092a8bdd17b0aed47962ee824aa3c7171420851e1843e153c2bf51df8bce10aa456c1f50225205e40b88aca3bb050c0d751db87320a0486051d9903e21c42bc51d781ca43028ead1210361474e07291c4a3a3028406951cf8cae107423051cd8f9a1f0a8e5c7c7103d472620e8442a38f039414691c58cc643028d2c66d2181466e2ee9180a333170420851878f4220aa8c1c6fb0a2145ee393916f912621aa8afc7f50fb9456602c805b0409452e0f3875ea28f198423740858036021289fc0e905cd44de33182e8902b205443a5135827244be3538334a2571f140be510b815a0452883c22723051d4e0238752a1d30fc48d250e1808e4382872c3ef225543662e1913485d7088c17550c987de45ba848c3f122bd22de1119186916b00cc88348b3844e4242458c56b2335158e2b19198915700d48ac48a98e06442a20cc405083122961f8917a9147088c8a348a187f2452a44fc3f9225d226e30a9136912f0adc89f488383de4322439c3fb1105219e02090d890bf1e3487248238b5e43a22bbc5610aed111e1fe844688170fe4205440f87f2103a24ac3ff0929107e1fd841e89270ffc249449987fe126222fc56708bd1f6641187d89043208c410481590462052405c82310151f2641187c883cf21cc0f347d190e61f4240bc87310bd1f1e43987c68fd3205c3f447b7902e1eda3d7c8170f5d003e433800e9097219c42547b590ce1ed2428c86710a1225644b8894908b225c42248019142200242bc8a110ad20d64508834912722ac454485d91562172407c8ab101d1ffe45587fe90f722cc43d47a391661e8a429c8b310a521064598840901b22cc40648039166200a43fc89311352196449886490c7227c4314849913e21223fcc89f0ff11ece44f87b28fef22943fb4877914621da3ccc8a30f312136451884c8ebf22dc3af487d916a1d7a43dc8b10ebd162643d858890f321e42c4487790ee16223eec87f0b111f6e43e858883cf1f6c0f347d98fba079a3eac7d903cd1e8e3ea81e6801f1e8c007479f8f3e003a3ccc799001d470e02584e7215914462b1851089e7159427944f58aca13d2231c56708c511862b38460888b0ff4222444987fa112224bc3ff092d15d62b085748ae715842b951a9880246a277bc21b1ded465e1f69196882f100420b415b8ad6056a8c0c223230141f6200907ca31f08948c7517987da45e28c5c407231544b62f3912ca29b18548a65127880a449a894c405225144ce3539132a233101488c50d387f2434a88ec405223910562008414a22f15ac88b4e2987e238a28e0c049215142be2e090aea16f012c85b42e987e20ba2177c3f105dd11c62b78470853b089414e42a1844a0a8214fc225053d146e2b5851a8827100420944118802104222cc40508b1114e202845288a31014228509d844e4272235c56f08d511a62b7846888df15bc237436f87de0dba1b9c3ef06e50dd61f783748953101c25443b387da0eca1d6c3ed07590eae1f683aa849b088c126424984460922127c223049d0a8e11282a2865f089c1974333844e0cca258c407096112ae20384aa848f088c123442b880610aa27fc56d09fd0db61f7836c86e30fbc1b84337844e0cda198c22706610cd61138334854b0894152442d880610b2214c403085110962018424884f100c2134455880a)) (q (ReplayFast.packedGroup 6 0x31c49c6822b054e0ad49bf4dd987da0fbc1f88dd586620cbc2cb801d049d32361f683ef191936261f683ef1b1132461f683ef192236266e193511a9932469bc83ed07de10c4646cd5126a23772641c3ed07de386c9a88d60863f0c7c6dd8c8319223232657c09f054932469bc8dd5086600fc70b8263057a4e2a641c03f1c2e4ccc12882bd04561f9c416840b26f237542178df698ff025405a431f995e0c7c63d933304de0c8619c8d72863f0c7c648933304de0ce46c4431f863e00fc9bc832104a24ccc6418c7f0f3610c46cac8250815338611587e7105a102a190c03f06420af411587e10f3a19d42f84c83a6f20fbc1f8824704924ccc026801b0b2a31fc64184550862116c439431f807e0fe41908611057a0c7c3ed87dd0b1220b43f4888d21b6102a190d37907de0fc42e585d1049e017463f431f87da0fbc190831f179532be134937907da4a1c6d58dd9007e10fc205882f0fd208ac1a1833d054e0b0c6708d9526ae32ba9c5d38b04554e3621c938b8fce20b444f52878ba210e40288033250e36fc9c587df0fce1f843cd87ad0f3a21cc03d85f308fa36ca9c5c3ed04560d0c19e82a719ba36441f082c3039232aa943d2870872227a943c5d108724a1a9c4c3ed07e24e1631380a905494c063f08e018f3a373633a85f299cb4a1c44f43f5998e4de41fa85a70b82171c2e283f107de162c1248251049e01741f6858d0036163c00e833719ca00442098e011b9a35441a28ddc9c03386c6e8c3451ac137361f683f1054a373469f83451a4537362e883fb006637346b48e1f0996184c15a8e0704561a549804dcd868a138c1ab8cce99cb32541a28c7098cf004485443f587ea10548548411008a138463383571929302600a90ac8ebf277c1808a0087eb30242b28cc726f20fb43bd820103de07dc1f783f1082a470485484110022004c00a84cb09b64dec12781d30b2a165c2ee8457066e11c46728dcd1c022fbc5d08bcd18162a8c60286c302ce061c37f820d0cb64e04404875f07ea4c1a6e6c1ef03ee074c6e88dcd270a4e1e2868ab49c03107421c8c311c0214347054c09882201b4663937903fa08040f78777099613fc52891c1181201cc08889faa70b32bc67081a51ba14e0e08082bb22094406880822aa703159c06f81e6a6ff0a746914d55853e348a007c095024e003c1154ce599ca0d0c6aa400f801e1f9a9bec4db0afd4dee3b881f70996136c28f537987de0fc49bbc5e700d2093a9bac5950036093a9b9c61b22314dc6043936f803603329b6c7df0fce1f8c41887b5111a111c05a847d0c654dae04b87e70f6a02e29b4c4f726cf017c21540998132185422453658cea18c29b1c4db23514d861f683ef26bf04e43538336a6bb186c324535b8b824cea857c04b215d4d261f683f126914d661f683f124694d5e0e483e0a6ab16a49a9c6750c654d4634e83309a3f025405c4d098046055a682c7b30fc5331e6638d05067234241a286ed1a3d4d3e021933ea69b072c83d534b8d361d0435f5349813e0a72191c32310ed4d1e21885d122c14d1627b93438bb610aa9a0c4d9267f04bc0ab533d8b8e138420b4cc787da0fbc19892a50d3a331c1ab8d1ea677011485453398e860f8a99bc76907de1ddc99ac38d0ded4cce1f783f100ba091a998c3cb228521ee37e887aa65f0ef40b386c3063a0de41b091431006206290dd21b04554cb62cb842926514cae112822305d14ca625284fea64f1e4c992c6070d09492e352924aa6471bf439353219e320d5c808528f805645d4947531f8b8e470298ec797263708842bf53198d6a1af48ae5317a1820bb4148823d0b494c563b187730d0942d6102813321694c4e0cc87110a3d4a8e3c192a2a6230384071802aa61f060c37e8396a61b0f6c8b4530b8f164c2610c84810af14c1e361816706c54c1629b81b09023201c408530384c639ba980c7e90fb9498629b91f2a477060c1e2923aa3e70f148f9523ba4c248ea97fc26304ca397a888c09f044a444297ec09f01a52b0623f847315814bee23c8aaca3ab083c0c2852b23aa15d297cc2bb1d954bde15d8eee8237046c62852f58a5214dc54152f382e213fa8bdc6fb22f54bc610a817c831305840b18b46826f06240e84133826e04cc10252ef808a022a976ca590a6e283a975c1d722ce062c15152e982c2058c5ed52e78026006c0455223842a488a972c0110036034a971c6030d0d4b8610983cb0f0a0e141fb52df87da063410252dd8a8615fa96dc18d07614b663b0870b0e1e42842d2525780e6495a96bc66d01e211ba94ec16725394b560e1884ea5a74a9484652d1901e206a967c09f25954b36943840aa597187415052c98542028c04f8116a4ab0f7492a52c7831a45e28a4c1850a5e4522930d29503611f2e0c69260841703b412182ec81fb010406540f98306082c07e81ab01f204043ea87c502ed03f63e787cb0f8a1e8c07e8176a5674acc0c9832ea58b1db428f52c3858e193a94fc66d253d4b06039817ca567076c9598330a57f189415152bd8592469295dc6fb0e4d4ae61b0817d0f8f1f1c40452b782f20e5c40787c2a3eb47d40da52b5a52a06ba959c6a50a3d4ac60218086a55f05a41b652ada2b2021a955c84510dd4aa60c4814d03a54a9e18e910ea54b04b419752a38aea45bc392517b8f0645ea950c407080a) (q (ReplayFast.packedGroup 6 0x14a4624414b8f7e052a9f3c56d14a14f969178724a7c700bc08082bb220201fa9f0c427084a00442c590a8a7bf0b6c11a53dd825e12c29ecc56d0ad64f62632cc6519794f6e34d917ea7b304bc25553cd880e44ca632c26518c94e7e2f9939f00f53196632803f0b5a102c413879d279932c665891a319394f5e26f93d0a7ab15ac2b793d38c3611429e8c5690ad61d1c2a94c658ada15bc21f843118ca32c49e7c05f084d4f362d6856d0ade4d1c65891a3193a174c2fa843f084e017c63252fb8f061caa86fc71103320ec22d9c6110b66437a8efc22304f12b0603491de954b2b0497d8aa4a1fb1e3c87e5285a50a17ca6e6c26d1b9922b60f488aca7970d948478332a75b015c11a5395812e4e52715c34506ae38aa9b6c0970c224db2873c36505d920fe87393ac8feb185404a82b3089220fc3fa87b70fd20a2405a82fb04554f26382851aa78f143461d53c58c3a0b1c32853c38c3a19329e0c61b08a94efe3138456a72316a49c893bda48e08aa9ddc3df05ad4ee608180baa76f025c05a53b58de61dfa9d9c553031e15729d8c6c90a114ebe30893ad8ce618ca9d5c10101694ea604b8611088d456e30982b722b54e761b2824ca5e7174421c85f4a30f0d941994d8d8daa4bca6a3c02301a533c6650833919e1350e8c3840e9a47094c1154cf18dda329266cc3ed267132666388c991a9a0d0c66e4ccb8046033a64cccd918e2332c65083431931335601182a4999f1e8c40c4ccb9996335466784c3098e35746a38d6899ab332c1a18cd519e20d146a38cfc99ab130467e86ed06723352665cd651a86332c6b283431a45359616293489a8735946a18ccf06ae35a26b2cd43068a0d0c67e4d438b7600fc1f68d43199e103c41787e9273a0a9c15a83e30e8633e26a1cd4306860fb46c68d648d2b049c34a539d8b7600fc007822b0672095c66a86eb19e9350e15a83430b7600fc007840f105e1fa4115834d04ae350c3758d609a8f0fb40e7874507c91a5634a849699b331c49ce8d47068633629d3c5c30d7d4e76638939ca74b4d2469653a398e24e8619e8d4ca73f0c0c11a539d867a0d44667534b8b864d2a447c87f111d36363a182cb07c536262ed936899db42ac11a4c71863631c42dd85b91b1131c669f8ced18e236341ab8def1c3536361ab86f51b194dc60209370a737005401180cc9b1b0fb41f7834d1b19437e20790df0c6531c667a8c710dea3352638c3ed07de4d441bb8c7119f94d861f683e3018e0f926c6d3511b1937be1f683ef26a134fe1f683ef254933b61f683ef254a4e6c9b083ed07de34fc6768def09764d4467e4def807e0fb41f783f1065e0cc4011859d054a332c6f7840d105e1fa44114def887633a269fd39b007e003c2e9936107da0fbc1f88357065e0cc408e80230d1e167434e82a5198634fc70384bd10460fe43ef884d10ee125c30986150a16387c9b98deea7370c6c1f683ef254a36249ccc35719b94e5e161822aa72b14342245393a1ea18ca9c8c5d10ce64e42863c0b90a62431a9c1c5d127054e4621a85f2a71b01ec8b985f2a71732ac1598d2ca70710d49bfc67b0be520ce22e8007106642e2631cc63006a00bc6554c6398f600e463153798ba217ca70bc05d2561222e2d485d1086a19cc2f9888b0c6537663d88831088d331e2df8c8d89c242b2638c34f06ae33521fac3ed07e2457a007ccc707ea003c70b937f27164e3401f83ef07e21774127801d009a00448b5825104e64de42dd8349067237646a38c8d18e235a4219939103924e0c650539189ca05629c7c1c901a54e369c5937f07de0fc42ee824f003a00449288dc2a7174dfc70b834d0dd233f29bfc34f1c2d4dd604a80971a5a4e246d75337806a1034898807aa2bf0b5c166861d0549385e1f783f122d609c46b983ef07e245ac138827318ea00fc12893791aee10cc2dd8ce1054e0aa470b8d24a29b18548af914c9c1f387c2608e0ea60316543284d958f363652943c0350f5e20bc20550db8c2618ca70bc3ed07de0fc414f93750539003e1fa800f1ba316bc2dd8dba801f0fd40078cc69adb0bfc5654d518b2a1922672c79d0be1325633885f2848f186c88e400f801e091a18fc3ef0719003e9bc83ed1bb20c7c6d58d4d19220fec19e83430672370c6c88dd119ba35cc2e1874319ca436c1f283e318f613640e482a7058e00cc0288db51956003c696431f87da00fc18f8d51067a0ce46e88c951c2e35b41f182a7058e0b2c11587e70f6a0fb41f182a707ca06743768d251a3e329286dc3ef07e21afc2cb824f002200740ab4e178e8635b63768d6c99cb09bc9994c959ba24de46ee8e1b1b1a1744218933704de339464a4dd184a20fbc132838d1b0935466ec93791ad232346b08d5104a209a49998c709aa3354401f8c83045535461f682a726b2348c15893391a8d0c7e01f8dd926f21aac1a28d511ac24cdc1288c830456208c15393591a45091e18f8dd9192237446ec937907de0fc41a2803f1aa2359421890db048e09449438d55857a08aa648c3451a99320e3f0879d268d0c7e18f8c8319224de41f683ef07e232346c48dd91aca00fc70b859521b6091c128928704560a9c15a8d54a50f09442e89300a1b7385c2ca803f07da0fc400d805d054a31c46918269271a0ad41154e17807e0fb41f783f10492093c128801b00ba) (ReplayFast.packedGroup 6 0x25c259806f0b52184465e8cef09ae337c01c840f104a20bc41488310f6e223422482c3158932f6308806f272a20c444482c30c224d52647c69d17cb04b419a4ac5812e431a55ecd99067a344c6bd8d5714230d9484c40dd8e864f12037c0dd197a0aec0d8806f191e2f945628dbd0b76037465e8039036212cc55e8a11081d2af60d884dd00dd284606e8d871c1a33dc5628dbd197a00e441787b7142202e469d80971579361e0d884e500dd323e2728cf697cb037465e81b100de069426e8e0c9423037465e8ac51b7a00e40d282b31a3d03760d8806f0ad615bc26684dd1c06383450890cd01b928462b68de9158a36f42b784271bae10bc6fc40dd80de06c42728cf701ba37a43768d8702ea323c50881ff0eea15ac2b7805f00ba375c1b9841d06fa2f926f4c1b100de137470684cd1c06368c6f48d638a1a358a6d1c56b0ade44a26b1c56b1815315e2b5856f186128462b5856f142201bc0d884dd1c1a1334701856d0ad614346214ac5836213840374abd94c637a2432c0570baa107a0a5cccf07ed01be0a58dbd00de2aa470681b10996380c6fc856b0ade44a46f4850d10c92aa602484db23524ff2432c56b0ade30c42b48c4b08e6302a037c14b1b7a01bc9fd8dd7197a15a42b681f103f215ac2b7850909b6132c2718e0d1c0633dc0e981a510ca37a42868abd158a107455448658ad615bc228858d267501be0a58dbd00de37a434184db1c1a32f40f881f909c633dc0e981a50ada15bc5578ab327e22a8c20e8dd680df32f4647802f029636f429d8e1d01ba07c40fc856b07fa025c4328e0d0362132c2718e0319ee074c348850d02420694554849700de1e7e3d0879e90cb052c6de85690ada15ce26d850889a315b42b584d1095645fc00e8597227514ee25981b18ad215b4284414b9c3a052c25981b0829700fc70e83571c3a052c348853b0b6e103c415887f0d5e15cc67b87151c1a15a42b584df0aa515ce286871f0ae637a20a5ce1d0ada15ac0a5453b9c3a15b42b5853b0297380c20391331ac650040a5453b9c3a16dc207882b10fe209442686910926125c090853b18ae21943574c578ece1dd41bb86f690cb383467b80dd0ad215ac43284df18ad21960b182150f0646e42ba453b81ba38742db840f10561a44412884d0926125c0908cf7024a0474006816310ca20bc3db855f280601b4021834f02a205ec0ce87c10a7a14ec38d8721042a488c6d187a3039232f407d80b2a807323c2db840f104a213434884970242047406e849302c620ac432834f280633dc06e85690ada15ac2b794050a7630940ce843302a2375c0088426a80b08540bc87c5103a4b82a01c87f0b6e1abaa00c4cf27b14ffe02f913a8363131c25d81b119ed4ff63b787670ad215ac2a98555039e1d2a604c4cb0ad615b4255917f0b1e30229fdc56d0ade4f3a980c58b26014fe62e291c09c33137470c53f78e8215a42b584e90aa5470e2e291c2a7eb02b42b481f103f215ac2aa93d103a14fa62e293e789b610428adc4cb082d434e2b6856b0ade114c22880230b3a12c270cc5690ad6154a531c56b0ade02a4313845894bb1d142ab489d8d3a0cd22b9d3d51c3106c69ec8e0282970d1c67b40dd81ba1c5444e85690ad6154c2ac819d0966137c26d84c909ba33dc6de8e031c3a00f48698121029503765318a5d113a1dbc3b38a5901ba13743a540dd8ad2295444e8a6314b21544507820f0ad6294c0c284b314ba037470c8525076a1d1470e84df09b615cc67b8dbd10d221ac01e88a1101a1f341a388250362358c88788391486456c1cd8d3a94c74f9c2b6856b14a6293c2468e0322fe12b49ec869b1ac633dc1a38e1c8d0715ac2b7845308a2004c2c690ac81bb1de43b385690d06037452a8a5f88f2295a06ec56f1499036e06d80dd0f31297652f889d0ad64fa453187411c3a42dc26f8dbd27b2297425d8e02a7d3297c44e84df27ce4f64527848d1c05297e52c8cf7113a1d043a38e1d06aa368a44ec89d14bd49469178722a19b1434508d1291bd12276706889d19ee4fd41a18d6327e6380c25c90cd14220f7434e833107be4fa49fb838b24a14fde35c93f5913a4fd467b4a11913a33dc50893f586ae3872508c89d19ee38341a18d6327e6380c25c86b90ad215ac50853f38ada15ac9e653f18ada15ac2b78425084e165400d8458913b227470685690ad6283c52a912f8a56294a518c03f2436103a44ec89d1ac643340e48cbd07be38342b4856b068a38743a1912f1c320b0c5198527146144be0e48cbd07be1d0c70c82c309ca28b244ed0cd039232f41ee87151c1a04b419a912f0d1e1a747018e1d096e16e401b86af113a20b42078dbd27df012c9f6c4e302ad494650e8229145943363b7876703e207e46d1874d27da43340eb8047067a358c0969250a19b4fb43b78767219a1d329f6cda31c1a07c40fc8cf703aa069c50753e9a7d238741a78d8694bf38342b48a5f14aa4fae2948a5894bf15ac5294a1194ba297c2958a10a7d3361c70685690ad64fa49f58349069a0ce46d18cf71ac6072434e812d197a0cd41ec839b1a760acc5198a310a5228da9f5d3eb1b0d4fa66c393e927d70d348668cf6a7d3361c9f483491b454fa66c38e0d0ad215ac3a183df1c321ae49f481c9197a0b0c5198a310a4e28b29f4c34d19ed1efe2b6856b1886)))) (q (q (ReplayFast.packedGroup 6 0x12cc3f3882d0fd200dc2d78e051bb6103c1ff85d11b821f7427586911c411e9603784df01fe1f8c44687e70f6a0aec01b85af0ad215ac2b784530aaa154c2288091033a1c5430580b1020e4d946fd47a1825a054207fc0370b5e0aec132822a8017002c07f84df03611e7e22e88648e4307342aa471b887e227a38bc5d3009e097c11a46598b5e43b22d9c5af045513a66ed91a31a3913460e685690ad613a452e4491886a20ca247c61d054506a621f84310876372c9fd8c86824b13549ec40ff99ce03fc0378ceb08ba10d42b78c0481ff339c005806f19c603fc0928cdf035233ec2e284498ada15bc6338426835315bc2b691a319924fec635804f04be00bc2688cef012e0ff422f85a90c2206a43ef939683531e642488876824b002c67380ff19c60ff4037845f0b5a00e409381a9081620b49fa8cfb0c221f6c347917f19de123c09241a980de338c09385ad0ade15b48d18cc9096609749fd8c6b009e4cdc0818cea824b339c092806e824f15b42b7843f084e017c6354125807219d416185b281ff338c0f881f9015a03fc0e8812719be01bc09293fb18d5049601c85ad0ade15b467191a31992117c12f8124824f025c1fe806f08be15a42b584d119de136c2a993d10e8a33ec68085a90c221a4492240ff80de15bc2b68ce32346332404b845f0ad215ac9fd8c6b005e06a466f843f024e16b42058d01104a1374418855708921d0407f41a98ad215ac26d8554824f16ac12f802f024b10fc966400b80de06a40058cf319ce04946808cf319be02b40f881f903a6049c32c8d0119e6337c260856b091613b461d46598ada15ac6778407226617361a28cd2824f13042d58039081e20ac43f882f0f6e025c2b6856b0a1a33bc2039133024e334a22fc56d0ade174c2e88cc92346338a093c6930d5e1c54390853119b602e415383ea824b15b42b5856f181233bc286812319c6310c618841d1815048e2b6856f27c103fe3088cfa8017002c059c4e30361002e56281a900de500409383f90b5a00e400580b31bc637c425a8691081e209443b80f78ada15bc2e985d11a26468c6e340b3807201bc2d683f9280215b42b780f71c1202cc260843f1156209c3ce826901fe373c8d190a71a2d03fe2e885f481ef00e425a9395106e103a059c06f0b5a50047048c8909824fec2078dcf104e1e743d08d1704ba4d1a005cac50352049c01c806f0b5a0fe4a00858500163824260840f104a20bc3db80b319124fec6e780f700ae1e8468b40f7a802378c04b8799023a1c6a059c4c1007216b43cf840e8017161c56281a9024e00e403785ad0abe12d42078825105e21343db85cd1be21c5c642843f0f4a125c006800b0246049462b8659107602cc07f80f704d24cda07fc7d908bd02ce01c81a301fe02ca41dc0ad040607c4081811313dd1e9621f87a5007216b425a840f105621fc2c3883a8e2f06a42e68df1158a049c01c806f0b5a12d4207882b10fe161c38b93fb1b8e10c43d2883b8a521aba3d2c56918191e863b387751b7a1bda38bc0390b5a12d4207882f0f6e20944268497001a047438b45cd958a06a4093803900de16b425a840f104a213485585870b0a02b43b381f103f21dd430a850d0d2a125c005811d0b9a35046b5879f192e010c37b8dbd02a234840eb8257046e0e6c1ad832e8f3f209c3ce879e8b9b161c0d48ac5024e12d401c806f0b5a103c412884d0a1a125c08e80970d2a185430888270f3a20ac43f882f0f6e182c2c2871b0d5e1c843cf8c7318f231bc64985cd07360b1c00982a28f3f16b421f82690be91c6e04b8717808617322e7c7c110a613d22e6c151033a0aec05c4127824e36c2249c56d0ade174c2e881659a1e468c6d641279b8a50046db84b70d2201bc2d5855f024e0d146a7812d02ca161430586110c2a3704697849311321e7413285f489271de410186af0e420d3c6c98d7507360b1c19790e7053d059625b850d0d2216ac1fe939510761e9443f87a10fb61abc24984970b9a173c2e887170e36059491441279b8a50046db84b70d2201bc2d580970ece1dd437b879f1b5a10e42e88c7d1b7a343c02b8adb1a9e00dc0934adb9b7a343c0218097015a07c40fc812d02a206740eb8adb065e00dc6eb4adb87fa2b6a6ebc35b0716023407a80b304ae1ec4855823695b70e3c1cd8d2f056645323cfd4011b6e143404b80ad0ada07c40fc856b0ade468c21284271a1e165c008804d003a017c63e802f04be049c6a78335213a05441c581d707b20e6c56d82b31a5d049e1fe8695024e1e7a6dec04304de361e02e808a9a7715b42b78d212346377a65ec56d0ad64f725c8d4011bfd2b160d481b100de38545c884e31b7216ac259840f104e1e746dc8ac51bea15a42b7843b0bde301423c8c0c972300e42718db8971f012c8d44ac58ada15bc2e985d10feb34648d18dd2835306a40d844d78ad215ac2978535189506a6056806f03e207e425984e519e6339c0e98097158a33ec15d87f509ae337c2d68039081e209441787b70fd202e40d48cdb197a0b1c541c82319991fd667980ad03e207e40e9856b19de143454185af0fea336c0d48ab48feb00dc16387f519992a0e2b4856b15062e3c0d492f519b61d0c5c84cf7855a333234ac50d0d2932f63a1884d106212cc1f484cd19de14349ca86950c2a334c1cd8ccc958b) (ReplayFast.packedGroup 6 0xce422f8c65039204b40ac44938b8e41f222fc56d0ade31b2175d3fb1b964fec1758d970bd63444249845f06a2049a22fc33d0692319450883fe85d74fec33d87670bd61de43458d110926117c2ca856b04ca0bac0058127056213642688c9f1812374c6e3850d16460904137909907fe0ce463242eba7f6344402e845f0b2e1df41018343069a31941ff836504de0cc41cd82ea8fb707249484493a7f634ec1ab8d1108be165c2f58127068a0d3c63283ff06ca427222fc49318ca1f6c1ff93ff1a2217ac22f834f0692002c0938d3b1b2e2a0c158449389260ce41ff4493a7fe0d0c24945cb964a11cc58e44939a2217ac6de81268167174c2e880b318ca0ce41a28c8d07fd02ce2f585cb0ba61744059887727fe124c09387db07fe0d3c64984e51a751f6e9ff8c848927174c2e880b310ee172c688845f86860d346328c8107fd02ce2e885d30b02172c2f580b3092600d421f88b31a7632b400581270562011c134834506a61f6c632882f025a1fa40a8822b03920a9c22f8d96995b17442e988b306ae34ea632c56d0ade3192459c6ed0ba2174c0ff856d0eea15bc2f583ff069e34ec459812709ca0ce464991a306e6325684c8d06916717442e9834d07fd02ce2e885d30b9622cc05983ff069e34ec270834d192717442e985eb0016049c15883390692354c43c8d96816717ac05985d10ba60d5c646c6ed1a7502ce0598126990b3444640c26f00ba4e72636cd9723463432632cd532346341a604c56d0ade345c8d18dce916715b42b7842490ef15b42b78c81234631b2428c4e50a111f6e2c0840a88bf011c2b6856f234644ec686801b271d0ffe2b6856f1af2468c68542b18ada15bc658404d801601bc2b6856f009a174c2e88cb100de01342e980f70ba234ec093812d008e0ac455e876f03f20ec4952836519190ac603785d30ba234ec30e845f0592027c151839b1919013603785af024e04b49f980f700161de4101856b009a3314704804726e637c44598d2104ae05440ab81c9039612cc70a850d05620b2417692ce856336a49f98e0907fe1dbc0fc8d410762185415883350d1e21dc3ed87df10a208ac00284969167011c096876f03f20d9422f92a5157a0ec2026c127025a002c3bc8203009a0d9484e92a50b2e22cc1cd90c1049e00440a881570392138c2c448b3824e0d94952812d00161dbc0f881f90762117c6048c65195a075c8d947a584de460222fc2c9190a4b3a026c06f0b5e049c09680f70ede1d9c0fc845f1926011c0a881cb03921d343d282c9018209941d888b3254a0cd4026835b0b3a163c32486710be622048558237191b0d4c68647a5824e04b464980f70f4a3232649c127001631949f78cac991b04b43b7876703f2011c0a881cb03920ec43a68335190f16742c786508f4b049c096800b03e207e430e92cf053e0a84604839b00261e92642c09f008e04b41138365213a1684015823b07192af60e481509553027c150445f8ef2080c17640f7824e03dc22f93f70dda360c19c83491abe367c541c12d0392139483d445f824e002c6048cb881ef01bc2d78127001615ac22f858926e62a0c6b180f71b6200fc25a840d104a20bc41390ab0fd21e746428c87157a366412b833d0456355c15382b1213234cc1ad861d013e2aa41504c878ad64dcc2e1874310464f146994c8581ee16bc13385f495530b641194a8389b213943768d7f06720d246ad8d9d10f304b40e4907a8d271a4c19c83491a951a4e6b8833d1a8917be25a93c689b313649ec458998ca32b222fc83d024f002c0378c9b0b1233ec09385ef08bd18be1b283308bdf16bc09385ef19be00fc20588270f3a20bc3f485c315522a0a2f7c4e124f9049e09393f919bd117e68086930ad6002c64d858919f64dcc67383fd00de16bc22f8ceb0bde337c2e2862f10f21e7463cc5af04ca4dfa554c5af08be18741648265192a1932317c56b0016326c2c48cfb26e6339c3bc87670c16185466682c90d1619322f7c6930ad64dcc67383fd0b5e117c01f840b104a21dc3058615199a0b2404f82a3068a0d4c6428cd28b13002c64d856b0ade321c63c8d010d26324c03785af08be002c64d83fd0b1222342f7812719be2aa46798ceb0e3e19cc31745ef98f201bc2d785ef19d5322601f840a8bdf324c22f8d010d260ff443c879d0ce617ba63cc00b193601bc63c81271912171c66f4c7980de16bc64685c718f2337a64fc56b0ade028422c4c938c22184c6738a63199932260938c88991b002c64d806f18fa322666f80491919321e8948ce6990b0e6c66d4c7d8b5e31e601f840b105e1fa41328d548d2715b42b586910d2633bc9e68cd298e715a42b58c6f89be1552633c1cd02a9315e64f8a631965302663291c319592b6e27281b0958b0ccc1d94a5d870a22d60bc8899a3960fda432cded0a1a381241dc4cd27b520de26993da90671c7c357463780720fe430982b70b1221dc31b87b3104a347c29c91508fbb008c0ac47d9809e22d2093c1270862338a3d2c1d702a113ae16182b31a79002e00593d500de03fc3f1888d057616bc0058a6309d6333467d861326a513ae03787a509d64f6407f87e3111a1f9c41682bb006e16bc2b5856f0d06114430593531c2238146e084b5081d13ae07f87e3111a0aec2d7856b0ade434c22984510036182c2ca913b26a6)) (q (ReplayFast.packedGroup 6 0x4a745c0534b96922e0c94e850317114cde10e822115094cce8dc8578a65b1b0c994c41d09e94c5e18b89a4a61f0c5c4e2821323b20fdc0b089d3103a141c3e289cf028e05e2982c579028e46e297fc30106262b2a97bc21b23b143ce36190f309e94bd641c889aa5bb0f7406952d9862e273a967c1fb02214b3608c80e70cdd411621c843f2089444e77b91131b8147663c591d91b814a3e8b9807aa4db0c0459650e980a2473a0e2c76d0eca499411c82e1038a1d240e780cb07c2008c04e8ac4838b0b843b687790eca1dcc1f183eb031a071493690e8a50b3ba40808e8aa3eb050410491f4a4db451c1d9526586020c5c4e15257862e275a922c23906e548f60a38a7e81771ed49db40b7862e272a001c0bb000602da8e7c035239d48a618683051629489e02f916ca44b0c5c18989b4a39f4a1c03d51c396e246de1898ad2912b0394173467d90de225433e51b585c219ba8d9c0e522ff087408c517b813e033a853c58f0b1a162c3b690a706ca0ccc00e8191049e0b841d851518036021a8a6cb7307862d428a3c131066544ce10e81d0a2032c541828b70a1fb017c21450ed8ba610ec2f98881110a42ac41690bd0815439e35b874aa1cb4a1420550d781ca433610e8110904b013c412882f104e42ac3d7879d273d431e18185f2a14f1db41d683af05c20294150507985c20a7a3a9c2230ea531960198c64a0db4cac9475067a2ba4c5a821c215236d3d663b692d89e9b089c9324cf18b424392419cc7119e113a601b84e88b6316c44194f0784c64f8a741c02f277137362d48dcc9cf314a48bd4e75857a4bda738c20f2609388610892569c3b14e491344818902489245bd333116d341e2eb8d069c1b00dc9cb46378b5a18da701c3ed21f9380601c840e9bf316a49d74de987b248f269dc475239d32262dd8c88856f0adc69d44d389a64d2a656c16d1959196601986589bb71b349944dd7878a4c3a3e5c3db0f95372e10f92dc9b8f087c9364577841e15da455c3f9115537063c590789b7b0b249674d1b81ce451a22fc45f1a3536c615c82a91f4936b60f481f5022d369e2e885d31f05364e15c82a91f45359e17982f91209358e1f183eb031a0eca6aac0170032465238dc5ad0e35354e02491d09a83098497f4d3d961611ec5894d3b812a184c1444d2fa43e0a72690c84f02b1347e2938ef69a3b010c0ab4d178bae17643bf449b8a8e126a68ac09f0136430224dc49b1a27063c28f4d1183fa07fc0f581f322b201140434d0f8ee61db435491949a1b019c2134d0b803a05ac9964d078c2e16f42d24d0384ea0232669c5df085133360318204999333244ff847718653326240847313ed32c6658848108fe2802658c9ff09063142656c23f06e5323610e80e30409321626084c71eb132066568c81191a10e46424c81995a320473a84351cf132b66588c8d195a3212658cc811ce132b6646844120813216642904c991b10f46464c9f993e10c42179070993f419c21d9060993b32741a183571fcd32767a883451e11325664a834506863d1a64acf0706ae3f82649cc931fde0d5c7864c93868a0d0c7ae4c8d887e10cc82e4c85888210dc8214c8199023a242188e80990310ec2178e8298db10fc2198f8498cb095488080789887094c0074c13a4960cd2604c56f01ce0812591c21302f12af611184030bce447a4d1c20d042e084c4d14a83863a0d62508c68b04f6197c12748b39e9a0d5c83648798cca169243bc0a70a32115a428c09f054520fe3b2876d0e9120ae11081168f6f083c0d74691861a0c5c4e9468388ba30d231bc431236916ae2b6856b0a7714ac62142b18ada2aca133c69d230d03de2b4856d0bd6099c15880f7069a1bb46ba44e985864e4207bc5eb0a7603dc274453b8ad215b4133c851024d03de13380f689b30e6c1b840f781ee059421885ad007e1bb4653853b081a20bc3f480fe81ef059421885eb09b216ac09380f70dda13946c583390692359c43c8da68b570994274c03d02ca10c42d6853b081a209c3ce80b30be913661328165086216b405985eb0a762b6c093803d081a3804413445f8bd6117c0058127193a011c26c8d21068a0d4c6838d0d025a2af226cc1ff0eea1bb468583730672325222fc45f1a420d343768d0a88bf14ec0b284d91a1e10c401f85ad081a20ac43f845f1a2e1a4427487150d5d13a6059845f1a2e136468785ad09d21a442b4856b0ade154c68c85ef1a26298c9ea91291a06347431b8c9c89d313a468c84dd06ae3482274c53b02ca13646878431007e16b4206882f0f6e117c68b856b0ade358c6898a6308a64f548948d030122347464e82b721ad136622f8d1709b2138469086910b56136c68c816507f602cc2b5856f1a2a13a46898a631b46340c64e845127aa182c68e82b7107d13a62b5856f08ba143461844d98a7605942b78d15086a1a0c689845d1825117e2b6856b080e44cc68384d9099a117a26cc56d0ad6101c8998d0727b6117e1a38d2085d70a3498642b189c206c20b2c1b1056234ec17588770bd6117c21f816488bf0ac469d82eb10ee02cc2f584d908be0d141ab834f18ca01341ff416582ca138c1ab812689b300cc2d78dcd057a221c3f4865888bf15b42b784e8856317ac26c800b024e0ac427286ed08be0ffa26cc34d0dda0ffa0b2c56d0ade059222fc0470692) (q (ReplayFast.packedGroup 6 0xdc45c5c13504092d660738b8a838b071407e8e2b1a223a2c1808789165a19b45ac8f8316c211e482c4f8381063e0a82cca2706ee01b41c590b1167d3a2e0e28e2b1a2203f40418e8b1f074fd47874f7ba72e19b45b34e8b86ee01b41c58eeb0cda3dec7458a3325ee1db43b283b50796439c51b4e8b8f123a2c895876d0eca0ed41e590e717293a2e3c48e8a9dd71e241808eea9ef711d423f8b7a9dd701b49cf8b3708fe3a2e97b83512085369e3c3847f244534467158605202a38ac30282791a2208e41c28379144534461c2939e971702740508c09280211aa4eac78b242d07165b880fd1c56045496689d5038a45324eac9d508ea11fc5bd866d16fb0c0459b49d596c211e45ac866d24d90716302837706020712421c0e727c232020e2c0f50b1a162c3b692cd038a19bc5548b3701ce04640f4821d14ea086c8ec83b507760ec459541c584f609442c685a70cda08ec1708cd3038a210a3dcc7b90455210e8378e8b20be1eee0198659087201448814413910242ac18a40fd81fa19b49fe866d021741644ea82ff167103f671580fd20b216342c5866f02160af475c82bb05c2162c20985c11dbe3ba43dd808f21fa3b9421788668f7710f4280c10913e9104e755858d0b1619bc16c82510b4e39d413d90fd1dca0ade85d90ab11024e0c774423382e20dca085ce2b0c0a38ac07e884320b227545b18b7d08ee03642c6858b0cde0b6412885a70a0243f415b827906ee042c70687df107242ac82e89d516c611dc6d386550ee628d41198431083a42ec7bd8b8b008a344427f84cb082508ce23b80d91f0608cc230410b84f20ddc0368ee31dce10c410b8edb0216171c3dd8a351dd60d5c3e2817e856f162c87e8b630b1a19bc16c82510b4e0b8413792851c1a1f7c3f0883921561e7415b905d20d23eca942c7650ee63b8c7738431283a3b6a280c2d91c5609442d3827f04f60b842808e0d02021f7c7248839056d210e82c89d516c62df423b8251250908ce11988430f8a3882942c5a70b1641bc774928501fe43f43f0905f0f3a41a62e885f0a0cb137c633505d8b1a162c33790fd05b2417415b8fb905c20c547c35059861a02da676cced0fbd3a5600e80869c7f0c5c4e64ce1888210f49ec4be99c9a0b8471f486f9d2a416421990648f7b00fc67047b9a5ea1f7a0e2c6751d123ee4019822b0fbe20e444d911d20d103f607e8be9061a03f671581c50f72275417f8b3901fa09bc3368b7d16c6275406c8477042e01b4056810b0f7a21bc3bc930f26162e4a3dcc1c51c5649943dc80fc862b17549d640fd8082163c3b68773062a021c8a8801d00b208ec65680fd243e063419983aea61f0104043915100b2016c07e921f043e4b7a3dcc26f24ca01042c7876d062a021c8a8801d00b203f490f818d075e0e2c19941c59c5607144ea82ff167245344ea8b63015a14063368b7d146a0ddc23b80d9042e1954039810b0f761ee43de87c5108221bc230841d171605fc9858b930a02051c5c241c59c5607148a6c60504fd07160e28e2aa14f0c5c4e241c586ee499433693b90b1e1db43b28605071609ec98b823b19a632042e38049038a1d2c8539257229a1e04845930e873b04d41ce53f7841a0f448a14adfa8124bfc56f53dd806e341463f4003806e000c682cd0504554f667de85c11f613c3e37a93dc8fa706143e992ba9c57470c11491c3061a2c52187c14102ed07767158e39068639420d9c1b303ba06d20efc03b045505fe0bf81df02f506be0f181ae85fb0bf41ab83431f7e4f647f842fd9ebe3bfc1a2885107363c3a17dcad1061e26e2178c2f105fa2b7c4ea82fb167148969fb922515be0c444ea541f885203b41735079a80e01a43368cd289b316342c5877300ba0b8483c84d9049d50762e386f6a837064484d541982c2485a80ad015201e19d480653fd861a4ff2a0bd4171cbe097471d541784da096c7b852178426485aa0ac2f3176942ee02b90baa5bb1bb42e492ad89b6104a8eac3b51496084c0be87c5103a450c96e8c2c90cf0c348ea4315a2a2010418a91510ef61de402088672559504e02d84fe85ef28640a08a6a85e30bc418782f7061226da9fbc30d27ed503e186940ea8130c34a045411861a0c14583540f85e62e9aa06c1990765502e02493c6a8130c141798aeea80f01a412545cb8b962c1a898d13100fd5016067936581d24d92a01c5d30e2e1fac2f95395861a2fa61858a00860f058c0b08be885eb07d49ca82e685e30bd44e082f113cd0bd617a830715dd500603384fd08550e761ce8334a7ff2c1c18389f4a3ab0c2c4fa4e1d958e316470e8c5e978b0bcc5e34a9195222f143c591d4a7fb0c2c17989e6a7ef0c2c18289c0990b3cf46428f5ca7eb141c20953f1842611cc8ec53e380ba016c1ba53e1822a0464235821d1aa54f661cd8850862b06f406542fda7b20bf418a89c2a16305849114235a16208d29eec6ed0b914f664da830315954f5626d9220a697084c1fb91d9103a4d4c3e2880702f20d1c0a3934aa7a301a421453c7813a06f406953b9862e27228a8c01322a14ebe568831513914e7e1808a20a72f0c04597537f95aa4dfc56852cd844216342c5913925994e561d080a5243d4dfe20e8ad8a257084c1fb91d9103a4d4c8955365813e0b9a9a9c16302c22d1c2828b48a6974d2c2838505168a) (ReplayFast.packedGroup 6 0xbfc59b506f87360a7a82fc47b16cd35b637e92a2938735b482f830505f2270a82fcd6d136a0bcc4db4d6d86220c2c6b64fad9f7210fc7d6505982e20dd27efc5bd1a213efe29184c90ab934f62b88d3c9f6349dc97d4f4584ca41c2775c16709e53ab615d8ea497d7050491e4bc580da09ea0d9c52503652ce611c8278940b44842ba4847993a19ec649430985760aa475642fba75e0c2417d44f582c2369a183c305146901fe03f84f5220103f6423846080ff01fc27a8a5680ff3d1427a80fd00da01fc2de85c30eca1dcc18582130dee0e2c1bb826f16721414183817d0f82214c5e2866d17d627d450289eb265a28225f5c0831dde193a5e2cf4501fa01fc2c6858b0cde4ff40418eea967316f42e187730eca1bdc1bb838b00da2f143368b3918523ec45ea4b3986ee2ce40b08fbe97cf1d5c9944b3997d62f9c2398b389f7f0ddc109817d0f8a20741e383771f6737046284bc585e62f145cc8fb1878e05844ea4f4589ea2dc253bd0f102f9216629b83d1222521162a8874c89eb0c348db80fd00da01fc2de85c30eca1dcc53b84f5108a19b418683171c7e1bdc1c5850506ee429c4e893b903c24c5a422d3fd24c913d653b80fd00fe16342c580831dd619bc32787650442020c04085c30b22163c3b6857f228a4784777874701a609bc11c8023220e42320f0c161083a1b0c27a885910b621143e48d3b03c205f2777c221228a47849b280d28b9f107436185cf02f53bae110877b01ce045c5ac80d323c2193a53bc30d14ed3b961548fb308623eb253bc0fd00da01fc2de85c314ee499433687650ee642143c486910dee0e2c1bb90a721624c5a53bc30114ee2fa67bd8b3716c219b423a8b7a94ef01fc2e185bd01fa01b43c480810ef61db43b287730dee0e2c1bb8be901ca3b94519912b079622641da8b95266e2a143a681170aa229dc2844ee58b1619b487e83770f1217142de85c30436476482c83531d57327c8274be99dd649b207ec0fd17d24402688c2651a213a260f983749a23098c7444be981fa0c348db4b3997d6169e1e392f681fb169c07e807f0b7a09ec11d866d0b8a334c5f4807f01fa16f413f827b04722ce411d866d19a6169c1bb85c51a212b7e0a08ade9a234b3464091b314962f546148aad02c20f1c0a08dc119c3472c5914be99902219a59ec7870af12ce618685a695bf08248e681789523150429045a78b4e2d5a53bc5930b22497a530c3b71679296e1e48a7690870f2497b45a780fe03f42de85c504f608ec3368cd3190103f617e80fd02174ff408542fd95be502497f82f9167103f607e940f056f49b45b141c594420c0451a40fd80fe16f413d827f0b1a162c337884300d20e2c127407f81fa071415d82bd1c5609442c5807f152219b487e8ee50b4e2fa477782d91d720b8415b8eaa81fb2fa42c5807f0b2603f47158a910cda43f4072808301020bf40e282a9057a16442c6877b0ef2043c67082e1013e21448888279213606441bb82050262194c52d830d1f61296e15e830d14b6298420e8fdf06863d12670cfbd1f6e3eec33d843514952fa603f80fd1c562a440e282bb05520af413a8d1095230bf40e2830d05e628ea03fce2b038a0bf487380fd00fe1366302827a882711cc97b407f857a0aa4209866d01ea09442d3822d04e208ec1708be919a63ef467080331f6e01fc3d78887061a4de2209c27f04ee16fc1708fbe87d300fc20742fd81fa0fa4072866d05b213641bb905f038a0aec15482bd1c5609442d3858b152209d413790fd112a0bf47d88eab1dde3b9420993789f63020c03685930b2216343bd876d0ef2043c04f885121360644102815d026247541d742fd8b160fa43368e2b01fa071415e82a90576417c26c8a9121fa09d417e8eef1dca10d477442fd84de225404080e50b2616442c6877b0eda1de4087809f10a2444484d8191040a04c41d786ed05f92a4633680f504a2169c302827b045a08ec1708be919a63ef467080331f6e0144947937887d3136482f81c51c5603f415c82bd055216342c5866f21ce503c1f48eb9054202a415d829f032a0204073876d022e11ac10e822108562f1427b852305e62a421f4c2750106020407385930b2216342c5877b0eda1d940878aa920de3e9c7de843b086a3ec47db85c725ba2d6421594010e92426c8928c0903220fa2873c0fd038a0aa415e90e7281d136682f81c505760aa415e80fd1c56162c26c914d0eca03f40e282a9057a0ae4715858d0b161dec337940f178a039c87382210afe020c08b8aa916b243ec7d344d981fa417c0e282bb05520af4715858b09b24536336914d21fa344413c82e104723e647de8fb71f7610d4765c38117a934462df8d111d960d3c7784d11a29a09cc44a85bf010203942c985910b1a1dec3b68779021e4d94428911121360644102813105fa0eba26cc5710eca03f40e282bb05520af415c8e2b0b161dcca0790e70102181413c824f1a223b5c75c84d902e2142435d86f69a23043c6884fbf9f320d3c7df50e78b1a3384554811499c339346708fbaa177213c0b9506f95523eea834c3a50409417e18681c48cfb1e1c33e85789ef711e47bd505d88f22d9a7c1d29302f13a2e3c592229133084c0a083c9113205fa0e2c1c516e1344608680830102164c2c8858d0b161dec3bc87730cde093c5ac909b2146))))) (q (q (q (ReplayFast.packedGroup 6 0x3bbc1028023047205ca46fc6670cd622d2434d1b703ca15c45b9886916d122d649e85a490d3084c0a392e1070a20743e2817f02f201b4434935290170e144054857870a4eba24ec49d1a2521160b393289017084c81546918d4e0dd20f2d1b700fe2d3c0f2869114661e243358667284219b45bd8773108a2e242128163083a202c036885716920e040f0485784720e2c1b7869d070a485c1a9900a9017058c109866d16f621a45a483810d864ca442d880b10421f2494e83f7067e2c8a422c789129a252c336877320ba140c6858b4902c20e04422806d0106426c90b83b502ae2264542933714b521165c1821301ca45fc542814311690d2e1e483f683cb079496682d9169e2fa48db86670cd619b403f87730696086c59e886d10ae21144a2808311be28ac4a09207145e140c685909b02ae0de442192f7141a0ed410e8a5b817a062c0e84945908a03948bf8a0d10870de4421484584362cf443688350cce19ac33687650ee62504422894500da28ac5118a2f04720e2c8e4836f0bd64c124a2ca2310d308e41c58276908b4174511434b83ca4b34072878705b22d3c5f491b70cce19ac336807f042a2cf443687c510ae0d2c0b088450702488c591806d22fe21a447acbeb15021acc461486981ca45fc2818bea908b058449f85a5240e25241c0850324462c8c4a2806d028645fc47a434b842a2cf443a8821259a03943c3834b22ba21144d7886922fd26be1c28a5b25ed21a6036838525ee2d34821484581ca199c3b98239071622541b9888306de05741948851022201b41c292228697101c20189331b1a08e41c5894902c60e1413b806d1b4d079698b866d062e2d3c16c8be904362cf43b9866b236e01fc3338f7b10d2203442081e5214e21d44108e3f0f0e0e040b093f126660ed418b876d0eca4cc40a383c924ae4b6442289ae83cb38fc11c838b20ba0dbc944842513a20c6c34e83290502107469d9061138e40140f2834b0725417611c838b04652d3e5a78b60a057050445ac3c911692e5636181610eda1dcc3e087c51006214c40e836109e64b8418d848b172a1ac43544b4f969e289a5a6c3b5027a296c530814725c208740c681d5168a15445a64f7b862e23025a7cb4f205619b403f93b920ba3dea815c381167d3dee9668215167a21d441087870cce19ac59f8161266624e497b85a5076a1db43b292e10282051c5b28a7916b621163588844969f46dc333866b00fe1dcc11c838b06de089c49c8f7b070a1694194902b169d2a064218a80a85b089c20386a70b49508e19786a89283237446f85a4927f24fc4a085a4a843252c4a685a49287250c4a285a4a7fb06fc069539f84c60772982c69d0ded46de8db92e38cc62dc28dcc0410115230e36181670eda1dcc42b8807118541ce10a8143237241ca96ec38526094b3611282231129230e279929d09160c6c35448c1918623042d2512b80fe1932578c2f315e1439e17c8b32a0bf4e7c56e4b2d965a0bfc4e449d3a1ce274a81ec011049d2cde2b892dd05f22cda815c3b725ed2bc618589dc879f417c4e5407f80fe0f3c32092e315e13f7e96f8fbb81460a82578caf105e64b327dcc2f922262b72578c07f0cc6508c3318b2e879f01fc33183cf15e20bcc5db4ee59dca0aa47dc4af1879e2dca570cae105e60c145784ae196760be45704ead982211cc61b4c9f972a11cc5bf47c78f8e0d825dec2bd1f752cde5988473166d0f3e7ef82f3079d284606f80fd82ce03f21e7d3fd00fe3f7c33183cf0c061fae1799422879f3f7c179807f22560f3c34385c50b864c747ef87150cc2198c2c587650ee6327c12885070dee14141c58377084a2844036826f07aa50843f583eb18ce073c756814717791fae815903d20423ddc18a87eb268d50861ea86ad177b2ef43c28163242d327e34385c50b861984331858b0a0e14149ec8425193e198c11486ad15d93eee1548fba8faf203c3eb53f5948a11cc52643cf9fbe01fc33187650ee6180434385c30dee0ddc9fa82f3079d284608a8a11284250ae008801b2853087406943cf8cc2198c5d583cf08262e82a13c22d04f1509637e8394a8470c145744c9fa08e327aa10c11901c62842a0ecaff08e62c2a9fec07f0cc628e29fac2f31765285e18282f3142d03f620e86c301f94f862648522a7b30c141798ae69fbf01fc7ef92cd1452198430186870b8a170c2b8858b0eca1dcc28386f706ee0e2c9a993d18f0a4ebc91e806d0796485a9d7cb5b028e338667092e09fbf3f7c514534b8796444a7efc07f0cc23f7c301868724da17142e1858b0eca1dcc37b8b5706ee0e2c91e90fd193e1e141e5934a9fbf01fc330860124da2b4c34386630b163e1c8f38fdea75b21d441092e0a73f0be459b530fa5ba2b42985cc6d1efd38f613282531c794bfe3c19222a4db2d5c9368b6ea39b403480284311ff5327e2e18c9f23994bee5158a3325eb0f2c2095047993e416c21a9046a5bb0be459652cd80fe198c9428ad29f0f09947c35293827a2aa40e8528585f22cba93bca1505f22882936c47316cd499656a847315a13e1e1298f86a377479c8dd525f8552393291ecc8127a209ea8eac05d010d47362e185c5209d44ae895807f0cc6272c8e5c2f313bd45361c285a6a2570c2c03f866322430bfc597510785fe2cc2880c2ff167543ee17f8a20a1cf) (ReplayFast.packedGroup 6 0x1dcc1e790fb0a0e0624519942116c2084c35985030dee10945c483850716058c5a48b9502fa01b495a418980fe237c0bd83cf0c0e197c330865d03ca1d9432a877303121bdc28186b30d7224bc4a0893f125a2fa44a982150f062cd20c4c8df02f60f3c0f286610caa0e2c2818189144228ac5118a2701fa28ba0c4c65503ca237c330817b079e01fc1bb838b0b9e140c359878b0436141c3b681890f861f342b08b8323b215e499983b510da23d42a8885e8ac31e2c10d85610caa1f3c36188c310fa20744368dc11dee15e438c8c9e8f9f2ddc97a8b8c8f9b2d0c5948b35168d1f0e359876d167e2d74461881d10da37049708ef7076a2d94292885e8b9f197c330865d0caa24fc4968be9126603f4281892e879f01fc46f817b0c0e19743b28773079e23042e786f70f861ac469d47c38cbe1974a10931d208e1a1a2e7ca290cc2181c1bb838b0b9e241c32f8425108a06244a1931d0dda1a1c10987cf240e01b420b817d27a21f043e188530f9a2d0442b91e10a8226bc53e89a516f126be9968b6a90af2e349968b7e8f9f084c42b8b3f16ba47842a088c314f22d7c3e789a5879245224a1c18916922e241098147172a05e2422c18916ea2d6c5c08b4504261b0c3439207108a01b453b49078a0a2dba2e7c38b06ee181c32f86610cba250c4a08d55284224fc5f48933215a051c0b0923d0a0a01b42e7892e91830f3c0f288df02f6181c33087650ee6269481588c113a6051c596850513a2241c0b186f70d62275c1c28ce0920f27441bb838b0312084c89081790d861f044299329220e27321e7c07f03ca237c0bd86070cbe198432e87650ee615c41e78a0d0dee142451289071282288c51386b1146e0de497d49078cba198432f8a0d0ae2181c2848a25120e0e144d74a258ee632b486e817119a650b427f49078ae21dcc3b285090dee28b44a1869d21ba0e144834a0d86ee0e2c330865d120e29845158a23144e104c2398843222e0edc5068a37144a087471f4a6186ee0e2c330865d120e26be2b8866124da1e2c10a865d23b215e443687c5135e051c59149af876a1db43bc815d02c229844d7821d1fbe4b6a483ca2d16ea2d6c5a2821508e61e2c8ec884302c20ed41db83cb14fe4ccc5a98b87043a49540c69292879f079446f817b0c0e1d943b989a52056085446083cf0dee1ac44eb87830a664eb42ba43cf82f607941c583cf02c244821e7c14706ee085446f8661079e1e2c99948c19182237a0bdc1e5159e05ec283905e82f7079493b8acf24ca237c32f86610cba07943b9817b261e417c110850523764b2456c842514ea2b341c48077120d2b365658acd26fe0e047b682db1f2929d6110837303f605b441591b9023105ee567926511be197c33081e500fe0ddc82e930f20be141437a86ed15b2109495a806d082e3aac0bd8a75120f0be40b18b31120e2ca253ac16315aa2b34483c2130d8605f4878884482f701fc46f926503ca2b3c82f86f5261e197c3308505084a4ad40368ad902c6088432e92c923764c74292890706ee2a1456981470d5a05ec57087c323c21f3453a82f9233a2caa567c1e5159e49dc46f866103ca195410a8b37261e140c56c8fb900ee0e148dbc1631d153ee65658ad50f162cd25f4c939126e1692567c1e524ee15c446f865f0cba079403f8773159e2fa47dc8381236d3ee60f288df261e198459b905d25560be410a8acd0f16058496e4be99bae50b42848be904652b3e93288df0cc2079482e8b3706ee085446f865f0cba079437a8acf1f0e479c6884acf8ae23ee488b91d9043a2b841db92c924aa2b3a955cacb00ee051c3c59042928f1d0c35f492f9292251c8ca492d925e24b48ca526583ca270a59ac473083a2cd42bc52138bae182259ad2ab242527464e882ff16692cde59b9264a56b04548e08c8095b32b6417c8b3481fb037c23980fca4af32740ee8437192927364e6884513a10d2e106834aa08f1d043284eaba08e3aaa903c11524fa32028dbcb2905f22b32483c9070b4a359c4964907925e0be4483517f89461aa2890cb2905fe271210cc21908f615e253ac2f914e93ee65338acb0a6a0f247dc51178a664d2a881c21f0afd440616d8b2ea1f70794873d1211395429e2cb859d0cdd06be0a083c9041206bc1fb48c18cbe19740f2807f1182429c17f892ca14f197c32e81e500fe23048ca82ff125d41768738ad6a0572ccc17f89ce93af44044eb4f7b8286084c1e88539228606be40e881f0f8a1f440d74eef8a8a445a71fd2c924a9237e46f8b709baf0dc41b7816d049534ee32886869a2706541504a818f0605045404beb83f604625f4d4071b192e0e330926c926724cc498919496f707ec08b4a858eda1dcc1948a8506e9254e4a889530b49269687d89a4969f0edc5954b4d80da05da542c1f307652a0629b886a94b7011c0a8494d8c2e192a4a5c223044e0dba4a2c621155121ae104857510da21ac3e287cd035f06bc0bc493d9bae0f140c192b491bf07949cb48b58066440c32c48798c2e1932434c66910f107960f292e28d2305c43488d8c83cb079428388691451215e5b28b3f02c2215a434d1b703ca02dc96686630cce19ac03f876d0eca21a432688df0a9e1d2435888b491bf198c333864d0a0a088496680e50ef61db43bc876511be1ac43a59139022e020404193c701a6)) (q (ReplayFast.packedGroup 6 0xc2c5c2486790ce272418b8b62939f281c18689ce927341d482d4937926e24e401554218b2e018a9f2c3cb0f0a4f94970541b8c461142a09c6b9280f15443a853ff8eda1d8434453fd8c0217ec88f40f781ee01ba9fac60727bb1e4c34553d18bb618229dcc2631c194e3602886750b5209b42e88439271929a61de8a68a7674ecc899855ca75f171432453ad9e6e10c47a051cd95f20eec5354ac9877a2b22804d1cd247a3ffc2179008a36b18848da4fad8f223eb2548c70515211a4636a86909a171b346854e0d8b6a38320f2c70903c908ce36a82329bb7179ca03416b82d6376a963c3dd258d42d620190b4a6ff3b2476284311d854dbe02f9412a6a701049a950798bc241e29b1c0410f994b6633f92d8a6a74784069534b86260c045745337802a0074045532d8bae17043044b6796ce2dbc23c8b70a62f29b41dd8afa933b26644ce848d13254bee30f84508ac34bec8438560a61f005c00f808aa60b017c6694ba78b7a1932573cae706260be45d352fba10e314297cc2f917694bd60229362a5c710bc21d9026a5bb171499d4edd8bbe119487e4e8f80ba3a3a431c86310512e7625f8edc951f2e741dd8a8ea0eb41d425e8f5ca027451474745cba026172a5e0c2f906262f02124c5e1049146d62f091b4a363286c1c08af4a0272c4c23c8b0a822703940895003a362303a78dc225059d38f61318e3c95db2bb41808b209e2b3c5478f84bb1e353a3e2f0824a9cef39dc26384bd202539de80184bf1ff938d673b8e311c6a12ec71c4e779cee131c25e8e8e9cef39f425f8e769a8f00546a34aeb85e62baa96cc5d7259f16f430452c989fe142295aca2711820464604806298cb013c6324ae795ce0c0458352ab8712291212fd00d1ede097c72d52958cca446456a51219ff6396c21f900c9f5b152c2bf4e499f5a3914725843b1c913eb67d6844122414a4e9498e6d1cca10ec7345293a526110421f9018a527407421e9030a2630b84497489f913e00d48984d3b844e34ea257c6a7095d49de2dc911a9d972e0c93b830d1d953ba615e8ee8a4ef2e0c843838117c13ba615d8ee8a4eb3ae40bd52658a5630ea91ed1cd087610d47fc521f987e14d455c52078ef61de48eec13309553d4e10d8213149123b610d821311d93cee7a984bb1e751ede0c2852b0f6d47661c08b98a3ab16ec3de51b188f23012890c43d1f5d446e15993dc9a27465c6899178a20f0a3c05f82d09427086c109820d14254416146818d07b20ec287dc789242d43c614683db059d20562bb88152471417e1e0910f252a452282ec3df22352d1e3bd87790c420a945a380a304092f2618b8bc8a08f15143a4502b8a46154a7efc2ff17653ef61ed82d69f73191416b4fb79d8e040472d4f95844a0b32667c161199d2e5629c91dc8f871f0c91c49eb972a27aa4d8c3c9076e26c277fccaf059d3a8e02080cc836b05040da4e718c8a1a1a726c3511ea138fe18b8e3e97930bfc5e44e3f85fe2f024f0ca07060227826aac6170c9134f632385a4972b0c5c5ca4d3b96ea00aa550c77b0ef22a848d8824e99e301048ea4ce1825a296a656d39b14b5327e6578beb87ca0b3a257c139095d2fa6731843320052f461a7904f20c210cc7464bc7999227ba5c4c041010d27ae5c489ea978707a42bf4ba38ab615fa469c30111a52e5617f8b9897130c044ec4a0b85fe2ed2504c317171127764ee89f493c7282c50489e293cb2e544f24a0b85fe282a5cac3171729282e18b8bc293cb27945054a09860228225cac2ff178d277618089dc935b26b418b8301134d26b64d682ff1475279618089e4971b00449b74b8985fe2e9a5c3c7cd06e927460eb84df03a1260e4c189d112f12e0e9fa8a54970310c49bc46038c06190c3434b7f886232524ebc61716ba275a5bdc7470afd275e4eb864896f314948894b778b8619225bac77b0ef204c45c54b6581ce458a5afc19528352d761108b5b81ce045a5a9c78907ed2d261b8826f06e92d1e0528a7c968b0c745ef4b43844e04d484d4b3f8b36167c3374b37867a3f9a598cfcd068a40d21aec16106b92cb62ef842c95c340cc33a903095b31a741994ad581ce11aa567c76d058a0ebc53e4acd80664412550c06511bd2a7623f8a7f86022eca53ec621054929e610e80c7022129d62ef842494c307ac96749d78b16275a51bc29307c928ce0b1816117a128be6568cf0945b089c2d2832b241128ae1db83c907962a82513c1eb17d528961db8c0107ae2a72511c22505a1250e4a18c28941b306c1808ba2940b303c1808ba0836b0f241a592690369275e2c6866e93a720341c949d188e625ba4e6c20d07920d2c93481aa89431db43b985a10d52128401549af87920edc54f48df8ef61db43bc876511bd254e30f845492870c045d24941813a026c102493f9a7a26ea17dc2fb27fd018e0318428926702749fe492f8c420a82496c31d2539241e15482bd1f7a3edc21c8e4c91eb029410248dfa2fa093a460c1e924e9229e014802723fa465243ec65d0ca121ae10e8dad03a5215e26e84c91a1d21162a6931c8f9f153c98e47cd83d62dea3e1c8a72645128e25194228e3314dc5028e708cab006c076921e8b9f0af415d8ea28ac311cc61a449d857a4be21e7c2bd05523bfa0f2c5470939062629a886a82f7237c0bd86070cbe198432e807f0eca) (q (ReplayFast.packedGroup 6 0x8340c1814a8f33041c6d944ab9b2233646e1939907da0fbc9528c90890b003c6dd825d1b2212441fd8d2d07e2121465582cb05522b2a242c00f1b7609746c8849107f634b42428daf055a226c3f888390fda1f7c85e882289230b1c9ac4485815a003c6dd825d0ba608040f783f1271234b46e8803710461f843ce8117265617c2224d389015a4e2c01b9375001e08040f783f107f6094c11a80571b5611246b98db3022e09d408389b6846b34b400783fb04a608d2224d38907f60fbc1f88db308920fcc6c88485020e27641c089a6890b32aca2d8c988893489c10081ef090a124413a81171ae602b41f9844919323644a2d8dbe8923017c10081ef2372045a242c451244d112622484518ef6080485f44498c561da41f783f1271236cc86583fb0cee476451d43fb801e0b6c69641a98f261a220b2c213042e26aa090c65b1421047e5588c410a6e30f206ec37d13d502566fa812100de037404a8dd327f6322c0b285af292e15a42b7844103521f64242847d18650256090949700de025408f8db91b46379406e93f91c2237d4248939087f315b42b7947e835302546d18de501ba02cc2f98881110e1e6c3f4822b0cb2000464593fb1ba621cc22e8df48243047c6dc91bf0129047e08f8c8b293616ec06e82630f79047e2dd803f01ba047c037949704561f9c416840b08624fec6e9411f8b7603740d487bd04a209841298d831a3201742ee939d0dd638541a28d5e812b025408f820303e2045a08fcdb90ad215bc6fa81a9178d025604a8c8b023e4d6ca4b411f99720254645811f1b72048499e83571c2904869ad800a823f32e401b80dd0b7608ac3f3882d1c0212cc08f8e1527b637fc25e86e90015047e26384bb172233ca04accb9006e03742b6856b02420fec70a85b9023e37945318d37012a098c11587df0fce20b42248db907f2526c2068799096612ec08e84ab1bfd11262b5856f08a2114c2c690d4823f0fec70a85b91972098c04b83fd024200dc06e822b0fea1f7c6dc8799023e33cc857800a87f732e401b80dd04c604042248dd307f61eec03785bf1b3e379404b87f51b7202d409087b10f32047c679804b24dd1fd606e87f49b3f15ac2b78a631a6e446c2da93d31c21112613180dd089236e43fac5bb29361ef2224c5c7089104862b6856f009e01443fa40dd9fd2526409085c3057203746cf549b8ada15bc21f843300de51fc6e941a98ade37d40d4842f087a01bc6e99227191504860909499855234da090ce1506ae04841538cf3057632e404f938f808e4e3a7f4c2bd1c21048615c8d9e823f048408f8fe8a92f09940374fe99abe4fcc6ff4fb18f063ec2785cfe91e2212ec7854fe9898e12f47f44ced8b8a4d72144c095046b33b42c18581046a0a22676c22b19da1f7c2c2883905114bce2d782690cb2491c9794ced99da08aaa4acddb01e25142951c537041e4a8a42ec18f043e150c0ea45118a5a158a279c7570eaa1234279851110ab217442a5493828e08540bc54918d761acc2d2548f87e219ac3bf548d843a031c0eb548ba32a1a2aa3fc5db0849065e0cb947ea8cb0104a32548987ca157498954878332521638883ae836b0e140da54838bb64d9aa40c70d0efe42fc366844b0b4951fe0c9802aa46348c41fb5269a4d20fda908d33b02292f0e0cc921095231e442a08bc315211c36384870d0b4951f633090bea8b70b2ca2d547b81ce11baa3cc0a708ad51de3b9846509fd51d600b802702a51f7600987dca8e7176436685a4999333245e3547180be2e22a37c0452485033602480a1019951b607a8086a8d71654326545b808e516a670c1c919c151a60878c088a33010488c846701421464102810f0199519e0e591aca8cb02840155463813e00aa04dc09b014242faa30c4b32331517e097802aa8bb138c5c7545b83924742691c01d047e0cba602c5bb1a452f1e5e38c0d08f63012a2cc6b10d6e21a2360c3ef0d961dfa1b1c6c10ee60d8c11682eca41718f490554578cc64fd2940c79723a638fc94090ff214244e468a93530c3a19429dfc0a9277d018e331868b0d12176c03191a52186187405484570ada198c1f890a1231e492c34b944b0d9a1c24354545180d25142a2ac6010bf61692a29c6c90ded420603f90a0999700546654fafa102093a782c357068a3c127d5d3f9216e074a722cfab1f5e10e472254518bce10a295fc3a3257d30e63318e2918720ba2a27d24b0661513600d80e9049a38a2a25c6a30d3e1dfaa24c6cd0efe1a8c27f54478b8a42a2a22d3c10c72510e07490c0987303a41514c2f980e30bc20e8c3880c745b42ed806300d238a282fc5dd0499212618e905e905329144f7807115fd1a6642488288d2f1a6434b877ea8831c1c1d9543f829a053c8ba543d8f2643fa940d1d30f2e4a0471f543b8d8e1b142d254398cc650de32293269a7b18fc69e54358f26469c36286b10ded50ce33094318f2e1a2a960c211258150be57d831317f9508e3c6874890c70874899874703a5129e25385228a7b218c29e53ad870a226271fc0e510552bbe9958aef05fe27024f0ce3f13c1402e30d84589413178c3bf49dd941227725f4cbe920154cae18b8301136d41d656082ed0cda29d27b8d32b005645d402e82ec990b24e48298c849e9f094c1308f70970b4eb47a74a078d3612a24e7c9cf062e) (ReplayFast.packedGroup 6 0xddc89686ed0d3244f46b98f0e8d330f949d986988aaf46941f891fb0536155c102836907524ed4118455796ba08747a7823106ee1bb4379877f22121c1c2ab86999c3a1a641328c849e9f088c19483a70b4a1dfc3c68c5b8dca193c2e44ac38b521a6662d88591585121e34c84869e2b36ec02f8f03a53e334c17680e5011936ee6dd808c9b6b36d44dd4e7787b23e0270aca6d10b22c5a708c5e30daa4d9a700c73526012c0623c8b009bff0ef49914df58a0a4f3a6f2c78d0dee1ae42844dd3a5ce4f026e1c5e30d924d9a1d1c62507460a926dfc05f25dd36ee9fd805f08060c843c989270d16428434485db244e4d9c0738b2b0c3646e4973930f022e07bca408456924f19849824909924e0c044844db98c2e18643bf4db585fe2ba245ec8bd05fe24226a8c58b1aa110362dd840c9b670c5c4dd4daf8cc62f1a6c8c6ad1b2136ae2e1869b0d7d368e16f9259091d367e8ae85a50c3a43026c8c5331f610da61b490689b072b0c62c885918b535ce2f382230806191c2d28abd0d51300e30b861d23ad2b26182830d16492a7e5648a9f07a2300a564c3bb1591357e94f89531abd35961898311140129de361816314ee480a6afc63905d129061bc8a40889f03ac2274d4d8d621adc2d2440d807e486c2064d37a53e18e2053c3f101d2029c1024ae1a1162b82520c3851481282e5058a00807300e42054d2d98f2491c07f4d19844a017c201804128c5037606e89ac99e71b2c1ba4cd98f26522a156c2ad19b133761768e2900fe253266cc03919b12d2e30e8b4a99b3041c63f4cb9858e4b2a655c26504a63dfa4f3c31305f2279a648c31105f2277a4f3c31113cd322e01e840a98f7039c070845498c716b48764c61807216b42e990e4978f1e3c3454b9f95a60c444e54b9984ca3d3a5c8c0c10fb92e2e16b809f059d2d563b187730d152d3e32282ce9697123c14f80a305d9113e22790be967b1874164864a96771d045bb4b2d8cc22cb2599c0e505d92cae073947c965318741648850888711fc2218b3c95cb516435b913c95c71b5482c4acb852a204638783b287870f0c18e92a710224a7252fd24901fd145e311851708ad2936300943a94774efc8d28452946b145ca0d4a218b824f9a508c34506a60d5c78149d993b20d0c1a88fd493b33cc419e8f10938f08e417647d38a621f4a4e2c58d0b3a1afa4dbc013008247aa3ddc2690f7520f641e80529357130470049a787da0b2c9ab48f5863a3f02474c56d249d21ce2c78648872b0a041ca449f8326127c28e4823896a208a236c221014211b43bd866916b1208e2dd8e008feb010ca2f47f194aa297c52647ed8eb60e5a3dec28107250926124916b0d151e6614e80a311e916a673b8f14895712bc6c6448591d623a401544498ee63a3c1b943fd8c36115a1fdc6070d0d0e4680e9019086a405a19bc5ff0c0a1692191d0bb04090c869a592f916290c0e1128eb912750afe7828fd906863cfa143c59f0b26192211ac3ef02d22e2c118c6cb06e1052e92d81d0816346543424053801e0c0c15f8c7b04b6013c11a8c711a9a014c6df80b11a5a184c1fd814b054e16d4019822b0fbe20e48558287063a08c2181c23518e2353405883fb00a636fc1f6877b0ed20fbc1f88dbb0d0a19d45cf831d17310afe62180b107f60fb41f8830304ea0afc5724303846a31c41908d4c857f02c411a8c711a9a0fec1f783f1063a2b8a11ac0b10296014c05682d0816302c46558235020231ec62182bf07e20fb49c28daf00a636fc308814b054e003c70682af0fbe19d485588311b760c549d48dab08b6489a11acc4304690afe17c83f107da4e146d780531b7e02c4655861102960a9c11a8303055f16d49c98e0c846b02c465583f107da4e146d7814b054e014c6df8e0d006e02ee05d87e6816335940588d908297014c6df814b057e0abc9d28caa829708d46b9800f04b2014c3bd8ad302964c9c191414b846a35cc1f783f102962ca2191c2351ae60fbc1808b4b070228d211ac0531b7e08d49a48cab057e0e4417c832308922b4a191c39106020fb41f88235053e16741f7829d00460cdc6a680531b7e4d2465582bf22ca36bc1fe860b001e1dec3b48dbb0d0a174c9aa85a916962d54191888888930fb40298dbf046a4d24655839105fe0fc414f859d07de0a7401183371a9a0afc10081ef04ea04444e3831d13890e460298dbf046a4d2465582bf07e22cba11ac0531b7e0fb41f783f11a5a0fec1578b2b165208d49528448846b08d46c883ef07e22ca41f68b2b19ba0e44224c31d1a990e463b883ed0ed20fbc1f8935f1bde36d46e183e307c212fc3a48551166508d61f883ed16561dc43b483b5077a0e4459d8d4d1bde1d2a029c3ed07e2014c11a93591a5a0fec1558b4e850b008c0098150846b014c1f683f1046a34b430e82a500464e841f683ef065d08d61da8281059a02c605693a280a7003c6c884911a5a0fec0298c7b009e096c25582a7059632ac631828880a7364424883fb1a5a003c1f783f100a602c412982a915962ca413a8d7302970e0451040b18922003c3bd8201054e0b2c655844926ea00dc11a80571b5642fc91340539b2212441fd8d2d001e08b46308dbb04ba121425582a7059632ac13c9375006e03fc1bb82350fbe1f9c3f1805500a620e43da87f9050a1e6418c80b10cf2)))) (q (q (ReplayFast.packedGroup 6 0x1414564891f1c2229da238c8eb1d150ffe2018d1b123a00842008019122a022c64086f512b503f632d80fc80e300840a98599049a01c41ff8471233e22ec46588eb0802100c7b684331ed522ee0108599049a467c48a82f912a90ffe038896f0dea00840a98599049a100420183ff233e22ec465c91900ee238411788e491774c2c63684391ef10ffe4778077125101c603888db1176239a0a9c15307160064010808b07fe054c1c586f50de6245471e8f7d237a25d21ffc15308060e2c00c80210116100437a8c8080e30ffc463807112290ffe03b8073117d054e0a983ff08e324a447788eb0042164420085990032100c4ba808b0c1201dc82c8e5487ff054c20184071b1a0ffc4678fb11efa11c446548bb80ea22ea467c1fb18b6100c2038d8d1197462447584031196236c45f89151c222352465c8eb08060c4446788bb1196264c46343ff82a6242c20184071b1a008400c808b133a3ec47be86631b6614241ff80e511d600a40108025003224dc4b88a7923f623f44b48859077625dc889852b12f90ffe7d88f7d01ca474c33182310f261b2c1f785a100520ffc08881f10efe0e9c19a43ff880623ac7d88f7d23a6198c11682311a361e4c36584071b1a0fbc7fe8a110efe0ffc2198c7694230e9c4cfcb290d11267600c80210116289a4ccc2c5257d264e03b90ba9217054c2018d1b11d6264c179830511b624744858db3124a0ae49f84993860a24524c6c8eb0802100c7fc843d2009256e4758403080a395c72c845d1cb523560398e5682a741fc46a8fc1131a41fc47789750806101c6c6899911aa28440a9899f0f16084c59a895b0a8708e413b41538806101c6c6899911d600a420080190a0e3f044ba8993131a397420e899d1cae3fe42a1843d097a054a508c99902c6084c4758403080a101c036817d12ea1f044298a87133e141c7e0898d083a4ca48038757133a485c5e1854314222a7a543c8eb080610145438e8a91ab41fc010801911aa021c83f88ef0806101c6c6899902c623ac86a899f0f1612044ba50d591de100c2038d8d11d600a420080190a0e25d44c98e5d00e6267472a8e570a8612f4217815382a63c6285dc41d1cad259e4758e8b25ee0f2c4b3507f8c0e23ac2008403201225ba834c60704fd416672b84311cbd40fe2178e5a9ffb23ac20084031ff239541318e109cbb23ac2008403080e401c7fe84331cb93bae3618eea950f2b5454348eb870a23aa80cc7930c0e1bda7f4c403080a11d423f8ad513153f463b6874c9f6b10fc7da4fc18806101456a4fb18d960dca2bac7830ae901f601a807c9f031c1c1ed8f889def1dac3a64dff9bfe45bc77b45119dd621542884eeb891a3baa7bfcf5109763cda3dbc1410f6d3d3e640896e9e2b08549994a8788e611fc4c6497d92fa1514543495d843a031c08948f98b4200a419988f9258e2572787c16316452cd632d8b349e071e5c34449678806101c0b1816112cd26863c587851341350e5e185588c2b00a4010802500321212145c09705661854145493d841224f234ac03f0b76350c34a4e798d960dba70ec18d075528c62dd8a30851300dc1444e15806616d49c9822a8e331e0c38c4e11923e107448e4dbb8b7608aa03ed28700f9266e37b876b0e95259e4b38d8d13352b262018405159136ce33192809ae714948f94a118a822a1a4ecca1113b13216201840702c2058c4b28d8d132d2a1e20284072791150e2a18a8688e319b4201840501e211c262dc403080a19842384ac98cc211a2543c18f254129c610d83bd1cf1257e201840702c2058c4af498f81e241fa4afc95f1b1a263a50fcf251e56143479440b18b16165c2fd80b08aaf3854589444380be46e2183cf2d06863f42031cdbb00c60c1a1d4d011069240d21c3d2d127ed0da6560929f279d018e046879301ca018c83a43079b76155c2ed922727a2370c9b3929f01e219b42c7919b02e20c1c8fc9337066a1bd41b84307a44a155c2ed93671b76489c94f919b1b8603c48d2866d27a24b9c2c682a302e216f42f583f127f6017c20d850523720da41d48313083636ec2ab85eb27a216f42ed9367244e4a7c8cd8dc301e2469433692e70b1a0a8c02f93fb0a0a46e41f8817106d20ea410e8307070e2b245c9438780da0e1c182878b11322a1a1d4c21d00da316c2218a1f164a29c43c593ac86d330241b483a90de20dc2221c06d040e32142218adc990b2b2423f8ee88aaf36ec02f8f030aae0232572cdb31629211e7978357207d155e57286ed225a017c04580450086155c4238c9d19260afc21d8b0698b750445684c5986a62762572d079292a5144560909f02e236ec1f88c59181242fc10e90dd00be100c9fd91a51c2246e40458045266e179c5728c5b25360cd41f2858f26ba0b5a62dc3f123f60ca41d3918f18b61dfa572c22315c9316602f91b91b592b0e94f8cd305d91f0e39d87330efd1a662e18d9e8aaf0c4c2ab43c5878a1f0a2abcf15011a017c8dc9495022e100c9fd8dbb1e2a5254a2885e720f2427c7088ac102e2023402f91b90116010c02284f70a06155c5ae933704460fc410e869921ba2b9444e82610b522b0c62c4ae58f1a2b94a2946999b763c54a2891a520f2525404690bf0c4e100c9fd85e7213e3844560817100be46e40458043008a13dc2818557253608745ae822307e2) (ReplayFast.packedGroup 6 0x648ca490b803242423a9c0190ea5228e00c88a29213006489e490580324362481c0192249240600c911e91ff006485146538032194a47ec019213500ae00c802a8b4b00642d246e587a24fdc91786e48e53207440c8807101a1ca247dc2a91d6923e631c8a3b25f6510a47bcdad015523ce74c83571d7523c600c90cf0c4a5242477c2e105a249d2475c2bb057a3b7a473c2bb057a3bc2472c15b07c923863b6868a8e33089c1118cf2841f083c38c4695896a1a5246ec22f1211236e1ed923e91af0ed462c48d58e0a411a469c03f18091d7604f875c8e47168c39148cf807e36ea2dbc663138d129e2db89aa82cb086c0b241938326129a463c09f1331113e332844e918b006416c88c922e912862d184a09173158460648b5a52a51ea457c5eb247921ee1048b94836b084c0da475d959e2512391c6cf145d0bee15382fa835f0e140d7459f87ae2a021dcc26911690dee2f08aa083c308344d2401789e2005c0f08225169e24ea00bc87b07720894464872305061e1c00b875d0b26167c326837a90f7005c3c3875d12751e1e46482ff11a623221dcc787044e08940f09197077225aa3c3c93b0f0e1d7400b484181ce42fa2a4c54929191e1e1db8227044a07848cb88c905fe2312395c5930b36182200bc01703c21cac78d8017802e0aa449d401783c2089400b82cf0e57191446483011309005e113822503c2465c4638f8d004e005c1a18151119d1c8e113822503c2465c4b541e183c213c617988c886f70af47d341e183c20dec4a8872306ee088c1c5893111ba05841e588b925c2084c278872b103a0d0c37587c5169a09ea391c37b03c223248ef86070602253a1bdc1e10e4608941bd82ce8e471c8c4c4472b9192088c112872a8e470f2c7ca8841033a1e141bb8225059e18ac45c87870dfa1c8c457882110f6450a3c3c78712d522e61a284f090830ddc1e588b909e20894167834527ee206c44987850c56210439148cf9192088c1128efb05b63bca45cc3cb09e20e2c47b831d11f61e1c47f487b842e084c45c80c711ad210611382250df21bf41d6896a8fa7089c111838b1cf11cae7bb82db1f5113c64648227044608947c682db1ec90dee2c9859f23be181c32441e19192359c0f088c905b20be445e8f95018e23c20f0c1e113120dec46888c9044a1e1410682f91f2a0b3c4888923015a18ac930437b9192359c4c481e106f5118e2b3884110f61e8c278846286f70dec112872a86f725ac46482d9044a1e1410682f9117a3e54167931d015a18ac6b941e183c224ac117c2f9119107861e588c90fa60dec11781e112091f4e46788c905f224321bdc223119e23440f0837b071a3da20f0c227044a0eac0c681e1124223c43c2820d0fa523466b388c8919f089c1118225075a0eac3b58e888af31e0c2bc48c992ae233c96688c8919f255c18b89850446089489b48cda8820f82465c41d14ed231e46388f3077624d2463c3b9079a23ea181ca230605215637a82768ac721542b145118d86144244cc2a905763aba3e9c225059e0b3431580ad0fa51fb681c83451f9d1e1e113822507b238723aec0c71f291cae14382ce8e531fb41b041e183320782372c72b0eaa1ca2230c41d1082214c230875d2651007e00b801f010d1aee33689528c2b177413991808beb13dc56045a1875e0eac2ccc6251551164636c86e50efd12166158aab0a623092238c5d30b5e095c2fa44078d8e17a21e1cc1717e2307460a83c3179d10168f1868481130114044440387962aea200c0190e161c3ca2a43ff8cc24f720f0c227044a1c441d9415393ce2bba038cd6515c900a62de8648804b009473284392039009621984311cd9008600c86b30d76419a00cc019061a01c200cc0290042009400c848512de01c447580210032054c0f083ff0c2a11c40438789113210044c8895f12021e5498d92170a9e0f2c4ca440187fe0064014896f02a607840ab859887ff0064014896f02a607840ab80710806101423a848307fe2b544bc43ff91d6008420080190806101c04388cd0b2232020f0c0710a0e07842418fe911a107862818507132e01c447580210032100c202861508e2022c0438ad5131610740f083ff2009054e4b7807111d6008400c878708fe08542bc886d0f8a1854238815302fe4bc4858808b010e140c09e814102ba058c2d0802912c6252448186cb043a031c5a48e77066918564758401080601b464086f5131a10cc7fd4599828e23ac20084071e963c643768f7e8b231ba437a85a887ff0e2c4b2415380e21e1c47592232086051c4af407180e2261c0a9945727ea05ec179895882a7261c01080190b32021c2c880710806346c376860712de16840a98029066610047388eab07fe141c0ab86151e0a10bc64a46158b42054c014833319390ffe036861511d626844c183ff190a0d4c90b48bf857e2dfc64948bb843a27422ccc0710c0e100c2008f4e8b2341fc03843ff8c2a01b40a988eb0f164bdc85890430282259c1db88f880e3008400c808b02a601c41ff88bb117e00842cc824d0b22182471e48bf917e231c00c8021011211c245fc0210b3209348cf82f912aa008400c808b08e122ee18883fe88e323ac200840319021bd472a903f1cad0ffe03881531252243c1ff88bf122a11c423b8ac9123911c648a88eb11b605841088471124a)) (q (ReplayFast.packedGroup 6 0x30c49f88c0a8b131efc0b1852503e207e42b581d5027a162462787830d29162609e87bf0ade14a461b821502c605e43e088531d5a30445f38aae88f314943b7876703e207e423c874d15b6075223cc3b525ee046c2c4860708f116262b4856f283a0c1493641a782361de43b385ef264a046c292856b0ade4f4c0d387430b120724303853c8b1315b42b585889047280c29489fc8bdf15ac2f7852716da08a458845ef96d208a458645898b9a16249e685ee8b1315b42b585cd279a2b3a29ec1f103f2074c2c4813d001511e63bc87670d15069e0f881f924fa2e3c0e9411b823604f42b48ae5034e15ac2958c4d061a2db20d3c11b027a15a42b581a722aa14f454f878b03421efc0b1856f0d2a30dc23c914c8d2b08541ea8a5c8a7b15a41868b6e836315a42b58ab51896314c2968c3c834f046c0d884e50a4a046c0d381b109c6053425987150ede1d9c2b5856f0e921d349e9828303920f7465e83350a7a0d147048dc50d2a37c229ecca31ab6355c6a788230a1a14f2572cb6f18a215a452a82130ada31140b18789078e297255acab50a66149c6274ab5988214a461d4aaf82c63c520d0d3eb14a5046e29281f103f2046c0e981a1034f29ec1868ab8834b20ec35c82ee834314940fc81f10236074c0d3856b0cfa12c40d081a51969069e29281f903e2046c0e9883b034215a42b5856f18962adc0d381a519522abc9e98743196633142868cb727e60d1c6514aaf8a4a07e40f8811b03a620ec57782ee907715a42b5862d8926314c6258531156d124e5578abb0a522ad20d0c52503f207c408d81d30cfa15ac41d811b1936049c2b48b6f034216f4326861d19ed06861618cfa823715a40d0849319f6046c15e8b6e8237124c0d0862d023520ee2588cea8c5b1dbc3b385250e9233ec2b582bd16da149c35c8b68823706842498cfb0ad215ac2b7915502362a7c3168c3708f233aa249c49310764fcc5504aaf8a5614dc6274493834215ac2b791290a4a1dbc3b38493155e37b4572856b0ade44a42b4811b22aa2a7c3168c3708f23782557c1a109262abc2b4856b0ade14346268c4b18622db423c8b43189e18b46fd4b438a4a2bbe3b7876715c92abe292876f0ece38145578ae58d721d22557c5690ad615bc08d9155153e18b461b84791be52a7e5b6852916e5124e0d0856b153e2abc70284931c0a14943b787670e92382438f84c51881124e2b58aaf15ca130c2498db695cb0af45b44a9f8ad615bc8948de309722da41868c3e834315ac2b791290ada06842e693cd153e49f42f78acf95922abc1ab8df095930d5c7044aaf8a1a12e461d45ef8ad6339c67785ef19bd173655085cd1a012a861ab83431ad52a7e29281a109af4fe427644b188f22ae42958c4c85df15ac26b82ab855614d493242ab956a149c55842838b3a163c32641a18c9e18ac2b5856f225214943bc876f040615b40f881f90b861d0c32681d50b2a167430e8d4725ca0ec4258913b0342049c07b822d05de0aac6cc8d33034e0a0a155c2ab0ede07e41d886570a1a14ac69a8283952e29ec1418a8c85571dbc0fc83b10ad62ad45b68bf91762069c1418d2a834314940f881f903aa15ac2b79129055606846718d971b9e1b1e0d39386834314940f881f903aa19f422e81a08cfb15a42b5856f186230cc2958aae834333ac29281f103f207540d086578ad215ac6258ab70a1a069c6ce41a18bd637cc2b5856f0a1a313455a8c310cae068433e42ab83f214940f881d519ce366469981a7055629ea2d5c5c50c99135e2b48ab70ad2135c61e42b18b560ac2362c6c70d8a1dcc4ac93268e4b1ab429c8724950f180c48789750d1217f44ac4a818f1e49c2526c541263502160098084928346eca15824a917b09e4046478780822e24015810f1281007e00f88c905b222f200fc7870446181c00f4a2d9192089c1118a2d05b63dcc1a28f6291c70de44714a2f82c62972516c227044a3e2c1a28f9a9447141421541578a0e055a508c38f07c122f617c88bc803f007c13d49478b86251a504c5bf0d7d279e0338ccc938f24640e949ab8152189c15049a5901a476a4d0c22d22fa177407b40ef81de00aa4ced3d9061603944dc49999bb6430ca28497784ca16bc019805102124a3c9c144658c3617142ed90a90022004c214842b08ae11944bb870d21a21dfc3c68cec8b370af48ea40bb8576040401980bb277101ae2cd85dd0bb601ac01549978e0a1d2a4cad11d1785264e3b987650ded0ffe30383fe93230f7c0ec45f98bba088c2df86e3219e1a5c31285a48bef17e42c085f6931b177c50445638ac63baa00cc01919b1262e00c8d9e8d33006434c4989803235324c3c0191a7902c600c80b09307006452647f580321fd219bc019066d25f600c949092f30064a32470d80321c324bbc01928e5065e00c8196829700640a549758032522a4b8c0191ee125be00c943e92d7006492e49698032496a4b3c01927f9259600c943492c70064a1d495f803248524adc01928a9256600c920a92af006469d495580322d7a4a8c01924c5253e00c8b42929300645164869803221a242bc01910ad24ee00c8d0e926f0064683493580324c62498c01920d924ae00c931092530064833492580324442490c01922b9247e00c8f58923b00647a64919803249e248ac0192411244600c91a6921f) (q (ReplayFast.packedGroup 6 0x1a74374806f01ee08b41b9909906620ccc00e81b10e8a0e6c12b8d270432162c2e385c3085a35d46c58d79056a08a621891d484331a74026809509ba1afa09fc33d03aa04fc1a382191ae21bb46d44219827e08640ea83471b1e013404a87451c31086609f813d063608620fcc9ad028e278209fc31b03aa04fc0fc8cd704331bb42e6420380224a6209fc13f03aa1bb46b841f189be34720eac1d503e20d3c1a48da903f3013404a81cd18e507560ea86e901ed07560ea81f10dd20d3409341f1869a0d3c68041d586ee1dd40ff822d06e6013404a85690ad6075426f834f06921c846d441d586ee013404a909909a21a4a0d8c1b119ae0d2466d41b1869a0d446b841a7857a098c70a41a5a5560e1450c41a18086054209fc13f1b520cf46b541458bba182209fc34506a6352a08dc56b0ada17349e68ac919dd037e2d6803d081d02be1098a2e809b013408d876f01be1d9c292874f0c8a15ac2b793d30e9a02bc0a2813f0cfa12c427284cd19d6366c6f086c71be50516177813f8a4a07c40fc80df03aa1dbc3b3811b0e9a01343a781d705924c3464786ed0d25046e06f80af009a14940f881f90ad615bc24987bf291a075409e81a1042a058c09f81790f8a207443692e1246630dc23d8a0281bf02bc026820303e215ac2b783b501be0f7c3df821b0f16046c618814507ee207c43881a102c6485c10c806d0b11051602680df07be04fe2b58527015d046e02680df07be02bc2b58527015e14a402680df07be0ed42b5856f186e06849f88c1081bf02bc02685250ef21dbc10187670ad60bbc41d86b90e92191416390c101be14ac55c83011519037e6268301176102be05780df0ad2036a057c1450ad2046c5fd83b7015e15ac625852503e207e42b781d71b3a44a409f40df828a15a42b58c4b02362fec0c380af0ade30cc2b68c45009a1de410183df18a61e149978bdf034e43045d980df0cb606c42868463034906c62b48779040643045d987751a6a0c0417c82db18a22c4c1c5860701ee40620d3c56907be314c1db856b1896061c37f8281073220340d2ca5510324b820a2c569009a14943bc876f04061d9c177883b028a1ae43a48645058e31448608a7e828b15a408d8bfb076e02bc2b58c4b0a4a1dbc3b3856f1b3a1d3c28693d31b31046e2b480af0ad6312c02681f9023620ec55b83db261a0f245318d9d027f14346cc411b8ad2046c5d9804d0a4a07e41ec948d05fe27fa08dc04d0ede07e4882828d261a20ea06dc21314a902be9f98569015e2fec292876f0ece15b42b580db18a6046c3a6885f140d046e2b4804d27e602bc5fd80db18a6434c2b58c4b07be0bbc35c814481b70edc2b4856b1896061c37f856f186615b462287790abe29540b1821325c2207c40c81e7270220348ed8bb2815f01343b781f9075e0f6c1ec883a809b15ac2b680db279a01342b481a718962dbc2b780af22520af443240db809a15a42b581a718962dbc292876f0ece15bc06d87490362046c09f9129015d046e02687670ede149406d87490362434c09f40db8ad615b406d84cd140d036e02685690ad6069c6258b6f01b602be057811b14c613aa08dc2c310c9036e0d2804d0ad215ac0d38c4b16de15bc89488650582036c2868d9d1ab607241a18cee81b736646ab81c90686339a057ccc1196e0ad42868c56809b069c02685c3015e036c15885690452046c5ef42b18ede07e496383af278a0eca114c1ff0eea0dc41ba822d0dd603da08dc56916de2fec1df831d2672352a06dc0af009a15a40d3897f16de046c3be876f03fe1d9c0fc877505de20ec55b86b50e8624441e98d4b075e26845fd8375168902be0268569034e2dbc08d876f040607e434e80db191e42641148b130b6e0ac441d8ab70e860f4c05783b11b7a32a2158c11b040616dc272852503e207e40d8894724aa36f40eb40db8ad615b49e680db009a15ac2b793d30ad2069c5b7883b156e1d0c1e98cdb0cae366206dc04d0ada15bc2b481a718662dbc622811b0a4a07c40fc81d50e864c041148b130c0e1bb40938c0d084a0d3420e8d78809b15ac2b793d301b606c4026813f8ad215ac0d381451895013608d81a70ad215ac06d883b036204fc5898b6f18a60f54980856d0a4a07c40fc93cd009a135c0e9404d8ad215bc619856d188a138c09e856d0eea15bc80c8607009a14f4212841d0392365a0a2c5cd099e05142868df1068a355a0a2ce09068a356a09fc569034e08a45b740db8ad2069c52a876f0ece14943a683b50e2a15a42b581a7189626042b78c3316de15b4622855f02c60ac455b83dd17f6084c1c286ff030e169c5d983c7028a04fc5508147063614fc88788611026036c0f343c78ad215ac62581870dfe084c2b68c4502c61de42af8b231f0626943e042b18ada15a40d38c4502c615ac6258b6f030a02bc1c28ade815f080c2b481f1015a02bc08b89fe834f069c33e856b08f20f1c15845a781be1f5c91543c782c6080c0f8878b070a202c53d85a7078e11ec90b921d1365162608c89fc88f344bc50741a78ad611e40d38527870a06820d3c4790236069c1bb87750ad60e141c18a531436149c80c84e5149d069e29281f103f207540e9876f0ece069c35c874927f213b49f985cc88f315ac2b78479153e16242948ead0b4d162623c856b153e06842c483b50ade) (ReplayFast.packedGroup 6 0x4f647678431288e3b3214ec5ef07e622a4471827f04ee0a9c48c82bd05763b5c73782a712322bc4819843d086e407c814804900d20a7248cc5dd002e4b2c30e85bd0036029414f85a5211e1c2c1d748a9854e17bc4548911808245ea484c04100ba0a72454c2a707e617bc15e82bb1dae454496543279da23b3c22e8ed2853b2aa404f8595064e0a722f7c91107e622ac00b82a9057a22646948fa7121216f49fc8f9d0b7622a42f782771c8617744a3867f0d02364c21e891928a22b049bb8b2b21ba186c22f85a4928f503c492c43d1f4517be45483f30552226415e8fa727f23e744848d2912220a9c05980811b2617bc492842f09f713ec7cf49259ec24fe47ce803f0b7634a427d8d1b1f3e091c7d08d950f3d13ee340810f0082489ca4184fd09f62cac604856b212a47422f7c10d021e01049fc8f9d1a52005c153940f085e3e7c91385db290613f45ac85ef1206351a454c3f30552226415e8fa727f23e744548e43123f2bc421e8d929153242415e83f305523e9c44c93f91f3a0a9c0858af10cfe364c454842f1f3d246607a90e91f3d242615e83f305523e9c44c8911002e0a9c7d293f91f3a364c21d940f0f264fd4840890892230fcc15482bd11323e9c6c993d927f23e7421e842f1c86018c7cf49098cbe19744b2865091eb0bbc12748a98082489c04d80ce881716b422e90b908150fce1f988a891e30a9c32745fd8b8619422d0c0170bfa16f434083d30b490c9e00b802b049e064419385a091c70a9c4e148a9857222a245bc12d005522ae13088a985520af415d8f911fea36f476048a390a60dca44fc65309fd21960fb81ef03a521860f78201022d146e386851a90a71d8c3b98688909f02944a7483b826205ca41bc3e522bd20961298f6c8b070aec2c147d785761f5a2c1c7d70b06209241ac5b50b723d7a22cc5870c16125c28584588faf041c01b8d050fad209608380971bb21f5a40bc38511c51fbe098813e8faf00dc9db41a9a5960a844978595035218223eac2531edd1f0e1ab8f268f7f117c199479988ea2afa200c3ed080205623c3c1590e920fb41f2477f88c60faa3bec77d069a0ce4784477d9e320d0c7e34779906a1f523bac43d04c6166a3b7c17504d6227a3b3c48b25c91d4e3a78687237e4d6c08a474fa7f21714908472182d204ea37fc47f24651bc63c98607235d1b1e1be88f488e711cc36389b9160a51ec58046c788fe11d44df947b163511ce5838b25138211cca3d8b1c8313051c1c2878b07920622360d2bb102e460a35fc5c513150fa62dd83e88d2f0194030813e8d2b07d489390950cca11ba09cc1390d4e461a349c13d0dda211a346c5d31a5919f602181b0896f19f425b8f5709823ce225bc4b5096e3cfa33ecf3b1eb5196e2ee86150d02247c2d286cf02b10c3e1068385061d195e33b8b7088a7115422986230a3d18de4518028824b043c0868125027d17e642084288017002c4f345ef80161e1a2e6c00b0bf1169e005898c8b23002c4e34465801611922c4c00b11e115ce00585908adf002ca2740a78016029a2b6c00b1b4515ae0058db88ad3002c3e1432380160c8a2afc00b24f514fe00587988a7b002ca474235801608d228cc00b0a3114ae00591dc8a4f002ca2444eb8016304a273c00b2895135e005869689a3002c7d744cd80161b02258c00b1a41122e0058c8c88f3002c68b44638016380a22fc00b249510b600592d4881f002c96f43f980162492099c00b02650f56005891887a7002c92643c7801645621dfc00b21c10eee00588a885df002c8be42c1801622da15ac00b0ea50ac600586f08433002c4844205801643420ffc00b2219075600590c48363002c34641998016213a0acc00b0efd04fe0058204824f08341dd92692339049600581b70d19048e00589e70851046e33b81a6801b002c31088f0800b003400280b481ef002c8b289ab0c4e02a411280492232354c8bd863918f64c4c0cc821d216a4b5a05dc5970d3e0dd45a491e68167017413991e4812b43d4871406f8b2e163c304404d8fc21e749bc400b8016013404a9065017601bc1ab86f5024d01be02680950ad215b42b980bb0dea01bc132811b024a01bc0918d0101ee464431b88270f3a10c40599160824703dc08d856d0ade05648d183f927f6117c0378127027e095405985af06ae00ec0918125232222ac21f882482b3046c67183571bbd04fe08d8c9706ae31aa092c11b1b8a0d5c66f400b8016046e37680ba8017046c6d48351027e35ac680812d0176013404a84df269a331437a800a823702ec1a986f506ae336c02680950016519c65440f7809a02542458837024a046a05dc1d501ee363c05d83531ae102ee0ea80f71b1e04fc6a2804d012a0d5c66b812d039a02ec6ba84e70096056205dc1d503fe362c05d8d27009a025407b8d8f06ae335c0e6856b0ada04fc6a293cd1afe12ec0d88ca705a228443f741b183aa04fc6a280f71b1e0d5c66b812d009a06c404a41ff83aa013404a80f71b1e0d5c9eb8cd68177075407b8d8f06ae335c09f8d4507362f942cb877503fe4a941b98a631af6013404a81cd025a08643bc83e1058a0b1c6538d8b017631dc021805d04e624c48f3421983aa03dc6c7813f1a8a013404a835719ae002c0968ca70363137c9a640f783aa04fc6a2804d012a07fc2b687750ade)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc415382df05c2099c22e856d203e012400b9033086a11048148e6f00d2179c9b39451021e240c6a990be8adb10ec819445d84ce0af415c82a901123e9c14e82df05763b5c04f82a7077e117480f80492852046222ec3bf20760994819867b1cde40ec38d882707a71e742fb43bf85be0fc402e810f07f23cbc349834d1fe9099e044868707a5019604f83bf038201941fc40cb81964a4400a8f2f108e0d341a18ff504ce3f4a1e9c2bd0572022481d82bb1dae40cc1e9844119e239ba1e9c2b901120af481d90330cf60aa47d382bb1dae0a9c8bd80410a0239ba17dc173027d022614e8017054e117430e82fb0cc60224594856d0b7a1a041e98e2903ea247a182c30513390f4e34085bd1652198c30e83f1002e177432d85a507a623040c680d08b43409c21f8e668adb0a7417d840b8cc64f72193cff706ae3c4a044c29d05f6198c22e861d05760ae400b82a70112467c61c8e29253e3aa414c81f504a6102c2de86810b420f4c2d285d90bb644248058327061626f2205c2b905763b540448ea904a60bec14e845d0c3a0a9c33882d91b5e3b4c32885c518c63b32044c29d05f6198c22e861d05760ae41f88017011216f434085dd0b4a135c22f8ebc81130bec14e808905720aec22e861d054e36bc08a856d0112045415c82bb1da60a7417d8daf1daa16bc132845d0c3a0a9c03192d71d9e4e0c21a8881110a1e6c41686510c721714768840b1d99022614e82fb1b5e0ae415d8ed508ba0a7416f82fb0c3a0a9c4928ecd011216dc44c86508adb09bc76086510b86253a044c26505760ae4044856d087e389a492c5c50ca1022613282bb0572017403180891d9e3b34218856d861626e217dc45d0c3a0a7400b82a705f603944e0856d0b7a1936492864a8adb193422e8b29053a0bec07282b9054e271c478856d1182046413f9179043a0a0c6a391868adb027c59483f1002e043c4aa88fd0ada04c48bc49c7a7f2271c9499410938f01748dc464d88ba18741538ba70c9924961f882e10bba2692326c29d05f6039422e861d054e270415c82bb1daa0a7422e861d054e249411c88990c99253e1a78ed8924b117430e82bb05720a9c4a78e27282210fc492494f85720aec0318ecf282210c44a749c1a2560bb24d0c32d0b491f0e3e19034931709941318e6c85f7117430e82b9054e262c9fc89a112222e9c13d929305f526fe0768b88934b258c10c49a1854e262c22e8b29053a489411c864f01a2332c963898d85060cca4c5c45d0c3a0a9c5d3845d0c3a0aec15c82a7124a0ae415d898b1da922662c785c31db2226475e498b854e219c21d8ed293031ce426b49258b563b3244cc357213a3a6a22ec2a905720a748d28899048e3e849fc8f9d124a474c89b94511f3e364c217845d061627c24bfc03f04ca174421884fa924b0a74153892505720aa444c93f91f3a0a748d282a71b2625fc6d88867087a10bc72192271f3d25fe21d886692ef300c32640cf8092033a492cc032256475a48fc3d30b4a1764231865092330c34a0a4909809245ea454c58b0b2e00623d7c4fd084d13ee2d690e4853b0a7415382b905520af415d88a912ee247c07a88a905520ae414e89091b7a4fe47ce84fb04ea09c47218f61124a1eba27dc2b91152247c4848dbd05524fe47ce8d29054e50249ec8d93087a10bc27d8e42921316f415c82a711324b2c30e89190026006c4bf89090c9925fe0458114923f22a415d82bd05520ae414e82a7123e25de7d38da51dae251455486250561251e80f90af0092331c423491f91520aa415c829d054e270c085827504e2242444c8e4327f2247c7ce49098cfe4b2c30e8b4b014a1682454c8a9057a0ae41538947121226ac6de8945155240cc81d868710821654a078441086a39bc87e9028921322a415e82a905720a747d38d931f4a4fe47ce843b27b2503c4bb827b12120ffca284977887609bc7b085d318f222144168c88928f22a415482b9054e2bc408586871b7a4fe46c98fa508763e72454c2b905760af476b8ed5054e22649658013115226ac7688ed3053a251c08a826f1d52174c4bb8b2b130231e44bf88810f1e1e6c345879f124e3b3a4c0c2b905763b4c21d87531d9925fe2e982a70572226415e82bb1dae26ac7688c7911021e6c3cf8ecf260243f24bbc2bd05720aec76b940f0876253e76685c5082e4cf42718ed906ae3a6a4a3c2a70572226415e82bb1dae4b2c578844122a2389a454c2a7138622a408a490985520ae46c98fa51c8625dc7cf47af84c600cc027807b0f5e20bc64448e386ca4dda2f7d0a7126d0a7e1798ba0853b17bc14e829f054e0fce5548625128a4d240ea429f8bde0a9c14e8aa90b1a0fcc15e829f1b7a39bc13f903b27b210fc455d1c1203d0a7614f811505390a7e15e829d054e17bc4d583f311560a7c9a48dbd128a2aa4484902f10821654312903321fa40a422e8aeb03aa09e214fc2bb057a17bc1f982a71dae4b2c30e80130036029414f88e30116251c33f85a0928f0af41f982bb1dae0a9c2f788e30b7a4f0a471c2a70bde0af41f982bb1dae4b2c00989ab053a22ac76a85af115209e4471940f0ce22caca288ecf26f22214416944719123b32471c3f3054e17bc965801300363b5445482790c3a0a7c7698017087610d47668ecf0b8a179c56093770b4a423c86e48a980c6) (ReplayFast.packedGroup 6 0xa9c13d827f040e3ae44778867011e1bb44c088e7257e004c01193ed06ae173a103c27b04fe03dc06583f100ca0a9c433864d05c226f207bc267040e032c07b8299053709e411c849d1cea3ba433d8a4081ef099c10380810106039416c88c907e20194153810f0f4a0fe404f88fd07424bf40e79273263e03dc28390c3053a158464e4299854e09bc599807f2675099e32a8267043a4512133c0cb040e1e94133827905c208f403282a705360a641f0429b85b223241f892bf0ae617241f5829b07c10e8642787ee84cf032c10387a50102039416c88c907e20194153826f07160bd459987730eda01fc335866712420e8410e813f04ce008c14c817307c60cbc4c484f90d51099e16c88c9054e09bc599807f12421db43b980e50102020c1f888fd12ae04cc13343a185b22324153826f166601fc49086670cd61db494f87a500ca0fac1f08989053220fc4f8857d0741195610387a50102039416c88c907e20194153810f013e231c1fc865511fa06f40e7896b026604fc098886f04f20b842b984ed0a1223ae3ca857e90df0b64464826f16661dcc03f826712411e9616c88c900ca0a9c44a91d7047a08e43d2876d00fe24844c9869d0d62358a32ac09f010643da1d0c3f101ca0b6446488fd026602040418065054e09bc59983eb0ee601fc33586671242255c4c486a88573020c069420784f6032c103864d05c209fc07283f100ca0a9c15c90cd07d60e841f042b985c20ae2326d1a528a2241a047ce75011e10fc475445d857a21ba186c989107e136c83e4207840e09ea133c6ed0d51081e0728119227246cc103830d04cd0e86383898086131b6c373815885370a6c4d242b9918e292a065ca1125ba0e8422e8279047608e411e8a11053a032c5c4830881970a9c16c88c90572187416f8cf101960a9c043864d0086298c1b484f70a062532325c8fb05520aec75b843b1d610e8622e8279047608e411e82a705b2232415c806501ca300c8eb80cb11e21cf4a29864b07c208741d0464b88ba09e415382d911920ae411e80e51806032c03288f10e7a514c56092d714220b6446482a708ba0ae48eb8065073623c41ee829d04f208f411c808307e2300c32585c501ca032c39e9453158229fc5318a410caa19f445f46558442421c32a4a7fa3ae0b64464810f1a2a2ca41df80d294c70aec9bf465585763b8c76d84311dcd117650892dd142209bc14e8065054e11741c588f10e6a1d0c479805900be195417383dd0736080c45f48f3a53e01940438b89002a010c5259305117e0cbc1cd88f294970fc44c04a1184f608ec11e827f053a0a9c50885c510f20b6446483f10c9628be30c898094230fc40328a11054e193c39a898094230b843368cd3055220ea184c64d0611281e5a582e888bb0a9c137845c93e3020404182d911920a641cd88fd0942342c28449e796661db43b980810106039416c88c907e24d9408788fd12ae04cc35443a187e20b7c1d0848f027e273e011817291e70aa415d88f2938f10b40e181b905f50e861d080a5091d27061d0813e937b231c4c0499d8e6a1cf40ac49818dc21bcc0ac494fa64e042a4a6c5a9139d251e0b0880a924b400421e900e923f18940ea491d83de080408c49119c823e5c21e8f92921315ac32848ab91fa24ac05548998ed21dec342439187224b8c81884312045221600b8955076121be43790451cf610c4742483b9c8a20ec7da8e46907710c42198e4a8b43258c37b4025804a168480b4827a17e5144640476f8bd224023b5c56b0ad2194215cc66b05711a664c993268d271e3c342807f121e1ac44c9464b934a192a326c30d14810c2e18591ca8bef15642ae870d27c116de3c6874a8adb09344b488ff027d11c600e897084cf08b4a088c2904ce292c556823904fe1e2c5ea837707ee058440e9073100e306c98385031841118e3b587610ded071e0e381bf027d0f3623191090aa5033e1e680ce88bb039460189c0806300c49c643cd980616aa1dfc0e507e2030c0c692c7081e247434b865310750ae63b9876500fe185c4a689890ded0a761868c0e84cf0f3455640cb87e2170c34c89810c9502262de861d0c99019614e82a705720aa415e82bb01123b5c7d3809f04ce019407280cb233e0bb4697807f24262154182c76d002e0104087808112aa255c1d740cb84ce0af415c808905763b5c1828947019609cc8198063085e40a2182c29d00ca099c15e82b9055202247d382bb1dae0a9c4a383bf260639bc2dd85dd05c2039407a809f1182046410e8305253642fc14d80d32232011c3888847075e16fc34e918e860b5144874902880cb099c15e82b9055202247d382bb1dae0a9c03289471222032e737843d2065019613382bd05720aa40448fa705763b5c14e82a700ca219c3318e29264e0c12032c2df08ba4c0c73783f120660194484901e80cb042404f85bb019626e403282711e5e1dbc7fa445d808209cc8c64267857a0ae404482bb1dae0a7416c82a720760994133929f1eea117407282ed00fe16dc855888108e215b445545b78e2e0c5473793052051117615c8089057a0aec76b845d207640cc21a8441205251c4737445d857a0ae4044829d05b2099c7ba82b9057a40ec2d7826505523e9c15d8ed7054e40cc33d9403122239ba133c2b901120af481d82a91f4e0aec76b809f053a)) (q (ReplayFast.packedGroup 6 0x19464b184008c9b2e8417c8afe8c97005c4c4874a8963011c258456da24215b4220843d1ffd15b672a843b1cbd121e243914081fb2bd45898b0b15d203f4587400b80161ebc09f4485932e15721f3d45726ed0f8e34e801882432f7c6228bb3024230ca185c49309090b061b881b10ec61dcc85042bd821e192a154c34d069e3d42151c45f12b506c6065837083531bd4118408f8b7a194203fc2a318721774a26406583520fc40d8807f003e023c03282a7244a198c30085fb0f261b7410c83e2849b0e6c198859d10a106c6154807f272906a6185807f80fe0af4914407f80fe0af40478065054e06a41f880e5259a467c33181b10b7a300c08a81170cb6093410e83e6836350f40d4c07f011e0b042de811526b60af403f811500c60a9c04792e7035206c49ec42c1854e0af403f8793022a1a24973892f24e906f62d291fd1255022657e86fd164d01fe03f86f5011d01fe16080e507e20af415388d1011e0194044864d043a02f40de80c30ada0bb48cf807e8adb177434b856c811303942de8c0325b20bb48eb88c7102a0222326c2c101ca0fc415e82a7011e0194326807f05da19548eb407f80fe484a326c77f21fd0b061538065058218ee0e4886e85830b0404785bd057a502433f82a711a202b48df8c990bf618ec4d286508c77023c15e94090cfe0fce30c81d485830af403283f3037a087450b82a7011e0af40568065237e326432682c1078e1a4a1f9c3f3011e16f415e94090cfe0a9c46880ad00ca46fc64c85fb0db218ec4d246d98b7a19fc1f386510e1e07521f9c2a725ca0af450b83f30d2746e416043f3854e0fcc047464b821a066447e43f987661c2c1fc44f1a37e32621f1c1ff07c50af615e808f0b7a0aa415389770c950af6278808f00ca0a9c349864b01ca3ae415e8273253e2ccc03f89210dd220ac4f8890722891a4e278808f054e0af4139864b166601fc49086e913cd19369a4864c857b0af43254655918e027c89881d48bfb19b446381d4857b023c37a827704720fc415484f100ca0a9c8d991390bfa19b417082bd1d962ef2326c8c7128a0752325c2a912310f3e170827685830b0415e8175079d19063fa8c99026517f630286dd0bfe08640ea83e70e161c3c19b45e5924a398227cc83f04310aa6303808e83ff0fb40ac81ff0ca906c615485e5085e23ea047c1b1011e1faa22ec9c10a7d0bce10192b08363023c0d8830a853f28cc90b41b191e61e4c22e80830102023c03285fd06ee0e2c37686d90c961a1c087810d1b7a4fe432087470afe1a2c1ff877b124e06c427887930d161a4c00c41b180ca0a9c9e3813f02ba023c6a381b102e6140c27c829f08ba01b40478065076a0bcc7728b8313aa19345df46938ef602f44b5895709421422325c8f30d0e23cc153808f08ba020c2fe86d90c9626ac59580650dda1904965863b26b248d401190a920de1a4c1ee8151117e0a7a325c08f0c960a7a36cc8f30f260a9c43e86868d271e4c0408a108c973ae422e92dd0c9517f6479879308ba02040478065054e477c13c8a9f0bfa1d0c34945fd854e23cc047845d01021e4c13c8a9f0db201941f181ff0bfa1a1a54fd1ab0dee1b2c1274a7f817a25aa15dc71128190aa615482bb1d65298e80482071afa361421d805294971e3c34242bd857a0aa47cc49cf832204fc09883b29153006c4e74767a07a09ea2f2c2a905763ac222ec08f061623cc343811511e6179410e8065054e06f448e8a270ece292c04788d11152092c71e8a630c82470422e8afe94c70a9c3c9887c949701942f281bd043a23cc13d827f045a003c111808f115223c61c584d090fb21f434545e591e61a1c2f2811490fb420443e45e5811e36f403285e511e60a9c1f583e111a21e3c32088c111521a2c4ba89410ee62a144784a11840e380421449bd83de080408845e5822a0a9c03292e50bca0f823bfc78f07d51796479808f00ca0a9c13d827f0716093c46f85e50efd23863b088e0929b162c8e0445d88ba023c15392b5055216545548e4883a708740e94907843a0f82479c08f12311176047845d055236f441d48c985de1342160c2bd24bd0a6639b8298849b1e3c12687350581093633182d911920fc431d878f0c821cd4065815880c3018412648f1a2a64cd2238c01b08e1213e50d814114d913262ae855909922f0a047c08f109e1a1a474c78d0999213e4278daf011d239e03d9173268d023e047922890df351c52d484f854e102c32748158cc60b6446483f10f26258c0ac47ef94da205457d47a585de093239fc19907a9130e26184b68da312dc26390568d9f186432ac70b0b4919360a384b688e3004423845cf91d21b442d2457399260afc21d8c9c897b1674151408fa8ae023a24ec98913250fe638785a487431c348bf42f5897a131c776429d826645da14dce9d1d4a12ec75042998e7e0562103c5a7085103de07b8f3d1c6e10cc7a140f781ee10fc2188e3281ef38c421c8f3281971b4c36785a4811f032c103829b0196081c75c808f01ee09bc1c58065054e454495f8867253e0b6446483f10dc21bb44c0807f0cce4c1449082a307361aa414c915b00ca0a9c17a83f111e622fc0e183c685330fac41f91ad0992105c45f4207811e03dc103827904762e22133c62302b1081e15380f7011e01041379404811f03dc06583f100ca) (q (ReplayFast.packedGroup 6 0x64448a429f853e01fc09082c9059623841f3888511820ec21f3c12100fe0b2c1f380c7144a1d4c14f8c0d07224a4c49393f4853f1bd414f47838f0a08348f9429f91c201fc09082c923a60b2c00b8643018e0f9c1bb879300321a2c330829f144a17dc281875314ea07c22fbc5f714a90a7e47983ac83e30e445d282f91609048603f81211b6620ac08a8dad01c21bd4a18868711c2197c0f8801712b20e34166878322bd07c60908115105636b403f863d0c864f141c6921904ea50c4470865f037a07c41f241ff8c862a1c42b81930ab507c603f8643024220ac31e8115071a09d44709219278a36b4a18865f037a249c128931d25ea1bb41da806d0a4a2d743cb837700ca03d40ce8dcb108a073428281f11d5607fc6248c4117c62ffc2b18c4e83ff0d5c2dc86ad185e000c74f41f1878607c43c2829f148907c65fa8bd7184e158c611412187ce04846298bdf14aa2adc3c289468243048403f82d702420e343708793022a01fc321821d16b6005c137808101062544166919f029627440f88d1d0a12342c4874121822a0e3413a8687024201fc32193c5071a09bc13a83b507ca1b841ff81ff27ea1db449387cd1b5a47da0ffc3e700da1bf437086ed00fe4b743218509279e22640ff81a1117e076c27641ff8f26009c45381fe91330f9c37e86ed14260ddc8d688bf06363aac1ab8b85170605fc3e087c5100620748a18bed253a317237ecc2b1492241c5554121871a01fc96e826f233e09d403683b507ce0ddc10e83d916b61bb437e8503279e2264755835702422e0c109817f0f821f14401881d22862fb462e892d180122665f98f5318562f4c9978c1e8dfb01fc37086ed043a2d6c1ec838d25ba18ac13a83b507ce0ddc28486030caa4fd449387cd1b5a13fc37e934f03a51bf60e685728cab0cbc68583308c0730ac60c8bf31ea61bf4356853483ff101c0ff45f798a62adc7bd8c3c8a431e14918438798562aac1c385208a6b1e1492891428a432aac91c8bf289e3483403f44a390ae14242aa8d0b09450f9e03f83e70c8a0fec1c64493815a13c444c4295852a26841d743e7871a0fec03f85f70592190c0638535002e0e3430386ed0c0609ec1f38d1b048e181c13d83e723a615c403293f51182238446f83b11382080c69185210926235c1e6460380fe031405f8081021e04349fa877b0ca917de29a807f0bee0b5a1e6c9771cd507c603f863d002e254489981d713a20f3466a81f08bef0e34303807f0c8614d400b857106ee0ffc9fa811510c236b43e692190032238432f8081059a18e430185f70a42124c3c188ab9456444a3c1c01705260ebc19688fc8c07005c10e81d713a222c42a94535871a14d403f82cb07f514d61c68607022a0e341bb806d076a0ffc1fd862b0a6a4bdc2b888ed1d5a2e0c3c18d91242e25ec0b081630a06258229ac07f0c060fec9e293f51b5a23841ff80830f260ed4543853507ca47f41d988ab03b64bec5bc93128a6b15c403f821d22c624ac685850916f24aa224fc5250926127c29a49e79d5a1e0c6ff885904362a6c5448a95166a2a624eac0a50549246e82b86d120a212da29ac5710a69244e907807e91b3005c1da891312364fc446c49c19f7e15624cbc07f14c22d1c1684977a06e4bcc8124535823e14cc29a8aba92d74b9c987870d08ad22c64588192924b46f4345869711bd242611c919e80ff019403f892512121a64569496594ce062456b46998c0e1a621ddd1df0f1e22641dd46998f1e1a2c4b2868687774c540588699077626224b2c65f132625943a18016928b45b491391fe928310dc7fc490980fe0194484860715a524ee46f805d04fd24264848223124a1a1c643869285df08b400782230f26092434388e116aa1a4c17786f70d3a375a484c93b124a09e4484493b8c0e24222e7c5cf02b11a5e116800f00ba230434b49258dea118248cc27b0719242603f88d180ca2b4a3eacb75065d05ee032817a837b06f411383b2804b03dc1a880248f9f094c13182611c751c661298f6a873f0e7c198469184c21f5203fc07f07de09443c986cb08c218042fd890907761a443e7876d0cc619fc08a864b1182289c4a287191312243c87c81cf07c20ca4a2047cf80fe1b2c1f78909077611842fd860104a223444d246918d960fbc1dd85fb0c021e4c973930f123226944c48967121e192c3318e8f124e24bc87c8691150a0f842a887cf0a1124263c9825100fe118448485fb21fe249408a894108c201fc4928a270dea3ec2492c25100fe118448487930d1243fc36592e7261e3a3c37a837326c6257a484c6010d961e4c1f7890892331e4c36583ef0ad619fc2fd860125ce4c3c4ad865108be123c9f191d3049646e45c344618f26118203fc25100fe01948cf928488c301940bd868a80ff1e4c111824923a6198ca1e8c03237a4284328807e88872d6c68d844323dd0f361e6916682fb058c0be84610f81241e3c293ac919b23341f544ada62612b415d48fb801e0bba479c329071921f60cb851c90a339ac13490368feb0fbc47f802b027e04d41ba419380564f040c947eb915204fa3d7c5590eff141c2ad470f832e51e22cfca6b14322c242cf8b048db338f457f46938f262d5400c85c30ded0bee1e382fa8a5f49f464c42ab8556312c61e852f156d196e3318e8e8cab255c01581331275) (ReplayFast.packedGroup 6 0x2be45358a1905ee24f2059d3e30fe900661b8807f035218f40b680fd0d9600643c980b30e9e1a2c8de8115144e198488e837513323204326437182da03f4365801901664f8c8dc80fd0d961e4c00c80b30d161f3432d837483531a1c0b6c0fd016606a40b68a2723721f320d4c0fd003206a2151c371129623fa0d8c1b104460db2058c2652061006603f822701fa1e4c00c86890d0e1804487832b0d3a0ca434780b10cba50b4a1e93ff219602cc03286710736031c8df911d195e296c16783b507ca1c54a1185250546230429185550966140ca3f86f50972146e1549320897312e48898c0d12222fa42f286130b721abc447863089730e145c142a380321e4c34482270d0e1804487807f016650f432e80fd06520e6c37a82a28737045428d82d086cf0e9416742ef8972130c82a42a380fe02fc11380c511fe0fbc1b388a281970b441cd82d6811301fc29382d0803303f41f7807f0c7a0064330879303e21a2a00cc01901fa0fbc03f863d03e2022416491d3017e089c06288ff0c86032c05982ef06e5006607e83ef00fe18f400c81f18f26089c33f82a2803301fc04480c5018e03f43d0836506ee0b2c16491d30166190c113863d0196191431580190b2e1a9c194869d129207c471e855683e3017c9b791c10a1213b429285211f0e279c51581f08a43167c1f1ca2b07210d9e113810f021a0174359813e811301fc31e822701fa0fbc04486610f26117c4ad868a811301fc07e808906ce18f4113864301960f8c435436780fe190c113863d01960fbc33f868108be1f344ac85dd06e5022603f864301fa089c31e80cb07de02244ad86a50409022604480fd06ca467c03f8643022a1e4c11380b301fa01fc97382cd22be0e9c194890f0999022608a807f01664b9c9e0933725ba0ed407e879306ca0d9c1bb86430c8a18ac11383ef1b5a0064470868b0d4e0ca434e93050a460f9410e848b0b2245c429280891f0e2e0c209821318a6312c37d852081132bfc7558357170a2e0c8898213164e022429040b381fa0e2c05942c18f9a2d545a440b381fa01fc1fd863d0c8602cc06280bf05961c8c00b8959019609044af40b381fa0fec08a89090166477c03f88d904822564321863d01961f34160869d20312366484811504f202ce03f86430c7a02cc3e6836d06e6089c06547199296257a359c1351229134e8df827e845f0c740c1872881fb03f4090807f0776515c11743bb8c0e19141dd422f81fa0484303822f04fe181c3c98121021e128e4928278845f048407e8607045e4c9c251893b04f9128e07e81210c0e477c1178793016202041278278845f03f4090860704fe03f403f81210c0e477c362901900fe1b141ff87930f9a2a1c35984d281fb185447680fd0bf6180411783f1259a198c38c89a4845f23b48b5812100fe03f4322822f0f9e1ba43c790cb11b2259c7c48749076a14948898b12845f01fc07e88ed0dd23e0436e822f0c02031c322878f2196043c0868a8127fe20fc3ea930f0946243a46cc8d9124508be08a88ed00fe03f4322935b045e3ee2476c07f1ce203f2453c2631ca50a5600b82950761092609a813e81fb01fc07e87930492474c33191c7133d209612c800e849309248d883830491096e007825b18e90926412824922d603f409087cf114e01fa46bc1230c99209607e824900fe45ac8df80c7024246e402f864d0246155a07ec0fd02291fbe3f78b168e3301fc14891d281fb01fc07e82d7049203f400b807f0c7a19fc34088610242256c374845f211903f607e8615870646c2293c7cd168e1a2207ec24926b603f41178248853f4bdc589422f8c2a467c32683b50c2a04843c990cb244e08bc091c6910e3210bc41240fd8246092443087cd00fe1a0433f8615233e17ec14f8b2b244e0e0c07e429f8bf6218403f86430c7a374c68d896b1b860812117c29f1625048e124807f0d0219fc321863d0c2a17ec117812307ca245c32841239b5a21843e6807f233e08745b2812301fb193448b80fd0a4e2562117c24900fe1a0433f86430c7a235c117865091af092430a935b0bf60f9434dc1210e321a446d68861233e01fc10e8b6502462094217864c8493092444c869a914f031c2ab489980fe048434382cb0592005c5aa87930dee453c349488586f224320cac023032a2b12435c7930ded1a6e090807f04921e4c34d801705ae18f432185a1002e23846d689750d3a0eba34dc687049201fc32193c500fe190c3c9812116aa23846d6868b0dee0ecc8a988a70665146e97382a48827444c292886a853f104c585424980fe1e4c1248685235e197414f80c7193d0a7e3c98685235e01fc16b82d107ca29f410e92e7132d09263c9812100fe18f4321829f018e02fc16582c9002e474c2d086ab002e1e4c124868b12ea2e6432f866112a61a6c3598a2b0aba146c5898b1715f60aac10d8d6c89a74e9c6d585090b2e43f427f429f8f26048403f91bd16aa238408a86f7053e0f94973915e853f36b443087cd022a01fc31e848b22c645c463d81d309ba134c81541218dea0484738807e82430a7c090838d0dea1d4e3cb8221263a01fc06280bf018e50c434388e1124a1984165801704f60204086895703fd0be617c83910ea621167c3826504a632ac2178f848ea729a453942f994d60be4545429f8dea1a1c37a829e87cf)))) (q (q (ReplayFast.packedGroup 6 0x33b42e293d3064242b477789212889112696b947b0cd211244c988851209175e04583510bae0234973869b00c611545ae886a8baf0d440318689011a0d4432680630bae0d4435948998b7a4b649e8947a90e718e41688e2a8ebb1d7422b461f80c64b5c0a942678c3e099a2ebc38d07de022c1a88063011a175c435c32125ae02ea3ccc17b23ae0bf2344d2d70641175e4158c7b0c3e188c4c0447b865e3272154d123140211ec61a40bb8ac2175a045c35100c6022c04686f510c236b43e6848b0dd221ac28d408b80c60d4405d83770d12011499e808b1b0e023499b899300b22e6407a82a88d1302344308dad0f9a122c05d81a500c61a241a68b848d1302ec031808d15aa0d44326c8730d1102ee1a8864d113202ec022933d01164cdc85484c727de163c3cc8c9c9133018c1a8886b914601c2326d2dd0175131e0bd847105f902ee0318351011a228c05d84bfa012226205dc35100c6023499b88611b5a1f3424588a3071a1bb443585050a0e20ac072864d15ce3aac5c284bf098e02ec824486b8dda0d44031808d10c236b43e6848b114601b443585031195234e10e8e769197167c32d8681028e2e12245d33709160232451cad510e6228a458c42f1e85228e2b0859e913301947fd900d111f09948ea487390560394190486b871a32741b28f8710ad21662d793bc90af196c58991b7161d11ce1a8808d0f9a1bd42de86090bba3ec430a42a9905611cc9f782a8891745c424581a0817702ec8bb4853a79e4d9c3348840904b27145bb47f5a14e26023f9ca7d07451fc610c899d002d1fbe35b82188f5f11ac23492d703da07ec5a3479981960cd23c1c6250c420c221ebc6e707ad1d766d692c508dd1d4e32385a08c6f00fc31b47258d3600a2391c78d0b411bee3c6874c8bdf357c2f746bf82f6475a28bc9530a2e0562359d0090b3d0bc60bd897105e11a6e2ca858d0c111a263f883890b951a065868313187d0e8e0ac8b330745196e52b8313143519365e08aec8c6f00dc01d8e9c8c63306c1898b028c3306344ea45efa77e521c9c245e58eda1aa443445d7a00630322cfcaff0b230c4c607454b954a2aac3cc8ac68a4f0a5446e45218626314228ac1ef03a113c65d68301187d12e6383915e89472ae4628885918a9110e2c5946a8803167443943fb802a46121a8c01901190c1e1838351067a3c321f1c065173d026644d87f301310f5e36d856b12f907ae0f581d087ab0a5435f439f8f2610021cdc3d70e49008614a802086eb038447b428985660a220a5c01702950936162824c86e319fc2f7432b8c3218da05dc6a701750ca6032935486330a5449442fb852a242a17cc0650631096e412825a85ef1a941cf42c18f222932157c06511a50a56966801e83ff08b447d41bd8aca452a0d7c21314b9066e16182ae82db24fc5894121992236d207ec35106a63c7a059c02b0113064414a407f8fde2c4a00cc07f016619141fd80190442022408c807f01662a046d98e710bae1ba432291bb0f2e432c071916d144e197498e88531442152c2a791ad01fa0484300864d02da50b492b416d8c2a235c2d48b0c81fb1bd41b9408980fe02cc32283fb00fe00640598a810ef639c40448221263a153c05f85410dd23e048dc933703360f1a044c01900fe02cc3228db304421e5c7de80888167006498e852504421e5c03f816d28621a1c470877b0cc2197c32e86430e9e02cc08a81191182289c48992b5018e031416480e3037a005c64089751162156c42b831b129204843a98d4101f902ce03f801902da1a1c32194310cba197c33088e1263a1e5c0d780c7018a02fc165801701661d4c040894903fd02ce00c807f02da1a1c0d782cb018e02b4a188661260a1d3c315865f263a14946d98221237602cc090889917320be4515839116121e0c57c40b3803236cc110816d2862197c8dd807f0d0e190c3cb81af0596005c4ba8661021a02fc06280c7260a1d3c5aa80b306520f8c32641af803205b41108797035e0b0409084a28583006441580e100fe1a1c32187970582089c4ba832b11f906be03f801902da1a1ca18865d1056038402c8661260a1d3c321865f11c22d546d982210f2e019480991710a0e4c3c4ba82f7024218540d742f78f9a03d41ba8329285a1a748af83e5033a193475588450b72286c5868003028e0a6a0d7ca630c9905b600c931d00fe141c2fd86dd0c0206bc0b684f1123a045400b8205018e1c342ad416d80fe06bc00c874f0c021b742fd85070c0e4c74987933702da02b4063907b0ab63264386820482db01fc0d7860700320884973863d261e256c99b86f51b6617ec8dd86dd0cfe1d3c0b6836f0dd21804283931d0f2e21846d6820509ce0f5438687af0c2a16a434d8b0c835f00643038221088618042fd85071b664c7403f8f0327fe19740d781150232230406380c5223a156c291942d0eba06f45f541af80323c0c3bd82210c0e110c4a286f51b6617ec8dd86e90dba141c282931d00fe01b49ad9337035e031c062810d20f6156c86482fb0a2a185446b85a9163e2c6450e8af714de2c0c10688ca835f01fc00c931d0c0e08842218f0326b64cdc987865d128a1bd46d985fb2376149441587cd12563ec44db82d707b2185446b8a1b162e29b40d4c785035d05b600c879700fe089c4ac845f18e202b443040fd9612) (ReplayFast.packedGroup 6 0x261c1c592a50d5107460fa81ed03a12366116800e91af23c413d48cb8eba421468848a39cfa110482d467f8802215c33f445da06239a4979902281df117427640eb81d603ba439c017291a053c4b44857996242246074851a0e2413c21f8e8c908b1034825467f85ea2f943e74351881a0d4433f47ed8eca3f421a8c40d06a11d8e3b18ef68f9f1124598476f8e6615a42aa94770a451dae0098d0885173cd474e828b1df912ee826906b097641c2352cc1b062e27ca34ec0170c8e1a4e480874c8cff3f2c1a290208ca34a9484e86a525b513de00b86470ca1139e27b84e68ca31d343b6876e8917122c32845b98b7616e42d7905a88fb30c4626847d13f919463288c1d154e14c460b465190a2103480d463d8e0e15ba257c4af21be44d219ec33d0fd9168686f92b28a2310042ad90df066111760ed89d888930d4c59b433d86a60cf47f642f588921f0a14dc93920a63d5425d8f3c83e31c3429141a585360bd45ce8ee0807b394c0808ec0806b00f401a8e2e82db24043a540d19f761172047c08f02da09f406887970d1619840f881a484b7141421341f18a0a29d2068c08f0ada21cc047c27701a216840b68019003e228c3cb867f01a217ec047863d03e22112047c6dd0b4216f404740d182da228c2de867f0f2e006400f85fb01a2109412d83e3150218f44c1865103e2056473c85050a0e1c3450189f913da27a44fd851113f903460b688a300321a4c05685bd0cfe1e5c00c80d124fe072c36e8c990ed51a4e16491370241096e212825b137516861f7861489f72e4427d8155038215fa230c06521cd097e4f782ff174105b600c87cf04fa05b430a8fb103f638a4090416d8f9e118442b94170c7a006400f87930c86168413e868b0ada1a4c330825f0d3a05b41659082840f142410384fe88c31f3c23048578f9e1a1a0d2cc8103491ace2108508874f0e9c35947cf8f9e0fbc73c8fb10d9605a442b867f1145215e3c98019003e0e7c27547cf8c02181c3c98019003e1854451867f0f9e232c89b861d0ca22ca442b48cb8c0e00646da48a38c0e0064a1e812091330064090408f8432023a442c4f714e9023e2b5808e90ef00644dd487384fa505c57f486b803227ba12fd41704fa097a42bc42500321f3c4dd45ef815217ba27dc1cb2401097e00c867104be26ec42b84fb020639546308e3a89f73894761803509f63a9a42bce5f02063b2227dc5d31d9213ec761425f84be40347fd8f6f18c23b1a35ec6b50d7a1692060c0c901821c62422ce790c29139e27384a88f330d3c19c8e508ab30aec2ac4783829a24c23aec9b9062e2c1a359c6250e251a26110811286e751441b9466582620cca2f1c6891f8d162611285890cc910968ab8fb686e708cc2128d0d0bc60dca348c3531fe51a261a290108ccb1b8c36b821909ae282219ac1310669196e1db83cb17fd187e365861e8c633f6c7eb84311fc9187e490839c8bef30441e88aa28a97137c98d44c788fe17da25fc3c90a95122e60e83d1154d11261a98e4c880715ac01443fba09e0d147eb439d87f608620a4c149028e283a1b3c7c5061d0d461a9833d1fb107ae1e48402824707cc0f5405b811a006402d83f10641021618f805b810a46e402d808d00820494042808d024646e49ad80190082361c03683511732131c063848a86a30214046810f024646e41e38085011a46e49fc8019266e131c8e0858f0dc20e341b393e2837f1e549ea857e82470214046810f23720f1c0868019073a1414283835100de1bd4374829d010a01046c391b900b63ec4046810f0f2a15fc0df850700be006403684490c2a048c2d484be86a30214046810f23720f1c1ce87950afe06fc29285070302016c02f80411b0e02b403683511f622e643188af3143229ac0d68b0286a30234042839d06ee043c8dc83c70f2a15fc0df85250a0e060402f80190082361c056806d06a2211430f464d88d651ec33288768c3f196c58681ad14d90e76042808d2372017c0208d8700da0e74063861f0dea0064245886b0d21187e04291b900b6017c0208d8706a2187c7d886318c2a402230fc0852372017c046835106ee01046c38845003201b430f886b10ad187e04291b900be0234281801910d6232a1cec085011a46e400c84c686cf0cd41ce83668baf005c0e4947485fb006417e817b166512de1f78131255d0926638813182620922177c91b096e1314177435186a2167a245c65b162a122c53645278e5a07fc48244bf943a2c84537848b8f124eb2224c1a5089111ce3c1897c88ab03fc1328c8287f7091420342f18b5e4924115426180ca0994206408b84ce115a042c351011611cc042848b01520b443cc4085811611cc130835107f6021402282f105a2189c22a448b84c202346d680451b7e022c939930f266e4cec95684cb125616343ae845288e74b741304455810a187c22a44498b5218c2130c0630a4e122c239808b0c36122c1bb835100c6098425f87cd0892374a2e8c78d0ded122e24580630a4f022c1a8832125ae21ca245c48b06a2022c04688991ba512fe042861f2781122e0318527097e0e34376808d1b5a1f341f780630a4e1744755848b06ae2e122e8c5d7209a410476d85af04ca174452f45d780ca47547c382651e8a0d941a28fe48a4f175c6df83510d1202346d685d7008a022c1a888730a4e)) (q (ReplayFast.packedGroup 6 0x512257c4af058e029c64082fb09a9137673f8e87086239ca257c6f5095d13561238152899f2144451843b087a3a5a257c0a7095e133c640815308360ddc1c585070a0a26b44f581f913c6084c0b090f285f7469417d44cf895e029c64084278a0a03c683a80ed01e2109a257c0a70dda4a4c658835310a10bee17d94510b16507a053c6f5014d12b679b8357209d12a60f6857e89172e5c5cd8bbb0ac62ee2224c4dd235a0bd2059c017270a02a4059440f89aa1aa21fecd3727090f0e64e88b325660aaa1cece3d06ca4e7a172cdd50ade0b943ea435189a209ea1a0c1db05dd0cfe46282e683770cfc7939035068e3f32058c02307f9029e0588341014e141c41240a783760b2c08a80a6849f30b41808ba8814f238427289dd03760b1c8d283411aa208ec2148239080202c41538377014e0f6410f85070f2a14146e5857f09520f0c0e68448814f0b1c8d2823908020f94283850502aa029c25684a905de301a053c57d0ab6029c15d81391785090e5e48a02814f4f0445480a68377090c0dd86d8848709ec0ddc1bb06820a1c116800f048506ee0dd83410162093c1a882211aa246ea1a8c24f0376054a191c40f0549093e0dd834101620a9c1288323044204540638d510d2e093c1b289d902aa12cc1a84323837627720ebc1d722ce27520ddc1bb016244e427241bb845a003c1a08287048602c411c879506820a9c0dd8507073a440c0aa8323095e1684177848a873b02c411c8795045a003c1a086e10ad6141c164828d05c215bc4c083231b8e1004389432382aa27620ddc0b104721e5411d8341054e141c282857d158244e40dd82cd09f61004191885d0952133a191c51113b106ee116800f051a0b8416f856f13b205540dd832286830d041ce82cb022a13921cec3410162191c36c86e10dda14141c6836515ce2b041f78507002e0e7430f876d05ca1fb435485410afa14aa27bc639227d13963ae8311062627d21ebd1a5277e263a1a0c0b10f22191c1eb82cb058e1d1c3a1873507be09ec0ff8223130e0d0408a825e86830bec28381551c46045435282ef0d4e32740ee810906810f5e05883d709ca1bb48f0827b0f2213dc98d869d0e9a4e6c65682410a0346844ec44f7a3c209ec116800f0f2215f439981ff0716235c47a88c1171913961eb827b045a003c16480170c7e191c05882a705f608f448085070a0a1bb44d286fb05ca153c2a0857d235a44e429584cf8d4a112614d8e3525e6112433d8500889341841ab8f4087af0f5c22444bf93de0c5c6074449822a27721ebc3f10c7e191c13d83d70599092e17784f0816302c4164811504950f5e112823d05c22692125c9dd0b3e02c414683f10c3a0b1c13d823d05c2092c5bb867e8497187411286471349091e13d838b26ed06560a7878282b7032401540b1832a0b2c00b80b1018e2384116815b001e090c12382cb002e08b4007815b0486031c15a81b7025a0eac33f415b818e0b2c0ad86ed048f23c4107d08505e9056e116800f0c8e0b2c15a81cb025e04a40a693b10a121bb437d8abd09fd04d61b28dd4816323840ad84011aa206541658017054e08b40078243041e02c44ec8365230e18bc00e8135049e0ec43b691d6841f17dc056813d008e46b460687a10f160cf497681af18222a8c0f1820e848735441eb8824816317dc6a88b8d0162092a0adc8e1048e0654121815b06ca13dc6ea88c12619056e16586ed232e23cc4ec86470596005c52d8155235a133c272812b0ec6056c26485e7116a02ec22442438596469412183650dda1bcc1c6823d0d3a46b425f82f48487469431f82cb002e465c47980bf018a475c25f85e104861af43e744f7971a4e6c9e588f288bb26bc0628915032e04cc2aa82ef06022a3a123c1950596005c12380bf018a13dc4708ae708ba4ec40aa85090dda0e2c329937709fe12bc4ec445d854e065416584f706ee238412386ed0a062b0422e88c122d2250c889852509da44d44ec445d94b6137c267812b02b622d405d845c89ef065412380c5017e18fc32382cb002e0a9c1bb91a5112a475c2f082430d7a1fb417d852508ba444c45c42438c8e005c490824304761bb40c942438c8e005c490838d0dda090c0c94247832a0b2c15389dd01630b648d29085048e02c47d18e69206240b401985af0f710d565d9830118a1065608a81948683077464982bf192a09b402888e6832b1bb40ca82a706aa0d0413d86a513ba46948429451193a04e425d81a51c6a16e49798f07028e3d021aac2cd076a0654315815507be0f644ee8377234a421497b86028683054c8d288ca83271c043f681930aa90bee8d2945105f65084173433f867e3c241aa8fe6867f0cfc1a08f508993261c48086a8861713dc39986a9130e21a420341958dda1ad420082cd13ba007c15391a51196421413d823b0472140c37986e1032a0f643178c9d07e225bc4e34195a34a232c13d823907e20f9418588dd099228d40ca85168617469425984df099e4c4c8428d110616211246ec4ed03b623b235ac01f0c8e18fc46e86b50e5a1ce435e81ff05f6277247bc551132123ce4d88317135d237646e82cd0e8e0f6c276913511db23b4478d1a513b923b68428c9c91bb133c16687350e7a0f6c1ef82030dc2237447081ff0497093c1c5824a91c338f413d8afe91bb007c8d2853d1196) (q (ReplayFast.packedGroup 6 0x9441c5815705ee1fd4198400b839a0a2c12d82cb0f9a21841da8041010a002c1bb80b11d560e2c370857303b60bdc27f8981067e141c276852506ae2e1454e911318be29940d48ac68163002c12d81cd05960ed4053804104de02140368377071608a40ed80b10a0e0bcc27640b1849e283414d80b1034a1ab4256845520c10736145825b05961f340538083010a002c1859163039a03841c386f30dc24c6c1b44387829a0a1c47e4369a67e4b22185c28b04b60b2c6d682c7014e020c128808500160f940aa87a1076612cc3b0876d0a9651ec05d830a867f275c284425b810a096c0208a0485e7149488986fc85170e2c14542bf86662762145c041014e0214005806d06ee277475589eb048626b41ab83450d5a05fc4f087c10a06200c94e89e28453094415381579926325411482be81df4ac40e181b9078d0106053826f00820b1c44a82e700b24ac404280ef07b20e2c1a0832f117e324c64e867b181d03be005804107ca0e3c053826f058e22541738059256203a416585b904a2021415380ef1d5618dc11587df1072357c1ab8b8506d20a2a077c0a704de01041638895097d0106053826f01de0104164833f112a0d02077c0a704de4a7c042800b059a0a3407791e907160d0419787cf13b24214021815681df0a04137929f06ee0bcc072882b14560e441c3838b07ea0ff44ec80ef0caa14221fed2a501761f3a1fac3770a4a22aa179c2f307160d041e1c32f13b10da621d88b08683005474a420f851e23f20c9d29f041d03ae20684ac8163069477a868d0535021600580eb0c2e2ddc07580850016029c9828b650bbe4da41e183770a0a140c058411f817e0af2075c00b023e03ac053411f810a029c02f800b023e14149b3858b03250c2e1538a3107f5047e053808500be002c1bb8d5126d210a4215850316ca02c60aa855d05de360c60384c7023e15744594085814e017c0438043002a02140058d51080210ac376838b0a0a0ccc05842e387da0cba0cbc19703e1083e27b86ba832735449ae85f881d7017c6a888250167140c21540b190ae3272005c193041e03ac3768eab001612bc3a380b28017029c042819301d6083c00586ed1d560d141c580810ef61db43b287730162158412d863105961d1c1ed81db254a1f34276820684b73aac059c353072102c6042838b0dda0204041826f0c8e1d943b98b6501ce19a423582e301620b2c05f810f116a005c3f689570a260c2a058c64701661d1c1ed88bf065e4acc05840b38cda005c05940eb841e029c04280810106002c3bd8773032601b41bb85df260a0f0c9b4940116ca1bb41c585050a060b8c2a082ef149e2f6461f84f51879002e1078647014e1b84376808504de020c040800b0a9e096c2f480eb23c20d04430400b814e0214107808304de1bb43708647001617a4075820110c2458c1a0c0ad19320b8e25480270341002e376820f0326145c053808504de2ccc04080830dda1b843c6863f0c8e2604267899d0fe21c1c382800b0a06214c1fe93730599002e00b85090d66139c27e856105c6031c087810d024a002c22e87c285c736b48af948d0fba092a107c01f0326029c0368377010a4544128826f041e0da41c586ed0a0a141c1e191e11d564dc40aa82e313c627ac4d681630d860d1410992b885c70a9c2dc863704561f9443f8eab0eca1dcc32387151abe2484548868f05c61abc3a38341117d0f0e2ef936686d3083c0538085032632c41c586ed06d23aac1ab8353068a2e141c8863100860f7c3d043698ee6007c323805f0bbe021c9b480150086132419783db05e9083e053808504de007c31f864700da0ddc107896307161bb4282850706d203ac1f883ed13c627ac4d681f902fe1f04401892d13b62ff21b4d15100be03c49b38b89010e165c1b48015008645dc17789e0841f029c042826f0326007c31f86471962258c1c586ed041e03ac0298df708623722107c78d1962454402f8b89010e0054021820f06d20f0c1ed832f0ae50f0e25c874c86d318fc32383f4841f017c323863f003e258c1f883691586236c267899d0a0607441e14193897e1e340538085010602040c98221080e1db437684490596031c05f820e8893064c25f8e3f1409101e25f80a70a560212107c10d0e9a46b44ab89d883272814053820f097e02144b6826f080e1bb43b686470102020c3c6889501ca4a7c49082c7051e458c3a6819301761122203c6470c7e25b44b18407134a262443080c70a210b8e335876d0c8e1d34166857d05c60a3490387d5099103ae20387f081671db433482cd016611ac3d7808901d512a632390a50f421322107c0a700be083c25485df144512a610780a700be12a412d854f96ba210416093728953083c053863f0c8e018c13784a8841f029c10793050cda28122a0c7470ede155400b8196841f083c05380630a5709bc295451784021dc44309163015a0b2c64c91ad0df5083e053820f260a19b44ee420f814e370c02f80630a2e2774137899d253e021c3768043041d0fd63a383f5099f1d1c00b84ce89531e4400f851713ba133c25482ec8a572ccc502451787e22772267c7330e76173c2d39366814f1bd405344af8f224c6a053c4af022a0b2c05392930dda0d4c2674511815a32646388a5b025e132227dc03300f1139617d9376895f1bd425744d584e2) (ReplayFast.packedGroup 6 0x296c281812b025e141c10182a7059e09ec0a88ac128f6114c12040a7850a011c06982a714b604bc3d081550a0e12cc1c5825100320b1413d84e51902029c3c688d5116a02ec1fd82610615029e6408285008e034c16282a714b604bc3d080f507ca029c2678c0d2626446424f84c6857f06a42718154852705c4607424d84423eb211fd1ad0ea1081e13d806528a232045ab41dd88fe2d5a0d4c6f5003904e600b879102d904d60328b7d172503ae168801901960a4c1468acb0cde0e8a018c019049a22542ac40258f1a158c31e85b6803b045400e8025018e087400c80f504f6230451391b3181203ac1c5878d048e00c41bd925500ca15bc0ee40eba3c20f7409a857c804b006400e80c7043a09ec8d980eb02720adc9bb858b2382009209cc0eb04f60d944ec40eb803a08748d9827b0032031c32780f5039e0e2c12385df238232042f0813905de13b460340318b3236f42db401d803a0e2c075803125ca351c0d4827b0f1a081c28088f4840f09ec00c823d06760a0c15f41a99a8e230402480d3013e45a41e140eb803a00c41f08707006b05ec4c04031806209ec00e80190f1a00d40758041059e16dc19d8703047a1c1c65740eb8c061d4426d8484806b1e341c588c104f6088489c86171192165430187071dfd00c613d8223144e0074153825100320b2c16283db00620d9409c8d230c5e04d417b878d0b3a163c350913923ae19b41868cd30176320410384b301d500c6162827b071603d427285e0803b00c400e823f25ca351c1c586f306660cbc171870b118205441d8403184f608fc09c83652432007400c80f50de606a41728dd511c60bd41e68041190202ec2fb845b108e422c0188035090d0f3600c80bb255a4c4c45a42e584f60064072823d05ca0b3c020840107a90b9613d823b06ca0544146856e835323041108507227215fc172855b0e22232200ec3eb047e09ec1b282f70272289c46083b5015a0ddc00c86f30dc226040ff86170352238c46f84ff003a461c85388b50a82522429284db1902059c551911323ea29220d4c3e5017e0b1400c91a50cce1aec4ca81a90c5a02ec459423f803208fc301864e847f08fc4ec4241879a32042fb423f81ea173c1f583e5054e2304162827b05760ecc111823f04821d8448a83f90e4217242fa84cb0ab64c6c30f45cf87d60a9c46082c504f60f9437982bb0766173c9bb8637044219062838ba28c6f03d4267861f8c5a131a30bc22122720ada301c0190e9e01022fcc5c5008117a68898b6088ff2dbc23f8b7080cf019c0b941718f1206ba052cae302e2029409f45e396d22db42968b728bc301940ee45df8b161724a0584d08b9f1db446391d68b9719d417c41dd83ba324c3dd8c948b73006405d445f803228121d3c45f074e05622d3c01902f62ccc2d041c580ca00640e245a180ca4e5c5b841679466291c0b38a3c8b3f301c5228aa317de2f3460582091091121624285548a5f02b4297457d80ca2d9c64e43518d361cac2de92d90e4a258c2b442b791820d42012c065004a0ada2b1c7650eda1d2a2aec92106110cee00b85c902d90a7e98b85cb053d00c680e8f21203e405c0188e6485571dc40fb851f055636046ae833b1c2511763a0845c869f158c2ae834f0f320ce421e8fd88abb2fa42ae8345085e3f0a2b1cbd10bc512ae25590dc897b2dbc5a0884314f50e9633787f0866b005c48086fa814b02941d284bd0669156609885588ac303c41eb455d928239522acc665214e0b8a2a7c04105a115260fb81f502622b622a0d31311c9131e2a484c70f7615022a4d077068a3faa2a0cfdd068a418a29ec64f08861a4a29dc2c514c114ae29d8ab28a3b072465645118f26144228bc239253d144e0bd810b07e20562171c2e30f7d114e31684530a3901868e2806105d11446596868a89ef1b4c29e44e789ce1d7a27acfdf13fd139e18b8a0a899f15641f244c79d260d1472744c38c8a1d0c04244bb9312258c29e40898046022415244b994ae12b618b89a881470a944ea80a30fd512a641189fe856b053415a447b8c7e269222ec63f0e761d4a006c59500190e1e969828a831f063c2a44369870e14941b44449818e234a214c227116d102600f80191309101e00f801912e50c362cb830c87fb009c32043f5821a26fa1dfc0bd077d0f1e163810a860b04341824125808e0492006c22500190ea63c6864a870f102436843698812130a1a4c28b0f42423219fc76b03162742198c14f029a00aa05bc0b716e10c9e30e8d13246908ce11c82328617413425d840c856b08b400782b485170a2c07e832685e70bcc1a783a885e71a441d4429ba10a146a145c34d06920d3c798425b86660224198424f8b8a08a620a88f68157062c05541dba17e11ac334842a82af17140d24085808202140ab8153071617146a8933b21521bd43b3415787e2010404285c5275e3554517408580821714208850700821714854801502ae02141ed885703b6054c1c5847a83b701042e290a9002a007c31f89630822055c39a83db0f1a14f426584c9065e0e2c03841cd94060c5c62a41a99a860f920abc0410b8a055c0d2c5070821055e04280b082a30e2c13d82e111bd02c642b82f4814f1e840a883e502562042042d45d00831bd4005c0a700b61bb41458041010a0a9c12d82cb039a002c1ec8b6510c2))))) (q (q (q (ReplayFast.packedGroup 6 0x5c8f08987126e462c2ed85690a12425c27f4267876e4a9a130c3df04c207641258351277509860fb8514845346648df85c10451093e9fc824e849b0324856424b8c8a092654083df002e158c32e865f131109060ec82d50ed60a9211fc5c10289089e1db8bf68437006435f85a083e309e402d41db937a029a0e7c293148906fe1b98d8c825f00dc9b5812e82d7094402d8d4082a3029c46c827a82771da43b8874c8273254402d411980ca2d5a07ec17b129d03ae116800f04461fba073c6cb2515036e0b0837d292502f60b192c08147016c08a409d80b60462045cb5d1be900c61c183851435003602d80830c0a42a400640278436036a006c6e900b609d41398031004e022c073800d244e020c2dc851b267e1dac05e400d80b609d4139808b0f9a3ec4006813900b609d41398031004e022c00688610c0a17fc04080830032027405d80a3112a0dc40a8847b07e600a2051c01927860b1c179409d8dba006405d8503013a169c37782d70f9a3ec44308dad0c0a17fc00c80eb01fa0cdc051866f220e00ac250812d0a35028e16b80fd16660e8c10c80a3043a08fa07ec621052e0e8a006c8610bfe1b5c37180e712fa00342b5809c81cf1f347d881be81171ba4045802700b600c413a80e6817b02f428440e7803202ec073810f021a146c670867d1bfa0d146ac40e7803202ec17940bd8d92227a045c10d004e016c0188275003202f48b180bb0dd20bcc9c7851a804f1ba404580ad00b6020401380e70ef6114464c947b12f2175c281948281cf016c13a80830116009c13985ff01ce39e40878b59010204e401540e7821e02b41138c7116b223f2013c08b021e02b4073824900b6039c040808b021e008c05683fd0106181401380fd28f6520c32985031b86210413a816b12a2458c09d938f211905ae377805b0102039c0878023004e02b41fe803104ea05ac3b88c990d520cdc2258c6f055505ae02d8081021e009c041813f04ce1c3a07ec77312ae1792045c0e700b609cc94f86050bfe00c404080831b5a218408b821d01fa008c01386e9039e21a40b584a10a060cb40ed87650ee6022c777883702f505ae01388690ee6008c0738117043a36b402d808101060064284816b094a3b742f281f10852155412541cf80b6218407e8027004621040e7859d03aa1c2422b41cf90c2210419b862303a903f602d8275006217fc3028273253e1f347d881bf11fa113c19b80fd039e1ba402d88fd01ce045c10e8285047e0fac145423f85a228dc5c541cf80b623f4227896301ce21844d289890ac605ec38082d107b602a4197846b26d21aa207ec44f01ce045c10e886100322e9c482864908f60a1428d80fd06022a745d040fd81ce045c10e82850032290414580fd058e0dd42268be106aa444c6e0921f103a140c461852a837f005c00c8303050e1d0c09cc817145904ce51880528063016c139813300622d742ff86050f2a1b7409c41738f0a1c9a09cc861112a006404e856b074a100a04ec2d102e500c609c80bf017a21bc3748139013a043402d846d26b602f405f813304e609d40184173912a054600c85a080630a2c1f584af044202b464c813f119a0fac3c8803106d605ec14c4139821a02b402d8273026622541108081003204e447e82270b46005c3e985070f2a06fc28286dd0bae45dc98d948302e632640e7813f0c9a054459f82988273016c0cb813904ea1ba411f81cf03960a2a11fc2b900b5065e11088ea827304e4110810d0266031c1678197047e15fc3b08769139e0f9211fc197027204cc1679361021a08840988197027204cc16780c707ca0aec3bf419780b604340408221015a4d6c1fe813902660b3c063827504e612dc01383db049a0b042578c670a4a1cdc3a28c9902624d6c02d8273026609d430285050dba07542f288950032167c0cb8a4109e20c0424584750ef9065e2d484f08273009c08680ad0442016c040808300324fe42de83fd0272031c0cb863f0f2209342578b3b0e660554297813108f2258c26441978b7a088400c8d5126ba065c3ca8640827300649a9864e8267016c00c8225047e008c12081330b7a0b249a98b3c8267016c2ff822100b609cc112823f0482043409c83f1166604c409987730eda188437486a9066d04e6120805b044a08fc0118261018e0b149ad82b702720c1453e42b7815a1da464c854b02a904e602d8241021a02041108225047e008c056826126b60ff416280c704e6020c09885ef044a088430287950b1204e40cb864084c324bc9a4859903a9090602d8225047e008c110827316ba36b48a28861048217fc3ca86dd04c224bc48f82a084c30b5c07587f284832184110914516ba008c11280190b7a4b2c65c837122be09842ec82411aa1098630e802319724b2c11286cf011109062b484ae847f020c49588fd013e20aa103c5bd134906de25a83e882a30f942ad8bc30c720aea097c0370455019e27e806682570fc409040f38c8a010202cc05901e5044654682ff1365034e530811101ca14fa053c1150352029c095838b0032034c10e80c7039606dc06a864f08860cd426884d881a7011c142860301a504ae08a82cb0c75029e37a81150352029c0db80c7043a04ac5138c09040d04ae08a80a7043a0e2c8d9894d056d029e0d482bf022a029c11f91ad014e0a1402380d302aa) (ReplayFast.packedGroup 6 0x16ec0a3807c810f518401cc0071ece0194129803914623f6201cc0391e224d6c0438fe30b82001c7b382531fce47048548ebf0022160c22d916c810f001c7b38e511fce04242e080651ad2470408a801f08ca3fc42da817518c900e6788803b1fce001c7b38fe10baa015c0328253012a3f6404385b51fe24d6c7288109086e01ec4ec87a70f3642ac3cf93df1fc600e47c740879fce3f8403280071ece094c04a8fd900ae021c9ad8e50812b10bc206408780ca042412d40698b6a019404a82ae8093174c15787e10f3a1f7c85585bb04a6019421f8717218e1f6201cc63901524a7c65c400780723fbc003867b1fcd001e01c8fef0b5e09940248fd900ca233c3f0879d17023f842f387e7105a001c07a80691c2e037a034c0391fde09940248fd900ca233c3f3882d0e363942024c0491fe2001c96e8e510202093a024c11f00723fbc03280491fc20134728804500ba51b40034049823e01a400380f51fce041c0848ebf1ca20124043411f80723fbc1328fd90b3600e41348fee800f0904728805b00723fbc14b8ff10cea0904728826500ca088c6b48fe70d0e001c7f182a31fc210d42748287049a27d475f811f1e210a8e1208e5104de00e47f782971fe219d402e82650b5e01941118d690bce10ac86e937709ca0b6405482f90fee1f8407f81df1d7e423478882c5057a1f6a003c2971fe200e47f7826500ca37e4308888b111222447f088310fd251442d9845b000d0a5e1208e51052e4b747ec429780723fbc132806523aa09a621d8fe6848300e47f782691ad201b4120803904fe029c7f780650cb21f843ce87e3111a1fe413282931fe237342c28328852701944e4827f05260b6412f429385f219c4042424180723fbc03287bb1fc201a42f3842b0cb21f8c3fc806d04ca376c84f907905b20bec36a82f90b9619c47f8861d052609044dc42938bce00e47f78223087e3f642e293af0b5617d4264424180723fbc132806515a225748fd82c7239a3f5201cc2991ca20a4c75f826304821fec01c8fd90b820404859841500223c441a68fc904e213548f2867105b20be2120c0391fb20a4c75f82991ca2040413187ad052e3f8402884fb215e3c440bac17504810a5e42587b500723f641498ebf05323944080826300ca088c6b4945108b63f9c2c18fe308ca3fc49dc8e830cee046c3f184890c1e223431a83d1254500e61498ebf0532394413180650b76233c3f3882d1fce10f401c429385460a4c1318065237e47547ec4293852e35a41498fe1055609c46ed949520f2430446382b085570a4c7f080690bba10aca2882971ad243749bb85fd09c90a5e14b89d8852710cc1494297852e0a8e728829984e6016a14bd0af1fb23f9c0328263119e1f9c416843d19110a4e8df8fd884d311047f3404d8b5e09a432c843900990a1e2d7804d03bd096e21b8acc84831bd47e440df9e22037c6458f0b08624da47f0408da6b63f62005c00b011a340c1378fef04823d9c44387e9055e03fc7ec824fa7f23afa005d2dd1fce00347f780191fb2002c21d824d80ca19ec5b1424184823d9c124c26f00b5090613285af0ba63f9c63c9383087606fe7f0946f1fb1037617e89c28193042450040b1837e090405880c7039627bc18b8249181d02c606480c701ba02c4035856d248622ba120c1bf018e037403581cb23c2092442b900c837f072c9dd40dd839601ac1ef878d13360f7c0df86b10d6e03742ca870304b64b1c0e58615077629040358ae1070a0edc52140dd839606fc30a824d07be504c1dd824f0e0e1cbc06e8240849f06fc0e58615049a0eec12780dd818e0372127c1bf0f1a0f7c00b86b70d6216940ff806b0c2a09f40e59413049e062c3b5913322a1093e0df878d03960f7c16980170d6e1ac42d281ff00d6185413e824d054a4b1c0c6909915b244cc1a0424d8d621adc3c683df002e0c64126909305a61cbc14884ba849b1ac435b831901d20f7c00b89210f1a41740358a3b048a169411e83f504f909163818628837f072c1ef9413039601ac1ef80170f1a1b2c37b86b70d6206fc38387030e5e24041278245049a1dac5f282a301920902127c6cb0182425c7d8424d87be3bfc4c841bf80d61e3436586f70d621adc0e5905d07de0f7c00b91e102b221a46f284ab110a06fa0e5c24f0c8a072c058806b001618fc32383df002e093445e424f8c8a093c0e580b100d6002c1ef801712a21174a46426181762d9442b424f80b6072e03586450162002c13f81ca849b1e342938722839719140e580b100d6002c31f864707be005c3c687230e5a12ec0a941cb818e0452058c0b103964eec2e384e1049908a678b83431f89072e1ef82d707be501c910418f8ac6292a035c3df00d604ac374816d802e1e342ff860502d904ae03583df002e18fc09586b1066d04ae09580c7029b003408a412b84960f7c8f08857016203cc17940b1849e478a035c24b00d6031c05886470592484c0a282e902a502c6374806b07be1d440e580c704964784058406b87be01ac2de82d680d70f7c095855111ee424c84b814f029a063c0068873003601ac35c8334831f04ac1ef82290496478435c940701e6215c179412b84c2092c1ef80170f1a4eec31f8963031e1824037812b08f21c14143418f801a26f41ef8017277618fc4b1824b031e0984037828787be)) (q (ReplayFast.packedGroup 6 0xc7a8401f84c609940db4003837e4752000c02b0072000c00f91bf00023d4408a8cb08073000c00f8e39009a170420890a9002200e40288f470bb602ca026c003003e38e42e0800104a209540a28ef88073000c00f8e39237e3a9402685c11c4601ec3d387ab0f5242ac3d987e11c1a3d7c01c858100be01e463f8f0080f3000c2e090a9002a007c0008cfd27860b1c14589d909aa3be411b835b066601bc0d4808480bf000415382b3031900e6001801f007238e2026c1031ea100ae00185c10349000e7a8802b1d4a4fe47af804d1e923d7433980031c7201140009273181e102421a8f4700be4f54265887d1eb63d5c2868c4c809b3d740158ea527f23d7c33980031c7201140008cfd2382162c2c68593223a303c21a8f4700be50044bc870f28d20d02015c0031c7201147ae802b04a2095c6c38ef880573d440158f491eba16bc3eb402b800638e402292dd1ebe08647ae82651eba3d4433980031c720b0c01b80451c1a13a40cd87df0fce1f8c7a385870c26183c30690ab109a1ed4425888d00be3c0431a822501521c74015811d009a105c2c5936726d213bc7ab84990a5a1252026c5870b0a12cc2658f5708b2125424b845b09de14c4294850f09122b0405c80fb020a3be400481bd046d000e00181091ea1000e7ae80031d4a4fe47af867504da01b40008cfd009a077c58380a709a5013600081df13e9000e7ae8101015a01b40008f51022a110433d89f48003013434381b11c7201347af800101fe3cfa000c1b11c7207047528101005e01940268f5f0ce233fc131883527721f7c3f387e30ffa1eb43da87f9111a0be416c8a211eb6069c88d8003000a02d431a85870c163c040cf81a30012024404982a5054201e41c780cb00020c9466792e08383070479f91bf009a1a1a0e0c1b11c7201347af80ff8eea3d42026c04d036238e4136826b1eba1bd478f404d81fe23440268ea527f23cfc0e08f5081ff181c7ae8065036238e432c87e7105a0134752871b27f23cfa026c04d036238e40808876809b06c471c8019009a0a9c3038f5d0cb21f8c3fc80ff03bf11047a840ff82020a4a026c1b11c72077c7ae80190ce2019408080ff009a26d43f18f4704fe1fe417c82d9048d077e00c86071ea2019408389b4836306c402f8f47040e077a0d8c1b11e7e081e00f92dd0d0d06c600c82070446007c7ae8f51037e06c2111c01f04ca3d7210cd2ad1eb5081e5c48ea483bf3cfc00f8f5d0ce225fa0e0c1c11ebe1dd471c801f0d0d070615381bf003216ec01f81c11c72042413189b90456181c3f187f9052507060df801f111e3d720dfc43d087606de71c801f1eb906c633d80ff07a61f8200fc05b26b63cfc7a8825104e63be415787df0f3642ac00f92271e8e10bc02b85d50f3e4f7c7a486391e01007e9ad8f3f04e63be415787df215620e40328251001a007c67e929f036e3d7c30381bf1d4a36f478082db062a226c7a38f491dba176c30d81b0837f06dc7af860704e64a7c9ad8f3f1df20abc3f387b504ea3d4400682ad1e020f1c14541b784e64a7c22d935b1e7e3be415787e3111a1f9c425882d00ca09442dd803f1ea233f4315859b0cee2284217806921b618d43198f471e923c04305860f1b12520c4d5836909fa06dc75282d7020e0ed400192a3091106de23381c70a3106c62de82070c9106369e18f0082eb136c949415f8c8a05ec3038bc682670e14522412985fe2eda092c6cd0741047e67483571bf901263338244808f519c02381c900921dc43bd87690eee269c3c340478092011c85b80ad18e20cf2023d0b700a6310c024800f055e1f9c4168065008e04cc0db84b309824cfc7034049823e0fbc0928615023e0c7c3748d85001e31d4024883c824b016c08fc6e90dda509c007409d81ca027206fc217228503360c6865107550286053827e812b2274145408d8c4a500410c870d074e06c202cd2671149013e1e483b7152d00ee138823e807301941318acc805b0cac0ea400b887631e2003c15f046d00060038f671fce00e47f782570ba600047288033088201f2000c04f00723fbc7f38001087610d40df40018072001c0008ff1001607c2000c08d006e3afc01d8f11007e3f64000802d009e007c0038f6700723fbc2e982570b5e3f9c6b486730be622043cd90ab217a0b649218fe10f3e107c7f1845b0142033402c869503821cfa046c0071ece00e47f785d304ae01f47f3404f800e3d9c01c8fef0ba6095c7f3808d1fc210d403e804f00723fbc7f3808d1fc210d400c8d69007600dc7888ebf021e043402d81990cf6093404084071229013e01c8fef009e3f9a046c095011a3f62027ce510882013a04ac0071ece00e47f785d304ae3f9c01f843b00f902360038f6700723fbc12b85af1fce35a404684411ca236fc13c806500163fc404a81df1c1a3c4475f93ef0252049204acfe700723fbc003867b1ece174c12b85af19ca1f82046c0071ece00e47f785d304ae3f9c85b8f11007601f6032885918f1013e07a80071ece00e47f78e51009e01941dc4039800e3d9c03e8e51009e09547f380391fb216ec21e8109239d00e6857803880fb023401c800d000e3d9c03e8c89105e021e3f482ae80fb010c7f3842f24863f8201ccf11007239440068d03069a3f2201cc0071ece013c12a80391e223f9c0438fd9087a) (q (ReplayFast.packedGroup 6 0x32e06582810186003c1f88c9900ca02b4166910081970a04061804700ca0b3400783f12201030e06180cb07e2326405680c5016b139c007822d040202d2065c0c3008e0314007822d0402032c05ac6070169032e02380c507e2139a064cca1068a330a062c00d1379030e0628d3f1ac2030c37683391b09030e0298e1b018a030c00782af0fce20b425390651c15031667a80c51c3637bc1a18d60818b0d5c67a40c380ea32ea048c83300eb011c64c40259c3e0d5c67c401d84a201d200ac6f50a06005404880c5003a4b741c8936701e6110a00ec38b002a1e34062801d0aa21d2c3b884db235a00942b94091818a00540ba801d802a1e3400b87510276029c29e85c525261d443c680170276029c29e85c50886140c00a93670721005600a816d031e007200ac09102be0052048c3f100bd00763a8816d09b6024400e40158186005c053844310f224041588014818716f400a40a78c8e0104042933b014d005606285030716059c06180150ea1030e2a88a45039e05045514015802a03141c5878d0e9a04ec3f68707019209bc06140c98046219a00ec50707161e343a8874b280e46b43b8801d004a215c0dd40c582be063a048c50704de0e2c3c68091018a1d443a591ad0ee200944ec40c586ee03cc062852500ca17a2062c74d0fda1c1c061409184de501c048855101e61fb4061ca0700bd01d6414807500ee26a205ccc11031e303a05ac1211c5201c2017c02f275502ce26d8418813b168c04e40358a6600d2054c1e90a91006e00c801a814b087453f40a1808e124a04fc69d0ea102762cb8124812716fc2c440918e0e15441ee885e81072624a114081818e0f7c03cc01905ae006c166405f88be097a02ec6071ce100ee303868a806b08542ba4023814e0e3200dc01b0046088401a864f0046088400d809d0036008c01d80e50c3a2e9c1f8805f014220ac04f93528077008c110801b006b0b248a2402380f2017400d83f100be008c08a817b16521c1c4c0807900ba045459487070036039402f802302f60bb404f80cf00ca0fc401d803503aa05ac56e808115a2209c64093bf0bea1514989408192ca285201ac01b00be01e4011805d0c3a00d203cc05d0036193c164911480bb006c072805f0c3a003402d805d275e020459c8079058e0a341c340818082092466e40798c9e0176032801b00b6039402f802302f60bb411c803b03ba12f201acba704fd008e30e82250c8e0b2488a800d12c6180c2e8401b8036193c6de80a31b7a04540068023243236b4163803b00be187401a82850f420a9423183ae806b017c01182c70515008e00d861d0bf2192200dcdbd022a006c163802300be003496e80410ec6174200dc05d0c3a0a84973800d00be48d4383801b26b21e3401a8a9f04f1008e01d8023235a1d1c02f805d00b601e4137828a80f3016c006838b03e101766de81148047008c6de822500f2136c020805c80f3008c8f180411b7a089402ec14d08b9008e30e82a100461d1c4c683268077187410e803b039601746de8619054248d443183dd22ce137c3b5405d8076072c9ac805d00f21ccc2a888e901ca478410e82e1014a142203cc05d0076072c9ac821d00be020439a83dd165223a4069800d00b60e2c4c9405d8076072c9ac805f00ba01e404087350e7a0f74247801b0f4a0bf2040c0e50076072c10e805f0c3a089497587ed16520efc176407980f208741128b29077e0f743f68b3280f303940e59359043a1874112811325d604e4041808103a6271c281855e80bb039401d81cb26b2478410e805f0c3a08943a38551174e0174050808301022544284813f14fe240c19f812280bb00ec0e582830e8e03949ac805d1652030c0e38933228e45e202ec05b21ad00ee961803b0c9e03941f8821d044a0b2453c828f00b623f40cc8136807736f402e803b0229017630e86191b7a4b0c45d403b812600346de821d00be18748d480792586075c2bd86490c9e17e401d805d153d01e66de821d0c3a142404880790152038408b40a9844a024c4b4805b1b7a087430e8cb911fa0a940a5812d2909024e30e801300864b2c22482a48123087400d80e302de0c8a03dc61d058e12440684079a58636f410e861d0aa6075a02fc61d0b86192430e822513121ce43968079001a07fc02f92dd007501e62e193c30592045202fc5c3278500ee02081f0802b01e43228041140a005402f803b0dd64cb45998084802b1914020807b140a191c8548015082a10444b6863f01221d0c39687390d7a24d418384f705c5024602092dd27f2303c04281db06262bfa03dc64500824b74323841527f217ac03d808503b62bfc1ce838c80f7191c35c841080f31914607896d0c8e18fc1898a05062e2bfc4f7805f01ca0c64380878d09761c8a02fc12b0c8a303c4b686470c7e281418b83f113de003407283190b2e241408a82cb018a029c1a4405181ca0c62026cf2108763cb201cc7890f0a3152015c66908d2108421185db1082430c015866908d2108421180390bb6144201cc66908d210842ed85e708362104861803913c6141c4d681f9009a0ddc1c589eb240a216c3e48bc502fd00e633484690842176c2f3841b1082430c4f18039009b22f413e403986ee0e2c4f589ad02ca2f1453b402b8a22054a00fc11513e9000e33b80c88003000479f8065003e) (ReplayFast.packedGroup 6 0xbfc01989ff00ba26a450183850f0a4b8440d88930a0e27e429c86ad073606d4372860f033500ce00b8019005604441e4801105fe007c02f89a9070a4fc41ff89f68057005c00c8461003e004417f802b13fe017428389a9140627e43c283cb028e02bc28289fa805700644d4824b0f260e1400c8a03079615c43388409222e444c4fc84a903ca2a1a00bc5a109ce005c04084e700220c0452b8033188e058c2b2801704260e142d08ab902820f2401a83550a0e0554015880b16460f6c3aa87c117fa20340c187a305ba0e6201ac1630f16202a019c01709ce00441808a570b42140c61f8081157206242828354802f00441808a5718aa4b8440f8871002e311c2828355006a140c61f401780220c042738a5718aa4b8440e87c50796084c1c285a102c6005c1aa8179028e141c61f401794ae15c478784a3027a031c2094011803e00442738a3904262ed43c4805f00ca2cbc1c2803307ee207c43886ff06aa1e242838bad028e02bc00b403387960f245db80811519007e44c83208023017c00f8011070a28e200fc01913be11dc9fa86611755004600c89df042e181c0328b2f002213d4a198a39175601cc06c817d002f14145d7401180220174094401187964bda005c25100b638f2004c23d0d9d001600b8f2d00163c848df80171e5a002c7908e9b000a4d6c7174005803e3cbc9dc87e70f6a007c7978f27112e3bec16190eb001216d401b936d1e4a040c00287e510fe1f7c426800b1e42005c79685c104c62b3421b8f230bb6463c3478033002242b40598cc709663cac2d880008067005c796800b1e424d0c9a284ef1e52518424a40179e4e005c0198e2e802f002c79080450bd600ac00f8f2f1e4e19cc99e92ad00023cac38f80b9086a51bc791400b80163cb400f8f2f1e4e10ec63e400b807e38bc14c8ef3002e3cb42e982af0fc21e740058f26802f1bd4779803f1c5e3c4c12c82af0fbe42ac02380171e46017c2178f26802f00fc7178ef31e26096415787df2156011c01f8e2f00c618142ed803f1c5e018c015801f01fa00fc717802b003e3cbc16782d71716346400b86271e4a01a433884e6802f005c2d282a50e160222023cef305b24a7c18a92271e4500fe00f803e805700ac790801f1e5e011c717800d00b63c9c79682510876166a023c01f00563c8401fcf2f0eea3c9a015c02b007e3cb42e091c100f100fe003802b002e00fc7178047017e043402d810f263e23f409889d8808f01e4015403f9e4e00ce220801f1e5e09b408d80330b0a01f2015cf270032007c79780650cad007e00f805700563c9a017c065016d007e793801f005600640208f130266014c790402b803e3c8402a804d007d007e9f48f27000e011c9fc8e9b003e3cb49ad8e2f00ea17140328017022a332422d807b1e4a00ac04b802f0f6220c422384450c16287c2d2869f0d46081496782510b0501ee00393f926b6045474d8e2f0202005c23289ef086e3c8a00fc04725ba38bc00f84411e4d007e9fc8e9b1c5e04044358f270cf6007a03ac157008d016603289cb00af006c10d405580ca27bc18891d4808f015c023879700aa00647939237009a07b44f7805f020e4a0c74d4057808e015400c8f27009a33244f7810700be4af474d4055808e0464793804d9e4210f4026842f1c5e181c0318f22808f3c84793804710ae02ec00d91a500be014e21e804d001a38ba023cf27032e00fe79084e700e212fc21e804d085e38bc1398f23253e489a007c141001d00ee14690c105ce08ec3b6801307ce0ec2012c28d075607d402c4013851a0b32007c3851e25001e003820103de00fc009800f022e011c3bd937b004a16e485f809b21de4702012c03f000e138408f4013800e1da40f7937c801f0fc43bd80130ed200ec4d683ef13d60584085803f000e003c11687710402279426d84e1004a09e413d8377010a01b4a37874908de090c84292fe804b004c007822d10aa4d6c003401387e2014c0a98055001e08b406e803f000e0fb40f781f7004a1914a23801322be136c7d583e4804b014c007822d07e2054c02a80dd000e1dec3b4868505ae42bc01f80070ee20fb43b484db09c2009202ac00727f20282029c3f100320c8201fc00707e2014c01f815300b648844de403f807e001c007822d24e609ea029c03f000e1dec3b48404807f4664003402590ca1d241f2400780ea030c1f883ed000e4e1405a800f04ba019402985ad007e006c3768055197e37ac0978a31004a06748d68e0e80ab02d4007825d0ba6014c2d686750be2021c443403f807e001c007822d03fa0fb43bd81ef07e2015403d8b4b22a2457a02ac0b50bd60fc43bd87690d0a139a01fc0b5001e17ac116827b063d001e05a85eb001e08b41f780571232001c63880910191001e00780b50ba6014c15787e10f3a002c3ef90ab007e01b402b80c504ba01942d687710ed21ddc1f882f108aa17c433886790dda153c28981c500aa022c09a8da72162001a02ac00f1a6237749ef835300aa485a02bc0c5016a003c12e85eb045a09e40478d25194a018c16d8056818b0ddc06140578512015c6bb40c3816a17ac007822d03e2023e05a85eb001e08b41f8827d011e26f40a940b58186032c05a8d3900ea32ec1f883ed270a379c6d0806518863744097819d009d02d603a80c507e202d203ac0ad00e9)))) (q (q (ReplayFast.packedGroup 6 0xf2425c8385062e05044d1800b0022000c1468bfd04ee060c11c8be102c20c7407c87290eb20fda001c00100420f2425c8385062e05040058011234a4a2461a8be10ace058407c8bfd07b6000c6568424800712e400080210282002c001827680432ae418b89b28007002c0088239006e000401c84b9000627a44a389b2800738b425c8073097d0006005801112ba02c401981cd005200b411c80370042000c01386ad0001000e008895d006612e40a38021004d00067168001104a3c740018f18806b087c2a6919324a6056c0ec4021802200cc005802d0052141c01a8507047a08e414a828b004225f413081f505be490400d4035802200cc005802d047200a41ec8261003500b613b800a8053002c13b8007001609fc008803312ba00d4014823d047208ec058803f07b206e40e481c3254a00b4860842d138e157c09f82910096001c005827f002208e411d82950b9a181419b84bf013a010403383d6808345b41a7402d800e004416f802d05a100fe01f82df019a0b3c4128386807f001c86091f901260e1a01bca41070a12b2014c66d236a199c058895d04fe00a4477851d059d00d6003800b002208e411d829512de0654198814f056a37a43b6866d236a062c05588f90a8e147c24d9341138e0e1a019d0690015009e0138c3e80630f241db8ab90f962ff2013c31713f10076241847513ed006e28d93510ef9002e0088295001617ac01380710cc61e4c30085fb003a26ec57f821700661b2c2668031073e1c345858afb1622159c06c8477030e286c039801b0a0a2c3c0b187792391006e005802700e2007457f89bb002200cc0188b0b08ee180414a85fb0f26198c266870d16221b2c1cf8afb00362c4ca1e862b14e100ce00d801d0f0a009c4dd8217001601c42fd86010022198c1f1829500c20a04148828d102a2bec38683bd162247b440688190c2a0fda00ec01b0016009c03885fb0c02004433183e3052a0c443c2801d00c227a41408291051a0dfc40a89ed0e1a0ef44fe91ed101a20641fb82131351007600586f5004e0c44038800b00220a5433186cb073e27b430085fb0f26133438689fd030e006c1de820b006245b44fb878513de00cc4fd841d006a141c02d801d19923a0201ac9fb13fa00444fc852d091a1b04315943c8067140c2554031800e180414a85fb0f26198c266870d0d9646941eb86f50119006e013801b14060c4458b4027801600340089139006e149400c8e2b014602b400d80330016003400880e514f200fc01c8027006a00c402391d723f20a0491d942e806f0064715801b0066002c006801101ca29e401f8039008a00d4018804700360064005800d002203947158a79008a010401f803307a2028c8eb8037058a098c73540478cda02ea018c20d0aee21d44108030808b001c051800b001a004407280191c5629e41108505237e01bc3748507053a12c4177868080630f4401883f6808300d401f8537006500fe0228a6c806b1484589403398aa0c4c58b401b801600cc00c8e2b00d6004401a8b150f1200fc46d8afb003614945368031109e049a00dc007001600cc00c8e2b002200fc59985dd23ae0a442e6801b0f1a0a5404f8083118e053201fc033003200d458a8789001638ac0358a6d00220a543358667131200c4427834b0792207c3e8800d25b2045441f80ad036500d60058033003238ac035800d00220a54022831314ae0e2401a866b0cda199c4c48c3507924b64607811521e220fc03b93f1015a2ff429285210306141c0d68c3e806b001c01980190626295c1c4800b1c5601ac0068011052a475c59988db0b9a0a442ee804f134a163c6078077006a398c45383570a7638b41018be50462417a01ac6f5001500ce0058011052a0f8c03886630c0217ec4b3881511d20a44030400b806600d401f804100160132022c3131571002e0038045006600d401f80410016016c00880e5044247c4283868928a212c491080bf008e254c1708053141e291400f80f680a700642c8801900220b64032807701ee20ec26e80990a16156c0a08ab915762ac42f6852d1d2101160198035008a00fa020c05b00220064032895d0081013601f803500b600640088045009a011c33680bb1a2101360518034808f004407291f923ae0b14027898a808b0064032804186262dc201fc035007e141c0038aff00b600440328ad30d1208840728a7914da286c58684b12442050c21380f6807f00d402d801101ca01945698a790062155a01bcb1700b60044072806515a629e45368b130a6e006458a878123ae47e41408afb00fe19dc1e2403580e2102c0084033806600d400c878f0d0a19141f14035806601c403291c30022475c140805b01ca1e3446d8a790062013c01a8b15143629b457d87890412060c1fb8819101a0e641c986f9099a0c7457a40358022236c02d80e514f2013c6a0831315722ff400381830626295c00891d70502260437c87050732313440987d103c21edc61f85070a4100ce00886670cc619ac0bd876d052a12744c480330c8e010420891c109b61bec05184c2806700443358667052a12741bb866d0cc605ec3b68083075201c402d8525076a0f7c1ed9139053e444c290402b84622f8200fc19d0282052452740178282202c9d681e300da442c4e64011803e094400880170ce20064230802b0222) (q (ReplayFast.packedGroup 6 0x1e4c33186f709ae256411e82788013001c3788643052a1b14331879302b20a34367823d226d001600380150016004414a802d000a07ac5ff828d0066073433187930de21b1489b81590c860022019c011051a0de4106801923f6225462a803914b21db41168b530282058440e87c5100e0c3c1ae806d06360ecc0c088ad015a2732002c00b002250e40028033006f0f6c00e403397fa290c3c48946800b00440059439003600040028033006b0c5c5fe4033851a0f6c46d870705d60eb43358667015202141d440058022002ca1c8001097205044f683db07920012016c01b001600445e58be307b650e400e800313d1005601680150036005e51f801b0022002ca1c800313d22f843c48385002d008e00c8022802b0c741e081830016094400a8699000203d40118209028205841be803306c21d6c95b4033863a0f040c18809100a1f443ff880f03562a0c93b839280470c741e081830022295c106837916a6207440c8807101a0e4c1cb82810eb62254116835e802b001c18e835b0782060c0088377002a083401980350cc6295c25c8b5300462064124880d0f7a225201ac007001600cc00894370972008c1248b328067002c00882950d6e1ac44908051286e12e200ac00706ee0c741ad83c103060e3c0058011052a05040b08729000a005401980350e621adc358855c806b001c008800b0de208241bb8183006a008c036824902ee22543e0828113a500d6104838f097e00d403980f918d233441a0832e806b2d4c50040338e8600ca00ac00b02aa4a9435c80150067001c32280a6802b001c00581550d720a143c68011052a235451d8049002a17fc30283370dbe13e4480840e802b004400581550d721e3446a86f10a061584078850709c6073c05d8630800b002c00281550d720052016c3c103060e3c1f2801b17c60de418e8a59028205840028729254a0d2c01c80191a9203e4501401b801600441c582390d96220c916801b000100ae0168011005e169c12491b300ca00aa016c3b5001600440328001001a013c00e802b879229ea00ec0e5052a00ea00dc0e5052a4a2411c84b7051e23f406a4013870a0004005801100362ccc3b99219007e004a00dc00b002208e4009c379147d00360088001002600348f48011001601945b88a2916de169c5a0822d04762d5c00381610702087400880e5052a01946d386ff00da21b40898807014a4c1c5b5400d8002004c00880f500ca006c5b88a2900b22d041c09139001a405200dc01123d20002009c00b043a00440728295251208e411a85a7041e00b2007d1e90021000e18b8be08003000c007802f00020f6c01c83d9004212e418b80331015000e007802f00020f6c01c83d9004200d401b84b914022f84001834b02c201b41b3881c800300d401b80110026199c335800f076a12e40058295000201b400d8273003a2f840b0849d0072485a00ec317000201b401a8037001e0ed425c8a01006643ea000c035005e0004001802a8037004400e8013006a19b43b28773001e00bc003801105ce03b40f6800b04f22e2495882d10036100c5bd9084803b004c00881930cda003c017800b058a09dc13c9227000e00d401b8011002619b400784bf06820cbc00e80ef0341007600d8229003a1a0c50081071d8900d600880130cda1db43b28773001e0ed425c802f001608e4944823311060dbc922803f03260a341e7913502ba07cc0b4804300da148c44e84bf0536146c2bf8507003a11f4292802717fa311c1c29217030e13ca009c007005e002c008801304724a2494b82ed051a07ec13b836d068213aa009c00f076a12e40178011006e004c01a80b1039a011450089e913da084c0208b52808b00bc01a80b1039a004c01b800f076a12e4108831700222f845fe933100830c7401ec81d1032201c406835d251a509201ac013006e003c1da84b900420504015831717c22ff40b08183063a03e43948759069500ae01089a3006e003c1da84b9140200cc4f489ed045e2d4a009c037001e0ed425c802f00220a341ec91f9234a0ba44d1802101ae03a411680130006280401989e913ee2d4c2b3881d103e079c403818506ba27f4014c31b0575004e008802f001609cc75182d1097e0bec96e9008801f12e401780110052000c01580210282003c238801303d6236c0274013a5620012007c02f0052000c00580110ee6003c11c928906de491401f828d02d2010c04a400f806e12e40158021028200a40178011062e0f245f0800f1ade058465680f900262ff2015c02f0052000c25c82110016004405881cd007a0c5c01587730eda19b48828bfd006a2f8499786c70caa311a01ac239248a030401f8043024500ae25c8385005e02c40e6802904224cc440e87c5062e00f401c800300da002c008829508e200ac0028147004e00d4a0c8be10a2e42147f9402b802211c4036813d008606540bb926b02ba0584015403f84724a241478718807b00bc05880290006002c008865b051a37a494480cd01da2e240e84029805e00a41e583c9140602c44d94029897200cc014806d070a43ec5004033801600440b0816313d208cc4fd402989720e145008789005e000401083c90696003c40c8cad101a0b34005801105020a344f6818307260c742a189e88007000401084b9070a0f24001800f195a00f2001c0010042) (ReplayFast.packedGroup 5 0xddc0028003002212e410992e1039a47843e58013076e00c418b89ec80272d4c7d94009801e0ddc002800b0036004400c94390012196c6e0801504260fdc8a1875717c62ffc6298161063a1f1c00940159352037c52c400f8006002c008801500190016003881d100e002c0088295000a003c00b80190cc61e4c37886c5287200244d481590c56296432d8a43042e1be429a892d0d5a29442818a4e802f000c00891e90971003e002881d1002000c0088017003a003c8f480270796051c356801f06b1003e003801d002e0014007821302c2206c449881d0f8a002c00882950cc61e4c37886c500120564315865b0df214d40b98b23098a2fdc1a3803c803b002c00894570006141c00891e9003a314418b89fe803b207440380050022000c8f4801f06ba08b400b8213103e21c400e401f8006004418d831d006a0f64012401d800600448f4929f055215e200bc005001e084c0b0881d0f8a000c008801318a61e2c00b91e90399005e00c8a0309023042009c1610a0e31040098019140638846084013800600440e680e514f201b40a38176801f20644068003002247841ef87cb03961e3482e9413001e2fec1338c4a801f20743e2800f01b630ea007c819101a207c4388d1f044e4a9c5fb4005903e21c400d8003147e00145f191e107be072c3c68bdf20ba504c5ee8d1f17b100163c2881f10e220743e2801b000a27a45e680bd26122f6c2828bde800b003c001c005003a006c5498be30006005c9fb4003800600641bb8012802f007c00e801b152608240028be3002e004440e881f10021f440108bcb051a0e140a080230a062f64356914906b200a45ee4023803a006c549801f00060064002803925d2202a010c7d110e2001400e801b17c6000c00c8be11526007c00b818310f62f645e686ff0a0e2f7a00fc01d003628fa00ec017000600640028039002200745078a59041a0de41a58023103a207c5218801100e1f441468895045a4c1c5288503003e293c356914906b200a4529401d82c2005c0018019000a00e4008800b04260e041fb881d100e00744058020803b0a5414691fb112a1db4116823b06ba0c6c1d989550322245445640178006002c00883b5003a013a002c0170022002c00180370e2a0014010c04f003200445078ab9152e084c1c2816116a60c7440e8819100e20341ae8361045a1d6c1ca8894802f006c00b8a92800700b401080030e2a0012001c02d007600fc001802103d600e425c814102c206ba01fc02d097200b40108a01007627a40f5814102c205c201ac03513d900ee016800100670e2c005402d8016515c0084015800e0a5436286070de2))) (q (ReplayFast.packedGroup 2 0x450c116823d04e209bc40e8151100e1aac36d86e7061211cc1ae86f9063a4f945a891090bc500160198001800605ec005801101ce002c008945700ca000c5148b4102c205ec008800d00022dc40158a7b16660824116878907022d4c40e8807260e2dac2828b6f20e6140c5b44003800600448f48009001e) (q (ReplayFast.packedGroup 1 0x84c5a980e51666207411e827104de201c0a8836301d5001e003806500062dcc0168005168200041bb817b0016004414a802f145200ac59991d70426) (ReplayFast.packedGroup 0 0xc0328005168228a40b08007005a00ac5b8800106ee05ec0058011005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35136 : (runProg 6 (evenMask 217) (s35136,get4 s35136 0) p35136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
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
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h24 h26 h32 h38 h76 h82 h88 h90 h96 h100 h102 h104 h108 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s35136 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,Z7650,(R u1 Z3 1)⟩,⟨(R u79 Z754 79),(R (R Z4873 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5704,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2684 124),Z6662,(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨Z173,Z3793,Z173,Z173⟩,⟨Z1023,Z5082,Z1023,Z1023⟩,⟨Z2048,Z5996,Z2048,Z2048⟩,⟨Z2896,(R Z6849 u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u24 Z365 24),Z4164,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R Z5269 u100 100),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨(R u108 Z2269 108),Z6168,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3151 127),Z7081,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z618,(R (R Z4607 u38 38) u102 102),Z618,Z618⟩,⟨(R u32 Z1400 32),Z5397,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u49 Z2509 49),Z6478,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),Z7361,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3619,Z7696,(R u65 Z27 65)⟩,⟨(R u79 Z793 79),(R Z4937 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1808,(R Z5776 u100 100),Z1808,Z1808⟩,⟨(R u113 Z2739 113),Z6712,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3861,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1072,Z5137,Z1072,Z1072⟩,⟨Z2119,Z6050,Z2119,Z2119⟩,⟨(R u113 Z2953 113),Z6895,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4234,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1242 26),Z5295,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2345,Z6292,Z2345,Z2345⟩,⟨Z3196,Z7118,Z3196,Z3196⟩⟩,⟨⟨Z684,Z4720,Z684,Z684⟩,⟨Z1481,(R (R (R Z5464 u38 38) u100 100) u102 102),Z1481,Z1481⟩,⟨(R u113 Z2537 113),Z6522,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,Z7436,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,(R Z7734 u104 104),(R u65 Z62 65)⟩,⟨Z952,(R Z4988 u76 76),Z952,Z952⟩,⟨Z1837,(R (R Z5801 u38 38) u102 102),Z1837,Z1837⟩,⟨Z2790,Z6781,Z2790,Z2790⟩⟩,⟨⟨Z281,Z3986,Z281,Z281⟩,⟨(R u18 Z1094 18),Z5169,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2153,Z6096,Z2153,Z2153⟩,⟨Z3018,Z6971,Z3018,Z3018⟩⟩,⟨⟨(R u26 Z471 26),Z4284,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1295 26),(R (R Z5343 u38 38) u102 102),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2377,Z6348,Z2377,Z2377⟩,⟨Z3220,(R Z7138 u104 104),Z3220,Z3220⟩⟩,⟨⟨Z708,Z4781,Z708,Z708⟩,⟨(R u26 Z1506 26),Z5491,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2570 113),Z6564,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3432,Z7567,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3742,(R Z7781 u104 104),(R u65 Z126 65)⟩,⟨(R u24 (R u18 Z981 18) 24),(R Z5044 u76 76),(R u24 (R u18 Z981 18) 24),(R u24 (R u18 Z981 18) 24)⟩,⟨Z2002,Z5915,Z2002,Z2002⟩,⟨(R u127 Z2840 127),Z6827,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4064 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1168,Z5207,Z1168,Z1168⟩,⟨(R u108 Z2176 108),Z6134,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 (R u108 Z3107 108) 124),Z7000,(R u124 (R u108 Z3107 108) 124),(R u124 (R u108 Z3107 108) 124)⟩⟩,⟨⟨(R u15 Z518 15),Z4446,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1364 u31 31),(R Z5378 u100 100),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6438,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3248 127),Z7296,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4806,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5622 u38 38) u102 102),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2633 113),(R Z6604 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3489,Z7604,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3578,Z7657,(R u1 Z8 1)⟩,⟨(R u15 Z759 15),Z4891,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1712,(R (R (R Z5755 u38 38) u100 100) u102 102),Z1712,Z1712⟩,⟨(R Z2696 u100 100),Z6672,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z190 u100 100),Z3810,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1046 u17 17),Z5090,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z2054 u38 38),Z6008,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6866 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u24 Z372 24),Z4194,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1195 24),(R Z5276 u100 100),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6246,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u127 Z3162 127),(R Z7100 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4618 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 Z1411 32),Z5404,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6486,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7387,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,Z7703,(R u65 Z32 65)⟩,⟨(R u26 (R u18 Z875 18) 26),(R (R (R Z4943 u38 38) u76 76) u102 102),(R u26 (R u18 Z875 18) 26),(R u26 (R u18 Z875 18) 26)⟩,⟨(R Z1814 u100 100),(R Z5783 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2750,Z6729,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 (R u18 Z1077 18) 24),(R Z5152 u100 100),(R u24 (R u18 Z1077 18) 24),(R u24 (R u18 Z1077 18) 24)⟩,⟨Z2130,Z6060,Z2130,Z2130⟩,⟨Z2961,Z6921,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z434 65),Z4244,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1274,Z5314,Z1274,Z1274⟩,⟨Z2351,Z6306,Z2351,Z2351⟩,⟨Z3202,Z7122,Z3202,Z3202⟩⟩,⟨⟨Z691,(R (R (R Z4742 u38 38) u76 76) u102 102),Z691,Z691⟩,⟨Z1493,(R Z5472 u100 100),Z1493,Z1493⟩,⟨(R u49 Z2542 49),Z6532,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3352,Z7443,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,(R Z7748 u104 104),(R u65 Z68 65)⟩,⟨Z965,(R (R Z5017 u76 76) u100 100),Z965,Z965⟩,⟨(R Z1896 u38 38),(R (R Z5806 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2800 u102 102),(R Z6786 u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z290,(R (R Z4014 u38 38) u102 102),Z290,Z290⟩,⟨Z1112,Z5191,Z1112,Z1112⟩,⟨(R u108 Z2163 108),Z6108,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6979,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4292,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 (R u18 Z1299 18) 26),Z5348,(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2384,Z6407,Z2384,Z2384⟩,⟨Z3224,Z7151,Z3224,Z3224⟩⟩,⟨⟨Z714,(R Z4789 u100 100),Z714,Z714⟩,⟨(R u32 (R u26 Z1512 26) 32),Z5507,(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R Z2593 u82 82),(R Z6574 u104 104),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3439,Z7577,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R Z7800 u104 104),(R u65 Z130 65)⟩,⟨(R u18 Z986 18),Z5061,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R Z2024 u104 104),Z5959,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2849 127),(R Z6832 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1177 u88 88),(R (R Z5213 u38 38) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2181,(R Z6142 u104 104),Z2181,Z2181⟩,⟨(R u124 (R u108 Z3111 108) 124),(R Z7020 u104 104),(R u124 (R u108 Z3111 108) 124),(R u124 (R u108 Z3111 108) 124)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4476 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1381,(R (R Z5383 u38 38) u102 102),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6446,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3252 127),Z7332,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4829 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1551 u90 90),Z5640,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2645,Z6620,Z2645,Z2645⟩,⟨Z3496,Z7622,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3593,(R Z7672 u104 104),(R u65 Z19 65)⟩,⟨(R u15 Z763 15),(R Z4914 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z5760 u38 38) u100 100) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2706 49),Z6696,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z194,Z3817,Z194,Z194⟩,⟨Z1053,Z5099,Z1053,Z1053⟩,⟨Z2102,Z6022,Z2102,Z2102⟩,⟨(R u49 Z2920 49),Z6878,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z400 u88 88),Z4206,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R (R Z5280 u38 38) u102 102),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2318,Z6260,Z2318,Z2318⟩,⟨(R u127 Z3166 127),Z7106,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4660,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1452,Z5411,Z1452,Z1452⟩,⟨(R u113 Z2528 113),Z6494,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3293 127),Z7423,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R Z7715 u104 104),(R u1 Z37 1)⟩,⟨(R Z938 u17 17),(R Z4947 u76 76),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z1821,(R (R Z5791 u38 38) u102 102),Z1821,Z1821⟩,⟨Z2775,Z6738,Z2775,Z2775⟩⟩,⟨⟨Z268,Z3880,Z268,Z268⟩,⟨(R u18 Z1081 18),(R (R Z5158 u38 38) u102 102),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2135,Z6068,Z2135,Z2135⟩,⟨(R u124 Z2992 124),Z6936,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4262,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1283 u90 90),Z5319,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2358,Z6314,Z2358,Z2358⟩,⟨Z3210,Z7127,Z3210,Z3210⟩⟩,⟨⟨Z695,Z4756,Z695,Z695⟩,⟨Z1497,(R (R Z5476 u38 38) u102 102),Z1497,Z1497⟩,⟨(R u49 Z2546 49),Z6540,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3372,Z7451,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3704,Z7755,(R u1 Z92 1)⟩,⟨Z970,(R (R (R Z5023 u38 38) u76 76) u102 102),Z970,Z970⟩,⟨(R Z1918 u102 102),(R (R Z5811 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2804 u102 102),Z6817,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z297 u102 102),Z4036,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5198 u100 100),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2167,Z6119,Z2167,Z2167⟩,⟨(R u127 Z3061 127),Z6984,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4310,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R (R Z5354 u38 38) u102 102),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2393,Z6414,Z2393,Z2393⟩,⟨Z3228,(R Z7157 u104 104),Z3228,Z3228⟩⟩,⟨⟨Z718,Z4793,Z718,Z718⟩,⟨(R u32 Z1516 32),(R Z5611 u100 100),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2597 49),Z6586,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,Z7585,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z158,Z3762,(R Z7831 u104 104),Z158⟩,⟨Z1005,Z5070,Z1005,Z1005⟩,⟨Z2029,Z5978,Z2029,Z2029⟩,⟨Z2859,Z6839,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z346 79),Z4122,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1183 24),Z5221,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2209,Z6154,Z2209,Z2209⟩,⟨(R u124 Z3115 124),Z7036,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4576 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1390,(R (R Z5387 u38 38) u102 102),Z1390,Z1390⟩,⟨Z2454,Z6452,Z2454,Z2454⟩,⟨(R u127 Z3256 127),Z7340,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4860 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5665 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2669 u60 60),Z6628,(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3519,Z7632,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R Z7690 u104 104),(R u65 Z23 65)⟩,⟨(R u15 Z767 15),(R (R Z4927 u76 76) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1763 u102 102),(R Z5770 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2731 113),Z6704,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3843,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1063,Z5130,Z1063,Z1063⟩,⟨Z2109,Z6030,Z2109,Z2109⟩,⟨(R u113 Z2943 113),Z6886,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4220 u38 38) u102 102),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u24 Z1205 24),Z5285,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2330,Z6280,Z2330,Z2330⟩,⟨Z3187,(R Z7111 u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u79 Z660 79),Z4684,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1471 u31 31),Z5440,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2532 113),Z6504,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,Z7432,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3663,Z7729,(R u1 Z42 1)⟩,⟨Z948,(R (R (R Z4957 u38 38) u76 76) u102 102),Z948,Z948⟩,⟨Z1828,(R (R Z5796 u38 38) u102 102),Z1828,Z1828⟩,⟨(R Z2779 u38 38),Z6747,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),(R Z3974 u76 76),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 (R u18 Z1087 18) 24),(R (R Z5162 u38 38) u102 102),(R u24 (R u18 Z1087 18) 24),(R u24 (R u18 Z1087 18) 24)⟩,⟨Z2143,Z6088,Z2143,Z2143⟩,⟨(R u124 Z3003 124),Z6944,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4276 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 (R u18 Z1290 18) 26),Z5324,(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2367,Z6338,Z2367,Z2367⟩,⟨Z3214,Z7131,Z3214,Z3214⟩⟩,⟨⟨Z703,(R Z4774 u100 100),Z703,Z703⟩,⟨(R u32 Z1502 32),Z5482,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6556,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3392,(R Z7471 u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3721,Z7766,(R u65 Z115 65)⟩,⟨(R u24 Z975 24),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1923,Z5847,Z1923,Z1923⟩,⟨(R u63 Z2820 63),Z6821,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4054 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1129,Z5202,Z1129,Z1129⟩,⟨Z2172,Z6126,Z2172,Z2172⟩,⟨(R u124 (R u108 Z3100 108) 124),Z6991,(R u124 (R u108 Z3100 108) 124),(R u124 (R u108 Z3100 108) 124)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4336 u38 38) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1311 26),(R Z5374 u100 100),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2398 u102 102),(R Z6422 u104 104),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3235 63),Z7167,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z722,Z4800,Z722,Z722⟩,⟨Z1534,(R (R Z5618 u38 38) u102 102),Z1534,Z1534⟩,⟨(R u113 Z2622 113),Z6594,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3463,Z7596,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z162,Z3767,Z162,Z162⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5078 u100 100),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2038,Z5988,Z2038,Z2038⟩,⟨(R u24 Z2877 24),Z6845,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u24 Z356 24),Z4140,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R Z5248 u100 100),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R u108 Z2219 108),Z6162,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3124,Z7067,Z3124,Z3124⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4592 u38 38) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z5392,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R Z2479 u44 44),Z6460,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3260 127),Z7353,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4869 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5675 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2673 u60 60),(R Z6644 u104 104),(R Z2673 u60 60),(R Z2673 u60 60)⟩,⟨Z3547,Z7643,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,Z7651,(R u1 Z4 1)⟩,⟨(R u79 Z755 79),(R (R Z4875 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5706,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2686,Z6664,Z2686,Z2686⟩⟩,⟨⟨Z179,Z3794,Z179,Z179⟩,⟨Z1025,Z5083,Z1025,Z1025⟩,⟨Z2049,Z5998,Z2049,Z2049⟩,⟨(R Z2906 u104 104),Z6853,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z366,Z4168,Z366,Z366⟩,⟨(R u24 Z1192 24),(R Z5270 u100 100),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6236,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u127 Z3152 127),Z7096,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4608 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5399,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R u49 Z2510 49),Z6480,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),(R Z7363 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,(R Z7698 u104 104),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4939 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1810,(R Z5778 u100 100),Z1810,Z1810⟩,⟨(R u113 Z2743 113),Z6713,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1074,(R (R (R Z5148 u38 38) u100 100) u102 102),Z1074,Z1074⟩,⟨Z2121,Z6052,Z2121,Z2121⟩,⟨(R u113 Z2955 113),Z6899,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4238,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1248,Z5304,Z1248,Z1248⟩,⟨Z2347,Z6298,Z2347,Z2347⟩,⟨Z3199,Z7119,Z3199,Z3199⟩⟩,⟨⟨Z686,(R Z4733 u76 76),Z686,Z686⟩,⟨Z1482,(R Z5466 u100 100),Z1482,Z1482⟩,⟨(R u113 Z2538 113),Z6524,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,(R Z7437 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3683,Z7738,(R u65 Z63 65)⟩,⟨Z960,(R (R (R Z4993 u38 38) u76 76) u102 102),Z960,Z960⟩,⟨(R Z1843 u44 44),(R (R Z5802 u38 38) u102 102),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2792,Z6782,Z2792,Z2792⟩⟩,⟨⟨Z284,Z3988,Z284,Z284⟩,⟨(R u18 Z1095 18),Z5175,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2154,Z6098,Z2154,Z2154⟩,⟨(R u63 Z3037 63),Z6972,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z472,Z4286,Z472,Z472⟩,⟨(R u26 (R u18 Z1296 18) 26),Z5344,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2378,Z6402,Z2378,Z2378⟩,⟨Z3221,Z7142,Z3221,Z3221⟩⟩,⟨⟨Z709,Z4784,Z709,Z709⟩,⟨(R u26 Z1507 26),Z5496,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2572 113),Z6566,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3433,Z7569,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3745,Z7793,(R u65 Z127 65)⟩,⟨(R u24 (R u18 Z982 18) 24),(R Z5050 u76 76),(R u24 (R u18 Z982 18) 24),(R u24 (R u18 Z982 18) 24)⟩,⟨Z2003,Z5954,Z2003,Z2003⟩,⟨(R u127 Z2841 127),Z6828,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4070 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1171,Z5209,Z1171,Z1171⟩,⟨(R u108 Z2177 108),Z6136,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z3108 124),(R Z7002 u104 104),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u15 Z519 15),Z4448,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1366 u31 31),(R Z5379 u100 100),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6440,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3249 127),Z7320,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4807,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5624 u38 38) u102 102),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2634 113),Z6608,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3491,Z7611,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3579,Z7659,(R u1 Z9 1)⟩,⟨(R u15 Z760 15),Z4898,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1735 u38 38),(R (R (R Z5756 u38 38) u100 100) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2700,Z6690,Z2700,Z2700⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3811,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1048 u17 17),(R Z5092 u100 100),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2083,Z6016,Z2083,Z2083⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6867 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z375,Z4196,Z375,Z375⟩,⟨(R u32 (R u24 Z1196 24) 32),(R (R Z5277 u38 38) u102 102),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2295,Z6248,Z2295,Z2295⟩,⟨(R u127 Z3163 127),Z7101,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4636,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u124 Z1429 124),Z5405,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u113 Z2525 113),Z6488,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7411,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,Z7704,(R u65 Z34 65)⟩,⟨(R u18 (R Z887 u17 17) 18),(R Z4944 u76 76),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R Z1815 u100 100),(R Z5785 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2753,Z6735,Z2753,Z2753⟩⟩,⟨⟨Z244,Z3875,Z244,Z244⟩,⟨(R u24 Z1078 24),(R Z5153 u100 100),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2131,Z6062,Z2131,Z2131⟩,⟨Z2965,Z6930,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z437 65),Z4250,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1277,Z5315,Z1277,Z1277⟩,⟨Z2352,Z6308,Z2352,Z2352⟩,⟨Z3203,Z7124,Z3203,Z3203⟩⟩,⟨⟨Z692,(R Z4747 u76 76),Z692,Z692⟩,⟨Z1494,(R (R Z5473 u38 38) u102 102),Z1494,Z1494⟩,⟨(R u49 Z2543 49),Z6534,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3353,Z7444,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3694,(R Z7750 u104 104),(R u65 Z70 65)⟩,⟨Z966,(R (R Z5018 u76 76) u100 100),Z966,Z966⟩,⟨Z1911,(R (R Z5807 u38 38) u102 102),Z1911,Z1911⟩,⟨Z2801,Z6790,Z2801,Z2801⟩⟩,⟨⟨Z294,Z4020,Z294,Z294⟩,⟨Z1122,Z5193,Z1122,Z1122⟩,⟨(R u108 Z2164 108),Z6110,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6980,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z481,Z4298,Z481,Z481⟩,⟨(R u26 Z1301 26),Z5349,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2386,Z6408,Z2386,Z2386⟩,⟨Z3225,(R Z7152 u104 104),Z3225,Z3225⟩⟩,⟨⟨Z715,(R (R Z4790 u38 38) u102 102),Z715,Z715⟩,⟨(R u32 (R u26 Z1513 26) 32),(R (R Z5589 u38 38) u102 102),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨Z2594,(R Z6576 u104 104),Z2594,Z2594⟩,⟨Z3451,Z7578,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z139,Z3759,(R Z7820 u104 104),Z139⟩,⟨(R u24 Z987 24),(R Z5063 u100 100),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z2025 u104 104),Z5960,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2850 127),Z6835,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1179 u88 88),Z5214,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2182,(R Z6144 u104 104),Z2182,Z2182⟩,⟨(R u124 Z3112 124),(R Z7021 u104 104),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4478 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1383,(R (R Z5384 u38 38) u102 102),Z1383,Z1383⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6448,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),Z7333,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4835,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5647,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2647,Z6622,Z2647,Z2647⟩,⟨Z3498,Z7627,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,Z7677,(R u65 Z20 65)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z4917 u76 76),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5761 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2707 49),Z6698,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3823,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1057,(R (R Z5118 u38 38) u102 102),Z1057,Z1057⟩,⟨Z2104,Z6024,Z2104,Z2104⟩,⟨(R u49 Z2921 49),Z6880,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4214 u100 100),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R (R Z5281 u38 38) u102 102),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2326,Z6264,Z2326,Z2326⟩,⟨Z3175,Z7107,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z657 79),Z4664,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1468 u31 31),Z5412,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u113 Z2529 113),Z6496,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7424,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3644,(R Z7716 u104 104),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z939 u17 17),(R Z4948 u76 76),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1822,(R (R Z5792 u38 38) u102 102),Z1822,Z1822⟩,⟨(R Z2776 u38 38),Z6739,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z269 u38 38),Z3881,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u18 Z1082 18),(R (R Z5159 u38 38) u102 102),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2136,Z6072,Z2136,Z2136⟩,⟨(R u124 Z2994 124),Z6937,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4264,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1285 u90 90),Z5320,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2360,Z6320,Z2360,Z2360⟩,⟨Z3211,Z7128,Z3211,Z3211⟩⟩,⟨⟨Z696,(R (R Z4759 u38 38) u102 102),Z696,Z696⟩,⟨Z1499,(R (R Z5477 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u49 Z2547 49),(R Z6542 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3375,(R Z7454 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,Z7756,(R u1 Z100 1)⟩,⟨(R u24 (R u18 Z971 18) 24),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u24 (R u18 Z971 18) 24),(R u24 (R u18 Z971 18) 24)⟩,⟨(R Z1919 u102 102),(R (R Z5813 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2805 u102 102),Z6818,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z298 u102 102),Z4038,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1126 u88 88),(R (R Z5199 u38 38) u102 102),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2168,Z6120,Z2168,Z2168⟩,⟨(R u127 Z3062 127),(R Z6985 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4312,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u26 (R u18 Z1306 18) 26),Z5356,(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨(R Z2395 u102 102),Z6416,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3229,Z7159,Z3229,Z3229⟩⟩,⟨⟨Z719,Z4795,Z719,Z719⟩,⟨(R u26 Z1517 26),(R Z5613 u100 100),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2598 49),Z6588,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,Z7586,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z159,Z3763,Z7839,Z159⟩,⟨Z1006,Z5072,Z1006,Z1006⟩,⟨Z2035,Z5980,Z2035,Z2035⟩,⟨Z2871,Z6840,Z2871,Z2871⟩⟩,⟨⟨Z349,Z4126,Z349,Z349⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z5237 u100 100),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨(R Z2212 u44 44),Z6156,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 (R u108 Z3116 108) 124),Z7057,(R u124 (R u108 Z3116 108) 124),(R u124 (R u108 Z3116 108) 124)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4578 u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1392,(R (R Z5389 u38 38) u102 102),Z1392,Z1392⟩,⟨(R Z2476 u44 44),Z6454,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3257 127),Z7342,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4861 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z5668 u100 100),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨Z2670,(R Z6632 u104 104),Z2670,Z2670⟩,⟨Z3524,(R Z7636 u104 104),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,Z7693,(R u65 Z24 65)⟩,⟨(R u32 (R u15 Z768 15) 32),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1765,(R Z5771 u100 100),Z1765,Z1765⟩,⟨(R u113 Z2732 113),Z6706,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3847,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1064,Z5132,Z1064,Z1064⟩,⟨Z2110,Z6032,Z2110,Z2110⟩,⟨(R u113 Z2946 113),Z6890,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4222,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1235,Z5288,Z1235,Z1235⟩,⟨Z2342,Z6284,Z2342,Z2342⟩,⟨Z3189,Z7112,Z3189,Z3189⟩⟩,⟨⟨Z669,Z4692,Z669,Z669⟩,⟨Z1478,Z5446,Z1478,Z1478⟩,⟨(R u113 Z2533 113),(R Z6508 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,Z7433,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3666,Z7730,(R u18 (R u1 Z43 1) 18)⟩,⟨Z949,(R Z4963 u76 76),Z949,Z949⟩,⟨Z1830,(R (R Z5797 u38 38) u102 102),Z1830,Z1830⟩,⟨Z2781,Z6767,Z2781,Z2781⟩⟩,⟨⟨(R Z273 u38 38),(R Z3976 u76 76),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 (R u18 Z1088 18) 24),(R (R Z5164 u38 38) u102 102),(R u24 (R u18 Z1088 18) 24),(R u24 (R u18 Z1088 18) 24)⟩,⟨Z2144,Z6090,Z2144,Z2144⟩,⟨(R u124 Z3005 124),Z6945,(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨Z455,(R (R Z4278 u38 38) u102 102),Z455,Z455⟩,⟨(R u26 Z1292 26),Z5326,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2370 u38 38),Z6340,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3217,Z7133,Z3217,Z3217⟩⟩,⟨⟨Z704,(R (R Z4775 u38 38) u102 102),Z704,Z704⟩,⟨(R u32 Z1503 32),Z5483,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6558,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3394,(R Z7472 u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,Z7767,(R u65 Z116 65)⟩,⟨(R u24 Z976 24),(R Z5033 u76 76),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1977,Z5851,Z1977,Z1977⟩,⟨(R u63 Z2826 63),(R Z6822 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4056 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1130 24),Z5203,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u108 Z2173 108),Z6128,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 Z3101 124),(R Z6994 u104 104),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4360,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1341,(R Z5375 u100 100),Z1341,Z1341⟩,⟨(R Z2399 u102 102),Z6428,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3237 63),Z7169,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z723,Z4801,Z723,Z723⟩,⟨Z1535,(R (R Z5619 u38 38) u102 102),Z1535,Z1535⟩,⟨(R u113 Z2623 113),Z6596,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3465,(R Z7598 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z164,Z3769,Z164,Z164⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5079 u38 38) u102 102),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2039,Z5990,Z2039,Z2039⟩,⟨(R u24 Z2878 24),Z6846,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z357,Z4142,Z357,Z357⟩,⟨(R u24 Z1188 24),(R (R Z5249 u38 38) u102 102),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u108 Z2223 108),Z6164,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3127 63),Z7071,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4594 u38 38) u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u26 Z1396 26),Z5393,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u108 Z2492 108),Z6464,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3261 127),(R Z7355 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4870 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5676 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 Z2678 124),(R Z6648 u104 104),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3550,(R Z7645 u104 104),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,(R Z7653 u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z757 79),Z4880,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5753 u38 38) u100 100) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 Z2688 124),Z6668,(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨(R Z188 u76 76),Z3799,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1044 u17 17),Z5084,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z2050,Z6000,Z2050,Z2050⟩,⟨(R Z2907 u88 88),Z6854,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z368,Z4190,Z368,Z368⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z5273 u100 100),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6242,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u127 Z3153 127),Z7097,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4610 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 (R u26 Z1406 26) 32),Z5400,(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R u49 Z2514 49),Z6482,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7367,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,Z7701,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4940 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1812 u100 100),(R Z5779 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2744 113),Z6719,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3868,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1075,(R Z5149 u100 100),Z1075,Z1075⟩,⟨Z2125,Z6054,Z2125,Z2125⟩,⟨(R u113 Z2956 113),Z6900,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4240,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1261 u17 17),Z5307,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2348,Z6302,Z2348,Z2348⟩,⟨Z3200,Z7120,Z3200,Z3200⟩⟩,⟨⟨Z689,(R Z4735 u76 76),Z689,Z689⟩,⟨Z1490,(R Z5469 u100 100),Z1490,Z1490⟩,⟨(R u113 Z2540 113),Z6526,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3326,Z7441,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,Z7739,(R u65 Z65 65)⟩,⟨Z961,(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),Z961,Z961⟩,⟨(R Z1893 u38 38),(R (R Z5803 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2794,Z6783,Z2794,Z2794⟩⟩,⟨⟨Z285,Z4002,Z285,Z285⟩,⟨Z1110,Z5178,Z1110,Z1110⟩,⟨Z2155,Z6100,Z2155,Z2155⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6973,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u26 Z473 26),Z4288,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u26 (R u18 Z1297 18) 26),Z5345,(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2380,Z6404,Z2380,Z2380⟩,⟨Z3222,Z7143,Z3222,Z3222⟩⟩,⟨⟨Z711,Z4786,Z711,Z711⟩,⟨Z1510,Z5500,Z1510,Z1510⟩,⟨(R u113 Z2573 113),Z6568,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3434,Z7570,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3746,Z7794,(R u65 Z128 65)⟩,⟨(R u24 (R u18 Z983 18) 24),(R Z5051 u76 76),(R u24 (R u18 Z983 18) 24),(R u24 (R u18 Z983 18) 24)⟩,⟨Z2015,Z5956,Z2015,Z2015⟩,⟨(R u127 Z2846 127),Z6829,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4072 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1174,Z5210,Z1174,Z1174⟩,⟨(R u108 Z2178 108),Z6138,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 (R u108 Z3109 108) 124),Z7007,(R u124 (R u108 Z3109 108) 124),(R u124 (R u108 Z3109 108) 124)⟩⟩,⟨⟨(R u15 Z525 15),Z4456,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1369,(R Z5381 u100 100),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6442,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3250 127),Z7321,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4809,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5627,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2635 113),Z6616,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3493,(R Z7615 u104 104),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R Z7670 u104 104),(R u1 Z12 1)⟩,⟨(R u32 (R u15 Z761 15) 32),(R Z4905 u76 76),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1736,(R (R (R Z5757 u38 38) u100 100) u102 102),Z1736,Z1736⟩,⟨(R u49 Z2701 49),Z6692,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3813,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1051,(R (R Z5093 u38 38) u102 102),Z1051,Z1051⟩,⟨Z2084,Z6018,Z2084,Z2084⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6868 u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z380,Z4202,Z380,Z380⟩,⟨(R u32 (R u24 Z1197 24) 32),(R (R Z5278 u38 38) u102 102),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2300,Z6252,Z2300,Z2300⟩,⟨(R u127 Z3164 127),Z7104,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4640,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5407,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2526 113),Z6490,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7412,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3639,(R Z7705 u104 104),Z35⟩,⟨Z917,(R Z4945 u76 76),Z917,Z917⟩,⟨Z1817,(R Z5787 u100 100),Z1817,Z1817⟩,⟨Z2768,Z6736,Z2768,Z2768⟩⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,⟨(R u24 Z1079 24),(R Z5154 u100 100),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2133,Z6064,Z2133,Z2133⟩,⟨(R u26 Z2984 26),Z6934,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z440 65),Z4254,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1280,(R Z5317 u100 100),Z1280,Z1280⟩,⟨Z2354,Z6310,Z2354,Z2354⟩,⟨Z3208,Z7125,Z3208,Z3208⟩⟩,⟨⟨Z693,(R Z4748 u76 76),Z693,Z693⟩,⟨Z1495,(R (R Z5474 u38 38) u102 102),Z1495,Z1495⟩,⟨(R u49 Z2544 49),Z6536,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3357,(R Z7446 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3697,(R Z7751 u104 104),Z88⟩,⟨Z967,(R (R (R Z5021 u38 38) u76 76) u102 102),Z967,Z967⟩,⟨Z1912,(R (R Z5808 u38 38) u102 102),Z1912,Z1912⟩,⟨(R Z2802 u102 102),Z6791,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R Z295 u102 102),Z4024,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5195,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u108 Z2165 108),Z6112,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3056 127),Z6982,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z492,Z4300,Z492,Z492⟩,⟨(R u26 (R u18 Z1302 18) 26),Z5351,(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2387,Z6410,Z2387,Z2387⟩,⟨Z3226,(R Z7154 u104 104),Z3226,Z3226⟩⟩,⟨⟨Z716,Z4791,Z716,Z716⟩,⟨(R u32 Z1514 32),(R (R (R Z5608 u38 38) u100 100) u102 102),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2595 49),Z6578,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3452,(R Z7581 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3760,(R Z7829 u104 104),Z141⟩,⟨(R u24 Z989 24),(R (R Z5064 u38 38) u102 102),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z2027 u104 104),Z5968,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2852 127),Z6836,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4106 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1180 u88 88),Z5215,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2187,Z6146,Z2187,Z2187⟩,⟨(R u124 (R u108 Z3113 108) 124),Z7026,(R u124 (R u108 Z3113 108) 124),(R u124 (R u108 Z3113 108) 124)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4554 u38 38) u100 100) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1388,(R (R Z5385 u38 38) u102 102),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6450,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),Z7334,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4840 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5649,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2666,Z6624,Z2666,Z2666⟩,⟨Z3500,Z7629,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,Z7685,(R u65 Z21 65)⟩,⟨(R u15 Z765 15),(R Z4921 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5768 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2719 49),Z6700,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3829,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1058,(R Z5128 u100 100),Z1058,Z1058⟩,⟨Z2107,Z6026,Z2107,Z2107⟩,⟨(R u49 Z2932 49),Z6881,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4216 u100 100),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1201 24),(R (R Z5282 u38 38) u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2328,(R Z6268 u104 104),Z2328,Z2328⟩,⟨Z3177,Z7108,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z658 79),Z4672,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1469 u31 31),Z5414,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u113 Z2530 113),Z6498,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u124 Z3296 124) 127),Z7425,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3654,(R Z7717 u104 104),(R u1 Z39 1)⟩,⟨(R Z940 u17 17),(R Z4949 u76 76),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1824,(R (R Z5793 u38 38) u102 102),Z1824,Z1824⟩,⟨(R Z2777 u38 38),Z6742,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z270 u38 38),Z3883,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u18 Z1083 18),(R (R Z5160 u38 38) u102 102),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2141,(R Z6076 u104 104),Z2141,Z2141⟩,⟨Z2997,(R Z6939 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z449 65),Z4266,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1286 u90 90),Z5321,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2361,Z6328,Z2361,Z2361⟩,⟨Z3212,Z7129,Z3212,Z3212⟩⟩,⟨⟨Z697,Z4768,Z697,Z697⟩,⟨Z1500,(R (R Z5478 u38 38) u102 102),Z1500,Z1500⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6546,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3378,Z7458,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3718,Z7758,(R u1 Z102 1)⟩,⟨(R u18 Z973 18),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z1920 u102 102),(R (R Z5815 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2806,Z6819,Z2806,Z2806⟩⟩,⟨⟨(R Z299 u102 102),Z4040,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1127 u82 82),Z5200,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2169,Z6122,Z2169,Z2169⟩,⟨(R u127 Z3063 127),Z6989,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4332 u100 100),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1307 26),Z5360,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2396 u102 102),Z6418,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3232 63),Z7160,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z720,Z4796,Z720,Z720⟩,⟨(R u26 Z1518 26),(R Z5614 u100 100),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2610 49),Z6590,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3460,Z7587,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z160,Z3764,Z7841,Z160⟩,⟨Z1016,Z5073,Z1016,Z1016⟩,⟨Z2036,Z5982,Z2036,Z2036⟩,⟨(R u24 Z2872 24),(R Z6841 u104 104),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z353,Z4128,Z353,Z353⟩,⟨(R u24 Z1185 24),(R (R Z5238 u38 38) u102 102),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R Z2214 u44 44),Z6158,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u124 (R u108 Z3117 108) 124),Z7058,(R u124 (R u108 Z3117 108) 124),(R u124 (R u108 Z3117 108) 124)⟩⟩,⟨⟨Z579,(R Z4580 u100 100),Z579,Z579⟩,⟨Z1393,Z5390,Z1393,Z1393⟩,⟨(R Z2477 u44 44),Z6456,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3258 127),Z7351,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4865 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 (R u24 Z1624 24) 32),(R Z5671 u100 100),(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨(R Z2671 u60 60),(R Z6640 u104 104),(R Z2671 u60 60),(R Z2671 u60 60)⟩,⟨Z3525,Z7641,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,Z7694,(R u65 Z25 65)⟩,⟨(R u79 Z786 79),(R Z4930 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1770,(R Z5773 u100 100),Z1770,Z1770⟩,⟨(R u113 Z2733 113),Z6708,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3848,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1070,Z5134,Z1070,Z1070⟩,⟨Z2115,Z6040,Z2115,Z2115⟩,⟨(R u113 Z2947 113),Z6891,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z406,Z4224,Z406,Z406⟩,⟨(R u26 Z1236 26),Z5289,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2343,Z6288,Z2343,Z2343⟩,⟨Z3191,Z7116,Z3191,Z3191⟩⟩,⟨⟨Z671,Z4700,Z671,Z671⟩,⟨Z1479,Z5447,Z1479,Z1479⟩,⟨(R u113 Z2534 113),Z6512,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,Z7434,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3668,Z7731,(R u1 Z44 1)⟩,⟨Z950,(R (R Z4981 u76 76) u100 100),Z950,Z950⟩,⟨Z1831,(R (R Z5798 u38 38) u102 102),Z1831,Z1831⟩,⟨Z2783,Z6776,Z2783,Z2783⟩⟩,⟨⟨Z275,Z3982,Z275,Z275⟩,⟨(R u24 (R u18 Z1089 18) 24),Z5167,(R u24 (R u18 Z1089 18) 24),(R u24 (R u18 Z1089 18) 24)⟩,⟨Z2145,Z6092,Z2145,Z2145⟩,⟨Z3008,Z6960,Z3008,Z3008⟩⟩,⟨⟨Z459,(R (R Z4280 u38 38) u102 102),Z459,Z459⟩,⟨(R u26 (R u18 Z1293 18) 26),Z5340,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨(R Z2373 u38 38),Z6344,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3218,Z7134,Z3218,Z3218⟩⟩,⟨⟨Z705,Z4776,Z705,Z705⟩,⟨(R u32 Z1504 32),Z5488,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2568 113),Z6560,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3395,Z7486,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R Z7779 u104 104),(R u65 Z117 65)⟩,⟨(R u24 Z977 24),(R Z5037 u76 76),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1978,Z5859,Z1978,Z1978⟩,⟨(R u127 Z2834 127),Z6823,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4058 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1132 24),Z5204,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u108 Z2174 108),Z6130,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u124 (R u108 Z3105 108) 124),Z6995,(R u124 (R u108 Z3105 108) 124),(R u124 (R u108 Z3105 108) 124)⟩⟩,⟨⟨Z512,Z4424,Z512,Z512⟩,⟨(R Z1362 u31 31),(R Z5376 u100 100),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R Z2400 u102 102),Z6434,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3241 63),Z7171,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4803 u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1536,(R (R Z5620 u38 38) u102 102),Z1536,Z1536⟩,⟨(R u113 Z2624 113),Z6598,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3467,Z7601,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z165,Z3773,Z165,Z165⟩,⟨(R Z1021 u88 88),Z5080,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2040,Z5992,Z2040,Z2040⟩,⟨Z2880,Z6847,Z2880,Z2880⟩⟩,⟨⟨(R u24 Z359 24),(R Z4152 u100 100),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1189 24),Z5254,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u108 Z2224 108),Z6166,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3128 63),Z7072,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4604 u38 38) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u26 Z1397 26),Z5394,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u108 Z2493 108),(R Z6466 u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3262 127),Z7356,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4871 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5677 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2680,(R Z6650 u104 104),Z2680,Z2680⟩,⟨Z3553,Z7646,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,Z7654,(R u1 Z7 1)⟩,⟨Z758,Z4886,Z758,Z758⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5754 u38 38) u100 100) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 Z2691 124),Z6670,(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3800,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1045 u17 17),Z5085,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R Z2053 u38 38),(R Z6004 u104 104),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z2908 u88 88) u104 104),Z6860,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u24 Z369 24),Z4192,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1194 24),(R Z5274 u100 100),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6244,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u127 Z3154 127),Z7098,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4612 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1408 26),Z5402,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2518 49),Z6484,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),(R Z7380 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,Z7702,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4942 u76 76) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1813 u100 100),(R Z5782 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2745 113),Z6720,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3873,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1076,(R Z5150 u100 100),Z1076,Z1076⟩,⟨Z2128,Z6056,Z2128,Z2128⟩,⟨(R u113 Z2958 113),Z6920,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4242,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1273,Z5309,Z1273,Z1273⟩,⟨Z2349,Z6304,Z2349,Z2349⟩,⟨Z3201,(R Z7121 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z690,(R Z4736 u76 76),Z690,Z690⟩,⟨Z1491,(R Z5470 u100 100),Z1491,Z1491⟩,⟨Z2541,Z6528,Z2541,Z2541⟩,⟨Z3351,Z7442,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3688,Z7740,(R u65 Z66 65)⟩,⟨Z964,(R (R Z5015 u76 76) u100 100),Z964,Z964⟩,⟨(R Z1894 u38 38),(R (R Z5804 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2797,Z6784,Z2797,Z2797⟩⟩,⟨⟨Z287,(R Z4012 u100 100),Z287,Z287⟩,⟨Z1111,Z5187,Z1111,Z1111⟩,⟨Z2156,Z6106,Z2156,Z2156⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6975 u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4290,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1298 26),Z5346,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2381,Z6406,Z2381,Z2381⟩,⟨Z3223,Z7144,Z3223,Z3223⟩⟩,⟨⟨Z712,Z4787,Z712,Z712⟩,⟨(R u32 (R u26 Z1511 26) 32),Z5503,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u113 Z2575 113),Z6572,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3437,(R Z7571 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,Z7795,(R u65 Z129 65)⟩,⟨(R u18 Z985 18),Z5057,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2016,Z5958,Z2016,Z2016⟩,⟨(R u127 Z2847 127),Z6830,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4084 u76 76) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1176 u88 88),(R Z5212 u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2180,Z6140,Z2180,Z2180⟩,⟨(R u124 Z3110 124),(R Z7019 u104 104),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4468,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1370,(R (R Z5382 u38 38) u102 102),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6444,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3251 127),Z7331,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4810,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1550 u96 96),Z5629,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2636 113),Z6618,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3495,(R Z7617 u104 104),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3591,(R Z7671 u104 104),(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z762 15),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1737 u38 38),(R (R (R Z5758 u38 38) u100 100) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2705 49),Z6694,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3814,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1052,Z5095,Z1052,Z1052⟩,⟨Z2089,Z6020,Z2089,Z2089⟩,⟨Z2912,Z6873,Z2912,Z2912⟩⟩,⟨⟨Z390,Z4204,Z390,Z390⟩,⟨(R u24 Z1198 24),(R (R Z5279 u38 38) u102 102),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2302,Z6256,Z2302,Z2302⟩,⟨(R u127 Z3165 127),Z7105,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4652,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1447,Z5408,Z1447,Z1447⟩,⟨(R u113 Z2527 113),Z6492,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3292 127),Z7422,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,Z7710,(R u1 Z36 1)⟩,⟨Z922,(R Z4946 u76 76),Z922,Z922⟩,⟨Z1819,(R (R Z5789 u38 38) u102 102),Z1819,Z1819⟩,⟨(R Z2774 u38 38),Z6737,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z261,Z3879,Z261,Z261⟩,⟨(R u24 Z1080 24),(R (R Z5157 u38 38) u102 102),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2134,Z6066,Z2134,Z2134⟩,⟨(R Z2986 u60 60),Z6935,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4256,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1282 u90 90),(R (R Z5318 u38 38) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2355,Z6312,Z2355,Z2355⟩,⟨Z3209,Z7126,Z3209,Z3209⟩⟩,⟨⟨Z694,Z4752,Z694,Z694⟩,⟨Z1496,(R (R Z5475 u38 38) u102 102),Z1496,Z1496⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6538,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3359,Z7450,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3703,(R Z7753 u104 104),(R u1 Z91 1)⟩,⟨Z969,(R (R (R Z5022 u38 38) u76 76) u102 102),Z969,Z969⟩,⟨Z1913,(R (R Z5810 u38 38) u102 102),Z1913,Z1913⟩,⟨(R Z2803 u102 102),Z6814,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R Z296 u102 102),Z4028,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5196,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u108 Z2166 108),Z6118,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3057 127),Z6983,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z503,Z4302,Z503,Z503⟩,⟨(R u26 (R u18 Z1303 18) 26),(R Z5353 u100 100),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2390,Z6412,Z2390,Z2390⟩,⟨Z3227,(R Z7155 u104 104),Z3227,Z3227⟩⟩,⟨⟨Z717,Z4792,Z717,Z717⟩,⟨(R u32 Z1515 32),(R Z5610 u100 100),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2596 49),Z6580,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3454,Z7584,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z150,Z3761,(R Z7830 u104 104),Z150⟩,⟨Z1004,Z5066,Z1004,Z1004⟩,⟨(R Z2028 u104 104),Z5972,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2855,Z6837,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z344 79),(R Z4112 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1181,Z5219,Z1181,Z1181⟩,⟨Z2189,Z6148,Z2189,Z2189⟩,⟨(R u124 (R u108 Z3114 108) 124),Z7034,(R u124 (R u108 Z3114 108) 124),(R u124 (R u108 Z3114 108) 124)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4556 u38 38) u100 100) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1389,(R (R Z5386 u38 38) u102 102),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6451,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3255 127),(R Z7336 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4859 u38 38) u100 100) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5663 u38 38) u100 100) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2668 u60 60),Z6626,(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3517,Z7631,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,Z7688,(R u65 Z22 65)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z4922 u76 76),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1762 u100 100),(R Z5769 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2727 113),Z6702,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3830,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1059,(R (R Z5129 u38 38) u102 102),Z1059,Z1059⟩,⟨Z2108,Z6028,Z2108,Z2108⟩,⟨(R u113 Z2940 113),Z6882,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4218 u38 38) u102 102),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R (R Z5284 u38 38) u102 102),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2329,Z6272,Z2329,Z2329⟩,⟨Z3183,Z7110,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z659 79),Z4680,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1470 u31 31),Z5435,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2531 113),Z6500,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3298 127),(R Z7427 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3661,Z7727,(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z941 u17 17),(R Z4951 u76 76),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1825,(R (R Z5795 u38 38) u102 102),Z1825,Z1825⟩,⟨(R Z2778 u38 38),Z6745,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z271 u38 38),Z3885,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1086,(R (R Z5161 u38 38) u102 102),Z1086,Z1086⟩,⟨Z2142,Z6080,Z2142,Z2142⟩,⟨(R u124 Z3002 124),Z6943,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4274 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1287,Z5323,Z1287,Z1287⟩,⟨Z2364,Z6336,Z2364,Z2364⟩,⟨Z3213,(R Z7130 u104 104),Z3213,Z3213⟩⟩,⟨⟨Z702,Z4769,Z702,Z702⟩,⟨(R u32 (R u26 Z1501 26) 32),(R (R Z5480 u38 38) u102 102),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u49 Z2549 49),Z6548,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3380,Z7459,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,Z7765,(R u1 Z104 1)⟩,⟨(R u18 Z974 18),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z1922 u102 102),Z5843,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2814 63),Z6820,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z300,(R Z4050 u76 76),Z300,Z300⟩,⟨(R (R Z1128 u82 82) u88 88),Z5201,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2170,Z6124,Z2170,Z2170⟩,⟨(R u124 Z3099 124),Z6990,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4334 u38 38) u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R (R (R Z5373 u38 38) u100 100) u102 102),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2397,Z6420,Z2397,Z2397⟩,⟨(R u63 Z3233 63),Z7162,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z721,Z4798,Z721,Z721⟩,⟨(R u26 Z1519 26),(R Z5616 u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2621 113),Z6592,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3462,(R Z7590 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z161,Z3765,Z7850,Z161⟩,⟨(R (R Z1017 u82 82) u88 88),Z5075,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2037,Z5984,Z2037,Z2037⟩,⟨(R u24 Z2875 24),Z6842,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z354,Z4138,Z354,Z354⟩,⟨(R u24 Z1186 24),Z5240,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u108 Z2217 108),Z6160,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 Z3119 124),Z7062,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨Z586,(R Z4588 u100 100),Z586,Z586⟩,⟨Z1394,Z5391,Z1394,Z1394⟩,⟨Z2478,Z6458,Z2478,Z2478⟩,⟨(R u127 Z3259 127),Z7352,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4868 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z5673 u38 38) u102 102),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R Z2672 u60 60),(R Z6642 u104 104),(R Z2672 u60 60),(R Z2672 u60 60)⟩,⟨Z3546,Z7642,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,Z7695,(R u65 Z26 65)⟩,⟨(R u79 Z788 79),(R Z4934 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1788,(R Z5775 u100 100),Z1788,Z1788⟩,⟨(R u113 Z2738 113),Z6710,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1071,Z5135,Z1071,Z1071⟩,⟨Z2116,Z6044,Z2116,Z2116⟩,⟨(R u113 Z2952 113),Z6892,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4232,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1239 26),Z5292,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2344,Z6290,Z2344,Z2344⟩,⟨Z3194,Z7117,Z3194,Z3194⟩⟩,⟨⟨Z680,Z4712,Z680,Z680⟩,⟨Z1480,Z5451,Z1480,Z1480⟩,⟨(R u113 Z2536 113),Z6520,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3323,Z7435,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3670,Z7732,(R u18 (R u1 Z45 1) 18)⟩,⟨Z951,(R (R (R Z4982 u38 38) u76 76) u102 102),Z951,Z951⟩,⟨Z1834,(R (R Z5799 u38 38) u102 102),Z1834,Z1834⟩,⟨Z2788,Z6777,Z2788,Z2788⟩⟩,⟨⟨Z276,Z3984,Z276,Z276⟩,⟨(R u24 Z1092 24),Z5168,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2146,Z6094,Z2146,Z2146⟩,⟨(R Z3016 u90 90),Z6970,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u26 Z462 26),Z4282,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u26 Z1294 26),(R Z5342 u100 100),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2374 u38 38),Z6346,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3219,Z7136,Z3219,Z3219⟩⟩,⟨⟨Z706,Z4780,Z706,Z706⟩,⟨(R u26 Z1505 26),Z5490,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2569 113),Z6562,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3420,Z7488,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R Z7780 u104 104),(R u65 Z118 65)⟩,⟨Z980,(R Z5038 u76 76),Z980,Z980⟩,⟨Z2001,Z5870,Z2001,Z2001⟩,⟨(R u127 Z2837 127),Z6826,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4060 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1167,Z5205,Z1167,Z1167⟩,⟨(R u108 Z2175 108),Z6132,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z3106 124),Z6999,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u15 Z517 15),Z4444,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1363 u31 31),(R Z5377 u100 100),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2401,Z6436,Z2401,Z2401⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7172,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4804 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1546,(R (R Z5621 u38 38) u102 102),Z1546,Z1546⟩,⟨(R u113 Z2632 113),Z6600,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3488,Z7603,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z167,Z3774,Z167,Z167⟩,⟨(R (R Z1022 u82 82) u88 88),Z5081,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2047,Z5994,Z2047,Z2047⟩,⟨Z2886,Z6848,Z2886,Z2886⟩⟩,⟨⟨Z364,(R (R Z4154 u38 38) u102 102),Z364,Z364⟩,⟨(R u32 (R u24 Z1190 24) 32),(R (R (R Z5268 u38 38) u100 100) u102 102),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2241,Z6167,Z2241,Z2241⟩,⟨(R u63 Z3140 63),Z7080,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4606 u38 38) u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u32 Z1399 32),Z5396,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2504 u104 104),Z6472,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3263 127),Z7359,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4872 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5679 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2682 124),Z6660,(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3564,Z7649,Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35136 ok35136)
