import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s25967 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774708755769425936) (lf 57349) (lf 57349)) (node (lf 6715398561535624495238) (lf 9150422813661565763608) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 64327135158293) (lf 12819251250) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 16375513148) (lf 16577880279) (lf 16577880279))) (node (node (lf 9597722763) (lf 878307491996762156) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 9150404810258172526636) (lf 1433647) (lf 1433647)) (node (lf 876647) (lf 134155384815696) (lf 876647) (lf 876647)) (node (lf 2105567) (lf 1098989367538090058) (lf 2105567) (lf 2105567))) (node (node (lf 1243006692703223812) (lf 1116999922857476160) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 67624059232283) (lf 1135009369000935482) (lf 67624059232283) (lf 67624059232283)) (node (lf 16712016103) (lf 90169349013516) (lf 16712016103) (lf 16712016103)) (lf 3178789)) (node (node (lf 270351) (lf 7084369458605781860368) (lf 270351) (lf 270351)) (node (lf 15570878660) (lf 122604942229516) (lf 15570878660) (lf 15570878660)) (node (lf 16040911055) (lf 801730897652367396) (lf 16040911055) (lf 16040911055)) (lf 3359067))) (node (node (node (lf 1597575) (lf 1116999919636250640) (lf 1597575) (lf 1597575)) (node (lf 128104447402149) (lf 6420241649148895789096) (lf 128104447402149) (lf 128104447402149)) (node (lf 16577650899) (lf 15571083368) (lf 16577650899) (lf 16577650899)) (node (lf 1153058410315284712) (lf 120959835799626) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1155211) (lf 864786796906020910) (lf 1155211) (lf 1155211)) (node (lf 11289668611578869858322) (lf 8855401020266358947884) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1990851) (lf 9932275720) (lf 1990851) (lf 1990851)) (lf 8658067521)) (node (node (lf 5838675991) (lf 136352529055828) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860077) (lf 9298276011418640646208) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040960235) (lf 9002956940865608237068) (lf 16040960235) (lf 16040960235)) (lf 3359023)) (node (node (lf 1826967) (lf 981863889644453904) (lf 1826967) (lf 1826967)) (node (lf 14832722061) (lf 1004400583371014164) (lf 14832722061) (lf 14832722061)) (node (lf 1153054011731837160) (lf 9003001990056021557284) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3309923))) (node (node (node (lf 10000375941) (lf 1080953530968047640) (lf 10000375941) (lf 10000375941)) (node (lf 102815948431499) (lf 819747496795750440) (lf 102815948431499) (lf 102815948431499)) (node (lf 121510733439179) (lf 129757338239036) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 129757942218856) (lf 16846119099) (lf 16846119099))) (node (node (lf 11745222795) (lf 927848737836482614) (lf 11745222795) (lf 11745222795)) (node (lf 16443023509) (lf 7896071250339426730030) (lf 16443023509) (lf 16443023509)) (node (lf 16443580645) (lf 11408850952) (lf 16443580645) (lf 16443580645)) (lf 3219847)) (node (node (lf 10330320810210796666888) (lf 6420151563962208682000) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1597507) (lf 9298276025712291807322) (lf 1597507) (lf 1597507)) (node (lf 13429788193594314407980) (lf 134150351650836) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3473729)) (node (node (lf 303139) (lf 756688305919426584) (lf 303139) (lf 303139)) (node (lf 61028197556295) (lf 1004410480049553444) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315699) (lf 8560280133385698639910) (lf 16846315699) (lf 16846315699)) (lf 3482023))) (node (node (node (lf 891803995751956615) (lf 107213658685480) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 59926403964941) (lf 1116985074618368040) (lf 59926403964941) (lf 59926403964941)) (node (lf 16980353243) (lf 909835989198389318) (lf 16980353243) (lf 16980353243)) (node (lf 141304224653533) (lf 909834882237677636) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1204243) (lf 981886984287633466) (lf 1204243) (lf 1204243)) (node (lf 1107989974220161190) (lf 7600923349557583544374) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16040911015) (lf 5369200648) (lf 16040911015) (lf 16040911015)) (lf 3293453)) (node (node (lf 14698111115) (lf 9150341744470226436112) (lf 14698111115) (lf 14698111115)) (node (lf 1613957) (lf 111063492804616) (lf 1613957) (lf 1613957)) (node (lf 16980484269) (lf 8117315080136474017828) (lf 16980484269) (lf 16980484269)) (lf 3195211)) (node (node (lf 15369314469) (lf 783709903683698712) (lf 15369314469) (lf 15369314469)) (node (lf 50033618231379) (lf 1004418176765280294) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114419) (lf 9003001993354556440618) (lf 16712114419) (lf 16712114419)) (lf 3359103)))) (node (node (node (node (lf 548869) (lf 837759150552727568) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 8855301930079440338968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135043605) (lf 14966882372) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 115461874925636) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476787339) (lf 981879287706239020) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 7600923344060025405484) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1892581) (lf 1098993765584617535) (lf 1892581) (lf 1892581)) (node (lf 2056415) (lf 1098993765584617552) (lf 2056415) (lf 2056415))) (node (node (lf 1243039678253408260) (lf 963883583041880142) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 94905178124558541550600218) (lf 8855365002464456196160) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16712016101) (lf 93467883945996) (lf 16712016101) (lf 16712016101)) (lf 3309861)) (node (node (lf 10551816850932691550222) (lf 7084387473004291375120) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 12175328513094792527882) (lf 1004411577950584844) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974385) (lf 1044925280483246116) (lf 1974385) (lf 1974385)) (lf 3277149))) (node (node (node (lf 1597587) (lf 878296495538143256) (lf 1597587) (lf 1597587)) (node (lf 127554691580068) (lf 8855211866882985787432) (lf 127554691580068) (lf 127554691580068)) (node (lf 9076798001593970114710) (lf 16376389748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255332443) (lf 14093533264) (lf 8255332443) (lf 8255332443))) (node (node (lf 11610988677) (lf 107214061338670) (lf 11610988677) (lf 11610988677)) (node (lf 12282388627) (lf 9298239971626505338924) (lf 12282388627) (lf 12282388627)) (node (lf 1876069) (lf 882795691481792520) (lf 1876069) (lf 1876069)) (lf 1056881)) (node (node (lf 10268893319) (lf 1117010368419266646) (lf 10268893319) (lf 10268893319)) (node (lf 516151) (lf 1135020364117213262) (lf 516151) (lf 516151)) (node (lf 16040943819) (lf 91269397528596) (lf 16040943819) (lf 16040943819)) (lf 3195187)) (node (node (lf 1318945) (lf 8855401004873196158992) (lf 1318945) (lf 1318945)) (node (lf 15906414733) (lf 1004413777510744084) (lf 15906414733) (lf 15906414733)) (node (lf 140753663525096) (lf 8560054953404329705510) (lf 140753663525096) (lf 140753663525096)) (lf 3228009))) (node (node (node (lf 13221666949) (lf 1134996726496591896) (lf 13221666949) (lf 13221666949)) (node (lf 129205167055019) (lf 7084387486198430908456) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510733373595) (lf 1004413780731969604) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 945853783786258482) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13892968591) (lf 1080971125167358006) (lf 13892968591) (lf 13892968591)) (node (lf 134152365310100) (lf 9298023799943902789678) (lf 134152365310100) (lf 134152365310100)) (node (lf 15906676901) (lf 13153894408) (lf 15906676901) (lf 15906676901)) (lf 3318163)) (node (node (lf 1269787) (lf 7600743184681767469072) (lf 1269787) (lf 1269787)) (node (lf 680003) (lf 122605478772744) (lf 680003) (lf 680003)) (node (lf 16175177963) (lf 882786896194338836) (lf 16175177963) (lf 16175177963)) (lf 3178821)) (node (node (lf 1351843) (lf 6420241640352802766872) (lf 1351843) (lf 1351843)) (node (lf 113813078204559) (lf 122606553006116) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867123) (lf 107763548586026) (lf 68727597867123) (lf 68727597867123)) (lf 3195253))) (node (node (node (lf 79790579942186610048679940) (lf 1080971124227833896) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59927477723149) (lf 9298239969427482083368) (lf 59927477723149) (lf 59927477723149)) (node (lf 1827035) (lf 1004418178912763974) (lf 1827035) (lf 1827035)) (node (lf 1153060609606975708) (lf 990899676335702084) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5570453523) (lf 1135009371618508858) (lf 5570453523) (lf 5570453523)) (node (lf 4362526761) (lf 9298023804341949300790) (lf 4362526761) (lf 4362526761)) (node (lf 9076870068535266164902) (lf 1098986069003108360) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490065)) (node (node (lf 14832328845) (lf 6862963493724590800912) (lf 14832328845) (lf 14832328845)) (node (lf 12027736550504384708614) (lf 122609640030216) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211047) (lf 8117333094534983532580) (lf 7584211047) (lf 7584211047)) (lf 3440975)) (node (node (lf 1368103) (lf 9150368770466037219352) (lf 1368103) (lf 1368103)) (node (lf 63228026183699) (lf 12819185706) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980549861) (lf 120958225186866) (lf 16980549861) (lf 16980549861)) (lf 3506559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927831143100301328) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 9150512885654113337368) (lf 57727112241189) (lf 57727112241189)) (node (lf 12544308434414017740820) (lf 14966931530) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13872528070710259515496) (lf 134153572876356) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13624500363) (lf 1116999921515298860) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971431) (lf 8855301941074556616748) (lf 131403384971431) (lf 131403384971431)) (node (lf 1876131) (lf 1099000919389798492) (lf 1876131) (lf 1876131)) (node (lf 2023615) (lf 9003002015344788996178) (lf 2023615) (lf 2023615))) (node (node (lf 10268876933) (lf 1080977171206242382) (lf 10268876933) (lf 10268876933)) (node (lf 138001260044443) (lf 1080969471202066496) (lf 138001260044443) (lf 138001260044443)) (node (lf 136905372803241) (lf 108861046964236) (lf 136905372803241) (lf 136905372803241)) (lf 3227943)) (node (node (lf 1564833) (lf 7896071233846752313360) (lf 1564833) (lf 1564833)) (node (lf 13893197963) (lf 1062954524816015372) (lf 13893197963) (lf 13893197963)) (node (lf 111225898279995991999184976) (lf 909817290051633188) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3440993))) (node (node (node (lf 2483101701) (lf 878304192119652376) (lf 2483101701) (lf 2483101701)) (node (lf 32438747504683) (lf 7084333443002902364200) (lf 32438747504683) (lf 32438747504683)) (node (lf 16644751512) (lf 1004423675128807474) (lf 16644751512) (lf 16644751512)) (node (lf 16980599027) (lf 16375513168) (lf 16980599027) (lf 16980599027))) (node (node (lf 1171471) (lf 1116988376039227438) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 8855256906177794457646) (lf 16308920467) (lf 16308920467)) (node (lf 7047258149) (lf 1044925280483049480) (lf 7047258149) (lf 7047258149)) (lf 17249050865)) (node (node (lf 14429642899) (lf 1135026965952036954) (lf 14429642899) (lf 14429642899)) (node (lf 1564855) (lf 9150666037728258162766) (lf 1564855) (lf 1564855)) (node (lf 15772246187) (lf 107762072190996) (lf 15772246187) (lf 15772246187)) (lf 3424567)) (node (node (lf 4362346513) (lf 9298239956233342550032) (lf 4362346513) (lf 4362346513)) (node (lf 129755929673868) (lf 1099000914557960212) (lf 129755929673868) (lf 129755929673868)) (node (lf 7718199347) (lf 108862791794726) (lf 7718199347) (lf 7718199347)) (lf 3178861))) (node (node (node (lf 2617319431) (lf 878297596123529256) (lf 2617319431) (lf 2617319431)) (node (lf 8633913990596238000266) (lf 864783493069537320) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9224371956933029609626) (lf 1004418178778546244) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419772) (lf 108857020432444) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10035389073414974177288) (lf 1135014320695902262) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7986405415) (lf 1116988373153251374) (lf 7986405415) (lf 7986405415)) (node (lf 1892455) (lf 14093533192) (lf 1892455) (lf 1892455)) (lf 3178761)) (node (node (lf 6107389979) (lf 9297843639466133225488) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 105014769303560) (lf 1728707) (lf 1728707)) (node (lf 139104396091621) (lf 945837291111841812) (lf 139104396091621) (lf 139104396091621)) (lf 3293509)) (node (node (lf 1351717) (lf 7600833261072361553944) (lf 1351717) (lf 1351717)) (node (lf 1071978770998018190) (lf 1044940127917113380) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867093) (lf 127554758180906) (lf 68727597867093) (lf 68727597867093)) (lf 3424633))) (node (node (node (lf 9740061028098951421958) (lf 1135014319756378152) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 130303739125901) (lf 7084333445201925619756) (lf 130303739125901) (lf 130303739125901)) (node (lf 193520221159456) (lf 1098987168514752575) (lf 193520221159456) (lf 193520221159456)) (node (lf 1056879) (lf 9003002007648207601732) (lf 1056879) (lf 1056879))) (node (node (lf 14161191059) (lf 107215269298240) (lf 14161191059) (lf 14161191059)) (node (lf 8120623145) (lf 9150666024534118629430) (lf 8120623145) (lf 8120623145)) (node (lf 66528037642281) (lf 134148203872264) (lf 66528037642281) (lf 66528037642281)) (lf 3277077)) (node (node (lf 14832279693) (lf 8855211853688846254096) (lf 14832279693) (lf 14832279693)) (node (lf 15503909063) (lf 860277698176778252) (lf 15503909063) (lf 15503909063)) (node (lf 7449927759) (lf 108862657576996) (lf 7449927759) (lf 7449927759)) (lf 3244369)) (node (node (lf 96218610196615) (lf 7600878297068635340824) (lf 96218610196615) (lf 96218610196615)) (node (lf 1089988771729391762) (lf 1004410480452206634) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147495) (lf 13153894460) (lf 8121147495) (lf 8121147495)) (lf 107215269134371)))) (node (node (node (node (lf 1597573) (lf 981891930814890000) (lf 1597573) (lf 1597573)) (node (lf 2751766537) (lf 9150548914451132366872) (lf 2751766537) (lf 2751766537)) (node (lf 1540278906820018198) (lf 14966997074) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 141303956283625) (lf 127556637229126) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9887652990688889487364) (lf 819750794189783086) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071961176664260750) (lf 9150512896649229615148) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1892515) (lf 747674506507681800) (lf 1892515) (lf 1892515)) (lf 2105473)) (node (node (lf 1237015) (lf 1135020368882270286) (lf 1237015) (lf 1237015)) (node (lf 1126004372998013082) (lf 8855419045659984740416) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925227) (lf 120955675049996) (lf 1925227) (lf 1925227)) (lf 3195179)) (node (node (lf 1564827) (lf 9298023783451228373008) (lf 1564827) (lf 1564827)) (node (lf 14832722117) (lf 1004393986301149204) (lf 14832722117) (lf 14832722117)) (node (lf 13577380161132188991568) (lf 8117513238520078680100) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3539297))) (node (node (node (lf 4630618117) (lf 107212584943640) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532266470469812234) (lf 9297942731852075089960) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033349713947) (lf 122608834625596) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846315739) (lf 134154512400466) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301739535) (lf 878304194132918326) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 837765193840148526) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852564549) (lf 11140382728) (lf 7852564549) (lf 7852564549)) (lf 17248952513)) (node (node (lf 7896026202252887867526) (lf 1135043456478969976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953567392) (lf 1135026961187029076) (lf 12953567392) (lf 12953567392)) (node (lf 68727060930605) (lf 115458653700116) (lf 68727060930605) (lf 68727060930605)) (lf 3350935)) (node (node (lf 1319057) (lf 6715371531134182948888) (lf 1319057) (lf 1319057)) (node (lf 1695823) (lf 12819136548) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 129753513033766) (lf 16443662515) (lf 16443662515)) (lf 3342701))) (node (node (node (lf 13355835527) (lf 878304193193394216) (lf 13355835527) (lf 13355835527)) (node (lf 24741897609229) (lf 927833887852838952) (lf 24741897609229) (lf 24741897609229)) (node (lf 8389369947) (lf 1062957277017636932) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245789) (lf 1098999263142838332) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 87970662170764) (lf 927848738104918074) (lf 87970662170764) (lf 87970662170764)) (node (lf 93696104730988573316399126) (lf 9298276001523035996206) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16040927463) (lf 16375513096) (lf 16040927463) (lf 16040927463)) (lf 3293449)) (node (node (lf 1794203) (lf 7084306408210998558736) (lf 1794203) (lf 1794203)) (node (lf 1459221259480481796) (lf 107764957872136) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104396091565) (lf 91270471270436) (lf 139104396091565) (lf 139104396091565)) (lf 3227975)) (node (node (lf 10773348921001831055364) (lf 9297933715856727310360) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 62127843434513) (lf 14966636582) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936103172250681428) (lf 990885382684377130) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3375485))) (node (node (node (lf 2885787659) (lf 837764099630121004) (lf 2885787659) (lf 2885787659)) (node (lf 1062944631225090188) (lf 6863008545114027376684) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 843877) (lf 1062972121162809418) (lf 843877) (lf 843877)) (node (lf 14093889000144529899582) (lf 8117513257211776352326) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 7748434236364146507923) (lf 981891934036115520) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120705049) (lf 8043645209526441345082) (lf 8120705049) (lf 8120705049)) (node (lf 13282196226605860044840) (lf 1098999263142838280) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3359007)) (node (node (lf 120957017735308) (lf 7084333429808762830864) (lf 120957017735308) (lf 120957017735308)) (node (lf 1630405) (lf 1004396184787566604) (lf 1630405) (lf 1630405)) (node (lf 16175194319) (lf 120957285662756) (lf 16175194319) (lf 16175194319)) (lf 3359063)) (node (node (lf 100617059360903) (lf 9150404799263056248856) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327672045651) (lf 1004423674591936554) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130803) (lf 14093533244) (lf 16712130803) (lf 16712130803)) (lf 734170311808974864))))) (node (node (node (node (node (lf 90117) (lf 783715955024183312) (lf 90117) (lf 90117)) (node (lf 8486322024707362447522) (lf 9297996766251510611992) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 64327672045637) (lf 1564732) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880247) (lf 108864805060676) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403029131) (lf 927836092177694764) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 9297978762848117375020) (lf 25841409253391) (lf 25841409253391)) (node (lf 942183) (lf 990907379560972370) (lf 942183) (lf 942183)) (node (lf 2105535) (lf 8117513259410799607882) (lf 2105535) (lf 2105535))) (node (node (lf 1243039678253408274) (lf 1135012670153392192) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 32439015923739) (lf 9298239979323086733370) (lf 32439015923739) (lf 32439015923739)) (node (lf 136904835915945) (lf 7231862344203410636812) (lf 136904835915945) (lf 136904835915945)) (lf 3195173)) (node (node (lf 221207) (lf 819734302656217104) (lf 221207) (lf 221207)) (node (lf 1663051) (lf 882810539720867852) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 801730898994544676) (lf 16040911023) (lf 16040911023)) (lf 3391835))) (node (node (node (lf 1204363) (lf 1135014318145765392) (lf 1204363) (lf 1204363)) (node (lf 11342758052) (lf 6715389554328785485864) (lf 11342758052) (lf 11342758052)) (node (lf 14430134423) (lf 15839256684) (lf 14430134423) (lf 14430134423)) (node (lf 2056315) (lf 127556905664586) (lf 2056315) (lf 2056315))) (node (node (lf 11610988683) (lf 864786790463569966) (lf 11610988683) (lf 11610988683)) (node (lf 11289920813158002606098) (lf 8855419034664868462636) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1990819) (lf 11006148616) (lf 1990819) (lf 1990819)) (lf 8658034801)) (node (node (lf 5838659603) (lf 138551552344148) (lf 5838659603) (lf 5838659603)) (node (lf 68723839311917) (lf 981897974504915022) (lf 68723839311917) (lf 68723839311917)) (node (lf 16846266603) (lf 90169885884436) (lf 16846266603) (lf 16846266603)) (lf 3506479)) (node (node (lf 1564815) (lf 1080943082922999824) (lf 1564815) (lf 1564815)) (node (lf 15906463885) (lf 882810540257738772) (lf 15906463885) (lf 15906463885)) (node (lf 132507124990184) (lf 8707908128071660404772) (lf 132507124990184) (lf 132507124990184)) (lf 3342691))) (node (node (node (lf 11074117765) (lf 1080971123154092056) (lf 11074117765) (lf 11074117765)) (node (lf 129205167038635) (lf 8855256902879259574312) (lf 129205167038635) (lf 129205167038635)) (node (lf 138003542139091) (lf 134155384815676) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 134155988795496) (lf 2072701) (lf 2072701))) (node (node (lf 13892706443) (lf 107214598209590) (lf 13892706443) (lf 13892706443)) (node (lf 11946721428) (lf 8043645202929371578414) (lf 11946721428) (lf 11946721428)) (node (lf 15638241445) (lf 1044928579017981960) (lf 15638241445) (lf 15638241445)) (lf 3227907)) (node (node (lf 10268893333) (lf 6715299469142098378768) (lf 10268893333) (lf 10268893333)) (node (lf 565315) (lf 9298276037806919712880) (lf 565315) (lf 565315)) (node (lf 13429788191944845590572) (lf 1098959680723976212) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3506497)) (node (node (lf 319523) (lf 8855193843688383250456) (lf 319523) (lf 319523)) (node (lf 43435743043599) (lf 1004411579561197604) (lf 43435743043599) (lf 43435743043599)) (node (lf 16309182643) (lf 8707908129171172032550) (lf 16309182643) (lf 16309182643)) (lf 3506545))) (node (node (node (lf 13745036271623) (lf 963877533915988008) (lf 13745036271623) (lf 13745036271623)) (node (lf 33538124849165) (lf 1134999473396285480) (lf 33538124849165) (lf 33538124849165)) (node (lf 1810651) (lf 1004413780866187334) (lf 1810651) (lf 1810651)) (node (lf 139104664527069) (lf 7748542345840383574084) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3422724115) (lf 981891933633462330) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161174) (lf 864791189650931766) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16577781959) (lf 127550328635400) (lf 16577781959) (lf 16577781959)) (lf 3326221)) (node (node (lf 14698373275) (lf 9297915697060171284496) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 122609103093768) (lf 1630279) (lf 1630279)) (node (lf 9298240007368016167084) (lf 8707610890496253411364) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3244363)) (node (node (lf 11611185285) (lf 7895990173451506008088) (lf 11611185285) (lf 11611185285)) (node (lf 63227757764691) (lf 1004423674323501094) (lf 63227757764691) (lf 63227757764691)) (node (lf 16980549875) (lf 11945869362) (lf 16980549875) (lf 16980549875)) (lf 3383707)))) (node (node (node (node (lf 90119) (lf 878304191582781456) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 9150449835259330035736) (lf 1384489) (lf 1384489)) (node (lf 12544308438262509879364) (lf 13289119814) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2039929) (lf 120959433146436) (lf 2039929) (lf 2039929))) (node (node (lf 13624270987) (lf 981891932693938220) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 864785692092792876) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1925349) (lf 1098993770618060882) (lf 1925349) (lf 1925349)) (node (lf 2056383) (lf 1044956066809086032) (lf 2056383) (lf 2056383))) (node (node (lf 10268876947) (lf 981897979403911246) (lf 10268876947) (lf 10268876947)) (node (lf 94905178124557991190806554) (lf 9150512907644345892928) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136904835899561) (lf 97865930522636) (lf 136904835899561) (lf 136904835899561)) (lf 3326245)) (node (node (lf 1319067) (lf 9297996761853464100880) (lf 1319067) (lf 1319067)) (node (lf 12175328519691862294538) (lf 909832137485139980) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129856946281) (lf 7748515306650433257508) (lf 62129856946281) (lf 62129856946281)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 783715955561054232) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15570641062) (lf 9150359772062875484200) (lf 15570641062) (lf 15570641062)) (node (lf 2040023) (lf 1004410480989077554) (lf 2040023) (lf 2040023)) (node (lf 8255332411) (lf 14764703824) (lf 8255332411) (lf 8255332411))) (node (node (lf 1155205) (lf 963877534318641198) (lf 1155205) (lf 1155205)) (node (lf 16308953267) (lf 6863008546213539004462) (lf 16308953267) (lf 16308953267)) (node (lf 7315726437) (lf 891802890870751240) (lf 7315726437) (lf 7315726437)) (lf 8657969217)) (node (node (lf 12282175639) (lf 1135024766928781398) (lf 12282175639) (lf 12282175639)) (node (lf 516143) (lf 8855401038958056620110) (lf 516143) (lf 516143)) (node (lf 16040943787) (lf 93468420816916) (lf 16040943787) (lf 16040943787)) (lf 3227955)) (node (node (lf 2214797329) (lf 8855419019271705673744) (lf 2214797329) (lf 2214797329)) (node (lf 15906611341) (lf 122605479264276) (lf 15906611341) (lf 15906611341)) (node (lf 1990771) (lf 97867675353126) (lf 1990771) (lf 1990771)) (lf 3260777))) (node (node (node (lf 13221798021) (lf 1135014318682636312) (lf 13221798021) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 8855274917277769089064) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9224371956933029675210) (lf 107764957970500) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329235005) (lf 9003001997752602951730) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1187857) (lf 1116992774085738550) (lf 1187857) (lf 1187857)) (node (lf 16375906452) (lf 927837186387722286) (lf 16375906452) (lf 16375906452)) (node (lf 16443547845) (lf 13288128520) (lf 16443547845) (lf 16443547845)) (lf 3350935)) (node (node (lf 3959644179) (lf 684626313834856464) (lf 3959644179) (lf 3959644179)) (node (lf 1614019) (lf 105014366601224) (lf 1614019) (lf 1614019)) (node (lf 132507057873069) (lf 7748524305053594992660) (lf 132507057873069) (lf 132507057873069)) (lf 3195205)) (node (node (lf 1368227) (lf 6715389545532692463640) (lf 1368227) (lf 1368227)) (node (lf 1071978770998051014) (lf 945860936114782244) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528306159701) (lf 11409162282) (lf 66528306159701) (lf 66528306159701)) (lf 3277173))) (node (node (node (lf 9739988966106397196292) (lf 1116985077504344104) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11068532865973856059428) (lf 9298275998224501112872) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1827031) (lf 1004423676470984774) (lf 1827031) (lf 1827031)) (node (lf 1153060609606910172) (lf 1098986069003206724) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10134659219) (lf 1135014320964337722) (lf 10134659219) (lf 10134659219)) (node (lf 4362526745) (lf 9150512902146787754038) (lf 4362526745) (lf 4362526745)) (node (lf 1908841) (lf 1098987168514752520) (lf 1908841) (lf 1908841)) (lf 3522833)) (node (node (lf 10805747853) (lf 7084324422609508073488) (lf 10805747853) (lf 10805747853)) (node (lf 14430101703) (lf 122610311200776) (lf 14430101703) (lf 14430101703)) (node (lf 7584211023) (lf 97867541135396) (lf 7584211023) (lf 7584211023)) (lf 3457359)) (node (node (lf 30239724216359) (lf 9297942723055982067736) (lf 30239724216359) (lf 30239724216359)) (node (lf 102158438020455122562727954) (lf 14966669354) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863588) (lf 127555295051826) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3539327)))) (node (node (node (node (lf 1106053) (lf 927848735286345744) (lf 1106053) (lf 1106053)) (node (lf 2751782921) (lf 1080947480969510936) (lf 2751782921) (lf 2751782921)) (node (lf 12544308438262509764628) (lf 1564752) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 136905775554793) (lf 13288210502) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7453250302387237781643) (lf 1135001675037114412) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 9150449846254446313516) (lf 131403384971407) (lf 131403384971407)) (node (lf 1925351) (lf 1062977068226936936) (lf 1925351) (lf 1925351)) (lf 1958111)) (node (node (lf 1253525) (lf 1080977173353726030) (lf 1253525) (lf 1253525)) (node (lf 855786745484361882) (lf 1116998268757901376) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16175145129) (lf 111060070252556) (lf 16175145129) (lf 16175145129)) (lf 3309863)) (node (node (lf 1826977) (lf 8043645186436697161744) (lf 1826977) (lf 1826977)) (node (lf 15772377291) (lf 1062972117002059788) (lf 15772377291) (lf 15772377291)) (node (lf 13577312605488510992464) (lf 945846087204864036) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3473761))) (node (node (node (lf 4630585349) (lf 864780748853870616) (lf 4630585349) (lf 4630585349)) (node (lf 25841543503883) (lf 783718699776720936) (lf 25841543503883) (lf 25841543503883)) (node (lf 1794139) (lf 1099000916571226162) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 120960372670546) (lf 16980599019) (lf 16980599019))) (node (node (lf 1140973579) (lf 1116999921649516590) (lf 1140973579) (lf 1140973579)) (node (lf 102816619585683) (lf 9150404811357684154414) (lf 102816619585683) (lf 102816619585683)) (node (lf 7852630117) (lf 1062939679260966920) (lf 7852630117) (lf 7852630117)) (lf 17249050817)) (node (node (lf 12282159239) (lf 1117024659922944112) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 9298239990318203011150) (lf 1564847) (lf 1564847)) (node (lf 9224444023324234301610) (lf 108861583835156) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359035)) (node (node (lf 270353) (lf 9298275985030361579536) (lf 270353) (lf 270353)) (node (lf 129757137682572) (lf 1004393987374891044) (lf 129757137682572) (lf 129757137682572)) (node (lf 16577896691) (lf 11140726822) (lf 16577896691) (lf 16577896691)) (lf 3195245))) (node (node (node (lf 4764803079) (lf 819747502097350696) (lf 4764803079) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 8855301938875533361192) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9224371956382669815962) (lf 990899682979577924) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 1098987168514752572) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10035389081661512728588) (lf 864793393975787578) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 30239992635415) (lf 1135002771931168814) (lf 30239992635415) (lf 30239992635415)) (node (lf 7047274567) (lf 14764703752) (lf 7047274567) (lf 7047274567)) (lf 3211529)) (node (node (lf 1269907) (lf 6346436645261274316816) (lf 1269907) (lf 1269907)) (node (lf 1613893) (lf 1564680) (lf 1613893) (lf 1613893)) (node (lf 16175177957) (lf 1098959680724140052) (lf 16175177957) (lf 16175177957)) (lf 3342661)) (node (node (lf 10773096719422698307588) (lf 774702704428941336) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8781650092016033906830) (lf 1062954526426628132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306045013) (lf 129753781469226) (lf 66528306045013) (lf 66528306045013)) (lf 3449251))) (node (node (node (lf 9740061028098951421956) (lf 783720904101576748) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 130303739076749) (lf 783720898799976492) (lf 130303739076749) (lf 130303739076749)) (node (lf 193522637176864) (lf 1099000917913403462) (lf 193522637176864) (lf 193522637176864)) (node (lf 1007735) (lf 945864778902536262) (lf 1007735) (lf 1007735))) (node (node (lf 14161207443) (lf 963875884313002048) (lf 14161207443) (lf 14161207443)) (node (lf 8120623129) (lf 9298239977124063477814) (lf 8120623129) (lf 8120623129)) (node (lf 13282196226605860044900) (lf 990907372917112840) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293461)) (node (node (lf 87971266199692) (lf 9150359758868735950864) (lf 87971266199692) (lf 87971266199692)) (node (lf 14430036103) (lf 1004392886252634124) (lf 14430036103) (lf 14430036103)) (node (lf 7449731119) (lf 111061680865316) (lf 7449731119) (lf 7449731119)) (lf 3162451)) (node (node (lf 127005338443943) (lf 819738700702728216) (lf 127005338443943) (lf 127005338443943)) (node (lf 1089990970752647314) (lf 891817740988891178) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147479) (lf 13288128572) (lf 8121147479) (lf 8121147479)) (lf 13086916643)))) (node (node (node (node (lf 1138823) (lf 1080953530431176720) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 9150666008041444212760) (lf 7046766629) (lf 7046766629)) (node (lf 1540295949585891350) (lf 14765514844) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 17249018101) (lf 129755660517446) (lf 17249018101) (lf 17249018101))) (node (node (lf 1206988890263601156) (lf 878301994572759086) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1071961176664227982) (lf 981879282807242796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1990891) (lf 9395339272) (lf 1990891) (lf 1990891)) (lf 8658067577)) (node (node (lf 1677910035) (lf 117660831105108) (lf 1677910035) (lf 1677910035)) (node (lf 9224227823600260169882) (lf 9298140903429819285568) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315742795) (lf 127552744914956) (lf 7315742795) (lf 7315742795)) (lf 3244331)) (node (node (lf 1826971) (lf 927820693713305616) (lf 1826971) (lf 1826971)) (node (lf 15906463941) (lf 860280997248581652) (lf 15906463941) (lf 15906463941)) (node (lf 132507192107241) (lf 9002956954059747770404) (lf 132507192107241) (lf 132507192107241)) (lf 3162467))) (node (node (node (lf 2483200005) (lf 963859940656201752) (lf 2483200005) (lf 2483200005)) (node (lf 102816082665643) (lf 6863008542915004121128) (lf 102816082665643) (lf 102816082665643)) (node (lf 12765696388745191374922) (lf 14965932092) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16846315707) (lf 127558113624156) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301985295) (lf 864791194952532022) (lf 5301985295) (lf 5301985295)) (node (lf 12013838485) (lf 9150422825756193669166) (lf 12013838485) (lf 12013838485)) (node (lf 7852564517) (lf 91263491948552) (lf 7852564517) (lf 7852564517)) (lf 1157563659344281792)) (node (node (lf 1253401) (lf 1135043458626453624) (lf 1253401) (lf 1253401)) (node (lf 140750441922720) (lf 1117024657037197396) (lf 140750441922720) (lf 140750441922720)) (node (lf 13429788193594314408036) (lf 120956211920916) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375425)) (node (node (lf 1581217) (lf 6862945483724127797272) (lf 1581217) (lf 1581217)) (node (lf 44535523139655) (lf 14966620196) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880275) (lf 134151559610406) (lf 16577880275) (lf 16577880275)) (lf 3285391))) (node (node (node (lf 11208417415) (lf 864783498371137576) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964965) (lf 8855364989270316662824) (lf 59926403964965) (lf 59926403964965)) (node (lf 68725718605909) (lf 1062972120760156228) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067180253) (lf 891820483728162884) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 9731948684) (lf 102265520816186) (lf 9731948684) (lf 9731948684)) (node (lf 100617327796375) (lf 7084387493895012302902) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577798375) (lf 945853783786012680) (lf 16577798375) (lf 16577798375)) (lf 3326217)) (node (node (lf 12550627475) (lf 7600815242275805528080) (lf 12550627475) (lf 12550627475)) (node (lf 11953940565910645915652) (lf 122608700391432) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175177901) (lf 6567788577942053109796) (lf 16175177901) (lf 16175177901)) (lf 3293511)) (node (node (lf 10773348923200854310916) (lf 6715398552731947221016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7583965201) (lf 1004400584578973734) (lf 7583965201) (lf 7583965201)) (node (lf 13724918087124272316500) (lf 882798990822244394) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3391869))) (node (node (node (lf 5033271307) (lf 864785690750451747) (lf 5033271307) (lf 5033271307)) (node (lf 129753983303820) (lf 7084369473998944649260) (lf 129753983303820) (lf 129753983303820)) (node (lf 876645) (lf 1099000918181838922) (lf 876645) (lf 876645)) (node (lf 2105595) (lf 9002956972751445442630) (lf 2105595) (lf 2105595))) (node (node (lf 1220629) (lf 1080969474624847936) (lf 1220629) (lf 1220629)) (node (lf 8120508441) (lf 8855301948771138011194) (lf 8120508441) (lf 8120508441)) (node (lf 13282196226605860028456) (lf 1062977062656868360) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3473695)) (node (node (lf 120956615032972) (lf 783705505637187600) (lf 120956615032972) (lf 120956615032972)) (node (lf 15637995717) (lf 12818939916) (lf 15637995717) (lf 15637995717)) (node (lf 16175194287) (lf 127554355527716) (lf 16175194287) (lf 16175194287)) (lf 3408215)) (node (node (lf 127005875364007) (lf 9297978751853001097240) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132995624981) (lf 1062954526829281322) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130791) (lf 14764703804) (lf 16712130791) (lf 16712130791)) (lf 878285499884830736))))) (node (node (node (node (node (lf 155653) (lf 878297594512916496) (lf 155653) (lf 155653)) (node (lf 8486285992611741450374) (lf 7600923333064909127704) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132995510293) (lf 1826876) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781975) (lf 111063828348996) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476770955) (lf 107213927120940) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810471) (lf 7084387488397454164012) (lf 61026049810471) (lf 61026049810471)) (node (lf 942187) (lf 1062964973599031378) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 990907372917112912) (lf 2056439) (lf 2056439))) (node (node (lf 10182981044251920580612) (lf 1135014321366990912) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 67623924949035) (lf 9298276008120105762874) (lf 67623924949035) (lf 67623924949035)) (node (lf 15638257833) (lf 91268860657676) (lf 15638257833) (lf 15638257833)) (lf 3227941)) (node (node (lf 221199) (lf 9150404794865009737744) (lf 221199) (lf 221199)) (node (lf 58829979639883) (lf 1004410478438940684) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040714415) (lf 8560090981101837107236) (lf 16040714415) (lf 16040714415)) (lf 3440987))) (node (node (node (lf 1335435) (lf 878294296514854936) (lf 1335435) (lf 1335435)) (node (lf 127554691580068) (lf 7084324435803647606824) (lf 127554691580068) (lf 127554691580068)) (node (lf 16577650887) (lf 15839518828) (lf 16577650887) (lf 16577650887)) (node (lf 8389615707) (lf 129755928952906) (lf 8389615707) (lf 8389615707))) (node (node (lf 1187981) (lf 878307492130979886) (lf 1187981) (lf 1187981)) (node (lf 11289920815357025861650) (lf 9298140892434703007788) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1597603) (lf 801730896981164040) (lf 1597603) (lf 1597603)) (lf 1056889)) (node (node (lf 5838921751) (lf 981902379597906006) (lf 5838921751) (lf 5838921751)) (node (lf 532543) (lf 1080977167783460942) (lf 532543) (lf 532543)) (node (lf 15906726091) (lf 7748371182666264117268) (lf 15906726091) (lf 15906726091)) (lf 3522863)) (node (node (lf 1826959) (lf 1116971880478834704) (lf 1826959) (lf 1826959)) (node (lf 15906611397) (lf 1004410478975811604) (lf 15906611397) (lf 15906611397)) (node (lf 140753663541484) (lf 93469628776486) (lf 140753663541484) (lf 140753663541484)) (lf 3178857))) (node (node (node (lf 13221601413) (lf 1116982327987077144) (lf 13221601413) (lf 13221601413)) (node (lf 129204227498123) (lf 9150404808059149271080) (lf 129204227498123) (lf 129204227498123)) (node (lf 121510733439131) (lf 891820491177246788) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732019261) (lf 134156257230956) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 11745222791) (lf 963877534855512118) (lf 11745222791) (lf 11745222791)) (node (lf 16376021156) (lf 8855301942174068244526) (lf 16376021156) (lf 16376021156)) (node (lf 16443613413) (lf 11945787400) (lf 16443613413) (lf 16443613413)) (lf 3285391)) (node (node (lf 10805780629) (lf 6862873421732043227152) (lf 10805780629) (lf 10805780629)) (node (lf 581699) (lf 105012755791880) (lf 581699) (lf 581699)) (node (lf 13429788193594314358828) (lf 7305793440084505690132) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3522881)) (node (node (lf 352291) (lf 9150341748868272947224) (lf 352291) (lf 352291)) (node (lf 12322920481182758551566) (lf 909832139095752740) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 9224480056519836713138) (lf 97867943788586) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539313))) (node (node (node (lf 13745036271621) (lf 981891932425502760) (lf 13745036271621) (lf 13745036271621)) (node (lf 59927477723173) (lf 8855419032465845207080) (lf 59927477723173) (lf 59927477723173)) (node (lf 16980353243) (lf 108864469598278) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345131228) (lf 9002920942854914785348) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5570207763) (lf 1080966176089964602) (lf 5570207763) (lf 5570207763)) (node (lf 1107989974220062870) (lf 8855301946572114755638) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16577781927) (lf 945863679390810120) (lf 16577781927) (lf 16577781927)) (lf 3375377)) (node (node (lf 10403094669) (lf 6420241635954756255760) (lf 10403094669) (lf 10403094669)) (node (lf 56630687948871) (lf 12818448392) (lf 56630687948871) (lf 56630687948871)) (node (lf 1957999) (lf 93469494558756) (lf 1957999) (lf 1957999)) (lf 3293515)) (node (node (lf 15369347237) (lf 8043564126041450856472) (lf 15369347237) (lf 15369347237)) (node (lf 47834460741651) (lf 1062972118746890278) (lf 47834460741651) (lf 47834460741651)) (node (lf 16980582645) (lf 11946033202) (lf 16980582645) (lf 16980582645)) (lf 3408255)))) (node (node (node (node (lf 155655) (lf 864780748316999696) (lf 155655) (lf 155655)) (node (lf 2751782949) (lf 9298023787849274884120) (lf 2751782949) (lf 2751782949)) (node (lf 12544200348022960848916) (lf 14966898758) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8121147497) (lf 127556503011396) (lf 8121147497) (lf 8121147497))) (node (node (lf 11476885643) (lf 1080958479508570156) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 7896071249239915102252) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1990885) (lf 1099000918718709842) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 1098999263142838352) (lf 2023663) (lf 2023663))) (node (node (lf 10268876947) (lf 981897981551394894) (lf 10268876947) (lf 10268876947)) (node (lf 102816351084699) (lf 9298086860234290741312) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638241449) (lf 9395732492) (lf 15638241449) (lf 15638241449)) (lf 3162407)) (node (node (lf 1319063) (lf 7600923328666862616592) (lf 1319063) (lf 1319063)) (node (lf 14698537163) (lf 1004413776973873164) (lf 14698537163) (lf 14698537163)) (node (lf 62129856946257) (lf 8117450188125295378468) (lf 62129856946257) (lf 62129856946257)) (lf 3375457))) (node (node (node (lf 872488965) (lf 878297595049787416) (lf 872488965) (lf 872488965)) (node (lf 15570641060) (lf 6715398561528040243240) (lf 15570641060) (lf 15570641060)) (node (lf 1761433) (lf 1004411580500721714) (lf 1761433) (lf 1761433)) (node (lf 8255266875) (lf 15570108496) (lf 8255266875) (lf 8255266875))) (node (node (lf 11610988677) (lf 981891932828155950) (lf 11610988677) (lf 11610988677)) (node (lf 12550824083) (lf 7084369475098456277038) (lf 12550824083) (lf 12550824083)) (node (lf 7852597349) (lf 945846087204503560) (lf 7852597349) (lf 7852597349)) (lf 1056833)) (node (node (lf 14429659287) (lf 1080983770423492698) (lf 14429659287) (lf 14429659287)) (node (lf 1581247) (lf 8855419053356566134862) (lf 1581247) (lf 1581247)) (node (lf 16846250187) (lf 97866467393556) (lf 16846250187) (lf 16846250187)) (lf 3277107)) (node (node (lf 4362346521) (lf 9298140877041540218896) (lf 4362346521) (lf 4362346521)) (node (lf 129757137682628) (lf 1004418175557320724) (lf 129757137682628) (lf 129757137682628)) (node (lf 7852679251) (lf 11140562982) (lf 7852679251) (lf 7852679251)) (lf 3309929))) (node (node (node (lf 882795696851353733) (lf 774711505823563816) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 8633913991695816810658) (lf 9150422822457658785832) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8191345281055680184474) (lf 122608700489796) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68726792364093) (lf 107757508788284) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 9346855575561) (lf 1116999922186387510) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 9150512897748741242926) (lf 1499191) (lf 1499191)) (node (lf 16443547813) (lf 13556596744) (lf 16443547813) (lf 16443547813)) (lf 3449251)) (node (node (lf 6107127827) (lf 8855121781696298680336) (lf 6107127827) (lf 6107127827)) (node (lf 1630403) (lf 122606552645640) (lf 1630403) (lf 1630403)) (node (lf 16980484331) (lf 9002902902068126203924) (lf 16980484331) (lf 16980484331)) (lf 3227973)) (node (node (lf 1400995) (lf 6862963498122637312024) (lf 1400995) (lf 1400995)) (node (lf 999912930287337614) (lf 1004418176631062564) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727329415253) (lf 115460130095146) (lf 68727329415253) (lf 68727329415253)) (lf 3309941))) (node (node (node (lf 9740061023700435124228) (lf 1116999921246863400) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 95119232770189) (lf 6715398563727063498796) (lf 95119232770189) (lf 95119232770189)) (node (lf 1827023) (lf 1062958376529264710) (lf 1827023) (lf 1827023)) (node (lf 1139548161054703836) (lf 8117513256112264724548) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10403094675) (lf 927848738507571264) (lf 10403094675) (lf 10403094675)) (node (lf 8120705079) (lf 1080963973643927606) (lf 8120705079) (lf 8120705079)) (node (lf 66528037642343) (lf 115454224498696) (lf 66528037642343) (lf 66528037642343)) (lf 3178773)) (node (node (lf 14832378005) (lf 7600833256674315042832) (lf 14832378005) (lf 14832378005)) (node (lf 15503843527) (lf 129755190755336) (lf 15503843527) (lf 15503843527)) (node (lf 7584210991) (lf 11006345252) (lf 7584210991) (lf 7584210991)) (lf 3490127)) (node (node (lf 88859811120682653817520134) (lf 6863008534118911098904) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1089990970954113218) (lf 122606955495466) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023543) (lf 129754318340146) (lf 2023543) (lf 2023543)) (lf 107214597963811)))) (node (node (node (node (lf 1138821) (lf 107212048072720) (lf 1138821) (lf 1138821)) (node (lf 7046766631) (lf 1116976278525345816) (lf 7046766631) (lf 7046766631)) (node (lf 1761367) (lf 1826896) (lf 1761367) (lf 1761367)) (node (lf 16712130805) (lf 115462009143366) (lf 16712130805) (lf 16712130805))) (node (node (lf 1155085) (lf 819750793317302307) (lf 1155085) (lf 1155085)) (node (lf 855780147877691534) (lf 9298023798844391161900) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1990887) (lf 1099008066416705644) (lf 1990887) (lf 1990887)) (lf 1958079)) (node (node (lf 10268876933) (lf 1117005970372755534) (lf 10268876933) (lf 10268876933)) (node (lf 1126004372998078634) (lf 1135012667535818816) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16712016041) (lf 9395896332) (lf 16712016041) (lf 16712016041)) (lf 3326247)) (node (node (lf 1269911) (lf 8855301925681393827856) (lf 1269911) (lf 1269911)) (node (lf 129206509461643) (lf 1099000914021089292) (lf 129206509461643) (lf 129206509461643)) (node (lf 13577380161132323242064) (lf 990882084149657636) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3490145))) (node (node (node (lf 1409392645) (lf 878307490654584856) (lf 1409392645) (lf 1409392645)) (node (lf 58827026571307) (lf 8855220874082240544808) (lf 58827026571307) (lf 58827026571307)) (node (lf 51133398278219) (lf 107764957872188) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 127557442535506) (lf 16980599003) (lf 16980599003))) (node (node (lf 1140973575) (lf 1135002774548742190) (lf 1140973575) (lf 1140973575)) (node (lf 133602945163411) (lf 9297978763947629002798) (lf 133602945163411) (lf 133602945163411)) (node (lf 7315693637) (lf 1098968476816801800) (lf 7315693637) (lf 7315693637)) (lf 17249018097)) (node (node (lf 14429642887) (lf 1117024662070427760) (lf 14429642887) (lf 14429642887)) (node (lf 1581121) (lf 1080981565829988436) (lf 1581121) (lf 1581121)) (node (lf 1941613) (lf 111060607123476) (lf 1941613) (lf 1941613)) (lf 3391803)) (node (node (lf 532513) (lf 6346436649659320827928) (lf 532513) (lf 532513)) (node (lf 1062970471896088716) (lf 860280998322323492) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16846332147) (lf 115459861659686) (lf 16846332147) (lf 16846332147)) (lf 3244397))) (node (node (node (lf 4765048839) (lf 878301994170105896) (lf 4765048839) (lf 4765048839)) (node (lf 1417261) (lf 9150449844055423057960) (lf 1417261) (lf 1417261)) (node (lf 1810525) (lf 1004423676336767044) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 127550328799292) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10035389081661512728584) (lf 878307492936286266) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 65424633258023) (lf 9150666020136072118318) (lf 65424633258023) (lf 65424633258023)) (node (lf 7047274535) (lf 15570108424) (lf 7047274535) (lf 7047274535)) (lf 3227913)) (node (node (lf 1269899) (lf 6715371526736136437776) (lf 1269899) (lf 1269899)) (node (lf 1459221260487139394) (lf 1826824) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 132507057823917) (lf 8117513229723985657876) (lf 132507057823917) (lf 132507057823917)) (lf 3162439)) (node (node (lf 10773348923201055662114) (lf 8855211858086892765208) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7583965263) (lf 1062972118612672548) (lf 7583965263) (lf 7583965263)) (node (lf 112434676557187077582389332) (lf 134151828045866) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3187075))) (node (node (node (lf 1138699) (lf 819749701120606252) (lf 1138699) (lf 1138699)) (node (lf 95119165653132) (lf 9150368781461153497132) (lf 95119165653132) (lf 95119165653132)) (node (lf 1585337443753263136) (lf 1004423676739420234) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 1007727) (lf 990900775847329862) (lf 1007727) (lf 1007727))) (node (node (lf 14161240211) (lf 963877535526600768) (lf 14161240211) (lf 14161240211)) (node (lf 4362412057) (lf 9298276005921082507318) (lf 4362412057) (lf 4362412057)) (node (lf 13282160193960349040680) (lf 1098993765584617480) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3326229)) (node (node (lf 990879889287708812) (lf 9297933711458680799248) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 118211393151111) (lf 1004393985764278284) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194347) (lf 11006509092) (lf 16175194347) (lf 16175194347)) (lf 3391829)) (node (node (lf 100616656707719) (lf 7896026202248525037592) (lf 100616656707719) (lf 100616656707719)) (node (lf 8929206034056095482002) (lf 945860936517435434) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 13556596796) (lf 8121147447) (lf 8121147447)) (lf 119859854393379)))) (node (node (node (node (lf 1204359) (lf 1080971122617221136) (lf 1204359) (lf 1204359)) (node (lf 57727112224777) (lf 9298239960631389061144) (lf 57727112224777) (lf 57727112224777)) (node (lf 1540295949585793046) (lf 14967079004) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16712114409) (lf 134153707094086) (lf 16712114409) (lf 16712114409))) (node (node (lf 1206988890464952324) (lf 837765199141748782) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 8781505959233624260750) (lf 1080958476085788716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1925315) (lf 882782497342062600) (lf 1925315) (lf 1925315)) (lf 8658067569)) (node (node (lf 1677910023) (lf 119859854393428) (lf 1677910023) (lf 1677910023)) (node (lf 35738222026797) (lf 9150666030031676768320) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315742763) (lf 129751768203276) (lf 7315742763) (lf 7315742763)) (lf 3309867)) (node (node (lf 1237135) (lf 9150512881256066826256) (lf 1237135) (lf 1237135)) (node (lf 13624713357) (lf 12819005460) (lf 13624713357) (lf 13624713357)) (node (lf 141303419347177) (lf 8560280132286187012132) (lf 141303419347177) (lf 141303419347177)) (lf 3195235))) (node (node (node (lf 4630683653) (lf 963877532842246168) (lf 4630683653) (lf 4630683653)) (node (lf 96218878664843) (lf 7084369471799921393704) (lf 96218878664843) (lf 96218878664843)) (node (lf 12765696388745191374874) (lf 115461539381308) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16846250203) (lf 129757136912476) (lf 16846250203) (lf 16846250203))) (node (node (lf 11745239183) (lf 878307492667850806) (lf 11745239183) (lf 11745239183)) (node (lf 16443138213) (lf 7600923345159537033262) (lf 16443138213) (lf 16443138213)) (node (lf 6778560549) (lf 990883183660941320) (lf 6778560549) (lf 6778560549)) (lf 3162371)) (node (node (lf 1677910025) (lf 6198790635077291409424) (lf 1677910025) (lf 1677910025)) (node (lf 140750441922720) (lf 1135039055815114836) (lf 140750441922720) (lf 140750441922720)) (node (lf 110016824881924623630630956) (lf 127553281785876) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3408193)) (node (node (lf 12953329817) (lf 7084306412609045069848) (lf 12953329817) (lf 12953329817)) (node (lf 61028331806795) (lf 1004400584444756004) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577880243) (lf 1044926379994873894) (lf 16577880243) (lf 16577880243)) (lf 3375473))) (node (node (node (lf 13355901063) (lf 878307491728326696) (lf 13355901063) (lf 13355901063)) (node (lf 33538124898317) (lf 9150512894450206359592) (lf 33538124898317) (lf 33538124898317)) (node (lf 8389369941) (lf 1098986074036666436) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719085) (lf 7748524331441874059332) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10738606222) (lf 107214866645050) (lf 10738606222) (lf 10738606222)) (node (lf 135801968418983) (lf 9150422830154240180278) (lf 135801968418983) (lf 135801968418983)) (node (lf 15638257863) (lf 990889780730806280) (lf 15638257863) (lf 15638257863)) (lf 3178765)) (node (node (lf 14698111123) (lf 756683907872915472) (lf 14698111123) (lf 14698111123)) (node (lf 11953940565910645915652) (lf 108864469516296) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16980484325) (lf 747687702123823140) (lf 16980484325) (lf 16980484325)) (lf 3342663)) (node (node (lf 11611218085) (lf 7084333434206809341976) (lf 11611218085) (lf 11611218085)) (node (lf 1513271052884099088) (lf 1004410480183771174) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 13724936101522781798484) (lf 8117513241818613563434) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3416479))) (node (node (node (lf 2885902347) (lf 864785697394393132) (lf 2885902347) (lf 2885902347)) (node (lf 1062944631225090188) (lf 819749695819005996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 942181) (lf 129755190755408) (lf 942181) (lf 942181)) (node (lf 2105591) (lf 9003002008747719229510) (lf 2105591) (lf 2105591))) (node (node (lf 46730922074131) (lf 1080971125838446656) (lf 46730922074131) (lf 46730922074131)) (node (lf 1531963) (lf 9150449853951027707962) (lf 1531963) (lf 1531963)) (node (lf 16175145191) (lf 1099005860212703240) (lf 16175145191) (lf 16175145191)) (lf 3490079)) (node (node (lf 120957017686156) (lf 9150368766067990708240) (lf 120957017686156) (lf 120957017686156)) (node (lf 1908935) (lf 14966423564) (lf 1908935) (lf 1908935)) (node (lf 16040943823) (lf 129753378816036) (lf 16040943823) (lf 16040943823)) (lf 3424599)) (node (node (lf 127005338427527) (lf 7084387477402337886232) (lf 127005338427527) (lf 127005338427527)) (node (lf 64327135158341) (lf 1062972119015325738) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130775) (lf 15570108476) (lf 16712130775) (lf 16712130775)) (lf 756694357259911184))))) (node (node (node (node (node (lf 286725) (lf 878301992559493136) (lf 286725) (lf 286725)) (node (lf 8486322021408760414342) (lf 864774696976515096) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 64327672045589) (lf 13154902084) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 13153992772) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624254603) (lf 963877534184423468) (lf 13624254603) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 8855274919476792344620) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 106994141370981130044981282) (lf 1062972121699680338) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056431) (lf 1044950569250865232) (lf 2056431) (lf 2056431))) (node (node (lf 1243039678052057092) (lf 113262784577614) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 94905178124558541550665754) (lf 927847081992372288) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16175145189) (lf 8560036924712169029644) (lf 16175145189) (lf 16175145189)) (lf 3260709)) (node (node (lf 188431) (lf 9297978747454954586128) (lf 188431) (lf 188431)) (node (lf 50033081278475) (lf 891817738975625228) (lf 50033081278475) (lf 50033081278475)) (node (lf 8855513644349823500462) (lf 90165322678308) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490139))) (node (node (node (lf 1597579) (lf 774708756306296856) (lf 1597579) (lf 1597579)) (node (lf 127554691580068) (lf 7600833269868454576168) (lf 127554691580068) (lf 127554691580068)) (node (lf 14430036119) (lf 16376127604) (lf 14430036119) (lf 14430036119)) (node (lf 8389615675) (lf 134153975529546) (lf 8389615675) (lf 8389615675))) (node (node (lf 11611021453) (lf 927848737299611694) (lf 11611021453) (lf 11611021453)) (node (lf 12550856883) (lf 9150666019036560490540) (lf 12550856883) (lf 12550856883)) (node (lf 8929278100447367282850) (lf 90163980304392) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 8658034753)) (node (node (lf 10268893331) (lf 1080981571400237142) (lf 10268893331) (lf 10268893331)) (node (lf 516155) (lf 1117005965339295822) (lf 516155) (lf 516155)) (node (lf 15906726059) (lf 8117306064141126238228) (lf 15906726059) (lf 15906726059)) (lf 3162419)) (node (node (lf 8191210140627507527822) (lf 1134986279256752144) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14832672909) (lf 1004411578487455764) (lf 14832672909) (lf 14832672909)) (node (lf 140753663541480) (lf 765703200144965670) (lf 140753663541480) (lf 140753663541480)) (lf 3211625))) (node (node (node (lf 11074183301) (lf 1116999920173121560) (lf 11074183301) (lf 11074183301)) (node (lf 102816082649227) (lf 9297978760649094119464) (lf 102816082649227) (lf 102816082649227)) (node (lf 138003542139083) (lf 1004411581708681284) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 882803388868755506) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892706439) (lf 981891933365026870) (lf 13892706439) (lf 13892706439)) (node (lf 16376021140) (lf 9150449847353957941294) (lf 16376021140) (lf 16376021140)) (node (lf 15906676933) (lf 491528) (lf 15906676933) (lf 15906676933)) (lf 3293443)) (node (node (lf 87971199107220) (lf 7084234350616960499728) (lf 87971199107220) (lf 87971199107220)) (node (lf 614467) (lf 122604941836296) (lf 614467) (lf 614467)) (node (lf 139104396091627) (lf 7453367392674450538516) (lf 139104396091627) (lf 139104396091627)) (lf 3547567)) (node (node (lf 417827) (lf 9297915701458217795608) (lf 417827) (lf 417827)) (node (lf 12322920481182758518798) (lf 1004413778584485924) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 2007157) (lf 11408998442) (lf 2007157) (lf 2007157)) (lf 3178869))) (node (node (node (lf 22541666230281) (lf 1080956280485314600) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403915789) (lf 9150666016837537234984) (lf 59926403915789) (lf 59926403915789)) (node (lf 2072797) (lf 122608834707526) (lf 2072797) (lf 2072797)) (node (lf 1153060609606975724) (lf 945863679390908484) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5570256915) (lf 1116999922454822970) (lf 5570256915) (lf 5570256915)) (node (lf 9076653868811560468630) (lf 9150449851752004452406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15503777959) (lf 990899676335603720) (lf 15503777959) (lf 15503777959)) (lf 3457297)) (node (node (lf 14832328853) (lf 6715389541134645952528) (lf 14832328853) (lf 14832328853)) (node (lf 12027736546106338197510) (lf 14965932040) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211051) (lf 765702101975515172) (lf 7584211051) (lf 7584211051)) (lf 3359055)) (node (node (lf 8412490009117514285188) (lf 8855220865286147522584) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 63228026216531) (lf 1099000915765919782) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712114405) (lf 115460666966066) (lf 16712114405) (lf 16712114405)) (lf 3441023)))) (node (node (node (node (lf 155659) (lf 878307490117713936) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 8855364980474223640600) (lf 22542605918217) (lf 22542605918217)) (node (lf 12544308438262509879316) (lf 13557555274) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121131113) (lf 129755526299716) (lf 8121131113) (lf 8121131113))) (node (node (lf 13624369291) (lf 1116987276527599660) (lf 13624369291) (lf 13624369291)) (node (lf 96218744414351) (lf 8043645201829859950636) (lf 96218744414351) (lf 96218744414351)) (node (lf 1876163) (lf 1062972122370768988) (lf 1876163) (lf 1876163)) (node (lf 2023647) (lf 1099005860212703312) (lf 2023647) (lf 2023647))) (node (node (lf 1220755) (lf 1080977167783411747) (lf 1220755) (lf 1220755)) (node (lf 138001260109995) (lf 981890277923520576) (lf 138001260109995) (lf 138001260109995)) (node (lf 16712081641) (lf 107761535320076) (lf 16712081641) (lf 16712081641)) (lf 3211559)) (node (node (lf 1319055) (lf 864770298930003984) (lf 1319055) (lf 1319055)) (node (lf 15772278987) (lf 1004423672578670604) (lf 15772278987) (lf 15772278987)) (node (lf 62129722695761) (lf 9002893903664964468772) (lf 62129722695761) (lf 62129722695761)) (lf 3408225))) (node (node (node (lf 1409359877) (lf 878301993096364056) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 6862972514117985091624) (lf 1400875) (lf 1400875)) (node (lf 2039961) (lf 1004418177570586674) (lf 2039961) (lf 2039961)) (node (lf 8255135803) (lf 15838576720) (lf 8255135803) (lf 8255135803))) (node (node (lf 1417357) (lf 1080971124630487086) (lf 1417357) (lf 1417357)) (node (lf 16308986035) (lf 819750795330633774) (lf 16308986035) (lf 16308986035)) (node (lf 7047258181) (lf 990882084149297160) (lf 7047258181) (lf 7047258181)) (lf 17249050873)) (node (node (lf 12282159251) (lf 1117012567442522202) (lf 12282159251) (lf 12282159251)) (node (lf 1564859) (lf 9298140911126400680014) (lf 1564859) (lf 1564859)) (node (lf 16846250155) (lf 9932603412) (lf 16846250155) (lf 16846250155)) (lf 3326259)) (node (node (lf 270361) (lf 9150666003643397701648) (lf 270361) (lf 270361)) (node (lf 120959836651660) (lf 1062972117538930708) (lf 120959836651660) (lf 120959836651660)) (node (lf 7852679219) (lf 107763280150566) (lf 7852679219) (lf 7852679219)) (lf 3342697))) (node (node (node (lf 1105927) (lf 878296496611885096) (lf 1105927) (lf 1105927)) (node (lf 8633859947400709554314) (lf 7600923341861002149928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9224371956933029675162) (lf 945863686705791044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 1098986069003108412) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 44531361882121) (lf 1135007172595253302) (lf 44531361882121) (lf 44531361882121)) (node (lf 3691405351) (lf 1080959575597416494) (lf 3691405351) (lf 3691405351)) (node (lf 15369543845) (lf 655368) (lf 15369543845) (lf 15369543845)) (lf 3383707)) (node (node (lf 3959644171) (lf 9150269686876188377104) (lf 3959644171) (lf 3959644171)) (node (lf 1663171) (lf 122606686879752) (lf 1663171) (lf 1663171)) (node (lf 15906726061) (lf 7748542319452104507412) (lf 15906726061) (lf 15906726061)) (lf 3260741)) (node (node (lf 1466531) (lf 7084324427007554584600) (lf 1466531) (lf 1466531)) (node (lf 1071978770998050958) (lf 1004423674189283364) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867109) (lf 120957688315946) (lf 68727597867109) (lf 68727597867109)) (lf 3252619))) (node (node (node (lf 9740061028098481635332) (lf 1134999476013858856) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130303739125925) (lf 6862972516317008347180) (lf 130303739125925) (lf 130303739125925)) (node (lf 193522637176912) (lf 1062972120894373958) (lf 193522637176912) (lf 193522637176912)) (node (lf 1153060609204256988) (lf 9002956971651933814852) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 12013707411) (lf 105564055699520) (lf 12013707411) (lf 12013707411)) (node (lf 3691323417) (lf 1116992771199762486) (lf 3691323417) (lf 3691323417)) (node (lf 66528037642341) (lf 120952453726216) (lf 66528037642341) (lf 66528037642341)) (lf 3195157)) (node (node (lf 14832377997) (lf 774698306382430224) (lf 14832377997) (lf 14832377997)) (node (lf 13893165191) (lf 129757338238984) (lf 13893165191) (lf 13893165191)) (node (lf 7449960527) (lf 107763145932836) (lf 7449960527) (lf 7449960527)) (lf 3211601)) (node (node (lf 100617059377319) (lf 7084369463003828371480) (lf 100617059377319) (lf 100617059377319)) (node (lf 981902380672499858) (lf 882810541734133802) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147507) (lf 134152364916786) (lf 8121147507) (lf 8121147507)) (lf 107214866432035)))) (node (node (node (node (lf 1204357) (lf 963877532305375248) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 1134990677303263256) (lf 57727112241161) (lf 57727112241161)) (node (lf 1540295949585891398) (lf 14094426194) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 16712130793) (lf 120959567364166) (lf 16712130793) (lf 16712130793))) (node (node (lf 1206973497100812292) (lf 819750800632234030) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1071961176664260774) (lf 8855364991469339918380) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1892547) (lf 738667307118723080) (lf 1892547) (lf 1892547)) (lf 9445859000902036996286)) (node (node (lf 1220741) (lf 1135020366734786638) (lf 1220741) (lf 1220741)) (node (lf 1126004372998078618) (lf 8855401031261475225664) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9150666052579048063144) (lf 115458116829196) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162411)) (node (node (lf 1269903) (lf 9150449830861283524624) (lf 1269903) (lf 1269903)) (node (lf 8634058124478159274122) (lf 860277698713649172) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323209296) (lf 1098968476817162276) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 927848735823216664) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 9150368779262130241576) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 67626072694859) (lf 122608700391484) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980598971) (lf 129756465823826) (lf 16980598971) (lf 16980598971))) (node (node (lf 3154255887) (lf 1135014320159031342) (lf 3154255887) (lf 3154255887)) (node (lf 133603213598867) (lf 7084387489496965791790) (lf 133603213598867) (lf 133603213598867)) (node (lf 7315693605) (lf 765703198936973320) (lf 7315693605) (lf 7315693605)) (lf 17249018049)) (node (node (lf 14429905047) (lf 1135039060579942512) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705601568) (lf 1080983764853276756) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 68727060930667) (lf 9932767252) (lf 68727060930667) (lf 68727060930667)) (lf 3506491)) (node (node (lf 1319065) (lf 6420223625954293252120) (lf 1319065) (lf 1319065)) (node (lf 129757137633420) (lf 1004396186398179364) (lf 129757137633420) (lf 129757137633420)) (node (lf 16443662547) (lf 127554489745446) (lf 16443662547) (lf 16443662547)) (lf 3309933))) (node (node (node (lf 11208351879) (lf 837761900606865448) (lf 11208351879) (lf 11208351879)) (node (lf 33538124898341) (lf 9298023796645367906344) (lf 33538124898341) (lf 33538124898341)) (node (lf 6241869909) (lf 1044942878508122180) (lf 6241869909) (lf 6241869909)) (node (lf 139105067245805) (lf 1098993765584617532) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10035389081661512712200) (lf 927843788759089210) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 65424633258007) (lf 9298239972726016966702) (lf 65424633258007) (lf 65424633258007)) (node (lf 6912794663) (lf 15838576648) (lf 6912794663) (lf 6912794663)) (lf 3260681)) (node (node (lf 1532059) (lf 6862945479326081286160) (lf 1532059) (lf 1532059)) (node (lf 1459212463387459588) (lf 122607492284424) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16980517101) (lf 9002956945263654748180) (lf 16980517101) (lf 16980517101)) (lf 3211591)) (node (node (lf 88255274378863047984037892) (lf 9150359763266782461976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436465169) (lf 12819152934) (lf 5436465169) (lf 5436465169)) (node (lf 13724936103172250681444) (lf 801734196187250730) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3219847))) (node (node (node (lf 1812045835) (lf 878301994438541356) (lf 1812045835) (lf 1812045835)) (node (lf 129753983303844) (lf 9297942734051098345516) (lf 129753983303844) (lf 129753983303844)) (node (lf 193522637078560) (lf 1062960575552520266) (lf 193522637078560) (lf 193522637078560)) (node (lf 974959) (lf 1098987168514834502) (lf 974959) (lf 974959))) (node (node (lf 14161436819) (lf 981890282822516800) (lf 14161436819) (lf 14161436819)) (node (lf 8120705065) (lf 7600923351756606799930) (lf 8120705065) (lf 8120705065)) (node (lf 13282196222757368004648) (lf 1044956066809085960) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3424537)) (node (node (lf 120957017735316) (lf 6715398548333900709904) (lf 120957017735316) (lf 120957017735316)) (node (lf 8486466157489704943750) (lf 860280996711710732) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 115459727441956) (lf 16175194343) (lf 16175194343)) (lf 3424597)) (node (node (lf 127005875314855) (lf 8855256894083166552088) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132995625029) (lf 1004418177033715754) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 655420) (lf 7986667575) (lf 7986667575)) (lf 136352529055779)))) (node (node (node (node (lf 1335431) (lf 1116982327450206224) (lf 1335431) (lf 1335431)) (node (lf 7046766601) (lf 9298275989428408090648) (lf 7046766601) (lf 7046766601)) (node (lf 14430134471) (lf 15570821224) (lf 14430134471) (lf 14430134471)) (node (lf 17249018089) (lf 13556645962) (lf 17249018089) (lf 17249018089))) (node (node (lf 11610988683) (lf 864786790262095907) (lf 11610988683) (lf 11610988683)) (node (lf 1466419) (lf 1135001672419541036) (lf 1466419) (lf 1466419)) (node (lf 1925283) (lf 1044912086343319560) (lf 1925283) (lf 1925283)) (lf 1056893)) (node (node (lf 3691192343) (lf 131954482479188) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311931) (lf 9298239982621621616704) (lf 68723839311931) (lf 68723839311931)) (node (lf 7181262891) (lf 134149814779916) (lf 7181262891) (lf 7181262891)) (lf 3391789)) (node (node (lf 1564823) (lf 9298086833846011674640) (lf 1564823) (lf 1564823)) (node (lf 15906611403) (lf 14966489108) (lf 15906611403) (lf 15906611403)) (node (lf 1153054011731837160) (lf 8707854084876131860516) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3228003))) (node (node (node (lf 4630814725) (lf 981891931351760920) (lf 4630814725) (lf 4630814725)) (node (lf 129204361732267) (lf 7600878305864728363048) (lf 129204361732267) (lf 129204361732267)) (node (lf 12765696388745191309338) (lf 122610311200828) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16846250171) (lf 134155183489116) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892722831) (lf 927841589735833654) (lf 13892722831) (lf 13892722831)) (node (lf 16443138197) (lf 864786791604420654) (lf 16443138197) (lf 16443138197)) (node (lf 15906709733) (lf 1062940778772611080) (lf 15906709733) (lf 15906709733)) (lf 3187075)) (node (node (lf 1677893641) (lf 6346364587667236257808) (lf 1677893641) (lf 1677893641)) (node (lf 140750441922720) (lf 1135043453861691476) (lf 140750441922720) (lf 140750441922720)) (node (lf 13429734148749317144620) (lf 129752305074196) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3440961)) (node (node (lf 12953329809) (lf 7600815246673852039192) (lf 12953329809) (lf 12953329809)) (node (lf 61028331806791) (lf 882810541331480612) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846315731) (lf 9002956955159259398182) (lf 16846315731) (lf 16846315731)) (lf 3457393))) (node (node (node (lf 13356032135) (lf 927848736896958504) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723179) (lf 1080956277062533160) (lf 59927477723179) (lf 59927477723179)) (node (lf 1567320846287716436) (lf 1099000917779185732) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 141304224719069) (lf 9002902928456405270596) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10738606220) (lf 963877535123947578) (lf 10738606220) (lf 10738606220)) (node (lf 855784546461073558) (lf 9297996782744185028662) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15638257831) (lf 1098976173398310920) (lf 15638257831) (lf 15638257831)) (lf 3244301)) (node (node (lf 12550627467) (lf 8855193839290336739344) (lf 12550627467) (lf 12550627467)) (node (lf 1876165) (lf 122608834625544) (lf 1876165) (lf 1876165)) (node (lf 15906676909) (lf 7231871364596804927524) (lf 15906676909) (lf 15906676909)) (lf 3162443)) (node (node (lf 11342749829) (lf 7600842268271616311320) (lf 11342749829) (lf 11342749829)) (node (lf 1728595) (lf 1004411579695415334) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250566740) (lf 8707854088174666743850) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3506557))) (node (node (node (lf 5033517067) (lf 864785690951942188) (lf 5033517067) (lf 5033517067)) (node (lf 129753983254668) (lf 8855256905078282829868) (lf 129753983254668) (lf 129753983254668)) (node (lf 827459) (lf 129757338239056) (lf 827459) (lf 827459)) (node (lf 2105583) (lf 945866977925791818) (lf 2105583) (lf 2105583))) (node (node (lf 46730922074117) (lf 1116998271643877440) (lf 46730922074117) (lf 46730922074117)) (node (lf 33539064487979) (lf 9298086856935755857978) (lf 33539064487979) (lf 33539064487979)) (node (lf 132506789404841) (lf 81373255860236) (lf 132506789404841) (lf 132506789404841)) (lf 3522847)) (node (node (lf 270359) (lf 9297942718657935556624) (lf 270359) (lf 270359)) (node (lf 1908933) (lf 1004400582834143244) (lf 1908933) (lf 1908933)) (node (lf 16040943791) (lf 134151425392676) (lf 16040943791) (lf 16040943791)) (lf 3490135)) (node (node (lf 127005875298439) (lf 837753099212242968) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734814781461) (lf 1099000916034355242) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 15838576700) (lf 16712130743) (lf 16712130743)) (lf 878294295977984016))))))
set_option maxRecDepth 524288 in
private def p25967 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf2e23683ca87a311b41e842e186620b82172c33105c90b9e19882e687db0d441f6431b865e0c6a18ac32f06290c4e1978312840f072c10342038396080a104c1cb041109460e6825087df0d441f7420183960802214c46b08510b7e19882de85c70cc417142b9839e0ae2129c1cd04a50dde1a6837687e70d441f94339865a0ce2229c46908a5113e234844e889b11a4226445188d211427b5c34d1f153da62648f6a9eb70d447ad4f3f839a3cfa252c4a51ed13e960dd8f289db70cc476d4fa39afe10246b74fa18af6169a37bc7d30ded3e7e22e8f6e9f3b041c796cf2d06b51dfe3cb877e8e631f4c3984f9b84760c4a7ccc15702e53e5e2ed835b1f2b1d443e64f9383760cf27c8c6f30f993e3e02b8f8904093e3627284df0c413e2e02f84e706ed18c60e786370c620ae27c4c0c5018200aa1adc34306b5006600c848f03cd3e1e24b802104093e16356847287e30d441f84f838912079a7c0c6a51efe0f843c087830fc61f743c6877b08e605fc20d4f6f836a3dba7bfc1510c5e0f8421e4f7d8c6e0c527bdc5770aea129a51ec33102560b7a3e8c7d30fa127be4f78a3d137a0bb44dc4a3d85f20bcc51e49ef85f60bc417b89ee9ef33de441282f910b93de617d82f710693dde5888b1707c22c627bac4df0a2d33e62678cf89ee7037c3a44f63868600f40828f2d06b50fc62e183f0948b29147b14e5782aa027c0b94e4f8d6215643334d439a86395c1ff8e4e9ee338446a083ff1c710fc607b83f09417282c500831d13ad21b6436890105ea211a7b7c6ad08e63bfc7534f6d869e14c42534f6b808609cc0f34f69892e00841034317865e0c5a7b3c18b032a051a573c42d07d9291657382f505d62912573ca5505de2b9a7b2c1930342051a7b1c9f9138a0ba45054f619eaa06dc0ca81769ebf03c41f94f5d88d610c27adc46908d60fb27acc4e509c21a5a7abc23b06290a8e0e382a29eab06dc0a34f5384d234027a8c35101e20fc2693c637062d34967a88d2507ee349a7a8c40507fe36620bec6b102f93d3e1a883f09e9b134c02984f700de3d2e3d686d98f161b627a4c85f106e0bd44764f479c3a389c1dd8e309cbf397c73283bb1cd53b1e0e584df04050cee19681bd06751c8676387209e8b02dc1464319865e0c627a1c32f0c6e0c627a0c15702f13cfe298809104a10a6e199829a9e7b0cb40dd83389e773424686825f1a393ce625784f69e6f0a5c79ac5830afe129a1abc34306ad3cce0e2807904711b261a3851f0d923cba798c03906b93cbe0e2807f04710d7625a835c8ea31e2c3a846f38f161bca796c7530deb1ce437a4cf98096079a673ccf319f20ff46734ea989ce3aa2795c56d065602dc1454f298d660cf219bc69f064a06d419183369e4f1aa41ed84749e4b06fc19e4f23868612d41ac4ec180f23bb26afc4b31d811de606f86ec8e4f0d34236846b06ed037e3ea872681b7037c0c780da8ed302fc06c46cf8432084c6af46cd8ef21df436786cd0f1a1da423a8181078d0fd607b83f49e4300cc1ac806b1e3f1b4c3a54f1d8986079a78dc03306b13c661a6805901920dda15ac02b1d620ad41714f1784da3c5602181e69e271f8c3904f118322068c06c4f0f8c6618c42534f0d9aea36cc1078cce9e1714a42c341e78392079a102c1cb04093aa60e58ea8867f0cb435b833e9e1318d4232866a9e0f06fc06f4f058ada165a781c56d03d60a321e7c46d01920f3a780c4751dff1d0c3cac7970f2903ae02080eb00550c1e3178151060d3bf6197863f02fb15d434b417b82f6062c0be4ee9890e3ba42a14efb8962076277cc4d700aa0da277bc1d700da3bd638186d38fae1b4a779c57b0b493bc63da87049ddf08740eb4eed805a033c04c4eeb890e3ba63d887d50f353b760e080371db93b9e2c7851b0a7d3b9632485409dc705940b581a69dc30d642a1874d0f6b1f3c3da4edf8c921772362c6c50f96177276ec26703b53b6e304813705c51d7e3af87d50e913b6625c803d08120d7276bc59d0b361a5a76ac40101ca041a769c7070de31eec37846198ebe1f5436e46138c26186434b4ed18af21692767c527094e009c12845a98af60a6a2a2c6170c3e1a5a2a0c54508f615022d1c5a30cfe16a2766c51b0a853b2e2ed848309ed3b266a082bd1a593ae631f831481db120427a40eb81da03ac0d343cf8b0a0f3a14cc333053135a6236858507a519be12f8d688cdb19b433d866e801300240018eb88ecb04ac0a3471588da0f3a365c6cb0e291d6e3c5875a8e2f1d9438b4ec78fc61ef23aac7d50ebd1afe35f87549d8b1d543ea87a49d871f5438b47578eae1d82760c6490a853afe09681a69d7b00240008ebb89a60d9a3d3c4f70d831b043d3472d8d8a1cb23abc6c10ead3ae628d83888d930e24364871c9d6f150c3af87658faa1ec2387c7d70e1d0a5619982948d931b243b247198e1e1f5c38c470d8faa1c3275ac72b0e371f3c38d4eb38f261b9e3e086e6826304c409a802a9d6304cc097802a9d5f04a4093802a867b0cb419e4ead8c6a05642274eab816e0352754c05f040d3a9e19283369d4b34241338dd29d4734046be82611ac93a860c6819502f13a7e0c7819702f1075e0e081d69d3b1a0c33d8157062d3a6e6ff858f1bf93a666f6858f1bd53a5e02b805b034d3a56134825f1a113a4e12f82651ac9) (q (ReplayFast.packedGroup 6 0xc410c84bb212f01bc84acef503b1424e028803300de424678f8356a11f0d8c846c4eb0701422e0b18641089d414e34f9052a1131a7c22c8474a05306cc1eb9028837f06fc19f5087843235ea842c4bd06b5420e0df8338a1033ac401582a905c541fe156831681d702140e680eaa0fb04dc21440f582a605ca079c0f501e6069a83dc32f02ae069a817c0c70af240ba83cc157063141de0ac839308a141d659383d713492cc635485390c4a116432a499d933a26bc1eb8b30933b0f6c1ea899ca0e7161406483d0a0e309645dc467182aa030c338506f8156045c0bd506d9ada343412c8dc69f7319fc3344735836a08c418e862f02a23ee418487350e7941ae042906aa07340e41ac506b8a4e093a834c1b51f71419e233866aa0cb02bc831c1dd04fd41860ab8d269d673acc06950278d5206cc813505f818a07e414d46fb8df6034a7f3c1b31fce03527abc1211eae11da82ec05103d941362c2904ca0b70a5482cc19d05cd1dae3128654878b0f143b58792a0af02bc7a0505588ba06bc829c4731f36194a7d3c69f1f4d41467c4829aa09f0d441a7844ca09b032414d504b879e3cfc7d65049895e0d62823c21f0b2d411611e8298a0871b043ce503f83de0a5c14a868d207d41060f7829b207f06741724fad81923eb281ec0990dc61d4a81dc75306b140e627b90378d821d2a81ac36b07a140ce31f8243063140461979010a0630dbc1e64f01836a3c027e6c24f049614c47e6502f86de0f42816c7830f1d40ae03380d4a05302e40694fe99fd20d6a813c56b01723c82812ce2f04ca35d2811c5a5010a15d41274fcf8d0e3f3a792c6b91e4940860a981550055407e0df8f288df71b9c37d501d82ae3d0a804c56d016e1e343c98f130dce1efc795900901a5406e33e86850cd5406637187b8a02f18dc33550158462371a300c6010d2d404e2b983c4a02318ec18b85bd8b7a1a5a807c1bb201b1ae419e500b8ae60a2a804c2610b29401e27b90058d821c0a801c67f0535400601c809a9fff02bc13d4ffd8f261efc373878d1e2602dc2b68f050faa085c06a4ffb8a4e093275fc46b1d7d3fe635081119d4e19543e5873c82170444085802a9f6f1ac47db4ff784620c227fac0a501b53efe0ac8fbe9f6b3ed42ca47b38d821eca7f9c38307893fc614a829b0afe09427f7c4bd1fdb00fc7f5c35503b23fa638587529fcf3acc23b4fe59e261b927f1c19d028d3f8675882e49fbf02ec1e34fdd8c82114a7edc5130b4d3f662aa84a69faf156c2d14fd587b63c027e9c12b05c53eee7538fbb01a50ade31d815b056e0c6a7e8c0bd1f9f08ec14c4fcd82c611427e5c5130b453f2609582e49f4f3e9c23a4fc789be08127e2c15908a13f0e0cb80d89f83189421f4fbf871a11423b4c0a503721da2338c391012516661c683ce8b27166433885929f7b1aac7534fbb8dd21d0a7dcc6ad1d4d3ede2ab8ed09e031ab47808ea69f2b3e542ef47c58e8a1f127dacfb108ed3ece23a8fb18f2a1f0a7d7c57b05313eb62c282989f5715cc1464fa98c4a10f23f0c7cb0fc13e9e32a8f9b8f961e3a7c7ceb301a93e2e10b8d7a9f030d643a886fc9ef31e7c3c64f578d8e1e327a9c0110df93d1625f85169e6f06243d14f2181a61654375c6eb0f893c6e2bc83d09df712e47cb4ee18af2167a767c3fd1a613b0664d8cd704c2330275dc57b052d3aae66b84b519912b9e1a88ae6856b0cc415a4a4586863b82436c5f31f011fae1998f368fd30d0c79047e783963e3a3f2c6a508e51f8e0e68ece8fbb0cbc7cd417d8c6605f2364c07f0d911f6e7bc886c8faf09947a947d586563d123e9c3331ead1f3e4f78a4486bb0d0c1ae47c186863c6a3cbc2611d811e2e1a28eba8f0f070477d42a1838e0a820e9c1c103a50a2e195828a8473071411c4237838a08da3a3c1b11d550da61a2836883db070c0f6428d86560a32143c32b050d0e261a3838885b30ca416c428986560a220ecc1c103b107560e081d483b707040ed42a5838e0a921acc34306b10d561a1835486cf0d141b346f98e8e1be23a2c7470e891c963a387248dd71d1c37541898f2e06223b6c7970ed91ce63cb87868dd31e5c374470b8e721c2a371c7390dc51b6e39c86da8e5f1ce439740118f160042370c78b0dc11efe3e087be8ed71f043b547778fa61dda3bec7d30ef91f2e3ee87da8f071f743c147758fba1dd239ac7dd0e691c7e3ee871e8f3f1f8c3cf46c78fc61b1a3c0c7e30f011d9e3f187668e671f8c39947bb8f761f2a3c4c7bb0f111dc63e787708ec71f3c3b146df8f9e1b7a3b7c7d70edd1e6e3ea879a8d7b1f5435e47738faa1dca33cc7eb0cf11f863f286788f471fa433c47a18fce19e23cfc7e10cf1121e3cf84868f3b1e74243479b8f36121a37fc7a3090d1bf63d0848683131bf40c446fb8df6062237cc6ff03111b1e37c818880231b1c00846c38d86004235ec6bd00210c2e193830a86130c9c184438b868e0e2a1f5c34907d53e160da8f849efb0cbc7be4f6d839a3db2693c32f1a4d3d7e1a88f5e9e4f06cc7934f2f8a3e3cba1fac5c307e93b661a18ed89dbb12dc76e4307864e0c1a77cc3451df116a619985a89d730cbc75c4ead88ca3ab214bc333052d0a76199829c87a711b41e9424b839a092a127c1cd049d09360e6824c889711a42254397869e0e5a1e6c46d0799) (ReplayFast.packedGroup 6 0x2dec5ce8c1f16da182c86d8b6508123b643a787bb18fa176a5b2c03f21b62d941ff861d19152db601f90db00062db41ff84050812322c64184c10b7217ac3218663041a076461e8c850e0a09943da85430a3214745eb8bf498fb16b460b4c7780a2083c84b4c65807e4312630c0e12259312e3a88ed8988b198c30e85ea80d3014409f8068981710042d68ede97172e2c6034bf385da0be44ed4bd7865e0ccc8864b8b857e436c5b68c2707fa305a5b6c03f16cb3fac5b0c20d00052d7630785da968b301c01f80030422430a3b1c32f0666149c886400984ce075a001cc450012000c5a28763007e44da3b1cb450ec6000c89e84b116ca1e1a5a2c003227a12c45eb90f316a600c40eb87010e121c0c35f86d90d82304c60584d300a613d403683d906cd00266228c4b0706000c5a2800904ce096c5c540098a6a31146258b4500124414001913d09622f5c87981d70e061b046098bfb16ba1c0c36087090dc2000c89e84b117ae43cc2c78bfb16da1e5c5f94b458a6a00248828003227a12c41ce8b4504b6301c5a891070f0d2d1629a8009000644f425881d7168a2d845ac4c4b800644f42588bd721e6312c6328c610b1e146c63b825504b643bc5f94c7783aa31b6778853e9897000c89e84b118262fec3d7870b03aa14d4001910917ad1d5e0298756988b44f4001821d16a52fee2698b878b1e13d25b6c003227a12c45eb90f3227e2e1a3c5c4d300a60eec35f83668ec70d4c0018bd716da1d8c3c54b6d97ae0954877800304b22fa25b2c7090ea20d646034b61a27a2f5c8798c4509a6000c258821d00a6075c38087090e061afc36c86c106ce01b427a83d918952d16001913d096243023c5cbd704aa43bc0018b7704b644da3b1c3a9073a442489b4009800600c401b803f227a2f5c8798b59168a2d745b6839d16ca00245b0475787760d9a100c3a90701000e1008763225e2f5c879913d00060e741c0400397ae43cc6078c0b000608046098009877600243ab8ebc800708045dc80030ec72d4c0168b7a8007000c8978bd721e61e2c1ce83a918fa31dc6498c6d07763af43ac87630712147c5fd826d21dd1e2e89c8bd6840344ec3c5820121ef301c1d48c2284031e2c100820b227644bc5eb90f3183e302c6038b53073a014c8a08c13181e1e941dd90f68f170804897878b183e450c6114b8b96ee44145c551438416450c3d686d9228a2d4c5bd805321fe01b28a2cbd721e6302a8a1cbd7041643cc605914189a612ac27a858f182544fe26984f4a1fb40647664f838956134c2c784f50f6614fa3c5c201227644bc60f8c070736082c7c18b7b17ae43cc5a990ff00da1b4435f8c0b1826303c1dd878a9f072f5c8798b5300a6302a100d13b04022ee2581c75707110806581832f06662f5c19882030926080400d825317d11c7638e86e121912c0e89e8b0317ae3e0c1998331065e080c24982010036094c13d81910332301c1d2817896072f5c7c190fd225e1a5434182730b42300460383a70d061a2c335832f1826308c6018c1b0b1e0bfc3268b02a27b44bc60f513b97ae0d4c89cd12f21e60e0289bcbd704aa43bc6038c2317d20ea412c8b7aa26b16dc7a7512f86fe44ba899c2eb12cd44c61758a6ca25f301c89884bd06622f5c1998ec7044244bc10590c4a2630cc45eb83331d8e08845dc512f807e00cc5a5512d81ca0cbc19890db057216e4645512b84fe09d42938252a25343040eb51278eb61bf2892c21f00661d4c3a586db0d8201bc1798f38a2470bcc17c8a7a9f070cc4199820100260cc41998f83040543be197833106660934877824aa24309bc8664c578db244525e8cbd1096212bc5df4bd198ae12f45e8511f85960b141978331223b03bc15c511ba15a1c843ea511985d22bba88bc4c50cc617aa88ac05300dd444e2db8f50a1fb0cbc19883330402080c00e90fca223014c887c13f00dd44360428252a21701e404c51098d160cbc34a83310666095488484930a66082400d824aa2130cbc199825504b609345f451078e121d443e05105865e0ccc881c5310122094a880c0310f0d410e82184f6a1ff033c60950fd892a0ae2803c4b1200e1e1a87dcef500dd43e64a182ed128d43de35f878aa1eb16c43cd50f386620ccc878c4e700be0822769c03b027e3b4a877c49300360822876c4b703b63bc476650eb8e021c2438287550dc21ed41c4809907b214fa874c4bd007e438a7f4cfe903b5439e2c7853ea1cb01fc28f838aa1c743040ed50e1955a0bcc4ee50df82e60e9c0bb50dd8b6e17aa86dc32f0662436607b85c3057114f63da853ca1af2c741798ae4a1ab0cbc199832d13fa277411889cea1a70cbc19990bea1a304fc7a650cf95260bac54050cd865e0ccc7fd50cb85da0bac7c8c1051f22176a864c0790135431e17f851d1e65431686081d8a1871e1c860c7090ea20d6285fc08504953b4e0828ed30f0d42f626990bb80a60da285cc03b020a3b4c0ec50b789a63ce285ac1db0bb642ce3dd8706a16316bc2ed50af8b6e3d7a856c56d0b2942ae19386270f3d3eee0d88fbaa15307340e58296a14f1ae419d50a58d6a14442d045bd8b8216f2851c2b101f216dc164504580563e2482241d38076074a850c18f0e29404e05d9012a13f19f434685a0878b06cc05c83c508ed427605281b902f1426e0de8338a133))) (q (q (ReplayFast.packedGroup 6 0x1d243b983ea9353082c61484af08060d543a7874b0f761b0476547e383361a2418c8c210d021a3c5f88c55186e0b0415d8c5f0c4219a461587b78c960bfc3078b048bab30848248b7d0e921d2c1d18f690ee61b0416082bb041617545f19109192117562ea8c8307d7183c63d8c8d186610d41fb83ea8bab12bc79c90b7090613545f384031f2d07063f181c1073644ec234846d0a4a0e5c03a839b20fa308460490490ea61b8c8a2809a87cf163c06789a883832e7c1f381c10fc61754610907d176e147413084ab1792439c3db86e10f2e2d322eacc210fc60f9c4d58c8320fa17545fe8bff17d62fda5ffd07d0b5a0b045f58bfe97fb320c6028c508bab320c255907d0baa2fc46398c51038a098428e8349186a31322ead07d17d617543078bfc8bab12ac2ea8bfc97db40dc79c45d599062fdc1a183fd1e621d3c3dd85d50c922fb25fec2c117fd2fae130803909560d643a986e3219126ae04a89aa87cf07046108baf17aa0f9c256914087cf1f8c04a83e700722faa1f3cc210fc6070404a83e706b22fae62d89ab873243521f3cbaf17aa320c643874f0f760f9c1cc8c8f058232542d683f916b90f9e5d78bd518b6320c64382c1192a16b41fe860f1f2d07063f18c2113562fac0e083e717cb11ac23684d509a62f921f3c4b120fa2ff401b821b03ae1c2438186e10d82442c27a83db18fd07065cf8beb0fc641f44d58bfd1842074404a86930d02168413c81c1190630620e0c1c109621474235846d184a30347b58bd909aa0f9a612c51d09a60f9e60a834908d611a42c78c3515420f9c5514c058b6216b461582bf18bd2fae3f1907d17d52ff6133825917f926ae3f1907d135609645f549ab806e30842588c050ea60d644d54c0598421c2c86549ab8fc60e6c60447e3a1c61f8c6028037182230941338edd00f626aa602c037184212c41d28c0906b21d4c3858c0504c6432a3f1d1390fc544ee01c8c08a27300b45aa49a988d611a44d447e3a272309489e85c7173e320c89d8bbb04aa1a240cd868f008e13240f382bb062e17143f19145980a09745f547e38d260694293824d0fc607cc14d513ba1c62e7c1d2913d1812320c61084ad2275450e1dd90c0a277304460c807b07fa44ec1ad513da27a2e7a8a0c2c1192944e65cf9139227b2eec1608c28a27344e4608851b227a1b8c3dc8d5f180944f603d809aa2771d4c371809aa27309a4602513787761ec4897c75517a126ae38486e1013526a64d189ab07c226a2777c4b11ddd31be235846d00a601445f2cc6f1ed62f92896c60f19192f0e2938250976713542698bb31ed62f0a1f4c6bd07d21e6a884c60f1e71441e235846d09aa134c5cc8ba79ed62e9a7f3c3d701723f9a639c46b08da13542698c4797ba3dac6234c6b86c60e025f3c46b08da2f9c7b58c7297c711ac23684d509a62f8c7b58c6aa07700e404d86e3207544162938562a1e71aa47da50eb9f621652871c09521ab064c0cd8178a19712c401b81daa18b1b042794bbd886a1d243b983eb057e2ef2861c35718bb31743a947a18c221f443d050c180aa135c1b3509788ce05da842c74906a91b16362874e9fd73fac0824a45896a291283ec46908da402e0488531072d3fae378874f06ad3fa6235846907e93f0e17182e505563d6e0fb84a69e6712e47b14eeb8176402a76fcc8b08e93b562ab85a09d7b1a4c34085a09d6f01ac04b8c9d8dbe1b52649c6a907b63c9c645cfb10b2d1b0e36f86c2990b1eec3d54c8388d611a46304c7d8b6e3d6a630c0f107dd317637a810687eb0d441fa4b7597123dac5ba4c598ac614941d74c538c82058c18c41118d4218940884c4f839607241124c4ba06e13d2622c18b1f8530f603d851b21d530d677590e697eb093c2498204813b033c04e4bef80f602625ebc15908a52f4603d8bd097a7134c029836697a3146c1c4475789a61d5a5e5cc0b0f9a1bcc76a4bc58a3a09847994bbf89aa41725dac4d309ed2e8e2f486669737182483e4b9780f6146c75b8388972300dc0188c9c971709040af8312970711047af4b77807e42125b8c0df0e010fae07483ea96db12f401f81da96cb12f401f8fe887d716c41f54b4b98062ee45a58b83007e12f4871825504ae09945bb90cd17212d2e5dc8b4b180d2d6600782a4969700fc25e8b4b0e121d445a8c4bd007e0d625a5c1db04aa095c8698be88e5f14742a146ff854a1cbc37f4b45891626e624d85ea8ef3038c01e81050ef20a8a365c6cb0ea51bb609f89b888ff120c15141d383a62ee45a286ed057611fc86d8c07173a305c6018c0b18961f325a2c2bd184d1bb615e8c27180e1bb4611476384da434a376c47f16f6448486d82bb0dda2e6c5fa803d081203943b18105027e2d423b1c6f10e9e3b62376c27306862e7460b803d081216b40728b9d0006070c0cf819106620ccc0a38b5300a204fc08290d50dda432c35e89cb0466276a254c13f1ec511fe23f84b9180d11fe0e990db065e0cc42548c270b720ae415e82bf01c22f2c5cb83ff007a12d423f800303860af45b88bd30ec62ed408386ed07462f1403f86bd00a22d2a254cbbf057a31720e9d0db000607445a284a917a212f425d84b71706313c62e8c59057e16e43b18c3517462fbc106803b18c2095c0e987090de62d641fd8c4518a52d66082813f16b12d166038b8b168a) (ReplayFast.packedGroup 6 0x30c609b82e4985b00fc0ec4c29807e44a229ec53d0e0930960188051183342540364c159ed63c6414a4c1196762c441768aec92b7257c1ea895a981b0bec5044c0980b6081a602c9c314a60bac5214bff80be08125fecf1f00e52fee0288be097f30f5c5844bf78da201b25f5c6a5035e11da5f3c2ed13952f9633f868d0bce142c3104be3944628ac17989b497c300cc5f04a9787ae2a5a5f0c06d17bf3c7c3e04bdd82ae0c5a5edc0bd052916463c987bf0b212f661488586837306e406e4bd581be0a925e7ca690646294a5e6cc4b06b11b2e3658358979702341274ba38d0e19fc5d145d5869217525e4c4af207112a625784a8978f42a48224bc1835e3d5a15ac4a105692d762568b5c88e3115c2384069842601a25c3c4ab170d2efe01c8358977b12cc5e5409d805a02721e2c3d707892ede2b6911a97670f648134bb18d3e41525a7c4d9169d2d1e0d98b46801300dc0044baf807607625d6c4ab17f52eae25a8ecc975312ac7734ba784be431a5d2c1b31fa92e861958f02969b04cc5a64b9980623bba5c9c217177d2e4601f8b90971f118c83b4b8d88c63efa1a1c3431e612e26138906a8f6f03ec3db4b8188d23ab25bfc4af0f812df625c835a96f33fc41254b7588ae3e125b9c39101860f325b5c4d909b61a5a5afc529072d2d3e29084bf094d016602c81a6969b07d4172483d843e421a41dc83b107a129a5a4c57d094d2d1e05b83db1d663c9a1e3c0b907b215ac1e34b3f8b7217aa596c08504a12c8e33f86870cc90cee35b833a935315ac64944719efe40b423847e383660f5c844475d8b5e0a8a1f5cbed06b507065918c0913520f9c5a38053167e1f8c63e846908da13ac0e083551d7a2d245ea8c7f172600c41d3839d191e31e41f583bb17a62cb43ae83db0db601b25a4c4eb03822d1c59f87e3182a12ac1f38bfb0f4a1ebc35f870b17a60eec5a48b73171a00c40eb907d04b62de25a4c39d18212d1e63e83e708d211b42758b69135207045a383a9074e0e7475e8b6f16d62d8c5b3858f077610d45964b3f89d626a400347e396462cfc60482c10fc52cfe10d821f16992c9617782a296470f9c275835318d526ae59283d713451c9e09d8726935326a484783e68eb71d6c38449a981f61f8e0c9819b02ee064c0cd83a702e51e7601791108e4f182c7ae46fd88d611b462343e7981a11b42358f6b17b1080685981d8834b1b4c37740d98e9a1ed429d404f89aa134c23c804f1fd21e7410f81a504020f9c072872718e6036476982bd0df903661bc80d88e4f03941ff84a887cf11ac2368be11ed631a2100c1a5009e0afc5cf41a589aa134c3ce821f009e3fa423c84d109d62f9c30783e70382001c5cf870f0dfa0804018813b03b21f8c384870717ca1b643dd83a91352069463983fd18d10f9e340868f09d6188423580fb1eca10c20d2c47909062d72027c4d3009e441c39381a5005e2d7a0d2c4d509a6013c883879d027e087c4d586fd1eca1c9c344868103361a3c2758f5d0c4203644e085e503ba0c5c61c8a1713a60c844ff40d989a631f463484d50f3a1a4c0d28681032613ac1ff83fb18e62f8c1d383a518ce2e2406c8be50b3e0f9a393c4d508f21344235846908da3dac3938bdb169e0de400e80e3027e31cc7b183ff07de2f824d5c04f220e135423c84d108d611b410d81d90e121b644d58f6b169e04fc4d449ab89aa134c10d847903b21c24379804f220e30b4071879d027e0402027c1a10d1e0b8c26a84d308f2134427580fb0f6e1bf410d820102761e7401881d90e121b644d48bdf00de013c116820693531c9c027806e8f3b11ac2368b5f1ed62d3a100c4eb01f61edc37e821b0f3a3d74305820117ca1f8c0188b548fc7134c23c81d90e121c0c3a886c109f6163c3f18c7306f2319a3f1c47906b11e76275872d8d0211ac347862108611ca610e91008e1f11ac2368b748dfb11ac2368bb286ab2e7c00381c11842320c1008bcd16e60e8c1d483ab178e2f045e784af07ee2ef41aa4487810a093a1fac6db0eb90d1e591845d165d08061fa8487068e2e7c610820106f212c46418c7318a22f7415f8c2b0b6203a416782a30e521cb4387870703da00040ec448788da11ac7b58201838208045be43f5868e30842588c64868f086c61040079842001c3b987b7220e0d1c63e83a7175a2e9425783ab175e0e845d4851b06920af45d081c70b621bf43a887c116910d1e3db8bb10f6e0fd461084ad220e1dcc00386930d020e841d383ab17522e945d7859f17560d1c28d858f0fc61e7424390c48fc711ac23681c3121e2e641dd8ba6890f121c37e87b50ea214ec2e8835487eb11ac23485ad0b5e2eb41fa8ba08f6f1dcc0b880068ee707045be40078d121a04003866b173e001c3b982c10f6e3254648864d18851ede3db86470c9631023dbcc8f0c9230fa3b9cb9f0d02308434784690582188460e8c290c1e2d0422b8b3e87d731e421a8c86800f070400383ea8bab03a42d886fe87d7064c0cd8176800f132434986890d02001c293826f058219a42d38562800f001c3f183eb03361a2418c8c210d021a3c16082bb0c4219a41d48b7917022e543db8b7e87d70ea45c7400798420d0c2578b7d0baa0e8c7b48007000a0b0415d83eb18ea2fe45f18c3f192230c428f85af05fe1bfa1f5c4af1352320c89683f706aa)) (q (ReplayFast.packedGroup 6 0x46d62da85b30d2d46ce312845b0c9d46c60d891af86463a9a2cfc50f0b3d46b608781171f1146ae0d8831d1d4d46a618b80f90c8218ec1f64fab81763eaa8d3c5fb0bf2129a8d2c1dd0595468e28a90d48d6f1adc7c951a18ad60f642ca461997de18645e8519d8a0246728cfc6a900e146762848f0ea3370dac83940738d460f6c03887910f261f443df86110cee165a038c1b307b611da000c073000201c28ccc525072d465e0678d1ea32b072c14e5193869e0d2c1da519183623a9a8c7c11302f5428e25084a3214600aa4dcc4c51372158a8c6c34f0696127424785630759462e7038e2b080a34da6e0cdc11c1638fc2048d3aa313101470451878912124c2b14e359c6a38341ff8d3ca30b382c71983ff1a75460e2b0866ca303148c2b1517f8d0e19ec2d0517d89fa141c787517b815e05ea74dce9b1bed45e6343867b0b4945de0e08c20a2bf144485cc6b50b4d042625e83ff01ca42e2081c109000a040a83fc091220641fc01550eb8d521a7c58f4069805e01a25dfc4b5177d302e2598c0a977b00d45de486d88ae21b25ecc52b17b132463018c909da7180c7694fdf8ae63f7a004c4b70011323e3018c8ea0b718ec82d44658c6a1192618c60918612ffe2738bfe971f18f45c743e986920fa237fc1c70dfd3ee68af8c3e9f67198c1654ea585ea0bdc50a4ea39c5a183c7184cbf9d4632fc75282591a39161e493892d07c2247a26cc4d90b0d3dc679f83ae98cb12f46324107820e3b3e00780969b3b12e401e84091b3935766ae8ecf1ee13e5626481e69b871a1c7dc4dc19b8235042018d309b83101c2028e109ac30bb45204c398d5243ac61c4cbd997a358410e820f1b811386270820299871aa47d9859497b313845ec4cb78962014c60c4c9f9986085465b4c99993e085464c4da3944a28ac1768a229ac728944da82f9145533ee2618eee997f3a8c12d8ea49967390466b821d1af908461088dc31b46083c67d42119ac632cc1088cbe9ac708746b147c59f7a1f148ad4cf788060fdc67a4cbd997a32bc1088cf69ea7100c77d4d9d9f2a0d6202ac0551ea535866ce82171ac1358e6b182171b4545d617b82f114f545ce1068219197119961d38664a2e31384102516f9c8a102469f516d8422401a8b5c0331df530961078c249f17163c66b4ce39f1633546718ca29f1745ac7c58d58a2d708741078db69b7b335410d8ca29b131d243aa838a9abb3dc420084091c11338e10e8211197132ee2d685dc994f35746718ca7042232ea6aecdbd1b12085c6ae4dbd841e08746de51698ebe0e225d1c6870cfe199c5d185e31ef53b7e3548ede93e30bb44f851678522432a60cc03118312ff63e0803317f9458e01e84091df536c602980511b6145062e191409d2735d41338d149ba7458c7498dd304ae35f28b2cdc704c237fa74ac25d1d2a374a8b1cdc71bfe096c6b64ebd9d7a273a8b0c6870cfe19aa8afc6a9191545760e481df0055446e1798ae097cf3af45f389d68d271a54349911181e60fba82ad11122360be482a515b8d561652767cecf1a71456661c8fb19f62164a8abc1b522ab1ab423b8eff20d1454e3be8418a2a31794310514f871a0f327e1cf1f1f853d6e78f8137186232447ad4add814e0ec2500ca0105d62b72888d111108d442e34a86930a56094c8858089034d45362e8845d20a509e62ad8278a29707340e48274a29301540f64af98c4a2be24efc2f913bd451e0da8476a28b1f2c3274e4f8d0e393c2ac8ba31ef5450607b83f2a27b044c7aa513b82260b2a89cc6870d1a421e1539087062d30a625e8c28a1f344e487c82f905e6260289cc997129e0bac4c2437586ea0182896c33d031a0b92894c10f02e5448e4fe82ed13d9446e82a82ed105d444648082eb1199232e47f82eb11952e2e1538b8aa21702348735109883e0e02883c0bf07993bde0188ef6a1af27dc1768a08988f311c86b5101969a4202873c52b04a5393e2f18e4ea1c72d3415a4f97831a3e5a13cc1cd039209e286ac1dd0459433e05380da8107020c04081a6a19714ac12750c7870210b41bb50c5811a069a859c4d909c208aa84ac1131ec1423e1538d27210f06541715077832e0c6a5d8c62706422ec2835c11905cd419e295824c9fe3006c0628ff08fc318943f0505b855e2f7282ac83520930bcc45e5045839a072c0e7905aa0733acc21450378752168a813c1cb0392088a7f4c1b307ae11da7eac4950936161a591c4670aae2c8a7dfc2e305c204cc1024bcb862a2f2c18b4f97833a03722eac1c70ba93d96343867f20cd3d8e29085629eaf055c798c2a7062d3c7e0e581cf05c13c0e343867f0ccd3bbe26c8516969316045a44ee7855e0c5a541c2eb15053b4e0f782ab05c13b2e33f868d0bc2188275ed123219d3ace0e783510b86129a414c8271052129a756c88f1122129a648c2ab05c5323e1558fd297b707340e58bda98ff31fc5644c8d82b205d2643c089049d31fe56385d1157d31e61f08e8888cb11947e246c38d86026a63ac6a508ed31ce1538eda98d704dc1734c69824a106a4b6c3db07aa25b262ac053217a0fd40364c518cfe1a343104c4b8d3e11742394c4785f20bac578459187aa06bc2c84c4383de0892620c19505cd30fe354847698731aa42374c3589a6401a186c30d034d1646354859108ed30ce0b1815b07e5) (ReplayFast.packedGroup 6 0x11dc7da83c511ea20d447887910f1a1e4c29a806300ca1ddc3b386e70f7e0f1c814859706ca025403d84ab09ee2fb41da87a508aa1af407e83e50819412635481b30ad60f643f883411202412409d842d11ea17cc23b83c50f221e343c9877d0ece1b9c1e3902900a601ec016806f0da223c435e812307ca106a824c901069a0d4441a8431173641228f4c5d11c61413e91d880e9353488c47688fd101e26a44829231041647a482749a99352112c47c49a991fa203c105922311da48ec827842f11e2240422b84f1135147a61a5834d070210bc8f4523b91fa488c47683d9017248e60d980d5246f1b9c3c9919e88970d3c1a88635089548d62318d68a4471614911523391aa189431e88f8a46302e41ec81b301aa1b9c3c98f270fc61154913cd6911f1488e1a6834f01920f4a90fc195031a05da827c80f106a019c42e4ddf8a1e0e026cfc34d069e15e41e9466f9bbe19bc6cf4ddf84ae09946ef4ff9815e0ed27ddc579079535a60ac904e8e6b1a1c1e94071a44601c40ac891d02ae23740cb922711e23fe435680951ad21cd448383d7015e221418e8fba8e6b0d341a783d30b0a22a439a921ea44f403c0388197014a20546b481b3012a0d2c1a6834f123e1aa41ed83cd120e15ac1d685351e4135a61a6834f016e02e46b44b31815e4632038d22d10722cc403888dd1f4a489c4784071966201c47d288f080e3413c48e815105fa0c9c9168839035e48c49118027093a1ab4057909d110a094440a8735235622a43a18795031201c40588faf123d48c61a68351023e04849104ff9814a2052598d04f123a248c22c8ff911ba2cc449086b711e20c7c7b74b31a09e24744918459245a20e40d787e516620be44784b318f1e1f2c91180af1ff22374827891d124622141908b31201e247a7fcd22d10723fe447886b7124248c474e8f92a4630a9c17988c2a45f0c6433d8f929ff33fe4491522d836e044c0bb4ff9a09e247422c8625244602bc0da834b069e22141918ff9245714d41d65229814a488a913d223093a0be417582f51242230c43085ff054e0b8418981ef015e121a912c2a723c9488e1a5834f075d48864618b9b123535a64838d691151487e05788849f1b17fc1708f8d1f7d48760a9810f02ed486e0dd8176a4333aa48265217836e41ea646c1b71919198618f914c8cb7198432d86968ee31dc41ee5215854e44aa291c08f072d148629085230d2d484e2af854f094d484652a8a4d063e29aa186cf35094e149c14c42db85b60c32907c67b0b892a5e54b897094b70f5c52d43f38b6e0fca1cac0c30729058635a8160a403149c900520d967e0b0a905c03d06b148264ac82ed12a9481e13f808504ed281e79e8a06a40b19f434685a6a407156413b4b5985fe2d6411c520197860934044829a88f70eac0bb4395872a1c5211bc03900f2026436e86e31d861d4c11b847b06b147fe5ff8ea91f5a3b6c7b54f9d807a10147ce4a0f87ae283a7d0c6b91f4147b635a850f1f4131d60d98c74a3430ca42fa87a2981304ac60441ed8b5e07b2796cf2d02053a5674a8f3a8faf1f5c6be82631a3931ae3048c6a97db2fb45bf4bc58882450238ec71d1789419e15e8eda9fe713340f34c57840e3b1c02b82988e2f315c384454384be150c38b8f2e9dbb092c0619066974f0be48f6476d974e3b0c3808edc8e83126c1f946e98e861db41ec856b01723fcc05c83d90e861d0437487bf01a6468404a8535076518062358600817b02f40dc51fd87b21f128fdc6b10a2616827c8c4c9045906062d680e51f21035e6238a1a81a303440c080d6a05b0ca408f86f88eeb065418b441388e6104c3ba878e887f11d4816843ea3f30f6c5094ee78c763b9a8fbd1871e893ec61ed8fb11e4d47d6233866ca18b092c04490c4a3e715b4645c6a9233e0f6c64550098d52467c1ed900887db110c1f64c3d896e30f28f8d1411735470607491c096e303a45b891c0a3df140c28584a6a3330ebc8cc83b6a3db0bcc57185d115d13af68a090af05890a8e1518ebc981b0bdc6064b1d94360bd458e4c3d806e099c61e51eb8926122c28b51e9892e123c28b51e78932124428b5195839a46528f2c5ff05c5478e15482dea3c31a1c18b4be7896e31b400442a3866a2f9a0f6c4d5059e085427b87a50e1a037c0f6800d054545a60238f1ca07b09bc7ca40558386015265dd03d0f812d468b48b50840312ec1008cba973312c410e8b99200a2ed28efc45716ea40b47bf51dd88b63dfa3c1c18d06791dee3c1877a82c33dec2d3415d82c205728edc2bd062d476635a86b10bd547560b1863d07e247528ebc16323ab190418b51d38c822e328e8cb9b22823b6a8e7c491094617aa8e6c4c10bd5472e1a791ca82bb05740154393872611842a683aca3970e3c2534fdd87960f34346819d085130f661e8edc8c7b058c7ee444b88c2112a31cc6390c7a129a8e4c5790e291d7e3af83588edf1dbc3b051c784ca357a772c2691dc947161058c64a387033c8de421b84362eba03ecec300fa08e40a586bca38316c415151bf88ce460a1c5c51b071546f6016806ca24b13540288749224a1c3482e5067a0ce440c38a51bb866217fc34b4fd98a963f628dcc57b22bd3a5e74b8208a16b12ec85a51b78036030410385a88b7716fc2dd86969b170fe46c54d9987fa36623b8c7710e99)))) (q (q (ReplayFast.packedGroup 6 0xd447ee88a68b3f15ac2b988ae8b2b0d341a885f30bea48fa27bcec517690fa6490834b069e173449a8e85246a24bc22b876b0f261efc35e84f711660fa44108b470b3e42b21f4c6bd0ed61e4c3df85cd126a240474283e90b2913de3b585cd1d0a24d448086bd0f261efc2ca87f71242173449a8e85120248d4497876b0f221ddc3c687670f261b9c3df86bd076a488c48a83c710420fa629a83e90a7224ec233865487d31284247849d0696125c1a78add1d590f1e0da845722b640a405c83c7078a324c06a84d3070a0e1c255802d00a6087c27b8f4d17da1e9409f83e908191af62e6893507b61af23b5c921246a24bc22b85cd1d0a24d48cf846f0d7b20841ea88811229195691a85cd126a009c1a58655233e22944104655a47a1e4c3df85350b9a24d44808e850caa2084440891507aa165232ac3db0b2917362e684631ad217367dd89151242009c1a5834f125e115c2e686bd12761a7c312876b076a12948cc83ad0a6a156c5c488910caa1f7c3ca8fe9014a208232ac69f0caa0c844738157245d1dae35e893b0b9a2484497845706960d3c494889124561daa494c5cd06960d3c2ad8ff88d7b1af42e6c4670b9923361dd8d448b9b24844978fbb122a128424785eb1276233441085cd07ae24a41f087e30862044c6a548cd9276248422b834b069e02941d885350ab62244423c76b1e4a12923b5c69f06463e147cd876a8fc70d2c1a88e6708123a222e6c34d06a22e6c4668fbb122a20841eb87e3108e3a247dd891510420f5c49085cd06960d446a891631ccd211e089900f20a91f8e7dd89150fc61e3c3e5879907ae06cc05c86250d3e248422b834b069e354c0b883b10a6a193c1fe81131cc2211c21c902c9aa73eec48a892106960d341a78d5308020ffc72f4d5392420d2c6a4cd5307fa35226a2c34b069a35341fe8d449a970d341a783511a9e35441dd8d4a817f0d341a780bea48f0d341a885f3248d40260d990089f931284247849d092e0d341a885f30bea20ec5cd882e9dff1a7c8d88eff1fd106f62508029076a12947c381bd067a0b1c33e8fc9057144ee0ee913aa49f403c252483f869e0d4441f524d854e0b1a925c34d06a223045cd8908a09f0d341a8904ea493420c252411f869a0d44090811f11e9491e2fa88f4a48b0d341a8889b173622aa921c34d06a2218c5cd8854a437055c90d524181f645ea91fc9251736231a8a2d1450f1d48ee7d284a4914b220445251fd8ad647f275ac5b11d6902fe05f83d2a467488c45452319f7624da913c9271e4a205a616c56d12251f6e51e91490fb512f625e8c2ca3270a7c0f482cf10aa45262ff82e0a1130ed44544eb581d20bfc1528eb51e5d3e360ab8312987300c425b8c6d03ad1dd615382e105be1a143ba4bdf896a1f02482c4bd03ad24062b6856b122a488c45948fd97be01ba26bc4d7229123e6160817a91eb23445cd892a91e30d2c1a783d71f7624642ab88ed88ce0eb2407c3290656226a252c80f094a241446ac881117b112c013834b08ce2296052919891030d341a79106901f129448288f1012a0ed445e88fd114a203c05b8027093a06cc47680d30dca3c4c0578f2b049e220411888d491e323c447a48d5a03a235247ac80f11da06cc1da88a5117a23f42b691930a6a43ca478c4a508ce241245ec4a5120a119c25289050d7b155c91e44a5894a22f422a8459244d1296252853506960d3c47686bd101d23b61ed83d711fa3eec47648bd8d3e0ed445288bd101e02dc0d984750f261b9c478809501a523c62528535211122f6252853506960d3c35ec0a50761129647886bd1ad223e422c923124761a7c91983b5114a0cac252923f0f45129635e8d6911f211649188c3911fa1a7c91984a5120211bc3c6878f0f021f2c32785c711791af691d8c3911fa1a7c91983b5114a0cac22a846311f223c492086bd0c9e24042e392430f1a1e043cf88bd91ea17b435a83b50bee477445e88d5054e18842888f8ca487115434f923108dd490622a92310d3e1f7c91fc79508dd48c661c88fd1f7623b41eb8ff5101d48a60d78c4a987348a422a923f24620ed4452856d187148a66b488f908b248a491f5231869a0d3c1ea9230a47f0ed4452856d101e06cc1ed8cc2a47b0d2c1a783aca4670d3c1a88627246548ee1da88a5069a0d3c2b28573079623b2918d10711d923d621588f49f770d341a78fba814f029c13a459f8a6a167a8f4c3d51985457e15382c2876b02f41da483f907e18f4418508986960d3c1d8504f900e2e6c40b418b83160cf2824c6a508dd0ed679e83b49d0b1a943548934935302bc13f43e58ad643ca1dac3e50af60ed242ec6d100dd20d611d827a894b0d341a885f50be622f45cd88f487cb0ed4407922311da0d2c1a783d707ca0eb40d9834b06a214d42ab89050d3e12943c787cb1ad223e422c86250c9e39a474283fd11e11296844922687cb488c476880f076a0f5c0d9845507ca14d42ad85571102241434f84750f1e1f2c23186bd11f223c4480876b23660c842e388d522be006425287f1854e0b12252c85d0032129478646bd88c623e447885d12365167e04a83b087cb0ed41f286b50b3d0f962338905101e488c47683d711e2128424789010bd647a21dac9a911fa488c476880f209e1aa40d9856b07b21fc41a0834b069e4124305842b085e) (q (ReplayFast.packedGroup 6 0xd4408f862b11ba248c31e869b123a18941de8327120d0ef691188a5065622a2193c351069e18f448e845906960f5c1ea8815123e02941d885350ab6211c442411f823e0ef41938d69077e128424785eb00520fa41a6834f06a2117473e8e91077610d47dd9107079a3f742c3818f07b6202c82b918c886b19541f0890c877b0d2c1a783af014a1652193c11f00520fa42e885cd11d5047e21a802907d2115419385d107fa10244758157023e212c0db81131a9605cc48c80a50e6d047e923834d06a206bc08f87e50f221df420d82f311e90c9e250848f0bd60c9c07d835106963572193c435069a128424785eb06a20ef473d8c8908c611541df834b069e355c0b88d21076201ec01c8535064e04ec67a80cf00a63ada1dec463086a0efc250848f0bd60fa41ff83bd0c9e0f8422d43bd88aa0d2c1a6834f077631c46a681710762394c29a83bd12620f5c1ea8819125a3c942ad84a50646222a1dec3bd086e0f84330924712561a947bc88908cc30d341a8869b23661f7c3ec87950f3e17d41eb83d51f0a413c2528f25244e2e6c4644435886a118c1df84a1091e17ac1f4834b069a0d4433085d112621af472e83bb1232220439bcfbb10460f6c49b46bd8ba20d341a7835108020f844958fdd08de233448c46618942123c2f5834b06a239bc1a7834d1cbe193c1f083e908b7116c7dd865488b70fa422d8655a4962424179842d106d116e1a6834f06a222047ee845b102d193e1a6834f06a224344408fbb1fba206422dc3db0b0d10d61df84a1091e17ac1a5834d069e0d446b4845b0b9a39c472f8e6f086a24341d78fbb166117360ab83e906960d3c2e883af213a1656057882311e2463222dc4a1091e17ac01483e9069623ac47185d108b639c21dfc4a1091e17ac01483e906960d3c1a883bf1cc639942e8840111d6351c31e893107c224ac237c34d06a22e6c468811305e6212a1dfc4a1091e17ac1a7846f1c4d0c9e1f4834d069e0d442188b9b1fba0c9c1f4869b077e20bc46381af23663e6c3f243bf87d21a6c01485f505e620dc41f83bf0fc246ca193c327109511be1f4834d069e0d442e883fd0812353c089884b08622e6c193c2f311a10c261a5834f06a239841fe8e7e837b055c916412d8d0a19a2014c12d00e235a41f487f70942123c2e685eb05fa00a4013849d0ba2117420e8309076a0ae41298e4b1bc20bfc72c412d88aa0fa42318309025a230c17681bb9e7a1292096c45508c606f418483e90fee1a6c193834d06a210741da84a5037611bc2f685f50b2a10a444d8151023204b47e481af08e61e3480686c7119202dc84186bc88df115432a841d094a174434d8627064e0d2c1a6834f06a21e8c3cf87a10f2a1f6423786530c9e0c8429a858f1fba3e4c1d886b9014a02bc54b4655883a0ed41a6834f06a219547ee859f185a229a32ad24f083b189c0da8660837b1fdc1f48309083a1744250848f0b9a17ac24e834b092e0d4440e81bd06422ec441d81131a8510761f487f70d36189c193862b123a246c46188a502a2241c20e87a30ae61954454430987d21fdc34d8627064e0d341a88b9b110e18ac48e891b02a22294483841d0e6e1e8c2b988a9076a0c7c17b830910c208bc81f441d8f2a1dfc39c847308de3f040bf83bb0839229691188811f7622a440a891f233e15b47bc48878fee0fa42e8834d06a22e6c166869b0c4e20744928151037a0c848a68653036a1f641da87331fee49120dec7f70c4e128424785cd0bd60fa44438431015e06f48a681b3036a205c78384a4837b0bf418f81bc903b1fdc250848f0b9a17ac17e83e910da10c440e831f0642222c0dec113227606f240ec86d0be6174434d8627229a194c0d981b50fb220641da90ab110222b42b9890c8fef17341f4834d06a2248c3fb8b9b125621b491a89308fef48d42e6893111a220741f4924712460c9c352845710da24ac448878d0f3e19543fb88b691231f940d7842d109520761a783510c4618bc5eb89308fef15cc2b6923112311fd684d84a48b9b112c2e6462d86960d3c2b08ff88c570fa41a683510fed17362e6855706960d3c47645cd87d20d341a783511d0a173448f892d10da249c5cd88c90c560bb41da88af0ae63f74489462b869a0d444368927173623242fa862f08ae0c9c1a7879f0f1a1f940d98fdd117a20722e6ce850c860c9c1f483410b9a1fd42ca8891121a488c44088ad103215b40d983db233e40248f9878d21e613b4277879f0c5618b477448918b2a0c9c2b588910f3e18ac31683d50ad61fd4321923b228e1e643a287930f7e06d41a08ea721e6165c18e84ed09de3ba2448c3d50f1a451c91d482187c231a23fbc5f30bea48822e6ce850b9a235435e476b86960d341c046bd8c5e0c9c1f4834d069e0d4440a886d08ae205c82785f50d7a1e7c3c6904907aa3f7440946bd8ad615b44099223100917360a8862f064e0fa40d983db233e1e342e685f308e21af22e6d19f0f1a0fa41a683510b9a246c5cd88c30bea1af63cf856b0ada48cc48345cda33e1e3422b85cd0d7a17d43cf856b0ada242491188aa8d7b467c3c6876b0f3e183464945cda33e1e643c681b3069a0d442e6876b0f3e17b421481190df202dc05c86bc8ed715ac2b686bda496488c92245cda33e1e342fa879f0ad615b42e6865585da0ed22e6c34d069e) (ReplayFast.packedGroup 6 0x44e47e840bf837e1292013c6b50a22188200cc0190052009c0df802906960d3425281bb0611006601383410052220400c813b06a20b343b58515017e407c2528f49035a0bd4434924310b221841ea84711702219205fc76b0052145427580270682220409d834b069e0d941da908305ea3d2443488710ad602fa1b2c02700523e1c7cb8122868300a41a5834d1bbd0c9e357915086130bac17a885480ab14541154027804e006402a84a505ea015425280290856468c42c886310c2477c91a886485fb02e41eb8f8f1fd10a2618f8f9e837b0aec6ae402780520d2c1a68027037714541c04027805210ac0dd8019004e1274128835110b21ffc427886310c206f491183b510be477c77f8865170221c20dec85900520d2c1a88f8710a208c46d28dcd1b92464c1fe83ff1b8a375415f8d2a837700a417a86b7094905263a380bb9fca1f52010c1dd044500661a783510c7a06ec17582f50176006442a88c70042201c0de889b06a20d3c31e88c7035a0c9417e802911862dd422b87910f1a3dbc3be8f130f0210ac462812107c21b1c20d8419029219cc33b843b0faa0a2c26b822f0e223d0c38d88d106463cba0dec029244623040de91b9119106f640387ed0052182c355856b07b23fa43c8878d0f261ddc3b386e70f7e0f1c461402183760bac00c82f505fa02f442a80290042125c104889b037a2324288822a837b220446081ad0d5615cc1ea8fb5187e1e343cc8f130ece1d147d58eeb1fbe404c7de84d704be1c647974019837606b417a8019029b0534014401980520a9c91281950bfe423c1a88335069e18f417e836510ca21c431284590fba006442782c50646171c82940bb83760bac17a8029017621540a6c5150ed502ee09d81bb05d606b417a80bb24460cd401485ff054e423c8a481ef1e9221c435091ed069a0d445cd8029054e45240f78863069e18f443285ff211e21c4434856b0c4a061c0c2886108b20f5421f83e107861b3420c40bf8b2214d429c8add109d02ee014814d0bfe02fc84780ba817f02c41a6834f016e02e418488a6817700a40a68351030a02c41a7863d017e06f46cf82890176217c288876a861344e41e940bf916e208c05d80bf123106f60a68309037a22bc05d8913017f44e405f4309805217fc058834d069e201405d88130e6a421a0dec14d030a0d441a7863d037a0a26456924508b23e143c687811f520f8445441bd817615b41a8834f0c7a00a491282a7032a45240f48881121a11647c2878d1e260c4c1178288829b226c05b80bb100e220446041238bfe0b92038c69f08e5015635b802987d200a417c923b00a900a601488d500a900a602a844b00520fa4013849d06960d341a7835108ce18b403881bd0fde238c4058831029a09443528457036610b47418e791cda37743f288df0a3e1e443c685f30efa1e0420d8183087a18a40918409022635520dec05508ce18b4013849d203a093c1da83350c6e06f47ab9054829b0154225802911ba238c41883e1085a237a091c7d10eee0fa41a08611081e102c26984af007a3e0208fc03311f9015602a814d069a0fa408f83270612117482487910fa2048c352834b211a18421b2cf8710b20a9c3ed414d869a0d445cd802907d217b42f988df054e3f4c218405587d200a402a88b905e620c417687f480ab0fa408f83270612117482487950d4a0ef40148055065217d417982ed076a12940a687a30c4a426c41f414d8ae6167c853882c80ab0d441a7863d07d2047c193830908ba41243c787cb02461a9446386252366194c29a8055076a0c8c43b80af10690156250848f0bd6048c1f486a506120c9c08f845d20921e3c3e591b30c4a1e343b387910eee1e543cc83bd00420d0424b834d06a2203c104889b0ae602ec8098fdf0f460e1c1c285ed0be617bc2f888c5085a10a44178119035e1be421c814d0816103c6df84b5007a0152184c12307d2047c1938351069e00a4475863d1262128424785eb069a0c244688b9b18f224aa184c2f305da1fd4425412387d21a941de8327023e00a41a5834d069e0d442e885d30b9623ac923863d1262115c82487910f2a1df4184838502462344194882112560d941fe84371cb60f043d14365877a0c9c08f84a1091e17ac1f487e308de352a091c351069e23ac31e893106820d345cd82a712560f84739841b1c920d9409186fe88b70f841dfc41b03063ea21dec327023e128424785eb00520fa41a5834f06a20ef47358e8907ee0ffc7468d49077e1a6c22d88d90c7a4124486878f02e21f2c1d885352365116e1a6834f06a20f347ee819d086b44f421843bf869a0d3c1a888eb123218f47ee893107c224aa1dec327023e00a41f4834d069e0d442e885d3061223ac48c863d244622047dd83cb126222dc41189370aca115c8048b4703662e5c661432780520fa41a783510c562374491863d0d3624743128327077a229448343bd869e047c1a583bd1cc20ef408f83e912460d441a7802911ba18f448e845920921e34312869b0c560c9c3cf85710ade1fcc1a083bf023e128424785eb069e3a021dec3e9023e248c1a8834f0052237431e891d08b2412434d878d0c4a18ac193879f0ae215bc250848f0bd60d341e083bd1cee0fa43f98341077f173c2e4879b21090ef61a5834d1cb50c9e192832b2111047e01483e9069e))) (q (q (ReplayFast.packedGroup 6 0x2940a6811108ce311484e428385063ab20a6c2fd069a0d040a6831d04f221341c2828305ae209a1dec1110d6209e42ab8f09111105360f5811105fa1ac40a688f70aae3c220a6c1eb05fa09e443e8111039207342ab8467029a19ba1a0c1eb077a073c0e483c7068220ca1e3c1cf03960bbc17d88bb229223fa1dec3bd092e0d321dec3bd07ae044417e86b1039e07347be82790aae3b441e343bd83d60d3408882fd03920734406831d240620021a6c1cf039a04447be82fd0653072413c88790aae374a18dcd0904ae340217ec1111f4a0ca418d88fb05fa0d3442d431b839e072c18d83bd070a0a0c42288cb07a731ac21843bd86360ca40e781cd02223df41a6885710d60c742f291bf10990c6e19481cf039a04447be8c4f069a219c18d8856869b07240e58ce286370c741a684f1070e213217ec283070a073c0e681111efa234c406883311fe0c6c17988bb07b6032c05b856d0656073c0e58c6b078623cc8cf88ff178217cc17e878c869b073c0e68deb05fe3742194c1cf0222072419485e505890ca6275834d070a13ac1944385839e07241a0432981960ca417c87f923e621021a6c0cb101a47cc47d43298196207c8f9893284ef09dc2b0811086371ab435286a911f61adc49941eb9f4a04420c4d01f0223032c0c48111046207341a68dc682230e140f5811108ba236a088c189039207341e9831b070a0ca4469834d03d637ec23188e1036a0442194c34d0312032c0e682311bb20ef41d5832887a714d46e94329865206221dec34d076a06221a6c1eb0312095418d81cf039a0c8c7c683d283d7062418d81cf039a240c0f5831d1f1a23a20f5c189019607341f4886f069a07ac46783bd202a23a21f4c1cf019606241f482310392072c162841b0c3a08a220dc8e9077a233c18d890305da24e21f4c31b1206073c0e581cd1b4e375c16788cf078628f449c82f910910b5e17c888e8313409c0c44285839235b2141c515189d062618d81c9039a0e140c4885b11a60a0c14282d705fe08346b242d7839e07241068d6a850b073c0e581cd1b4a0bfc6d5428386360b5c42d41898506029c0c48385063607240e5889307d20a12141c189070a0c6c1c3889310f220041f486a103620a0c8c842d78392072c142cdad1ada083c6634189870a032c19581cf03960734437884d10ae106c35080a70ffa36b46e38de3016e06c41e0828506061d0c39d81892156046416b85ed05ce214a1f4c3e910f90a0e3a1873b01960cac0e781cb039a36b46e38de303d60a14141830310ea42ac0c485ed20d5106e437831f10ad0f0e0e781cb22910ef60e781cb039a0c54189868518810cf605283b4865307240e68dd2863707240e782c50d6e473a180c1cf039628f217ec3010f3d032e17e80cb17b6106c1e183d708de206a065c2fd0196073c0e581cd17b642a475d82950aca19fc343881b032e063c18d833d101207240e6880d036a0e1c400831d1b9635d412d87c4829b115c47740cb819610e417e81cb039a42a414a867f031e409c19e885a819706cc065843905fa0ef40e581cd0d5a0534243849d086e41a423890a9052a1a342b280b1208a0ca445f449d829a125e0e781cd091f379417f8dca890f11bc8138866829b0bf40a681cf039607348548ebb052a1a1c83b88e487870ef40e581cd1d7624420a6c6ad03660ef40e783c31e0241a423888d7029a242c22c9061122d11c622a86e887870ef40e481cd0786235c2388879229609dc04a8535176511c60e481cd08e22ecc12f82651acd11c60e481cd04ba098c6b343298652073c0e581cd0d5606c46f28dcb1b660c0c16ac30505a60b5479b446f8396073475d443985fa072c0e68ebb0871112e2f682e6887f1a848d8443985fa0ef45ed84390836206c1eb8910887307240e58f0c88370bf41de83db083510de5d28f0108370f54408440b836a47a21f4c31f10f10f4e43e89030642234a1e3c883063a235a1e1c1cf039a0c4c18a81970d0e46521e0c31f23210ef6064858523290d2e3bd8f7e84b3345412c8d748613044c64642fd85fa0c2443981c9039a0ed41a58dd2876b07240e6906c86970ed417ec30910e60d2c450831d0646227417e88b4876b07240e680a507520e8c4018df71b8e35b46fa8df107ae01fc28f8b5084f302bc13c43518a1e3b82184c35106110e1e057914a86a30d441a588a1039e07240e582c3022620ac8e782eb2292225a1c2c1cf039a3e321b2c56104f90d460e481cd0ac209da1a5c34b112e426c41582f30d6e22c21a7c1cf1bc50d360e58dac8697073c0e582e105be19f43c1434182260b0a053c1c9039a029a0a6c16302990c260e781c905890bf60e781cd1ef9062e342867d03160c5a144c4b900660b3c36584d6837f0c5c189852f090d06ee30a861b0d2d036624080d8835b17ec274414d839e0734320831a817f17dc410402984da08b200cc14d017e00a41a5834d1bbe00a42178019104a1fec421919f07b606cc35487931ffa1efc4169223106e0bf42b59046817f006401481ad0376209441782e9017d06b692480290bfe006444081bb035a47b42878f87064e1dd441c884b051220c20ddc42f005106b601485ff00321284247849d092e209441b88430d5a06d41ea856b187e45543c687931e261efc2cb84eb042a0c9c7d5884b105a0c7c19188311052) (ReplayFast.packedGroup 6 0x1c10c80310976076438486d92132083c88a8c6f0e1e319c61e8c62807700ec07d804f034211ac314861d0869013e01d8283183a05c400382190076013c15f83b120fa31945f88c3718b62e143b68c2a809f00c41bf8c210386013c39390068077064c0d08147000e0d547ae8c2122ee2e7c305803a8c9f281c50b831f13fd18f606787e88bbb41f45f8879718990fae14183a11839001e0038bba854b16c415243e7891a145a1a4cc8118f62e5461e8c94868f00c4803420f806231da0e1cc2122ee083c39441c187ae293a0cdc7a70f91001e0d08193000e0d1c00381131eb9001e0cd82bb0d020a0c60e8c830d1e001c34485c50c420dfc02381c90a2a140478e8171092e0ec483e827a8337001c34786810c42130c28a8193033617740b94007800e30841608354800f13ac00381c10386085c1f3802f18fa04fc03786d10e1a2e4c1678349057a30ba1a4c1c1042e13ac003813f07ce00bc03786d70de2039408041c389d6001c3db83eb0382070c0278283183a31f45ad8b69042a0e641a483a516c62d9c5b784ab0b1e146c27a82bd0f4a43d45ab43eb832606840a381c1009e31f4235803d095e18f45b4821507fe0fac218463d807a064c0d08147009e11ac1f382170862182c79c87ad0db2443a31ccee7060918be2a485a48c5b146c7c1462b84ce30a2107cef5041d18a61418c1d07561dca1f5c60b07d5083e0188051041e01ba100c03104320802308c2f305e244522fdc13f1e6517c612d872e8bdf06943ce45ed84ca2db22eec0af1e2900ee027803a8ba700f479645cf807a430a2e6c0372169172e0678cba8b9312ec7f6446d8a0a0c12234c2f722310ad615a8b7e88af0f5c58340b9817215ac29c8f20807700ec8b643558342064c30e8347828e3d72141c4550326066c2348179015e0d541418347153e116454d434788ba115c5524283833611540c9817906aa0d1c04a909d08d211b4141845d08ae2cbc2e481b30172172c2e684768b971a943568b410d6e2c6a141c19b08aa0d541a38c3b213a172c22c89a708da2ca405c819b032605e404a86811f262c5414185cd8f261b9c06945cb8d0211a459c83231f262c3a1a3c35508aa066c84e846d068e115c22c8b2907ae269a1a3c46908da17241eb83468b93268422e89ac86ab11540c9819b02ee1a2434086690cd60d54235861d022610c21aac6890d0203ec1aa866887cf014402983e6846b310c0f78ed303be078411a83510921062e0c5908705c619ec3c1459f8a92154c18245958a9a157422545598bce178418243b58d6215641da85a48b2316bc25986490a3a17743e38ec301be2d6227bd0bd043e13da0c0c13f0301161e25c84030c8e1b141ae45858dba43222bec38d0765034e0d980d28ae31aa42cb405d897e158a02cc05d00b1142628485010609058e0b186411e6115be237817489f70244298824e89f306dc7b38172894f031c01544a583664532251cc331a4d12862c78df6893f00fc10c90fb09791276893836688f3422c1d0863c869713ec23c84f882c30d2c05f40198032058224cc01920fd0c3600c830c892f0064909449180324142243c01923dd11c600c863882bb00640ae446f80324082227c0192339112e00c91a6887300648d6443780323f8220dc01922f90fb600c8fd887d300645d143c780323f0a1e0c0191eb50ef600c915c876b00647274395803244021c3c01916910e1600c8b4e86f700645e3436580324202085c019021503ae00c80ea86a3006479a434f80321f9a1a6c0191ef50d0600c87ea867b0064787432980323ac2183c0191d5d04c600c81308057006401543058032129a181c6470a810bf63908f0485cf1ad41a8411182220ec216bc44f23310b5634385a685a71a841e042b5842644920c4c4a30311054e2518152850b00fc48242838d5a451a13cc5bf07d909de5b08bb884b31ae4779421b8962086a11ac12f23c508ce35690ea841b15f41ca41eb80320a040658f88820f00d408341898c06438a0a9c6030569054610e8cb6829b054c89441199f5a3052088c3b708c60e5a053d1731ab2084c65140a584b2372a012c0cb039a05340f59015014e07ac0a6811101960cac0e781cb08ce09e42ab83bd203605440528801016e06cc01280950312220c2b983d720521bec37281191e261ccc17387d5060e0b4c43a4189814e3edc08840258222119c05386b10aae19ac3438f09004a127c74f8189072e3b841e8837b076d062605381110aae119c1d940a58222029c35885571e12119c012849f0ed202941cb83b2814f07ac0a680cb0656128c248849f093208d40c4820d014e08cc13b828510fa223443a856d0d5641a439d909d02b22224317879f0bea0a0a142c14d067a08d213bc467022108ce11a80a5039e072c08884671d420b7a106c235014e08cc0a681cb109a0a141068dac8313062411ac1111f4a07240e68277029a0d3c11981eb01960cac0e781cb039a2004446887d016e15b40d886ab1f7a371c6d6873b06060c1436382d50f3e04642258874846707ac0a680cb039a40520f5c14d039e07340888f7d0196072416b8809070e21e417e88e503d6234c1428dd3076a371c0d8853507520e8c11a823323fa37c45a88df485fb073c0e681111efa0ca216bc1cf039a04447be81c9014a0b5c1b2887885af02941da814d829a)) (q (ReplayFast.packedGroup 6 0x169c0128348911b1ae4896488b831a05ca02dd0ef00b5066e2ae819a868f08741a3418188020602186c025061917c625b85f0892342a424843c18c120f021a0c0250681219e31d88668ed309bc3b44889825644f22cfc0250b3d221e012802a910b15442a38883804a0c120e2c033197501f60e2807c8e3b056c8d4440b8ad6102a16dc33105b50986130871c9103099c5f343659e3e0d921f4c02507d121f61e78bfe90f30aac161487785f6265a424c8491ac521d601e8fea88d311a457182f1162505760ae83b090e70b8c78f83289037206c0e582de90e3298452882f9138121be17b82f513d110de78f843690d729846b08a5090d3000c1098b5290cf0abc18a483f907e2702432c2f505d227ca431c6b50c4121065248a3b05da29323fcc8411419094e3fc89c6811b023412948618262107c030485f8d3e451423a485b869a069a300c601034d213e42789ce90b3360c6c98d911ace3ad46c348578a0e0c1242ac2f505d2272a429cbff0701214631a81a6909f276418f89cc909b043c08b802a909745d454982e9150121264248a9305ea275a424c2f705f6273a339ca25136a0bac51143498aea15dc339420383d2080c0018348908f371c6fb8dad1be620e46fa4845832a024c1944843898a17aa420ca5705de2ba200cc6b5240a00642628620907f29441758a40907b139c1c0483b947e0bb45274449891212542f5415d872e11241db408f811e05741cb4181805e060241cc51f00fe0eec5819142906f0cc418287db086a3efa3b7c52f034d0f761dd8bd10ede0f7241acb7b1846099c5dc48339bfa331c10b8dac90633a548b28f3a905f004c7e3443d88b210f2416cbe904be308a415cd1b04d2390218dc5130459095e5f482571771098e836831b04c609746b248298b820b12412c255219a2092413c7d71ada34341338dfe904b2fa48388b7a904712bc2558e0e90430dfc1d7481f8a4a1c5240ec2fb05e6255240dc7db05c520660c7856e902f41642d448158322067c0a34813897e202a408c4c31e29203e21a82c8821304fc084480d8522088a302c6090729121e31d863f090d070e19781a703861812405c5210ac5168635885a087230e4438a42d58cf60b52404c3490bb5201e8788380900b1f6c0d348038ab21882400c057040d1ffe2ff83268ff71fec49e47fd8af60a0406583330d6a112c0d341c1838225623fdc2eb12a91fe61758a468fef0a0406581fb191e167a302c63b06091806300860506091fd618390a28ee31dc459047f3931e269417689828fdf06bc4a347ed88ba3e9a3f5c60f09ed1fa631f83048fcf126c34447e58882402a079c0f31e9d1f8e88484308fc341cc80547df9622284c1758aec8fb7181c30183048beb17d44fa452d8a5a069a3ecd201052d1f4629383048f9303e40f547c7811a2f0a347c18f033a1a3c0a3457f8afe0d4482d825081bb06440d180dc8f8b06dc0b947b795660bac4f447a38d6a15643d0c44b0c411e6e0a1814503411e0e19c8f93031e400a3bfc989064226620f6c60f03d91dee213838086330c6431f86388ecf1d9c34283268ee702140df824a88370094358841b0ccd1dc657482f314191db6012876b832e063c21c81728ed3132488242dd83d2000c21a82dd0a420c123b3c5e50eb31abc3334249849218e601281e10c711d1e103846f0652068239cc4b50ee21f020bbc197031e05da298c6850cf618820b4c16f02d2068223cc0850a623cfc23c83968e6f063c90e405b86aa05ac02d80ea8e6b19742ee472d895e2f321c4c59b071119ce2ac8c5089ff0d241044389804a13fc25f859d07120c12000c6d9000119365858ae105e62812077c0ef0055105e323864d1c01060e3c8878d0efa1e0420b84190ce6060a21ec62500e21e443c6877d0f0210640c1c18308791c9e2a284710d990f162b983c48e4325ac4b382ed12e51c667498e2e8e2304c4214470f9aea34541318df68dff19f434685a481af311c86b80d68dfb2c2c1758aea8df712ec5d746e58f6a1d62317c5750c5d1b3629683968a8714742a1445188e2114230cc3bb0c31057e0af86cb82b600aa35ec31d22ad1a6e0c78fe28d2f314c8a0468f821a04540f5418b854e062a344cf6d0a4e0ec2340c05b00ae068233bc21d1fdd172e01985ca8cdf087c3ce466b9d9e04020f6c4ad03d919860b281a08cb715e438a83cf190d075614890e680b312dc0ea4007800e01620ddc0070375148600385208cab001c90b4653800e196a16dc00705b5151600385448c53001c8624613800e4442041c007010516ee00385ba8bbb001c8da45db800e3a5a2dec007237511ae0038b6a886b001c2de43eb800e41ea075c00701d503ce00380f28713001c8084355800e3b8a0bec00702f90d260038f588507001c309420f800e3b5a0e1c0071df9069e00386968343001c0d34099907a36f2002c00f000a02620cdc0070396195c32e854d1eb20c120c9c4ad0336176a027c481071100ee01c8efa800f2d54003821918ca013c626800704323194027803b18be12ec0d08283183a033c0c983ab1709068660c8c2500a61bf20c9c0070432319402780310076317c25d81d90e0a1ed438486e118b6064c1f58c490a36471c61b419398b62e142ee83b0809f00ec0038283183a0e9c1d2839906f2064c0278348832704ec1bf872c809f) (ReplayFast.packedGroup 6 0x49c21781c0824f0704012809f024e0ed40e081131ec213e440785511f6608ac78a41278382044c01281c11eaa06dc0938f67127205d2093c1c10226203c3fa83b503823d540948127102a06dc7b3869b1d7e1d94231839f07de4724863844904563574432486b84563da2432c46910d520ee41d8a5c901f0ed42d147f5a14e070204fc09f133d190686c86412281199e6d784d71c0516a619e8666876b144c1da4089800e0684044802a87d31ac41f485a4878b34346fb80cf198d0ed60e0899f076a07040128811013f044c04f43b58382044c1e2855b04fe00941e280ad0382028c183869b1ece0ed41be80610fea473416543c58382044c111837d038213f40538ff50d3620542d48f1b101e26841d8838310ca0f124d0c1c1124300944d0480f8b3616742cf8921101d268649c913c933f044c27c409f8152027c4cdc3071ea9255e6038c65177124e605580a1060d060630784ad030124de1798ada92632b4c1188b009243166c2ee8885127121de43b892092372bbc1758b128ff70bcc17c8ae2838307043fd888e89ab13541a348e386463e7a41bc9d915062a52402c805127d20a641482f505de2b6a414c9fd05d227b240bc96312b20c7c4ab4805a26625aa3fdc50f03811a263fd89588b8338046ff86471bf50dd66d68213198d04d609a837485cb06cc0384245905224da0e0c1c10ab6168c0e08025201e144c3e7824509fa141c2cd859d0a960fb441b87db100a170440b4245a01e070401287cf09fa141c8bc86ff05c20aac1a683050f9e0b8415582450d1209ea122c7cf05ca04cc12280ad06c9223634f877083830704115900f0f9e1c6661884308cef333c6ba8e2d0cee381a0e0c5130381070e67f80cf1a6d07060e0859d097e166c27e900f004a1f3c38c80250a4e070c90047199d76152441b41c18a2613f428386ff06fa07044cd888d0e32079c00a891b10611f5e19688e28e331bfc44687d70e323fd41d883b710ca115412c904d1261266e37f80a703ce005448d8831201e212248dc91b05ca0b840ce82a716f1070637f8f15014e22340e08dd2911b21244468be283833c540e089899c0e1ae66328d7483831bfc7fa80250d721f3c17082ab03823db448246b98d7209648114375818e0dd23b7d0d30ede2cb2422c19d1089260e64f821f042636a24b9c13f2125259e4b5897305f224fa4adc4350bba0b1a1e2ca2b1442254c1e28a268eff1dfc1918999063a262a49ec32106462bda06cc35901b21cb21e2c6a50789246648c8a0d064227f249dc4b718da076a438c8711d4a281c17d8b12927317748e6487792720bd443b4939928e0bdc4a748a18af6228249bc2c5223a0b2a467ccc9042636ba122c087048a14ca44bc51b1871115e17b8456838324840e083d7112e297229ec53d03ad212e0238f948ff3212c6d142538ff2233c1294935869a1692499d20912c124c67b781c0925f087c415492d87a2031c7e3492b9aea086466749298b1e0d2a493c46b060924963ed82e4924706bc1f241c38fb6070a490c93d12c20be44ac491f9932087c1098d06923b137c62b491ba01e1f3a48cc323063a280a48bce0f1be209a46874875801a21d248acfbf1d8d244e66b8ca304ce326a035c03300d524462668f14921b130428b42838a1214ac2978282853b065c14e45df843235f22ecc46318c111f62ef847d0bb121f643e8f6a92173da416541a5834a040a484c04703cd241e2b690f2920b0e1c1e5490387b62582365c315062e091c365490197161b2c1894447876e0ec422386cc9163126c45848ff963e116458c445788ae263a47ece6921d23652474c8e911f70f541ed899e91a7234c4d548f7a1d2364c1fe8d9691a70f5446948f586da472a445c94707ae28120cac195111523ce1e78f6a91af235c1ed8a0e91e3048c41f48ef8ce6301429c825291db163c69f45919bee38c46f28dcb0b2238ba475d1f1086123a64d883d71665239e1778af4914f22bc45348e5875a0f4429148e386621f3a470c6910d061882290c4c50a42195c2b141ad83f606b246fcd3107ee34e2428c6b310a114b67ea85dc8a5314a429647418e820e5a220c4411b81237652f83db12b9219612a8864888311046ae48db88820fba454c8a9007a00e467f48d99aba20fa46bc94d07aa252246ac3cd079641cc0c7819d2215230e461896e91a70f6c4cd48d18d5e19a2402c3311009233e17a82e913f51d6e3ad8ef8919b486483948939cce0fe4735425384a61fe211fc23f1125215629781ba8ce7215433947e78926122c3f348cb88623b6c5e28b9a914b232c4e188a514a5232e6068b1c91770aec45d827a90ab215453d82ef139d23260ab808c918f34dc2038e30918b1c6445348c387b62a7245dc8bb2205230634385c5070d22fe7008d2f081237c245ec95307b628a245dd1d7201522e67168d1b187a388a432c4fb197d1f961d887e5076d0f9e24a83e6907f20fc4328ae305de281a45bcd291b5e0ffc6da48b580560ac424b45cd839a03dc86c8241005500ee2e68d011afe00ec6b745cda1d2343c2e68e10916706440b948b1891a158a457c95b14b60f6c4ad48ad870e0f42455c351053522a668780351a61229e6ba90e91c0d229617c8a669143417c1bd489d87fa35da44dc3f11ab9225e17c89be912707ec182489197fe139c08c488f8d6a))))) (q (q (q (ReplayFast.packedGroup 6 0x3cf40fe8431004a022483780f51f2a1f5c165810f02da02840b2816b00561a04300416d81ea07f4044906f1f2a14d474f816d098e0de41bf839b15660f344578ea3124505b607a81fd011210c43e7906f1f2a21241318c731ee103d6044906f03fa10c4012816d07520e8c05081310352132407a8179058e09142a6812d08ca4504214837306e200ac1588304848b13244588769061a1cdc57140f5804a10c4044906f02da028430283a9026207f40d4853501ea0b1c08783bd100e088409a83b481eb05b40128431011241bc0508605075204c40fe81a909920e8c04a81d3048a153409680f5100d091629a802511621aec4058425120a0ed20d4c09505960b140b2816b021e074c0d0802b00ae088a0bcc333004a10e41aa416d811241bc0fe84310a6a00940bd8e9f02da074426482bb1db609ac1bc837f073608ac1e683b5061a07c40f9854d1b8641840bc8305053206a42d5822f0546029412243b585460294229426b811205ec0b682bb09923a7c0fe83b5061a370c8308f710531091687c80d7233e0f94879878f0f26159c2b4871f0f7e09ac2c982450c1e13bc70e8cd91bde0d1402981c709390c368c388b106190ed6218808902f60aec76d8e9f03fa14d41da8dc30546029481a8453a1f2035c0d9900907ca2af44ef8acc876b07f404484c918b1091637e8a0a82db022475081fd08620b1455283af0a4a05b42ae812d01ea08b20b6c05d045903d6282837d2071029687c83db01ad02260fe8431004a0e941d584670d7603d48fb87d707021dec1b58425101613241658099022e043c0b68167114e22bc04480a481eb119c35d81fd1162461c1d583a5073e11542188535004a091426481df0ed23d8c57a80f5021e2b8c40384eb21f2035c1ed8adc81eb1da4264918120f2009421886bb230e3d8c57a88b10a6a26fc1638715076a0ae4070801d01ea06444058425061a13fc6ae85cf108e114c5d3864e848b009416582c5223e05b40b38245044608b42ed84bf070a2bd2122c16d021e2bb421c82b911ee091c4fe41fd9e7a09142af854f0ac210c401286bb09f219048bd885303f90dee4ff88e883fb10c4122854f0abe00942b086bb09f219048bd810f015e3a8474f906f058a09d41bd823d00560dcc030842903fa3aca1bdc0af0a9e14d41bd81a910dd1906012839f08c6190413781e30ed6214e15d88099db61f3a3b5c0af137e06541638093228210a41b98371116919061d280af0abe009416582750c820ccc3b5464190a6180661887ce848b00942a7855f08620f040ee80af0ac20b1479e86bb048a13e475089c50852436c3208eb321661802122d1a503ba059c0b6810f022e10c405785610d76088c2a7855f078207740f480030d0200ac13a89ed0482091440445cf9a82173c7084b019c9a31946c3417988de05e252ec52500b927161be822c9247271452e892314cd201e403822a95ef21141714af59db60b746184aef8c1e3672149c293190d2bb60f78c3095d312543018fbe95c707ac1a8829895bb456406b4adba0be07e43468436891f123c6fb4a378cfa13e2437c8a510ee0f6c4838c3f0f261efc2c98a3709e221bc5634a37936e28dc17c8a308513084c1444ab381323dd405344e98fb60c141c3850503ee0db42744aa586fe08b2449c89319cd2a7e0958a9b8fb60f1a4f6c23d13d9260617b82f113012a560fb82288b0340fc0f7826f044505561b685810795024e0aa80929507296c6fb490190ce24040ff830493970f3c5ff89ca95030e1c38a4a5b9c62192c7154a57998234240678dca94a3334c0678d18949f38cc69d84011c7d0dee1bd827488a331840ac845085232ffc02f8290949b336466983f919a1291e6cb8e7719e22e647474a4199da364c7398b991d0d104e22e8412947f38c471583f91c51289e66c8a25a32e38c2511c297053609c44df43d1894e0f421c8c02b094e0e421eac3d513290ade1a082b70529283e88188d48ed708f43b589fc940730a45dc49ff8ba2234a4fec117026223f20d2c1a500dd19d633a8cc293eb1024703429583d60a5210bcdb31c5a085c66749ed83e200aa1bdc1791e820232148c27105220dea4f4c691185227667048e1107f2382a479c8f30701275e8c283fb23110dee1bd817a939b43a4708437b821e045c1bd49cb879a0f2c063917088a33d44630849508a1271e20f83f08233224408c49c1883e3daa08cc341092a04620e2c3c504aa34346fe8cc71b8e37c403c84af03891f2614a8197033a1f224dfc197031e05ca4dacd751c5a087466749ad83d60a624c6cd791c76087466943d587aa0f6c4c646a99caa33846c38b991ca11a96352869f0d522d0a253c0c3094d26ae02b83d090a73dd4429412d8cfa04b24d0cd851ab6085c65248fd82da059c0d048f782ce045c0d08093026123ae2358f448b7705ec0128c611ea2056424a848d0b7e05e42288b8d03223c2c2dd469191d61a4447b45bb8b763d4247bcd8b1b1d23ae6d08d991b19224e67b8ce507f233a23fac67d0fe920566299141062a0c4c2df8c32889b0564226429d804a219c18983510539203e47e88f711251fd6342868d0c011a5e17f8cde8d23100c1fb8d9a8aa3376c7238e611d6a399a27cc6850d1a1a44300445396262cec2058b26876b1a5c86c41c191d63b6a0bac10b1ea904a62388452824f) (q (ReplayFast.packedGroup 6 0xa4625c86c4836b1a1433d8520825306d409440f9833a03e425342719c5e37dc6e5825f0b2109ae34f847684af264c22c8998846f17cc2fa41ff8eb612f20e0c2571805069e0f7904c83130f541ed8bf882c32a3453d8a8f02c22a12094c1b30fdd048e23388d0822b100c1fb8e38814733240678d0e813f0aac2cf408d93e2281201dc68510e500862b0803b004a07fc091808d013e125c2dc82c302520454086802103e227b401580a304e904a60ff8123154a04a40ff803b004a048c046809f092e16e42da85b30b6e153c2ac85810666082c2ad82550d76069c406827507460294228412983fe00ec0128123011a027c24b85b30b6e153c2ac8339031a10c44e28428813f14140f98224811b009404f812303fe2a9401d8025046e125c2dc85b70a9e156479e8123041607fc2ad84c504aa023413880ad01460e8c228818901490236012855904ea416c895808d2206006c09480250ab2008410489c5038210c211bc1230076468c224412385220e941d4918f007607fc0918f3d05220ea413a823d0ab60e6c1e783610a9e009411b826b092e15642d985b910e61f3a135c4d10892182c1354291804a00ec2628123052217841588297087215a2158c297004a00ec14884c5024617841a88a22852f009401d855b0a9e08dc148883d0ab10a4601d81ff098a2cfc16181130076131459f8155042f3b6c21841559e7a1f3a091c0250076156c2a7823703fe1314091839b042e182c2ac84d102aa09ae04c88af1aea38b41a38cce846f08dc2f08508846f11247a2412383fe153c2ad803b004a08dc35b855902460afc135883d229109ae29a826a824707fc2ad82370a6a0a44012854f007615640578195107a048a148c6b704d710bc04c8290846f07fc01d84c5042f17ac59f8ae905863cf408987ce83ff00ec13982c1046e00ec0ff85e1004a153c28484c503ba0af4137829704d6085c1a04297842e4522135c1ff085e07740ff86b70ab600942a7803b0bc2142416082bd04de14d41358291052e20cc4c1881510520bfc66282131b550a5e41f88b71c6a0854148c6010d120f6c602426b83fe00ec0ee85e1004a153c28482bd04de085a0ffc03b058209cc0ff8237874a05ea0ffcf3d04de00ec262855b03ba11247a290dd0582078c13982bd03fe1f2410bd1ff070107fe26285eb15d2267c3e741fd83fe0d920ead0dd01f104a622490dd025100ee2ad803a838b2944715403b8076022408cc025013d012671983fd1c7d00ee2b0803b059604648d28f6902f500ee012854b0232468c305842b085e0124280837f0c2e187c1be8497007609541378f6910ce0aec02386b709d6043c75091e504a620fc0e285bf18c216ec5c68281135a15940ea8829091e07f46e38d0d1be20f1411b41fd863e0f544458a5114ae019c325869683ab3014344845d1925071641f8253004a171451f868707a2247445785cf06e900ee2d5837d06fe0954162821707e210d415780af04ea208401d809122061a44407889303aa41cc87486cf115d0126012854b0232468c217842b0d6e14d46288049008e09bc2648f69057607141cd83790a9e07f41e58025021e0ef44d6883f0c0a293410f85931c750716298831518a21adc12a8025070222448a481c504a6296c08783e5115e20a44c188cf123e01e417f903b1bde12b46f54049804a152c08c91a30856182c12a82c501320fc413584c707360de402482b1115e15443548a471482192c1fc8a6284d710ac16283f10232468c2178381015e026435b825504ea3a8414889e911e10466012854f0abe0e9408c85010a1209ac1638eb30556145435b842f11b109ae012854b0a9e0464284855f08960e941cf83ab0a6a09ac023826f05760e7c01283ab15ee219c28a86b70a6a10ac217837d0bb217143438253123a0f2c14b88470c0a20a42e7848e84d7009428482750a2a13ac35b842f0c3e0df416282af0556235410b843517b2029c135421790d2255a08cc025074a0e7c1d586b7085610bc08c821707020b2c1378891058e078c1f8857f11b1085e8d28119804a152c1d2842f23460e042158c510a62157c1cf83ab0d6e14d42aa804704de41e44488119021e15fc1f281c504a618142e782168c0b22bc3004555804a152c1d291a318a2095404c8117021e0f94453454b8aaa152c287844b10c5180660286890366241c51689b705d628c22edd20d0595173e414831f07aa222c17783db15c909ae4578b0104d6094c60286890c963ec22c9c45d04a50db61b688ac8b070e045ff81268aff211409145519cea33bc6ca8b991d15114642c8b0121d215421e1c3c308a10c660e68318876b0ed437e40b98d3a02e20d6c583035915a601288aa846b009411a4567818e40c22aec0a10ce114ae196885089ff1a848d74293904a20d20e7c52b052503be0e780ee89f307343e8449d83961d1a24cc01310c111961a2849c88a7073424c40198032168a228c5ff10050c662bf90ca8493092418c42dd839e0b7205cc3d90171109615786ca856324141e682b1094d0f961b88390877b11442468f50876b0be488d43738f6e2b1a1b8c36f07a109161228df686ab3e4c19c867f21410c364b68a9682db2a940b6426b9cd631946cb42459a2a09746e541fd8fb62bda0d4cdc31ec505e614d87d9032e349a0b6c20b131103d61c883768113) (ReplayFast.packedGroup 6 0x8e413b81c1140508e60e982bb01ba000c197833118062dec6008c231e22097417f82cf004229e20e9c22f0a6a074c06e883104720b0415d8c03184e1904600423983a6037413b8c070c562ee20e9c1910332074c0b9cb4b012a05ca0e9cb9d180608e460090db03a60af460b8bbd184d08e61178535180620b460384b500060cbc19882ff059e038c53c82a11f3a09ec3958c1b0e360e8411c8c0e8ce33c440104285850a2ee2315c62b16f5199607181008cc3137c48a4659883e44d232ac60f043e2ed2285c5570a15194e68e80cf1c5d193e25a8f9c8473097c17f807f04710a462d7829116f9134602984d08c973cfc27d91d70fc1190632484b30a3a1cbc3d88ec301be16bc5ac46299a5e097c69543eb937e0faa30fcbff1f8e0e0230bc56d0519151e1098d28809f014c02744998bca12621b8c1cd0a8d0c061808a9e803f007c1b8445188a23f32309c02503d2000c358885a8b8305ac06e86608b77065c47240d9895603622c9c20b15651096012842486e3004c1b842758af21ad42c940bd84fe02f413a457f83ba457a1a4c511069111b6286846c817b02f45c480da8adf33540678e2c8a070354375857089b305dc1d589be892341342739072887313140108562882f234c22e88e887ef002c5f0404f80f600b4067804f17ed0b86258858f01da220214ac0cf17f509c6850856e809f1d5435f80530776013c1b340f38b6e03ca0dfc19d05c620020d1c131052d03ae7b582e08173043c089816b02ca05c415d80af0582009406e8041034645a4110837f01d616ec33680b881d7043c0b5816501ba010421c849101d60a5205cc57f0442130c05c41358b82105c1fb40d78efe25d205ccf3d037e1dcc01280b9014200ac16f851505461dc406b85a7063a184a06bcdc71be238046fd8403126102e679e81bf0ee6009404a80a10056001c16f80b9094e0f448a781350d1a1a4c46040b9875a00941388b8f09b202e42818726817343e415180d70d3a14e405c85a71bfd09c63a086cd16be01242a280a504e1068e06e816502d60104012810f014200ac340886b01ba05940b58041004a043c050802b0d0202bc0b88617073a068a30bc3ad045633e216fc13305bd068e06e816502d60104012810f0142068c01545c9831223a4191830c8b4f246442740b983560ed405c86e90ee246ac3094543814200aa248c6811fe2478424844d582e219b2225ceb912021dd2101c20311ce287a101c2fb05e227ea0d1c0070701037604a80dd08962ee40d183a10ec6074c60382030756300c6138c0117d2308c60784b905fe19242a1444b83a209dc06e8c65180d068e06e8c07040621a40d18bb9184e306c20185c88347306c04a80dd03a6080c34586830cd21d8c001832f0662309c6008be918060b3c17f864b15bd037606e84d504060e7461383530d161a540d1868308960e9c87b8c130e2a306c32388e889ab1a5434185a7000607a4111c37f024d080e16081130406088c0018331065a2ee460f8b5313de1352101c22306620afc345832f0d060ccc196837f0c3a080c13b91eb221a2fa46008c0305fe2102111c00303d2088a309cb0505e62b7a302d0cf0041180634a867f0d1a166c4094307836e00947cc8e5701520c1a2fec0430595073e1e581cf079917d630f8617102517665698b3d2012269a2e7c2ab15d116ee25f80211212144c28a80888b533f3c3e944298bca10a43b3449989321d9a2d0c64915dd042610c81088b2312ec018821903b115a63708eec847f033c3cb8c9d237908f60e481e503c608f40a9823e80d721d4035456180f62eac80c90008a8f0d44873453d8c2606dc21845278b1e225a285cf030b41126601286af0a06142c2d44429804a16421c4c02104fd0d060cc88b28653197c32c85e508d6145a187c30f015e46fc1608564861f15844d442b79036081c09342038662080c0934115896e14f2024c9d9022a012201bc0370062326a14ec1170099091e35884c10cae151c2cd8735124d05e6050832882b7056c3ec84c90b7600941a885e30d0e19fc233866882b7056c0258047099200940938247053a0b1c88285e306a205e2123c15b0096049c02384c9048e0adc15e82af0682441418788d101110ade0128333056e0abc1a883410a4e441432985950fea10c215bc29d058e198c88242478d363d9c773856882b7132401282b7048e056c346868706a216ec0e785e3055e171436591d7058e1264630415b89920adc7ca84910852132415b85270922056c6938769003a0094365838905a907c60f881f3084a0c122ddc57b1ec5121e0f482868787121c1e145938bba1e822c8c44f0eb108e628e82388b0317f4388457f8442049a0ebc03703ad016e147805a83d707341838251049e07ac32a456588ce05ea2afc3a50351155687889ab041115466328e0c8a9f319470841a5805e069207cc19701f1152e6808c9b043a346a290d16f1c1d13460368f4b1769125e33e920e891f093c125852f17b91146297824e88970ea4332442980460ab45e143eb832a18a40ca83ea81e7108c07944178c96105c72243f79c7a192471f43e5a0160c4a01ac02d006a32821eac4b30956390a1dec8270f8e098a1c3cd2f1bf20ffc6f843478396017c015433d8da61d8218acecb17ca0e1a158c025067a234214bca37085101ae019909100d5))) (q (q (ReplayFast.packedGroup 6 0x410484790be8837119c80d8f6505620c3c0408ff51f4a4184052904105c642fc90f82c11ba50fd66fb902505820af490f918b05c6048a022c32708ce406c158820b004a01140508395154a02042f28ff51f4a0b04218837f06f2105405283bd9a6e06446678e1321760fd43ce432788ce020447c8aa5076d0ac623390948103119c040426b878210c2040c0810cd904b6077887281033fd40409095025a00940448327089e2342040c0810d62144c5918ed4832f05940ab83bc82d30cc41034081861e02044cf81690a1605a47fa802523ea09ac0444169810205a42b286b122d20dfc162812709be106c2cd82ad110905a68fa808102d205e6089856482d33fd425f80890a02119c158408181023fd40b480b902e2043c26a8113058a18c446886690d6202220b4c2cb1ed247d2040c02502d2065c0c780ab212e02040b8884d025a015c21b416982d201042fe4169804a14a4237817902d20684336816b121514f6050884c8a5b00942a14529826605a43368f690b820b2a288c9d711be4612270c57b15d2138409344e9990a175a272c4e50c3a223a272c50f18a242e221fc1bf0532198218ec4c1063a0c12003c025000d06d60da8f63037626e21a4c4b916fa3bec3a584830f4d0b9e3138af884d7165419340278982187428b4003800614b455f852913c20bd4519851509c9000e2968abf0a5227841758aaf09ca1ffc569800314e60c8c013400389ca14a44f0852d157e0bac55787ff15a60bd451980db15723fd44bd82d30e861e5400181ab04d5009e0138acf0a5a2afc7fa824f12f5009e272852913c214b455f82eb155e17fc17a8a330196144401383490bc20b9c53990a503ba2a541f642e78a5a2afc272852913c20bac55782f5146614443ff8ad30d421ad406583490b7a188c2ff80270b8e3fd44bd8323087e1cf43e586510a6a45fa001c52913c213947fa897b019614b455f82eb05ea2abc519851507b60f5c1738acf159615242a9800309d114b635b84e485cf13947fa897b07b60f5c56782e7159511361ef844c8a5310bc272427386fa0dfc139812689cb2b4479e8abf05f20bb44f08889155d127629781ba88f729f417589d287f3293c23d8d3907f23502248c72900621c5a23dca4f07f6101c71c42759a82183c69e4003800609d2079c00301e511ae00185f4848f000c123432980060ca21f5c00307d5112e00188ea886b000c47e4169800605a21dac00312b506d600181b48713000c2944341800614b2199c0030f350cc60018680865f000c24e41bb800606ea041c00301050c7600185dc8623000c23542ad800610d20bec00302f9083e001820e8343000c0d0424f87b6455a003c00302ca21340b5800683e324f457f831d161907360ab91da8053000c1568029010a07c4115916710aa073412781f30ab107c61568029010a07342248b45165a093c11681e103be18e418881f104550ab6057832e8507178400181cd050507ae0578113085e2d145968085015607ac82d82ad0bd61334161432f8c3a473424d905b1659066e001819a865b09b40f181e503920a9c22541fd89ca07f2170c54719410ace66b813f1a7d09be6bd82651c810896001854482b7056c11241b98bc617a4182415b84de056a0bbc017056621ca06dc1dd03810166321865d0cbe335c6698cc700b2328406d8cc91d5605dc0dc826519460af47ce80e3198906e66698ca1080a00f41ad874d0f6a1d4c3858b6d1d9a1cbc6518ccd19820af474e8f3e82ef335c6698cc9080a3aac01e835b0e9a1ed43a9870b04aa2db43978ca3198209b41db40db861e197c02c865d19ae1acc35786b10cfe19ec2f180031942331c669817b02ee0e740dc8fc5199e1c54469830d07f609946688ca30a7a419c57380a480b3331c32e8cd70582328c132805921d2332202cc6430cba335c1608ca3096e331c13286b10d5e17a42c980590e0a1ed47668ccd0bc60e7466780db04fe0b8418683139eda124427d42ff80f6146c6c442e199ae3b043978cc0857323d454042a1933a0bdc0c44293885a0fc2142c285043e084c6db42859972085466a427784d2357a0e7d07309f6073a139c57920e624b2004c2e1200a002211cc2211ee9074e06d8020838300942ff87750fe2421c0fb85e70bc21fa20cfc38518a1066611d8313032e16a20c8ce2d09a6384a0b9c2211021048e09187fb13e60bb450341239236285206ec60f1a8102361da808d1421000e0018c1f06fe048a001c1230322066427581731802437c00181e906620cb406e82bb057e089414988e10ff202f605e838882e7000c10a84eb03d20cc4167817301ba2dec1158b531e2243fc4aa417380060b3c5ce8003042a13ac0f4819f03220cc41158b53028e1bb2091c123180e000c19783310666300c5f49103181e05cc7fd90d3049a092c6118b7b0936008c15c8c01059e09a41978331065a29e453d831f0ac105ce199832f2206303c6018c07000609540b980dd16f600e403d809b0dba1b8c37080df0eaa1ee438481c1057644846008c23059e146c1c58d5f238210cc61390af182d07066038277050905ce05783408247074c0e081731846048c13986708247300c5ce819f0d160cbc0c88331065a2d4c0a3813f0b4e08e415185e5024508e66118c030322066412e847b16f505ce0e08191033205ca0e0c22f180e) (ReplayFast.packedGroup 6 0x12a466742dd8c1e0d22154ce07095e0d6c7f7874f1aea1eec15d82c11bca38c42d78b5c853738c47038e2907fe03942fd8cce851f38b43a88e0716fe333a028c20b199e00bc09f8051045a35d41478e07097a1c2436c837d05334454709428f80a22a92135c3791c2501460288db3044209ac6f280e306f238b4667813f005e384c33786d70de20402135ce2d199e08166f280e31c0e04fc01781010de21d3c5bf40519bca038c10582cf199e00bc09f8051040a2172133c38111e643c211ed141094507e60fc823c84c72cec58882f914262224608424d8c8e34ea0c0ce2d199e38c40c08e288153099c054424b8d4a11da122c3d9165108de347829a83af24cc4c081d6842f41cc50742058e1a037c23f905c83f708dc4fc85f7143107c60d9850283af25844cb82e9130907363928678825f2c0c5e94009843a002201cc039006600fc64b40a9819e12dc0eb8ef70e12002c2b4409f9532274417c8a88811b418c0ee920701520e5200cc01901823f5a00cc12f0032023404f85490aa609aa0b7c4091c19056e722860f1c8103ae76d837709c603aa09bcd37199e38c47168e13027e00bc2568f4c826704fc663408d813e03047fa82d50b4604dc046905b20f2167c0f9815a811b04dc00c900f1fea04a406085a30a6a0a8c87c8133008a412c04683d71c6238b4307816f039a1dc419086270fda048a0e6c019201e3fd487c83d70d7904de00c900f1fea04a406085a30aa6152416a82a321f204cc04f820b004a0c9c09b808d03e23fec2ae902f109a07ec0e685a3004a16246e88dd51a560d2c3d687af0ea21c2c76c86fb1b9235941cd83a500960ea440c91c883f707ec1188dd10c1e37520fdd12305f224da0f8d05b20f20c4c32d4137864e02dc022813705460f5c2b98e311c5a183c0f89079179608bc5c4828b0e1e1c8c09182bb0f2a231c23a41f1864e0a8c7fd8dcb039b08c40b7ca0115f904de356888c826703042d181370032403c7fa84c521f204cc04f80c1008a0b547ed869902de073404685db09b247241d1839f11f1073602283d71a6e08b40e68df70b4e04fc7f3416f813e03040b7417987ae023209bc019026e0afc10b4137813e030411681370182427c30386030b3d04de04f82bd03be0b8c43980a1032904ce04f80c102de04cc09b809f0032403c0608045045a048c47c84cd21ba40dc28841338182027c00c8575008a04cc42185a282df0b04116413788aa15dc2ba85790af6027c00c900f01823fd40128045026e0c1482d8133049a0a8c87c85a3075609141eb864d03e23dba09bc0c1098a168a099c48d04d5006606080250032125424d848d0f45006601280c10031027e060888f02aa1c6406085a3013e03040aa8bff05aa160c1cd843123a20e947e2412f8182168a04fc0c10b4605540fd809f042d030601280450a260dfc09381370a1e0554060813303ca078c0b781f9114211bc09782a902f105be0608ff506fe143c2898133004205542e78fff0a26049c26f81e51fea00847b68f17076104ce289850f0182055409b837f024e137c012887907da26a2060c513201e143c0aa837f024e137c012884901821a1c2bd85750b363d5c2e78305049a130c6e940c18a1e144c807884902aa0dfc09384df01820814009801b1e3a04cc153824b1ba612fc2ce82dc8267144c1bf812709be030410280131e3a143c0aa8133026e009417182c90cfa18bc18e40c18a26143c1bf812709be055406086030cfa167c2d240c18a26143c0aa837f024e07e409b816f053203041b280ab137d05be289850f02aa0dfc09381f909be0a3c131820f1eae3cfc1d883ad015602140b7832e84c7144c2878155026e0dfc09384df004a19ec297831d249a094400a8f1d05920ab442b41378a1e403c289837f024e137c0aa850706a245a44248137031a05ac648882709f2098a09bc51306fe049c0aa837d022e137c087834f086204dc8e8815903410d467fa80210dfe045c08784df0a2602bc45082050cc2006c15d9214869b07d416f432786e62fcc870430f853e475a158d13717510abe716821f199d04266678d371c0e0424714424793760bac51d402b8156028401541d5855e0b1a015c1770055066e012839082f3075416341438286051404180250b82015c08540cb871e2412040c0250699016614080cb06a1011604080450bca016415885e31f4a10c43e7819b1861029632b865d048e112a02cc045056202042f28fa5078e011418782b1014a0b0c233901b22c205e404085e90bca3fd47d288491ba60fd43e78877064e0a9c35880590b26229409f83db137a1af44dd43f59a4634fc1328d2e8623049c194417982f202042f280451f4a0c44331817b078f0afc40484308623011404085e5014a0c3c7d2882710910296022830f01020b044888564808b02047fa8fa5008a198c18882c102f6487c84a85e5078e198c2ab83a9014a462c09143c7898a00941e34311810201142f18310878f153454d43118cae1974012822d0a9a0c441c2831c864f405c3b740459eca47ec233802520360c9c0228b4d0a7a0c3c233901b211e3d9482090bf010217a4012921f078e18cc299808701560e52022c0810bca01147d2830f05620a8a022c045064e119c80d80810bca0ac47d283f508ce406c04085e51eca0ac41878ff51f4a106c15e8dd3014a)) (q (ReplayFast.packedGroup 6 0x11453583350646484451580af03da044c08b87cf054e2e2c01d8f5683db055c3e2801883b3055c15387dc83a701648b841cb93960a120e4c87123ca20fa0e3c829048e29220c9c3b711960ec20c8c4fd10ad05b602f816c807300e45c88ca9005a340a0c0cdc104f235720b6c42b06ed055630e91cc826f1a9c3518a9082130c344e58285117904161378dfc81ef24141e685b70b7203e2072c03f06b9014607b837f1c0e039402891c51ae903de028822d01c9014602882c101ee04141be81550301041607b8e0700a20b0471880e5199e384c08282211b660a24154410580a20b0471880f71c0e333c072820b1c5a06443078bec81ef03dc02882c11c6237dc667837f06f20e9c1d283991c5a384c68a8e2f1c3e12ac32a851b0f6609da028c10500f634dc072805107e2107c7098415199e04fc017820b05321b441de86bf04423be46d94105999e01ec69b80e500a20fc420f8e1300a604fc6ba8105093e381a082caa501c903de07b807b06fe0de40828d3701ca082c1de813700a103de08481051a6e03941058ccf1c0e462c07b8e2d044225cc6d9410982da0392082c0e5020a08b40828e2d00f603c466780f706f2384c1608e31095a04247a785ab0c1e19543d587bb1506175a084c2c11c6212b407b83791c26333c20a87ea820b03942898e2b0a2a14340e48239059e36cc1bf8e0701ca13ac1058ccf08060812072c07b01ca04141be837f1c0e064c0e38e2b080638c4160861d2226072c6ba892b082a04246d941c7820a064c0e381d303930dfc4958988838f01ec082837f0326071c71880f11c0e0df47098ccf03da16fc2e18de5039210ac287822511b605c414481d91b6645a44e58bd904f507260f6810503920f9a0f6ce2f032604141bf8e0700f6333c7af8b830866387c0b88bdf05fe34520e4c1c903b3064c082837f02e223120e4c07b1fea064c082837f22d202e413987e504f5071e2db861d098247340e58310832704141bf8e0701ca01ec69b918b081238c42db861d098209aa084ce1303fe381a082c1050212333c7168d750e521c241bc828e82130414716837901ed04160848e2d199e041410f8192820b34dc0728e31020a27d20c9c109199e38b47098d37005e01ec1de813f0cde105436b91350de2038408041099c5a039403d83df199e03ec07881091aea26d401884b105ba381c1bc8e13032638c420891350eee10543c884f718ea31520c9c60f1869042671682c11c6212b4072807b199e055470981090fd604dc6f241559c62011c0e48e2d00f60de4703840303da38aa084c2c11c6216bc0e38e2d0c1e0abc256804700f603c46678e1303220d143f58655208610543d587bb0bae37dc52d864911b638bc70f903d0a3e372a072c0e51a6e0424716818102aa0de416081911c620aec157860f032616bc6f2415581ca34dc0848e2d00f603c46ba81d91c6244d42108423085a10ac15f82e302a90766258807b199e164430787070e061eec36090b10caa37944e38e12830306047164109999e039469b837f1c0e00cc08482c11c620aec0e98df71bca38bc32482908213042470341d3a2d23da40e940e5999e04fc07241cb89be072c2db91cd121a13048ec88851269060607b8676826f10541f840e581ca1bc408141059c620de41bf8e2d055e183c09b40e581ca1d3c3838ccf1aea04143948312820b2ddc70340e58e9e1b5c667802f01ca38c40c08b7d1c0d03963a786d700f616dc26680e503b2041430e826b8bd6445c1f4832883b3333c0c0c37f06f238b43378e1281cb333c01780fb01ca0d5c70340e5a2f633e203dc07b01ca06047168e311aea12ec66782dd0b22381c38186c10caa09aa0c0c0e500f638a4718837f1c0e0ff4084cd7512563fba072c07b1c62039469b81091c52381c1fe80f71c5a333c01985ad06fa384c5be916b0e921d4c06f86db0c22470415441099c5201ec71885ad199e0dfc71683791c26060471783a51bee296c08441819bee0de4709837f1c5a38a403d8e310b5a333c3248109895a183c274865481cb01ec072837f053503960c0807b9c52333c0728109058234dc1ff83fb1c0e38ac1bf83a7074a0e6415783791a2a38bc70f83bd1c2601ec1f0879d067a0e2a084ce291256042469b81d906fe26220eccccf1aea00c44958e2d05ba381c1bc8e13057e37943c38c3506a21242084cccf1aea00c449580fb027e04241bf8e2d04361c2436c911504d503960728e29199e24ac1578213058218741bf8db31a6e381c09f82bd041613347ba82c11a6e37942d88779059a403c23440e59c52333c0728d37065e0dfc71683791c260b046ba822d006212c41a782bf14c2379424881d906a30bcc5b8434f999e00c43058c34865f381c7f782c11ae904167038e2d01ee0b72072ce2901ca333c017813f020a1bbc369832f1c5a12a488a826b1c0d0cbe1be82998532333a189c37f1c590b764da86b8840b0814167c2c11c6108160198b7d0e921c3410282cf05530aec6f242059c5a135c1be8e1281ef0aa427583810392381c07b8d37008e0b04718840307fa38ac71481ed883e03c41f7844511b6271c6f28e3109d607b46d989c1094e0ccc38a8c51086103de2758381199e381c20483ff1c6238a432c80f704090aa67038ccf006613ac1578e07055234dc7f78d7505ba38c415e8de501c6) (ReplayFast.packedGroup 6 0x4c2102d0dd08622d140d141d982161a6a0c5c4df0a263024060417d9de2076a091d0791f1a09f4342867b057a1882090c0b7205501c60288ff51e7a234c0be8a1316220bd40ac8071085e098a038cb1114261f7c17c81a71676062c28a87ff1426063c038815905ea0cfc58840719fea032428a81230352009418a89a3142606ac59e818f067e2c4427f87430f2a04841e58071071a0b8a090cff51346284c0d58b3d09fe1d0c3ca873f0efa10ac59a812101920d8c1e480710832115422682e283173fd428a81230352009418a801d1346081438a86b7162206c40c58b3d09fe1d0c3ca838d05ca2cda0c5c5150ffe0824115417d8226267c05080ab051101665f2805882473cf458880250246046450982f505f2056459d85ff0c0a0232091c123085e1f7a0aac56704e103866e78d1904ba37ea04bc6f5020600f4332809707fe379c36d870b007a1bd4332818b02060ffc080800d01c2076404b84091bde37a42db9135055e108419a833b222e084417f815502fa00940c84211865e084465385ed13410cee30e833c866b1bd4081803d020203842048665012e37bc0ec818b1bd216dc1f984430cb244d4210833506a60e0219ac35102a90abe1f991350856133419d409783b200f437a810101c2003408183ff03161c2c36d80fb012e0abc1a08345066a0af41ab834e866b0af419a43578b7244d41f984210c6a26341a8c61d0982184c7ba434f897a01bc65743458b720ffc0aa82bd131a0cba1a0c2af012e16e401e86f502020384006810307fe062c38586db008a055415e8cbd065d0cd66798d25043212f2157c097057a025c2dc81d9007a1bd408080e1055e44d41f9842108860cd41a082ff02aa130430943418db61c2c37a810307fe00f4080800d01c20d0404b43358db61c2c37a810307fe00f4080800d01c2076404b835306690d0604c832e855f1bd408183ff0e160abc6bb4335866a0cf6671832f897a0cba19ac12705fd0abe25e821919a1025e37a8103012e10246bf870b0dea040c20484bd0432336204bc6f5020603ec1a98d5d03b200f437a8101001e040c37186db07e2450420f80971ed20abc1368335096a10cc204803d01f60d4c2208dd51c4e1d7c872433581f645ba157c40906a6204407d8cd91c3a19bc0b7409781f60d4c1578409007a289c04b41d983b21c2c10584bd007a1bd408080e1001a040c1ff86650db60cd419e832f807a01bc6588cad095e44d432c8415065e32aa19ec6db0dea040c01e866503160404006820b03b20cd407083ff099a01bc15e8cdb19ba44d41f9842b0677118486e433587fe102401e8def066a01bc67a4335807a0fc420a841f00de33f467584af065f134c1b486bf0e92482a0ecc70b041612f401e86f502020384006810307fe102433286db00de076466c832f057a336a197c5150a1a0a6e02290dc83b3141428a850d06a632d46568ca521ba0fcc1c98eb2831710140814159853605644e18a5f03b206a41978335007617444718bb114a6062c525433583b206a414d8a5f11c61adc52941d982b23cf44528a5f0536076435b8f9f14a5076614d8f3d14a60c7c525832f03b20a9c51a8f8d045e3fd44af80b7053605644e18a5f24521e3478984870ee90cbe79e815918090a6e0228a6882b3297c0ac8a651fea257c0db81132136294c0228a690c4a10bc01d841d094a292c5e78f9914520bb414d8a4282b30564231922c85cb1164172432d9f163352194ca5905ee2c9a18dc9a5131e0bdc4ae412390ca0ca4608831b06523044147899f02450ca67fa81ed0fe50c4e2fc85c48623122c24d852512090bfe260832903c106e60be81b885bb163c028426b9a3e09a470041e18c3a112401341c18eea0a9c7ab81f71d3a18fc1e141a98352182c17f82dd086106a655386b715220bfc4ea82dd004a0c4402282f505d62aa45148a7f063e17fc5438b4d20b606a40e090870eea05dc0ce822103c2077c33d86870c7e07dc0f780f50a6222b4135431195223dbc0228aa908ba2a7217fca9d1fea25c416e8aa1036601145548c4b0f1a1e643c0874506222a1c8ee82d315462a4423182fe86232a747fa897103660b7455080451552312c3c687810f221df4189830d085e2a9c2f9831123a62a8a189c313152206dc089842f154e0bb43b28a7e86270b745508a9d1fea25c419d8aa70be631d43c8878d0efa1e0417f846315460c442338aa886230f8422e83be85ff0cec5538113153a0b74550921b245a2a1c0ac886d15450ae615c88ac85bb0b7421689d485bb10ac55382f91e7a2a420d4c2f905d62a9c9128a7e804306a4292802105ba01741c042e38bb2116459b42dd873606a61e580210352131c2af41a9804200940d48385070106a624688b108ce06a2167ccf9024e160c4178f1c855f33fc68f84091a1d05be721816f1a790aa67a783f10e390a6e196915e853319bc7a5913e80d300b409f80690dae1b5437886df0cd50a465378a77063e29c2147c0191fea02e402180a1051300944cd403f806600fc65142778a460f920cdc579033509be0098ada847312b432a4205891208120bbc02302ed007e2618238803b007400f426b86820c12123c63b0849081624a836c81e70674079417982f243e20ffc38d139507b61ed8050807701440228a6b1fea240c533900f14aa00ec7cf8a608077)))) (q (q (ReplayFast.packedGroup 6 0x49c02b86ff0105015e1bf81130a26049c1be84fd0a1e04b402b83bd076d04b61bf8193040d020e02084df0a2605ac0b2818b02d2020c198812c877b062c21a43b591da01420cdcdb100dd0096012819a81f3009407c404d804a013208dcff50235009e7fa80268623009418841c1804a07020bccff502f100867fa8020875f3fd42e441099fea042207ac02501e903de01280f6819700940654315804a0c52015c02500550236012808c8573009415c419f804a067a1d4c0251099057e012815e81733fd405c40d79fea035a1d2cff50871068e01281a2821700940854297804a0a5a1d1c0250b010dee7fa837a82533fd409442579fea095a0c4cff503110e7e7fa88c281133fd4044439b804a0f421cbc025094d0e567fa88d682eb00940ba4393804a23d20ebcff503ad0e467fa8688871f3fd44b3438b9fea205a1c2cff50e410dce7fa880486db3fd447d43699fea21da1b2cff511d10d767fa88dc86af3fd446943519fea20721a7cff5115d0d167fa877e868300942ac433f804a1422186cff506190cf60128470867700942374335804a0e52199cff513390cbe7fa894a86533fd44a6431d9fea254a18dcff512b10c167fa896e86033fd44ba42ff9fea24fa174cff512d50b8e7fa896885b73fd44c542d79fea251216acff512c90b3e7fa8976856f3fd44bf42af9fea25e2156cff512910a967fa895085433fd44ae429b9fea269a147cff5131d09c67fa899484cf3fd44a042639fea25f212ecff51285096e7fa894e84b33fd44b142479fea26ca11ecff5130908667fa89ae84233fd44d8420f9fea251a104cff5132108167fa899883e33fd44c9417d84b605f42f841ef9ade086466441eb9bfa087c66341e18986145a0efd1e723d63dd4492419b83ca007c4924191840e18241b24155811605620a9c481170d05167208e430c8e38ea0a1d0fd17dd038600c8ff501c1020641d808105e20bdc570411d80323f2a047c0191de5022e00c85a280f73fd400c80e100a101360ef8394803315242ad80190b3616740128191009a0ab400e82c4809b144c8b483b48033023c2ad85490aa60b540268019059e049c1c087fd1d521fdc03d40198ab60134147808f0a92154c0128019085a08ac1c084e7060a047413390f1073e077c045411d8a92154c180404d828627140268143240a023c2ad81270b06139c02f8ea9023a10b486381451fa63c6444882db209504762a485530286023c16a85830ffa01ea026c14305aa023c2a48553004a055408e81270b060134273805f1d521ff418281530046066c863807a823b050c272808f023905564e281438702023e00c83a9074a463a045c05f075e144c16a8025048e3cfc8258faf011e270404582d680f715242a98025024e139c182805f0862109c0a1843106d60df43f181270a92154c7fa815503de3e840bc807a82ab049c1e090f0823b0df41d1828f023a10c4213822d0a92154c012812709ce0c1402f8143856e0aac103411d86fa049c02f84e7218e050c34d91c88237261c4cc82eb12a1038602284c70c0a44142b18f6306c20ea41d2839b004a046c186841701c1046e2b38155041a2132008c11b023a00420ecca3d22920f4a0e3c67510bd06fe129831f038d04de1758ab4822b1aac09b8a9281db12ac076811481d303a415241b98fe220da0aed11307e20b12088c37d039d02962b680b701470f6c0f8408195d60ba4585402786360f5c12e401d8146044c05184c1004a00741be80270102178c30e8b73022e0812051c0a30c3a1304012801d06fa009c04085e30bb5028e2608025003a0df401380810bc618740ef82c116e6266c1024081819611b2013c0a30102009c1be80250c3a13045a283392136063414b843081473e94040c01d0a263fd4012861d00a226740408113227a24e40ca408183120be446b405b83ba02f2013c61d09820a6a00ec0270b6e187426090dd06fa0dfc00e802500b6241410b838d0479016e260861d004e43747fa8025014a0dfc00e87e5010a0fa417f8eef23d60eb480d8262804f0df41bf801d1fea1874260805b05fe009c77783e723d6136c04083ad076e02440518111015a098c1d6802520e60e3415c8217018e16ec31b84528223016c0f040a3839e11e2040c61d23d60094052860500b9016e012861d09fa016c05286050c0216742a4831c80b7020424d837f04e60074260805b1e2e0ec4048811080b7020427e8ff5004a126c1bf85b909c20c7435885b3024e198412c827306fa007430e805b0372014405181eb08622e6c0bc405b81023fd41bf85b90b66049c330825904e6007430e815d21d231944958255043208444898cd100b60ffc650415d810213f4012849b06fe16e4270831d0d6216cc0938661037e09cc1be801d0c3a13040ec82cd040e46dc009820503d6057419985da83b316e46b58d771afa00fc8e08f731e4506e643b8c8f03ad0206260808123b2169207cc0f91159007600e861d098217ac59f81e10b6a16cc1078208803b009430e80a5003a136c37f8026803b00940dc8ff5004a187405284c105fe3bbc1f391eb075a0edc0438263057200740c78f29033a009430e80a505fe0eb41db808723d613047ba892503b21f3a131c3970a56014415088ae837313f40dc425d86522c1a108c45720e9082624a812709c21bfc21f4131804a) (q (ReplayFast.packedGroup 6 0x841bf801d000e015e0028ca31afe35bc6b8826f00663c8c0298a450e921d34240851b0d7e1ed41b38d730a820f641d0866d1af2100c14d403980420014028837d06fe00740048039194635fc6b78d011e461d4c37187971aca09fc00c80511ade073c3f2889d06ad001e12a8007139900fe02881d100fa163c2a8403780820744050816b02ca00fc0b2816b022600dc002403f83a203bc15f8331014e001c2a7403780323cf402283a9058a0cc416f801d044e029c4774009807e00dc01f800500ae01ac4e68cd906fe390c004805080d700640e8801d013208b40ac800500a202a41964057803200140e88d1f003a152c68d822d05ba056201fc1d1104d00de01f8051000a12cc01b81db0e061b0438287b5000e0dfc0e8839900ae163c181893b131a054a02bc00700a20014259803703b61c24370837f19aa027468d403f80a2001c1bf81d1000a00fc2c788b8807f006413f81a88063001c1bf81d1000a0144013803119a6263471d85271c4100c6002864700a2001c1bf81d1096600c4196807c806300c40ed90ed0e06388c360821d0b1e03b2013c1d104ca3a6c03e4007800a001c6648031004e382c323803f1c0a43b41328df0807f001400380271c16191c664803103a212cc2e3817d1b920edc6f8866d04ca02bc0898f3f1e7a06e2013c005000e05c46878cc900a207440f780a8800f001c0b881d1104e43a2003c0050966001c201802703a200fc0ed87090ea21f04669402780ae0012003c01903a200fc0028071000e009c5b2805784ca37ea013c0e50b0e191c3a785ab0f123d7c219845e800f074401f8005000e161c5b285ad04ca37e2003c0051c66334c5b285390401001666b8057000e0b04013800502b5009e02b8007004e0204722800700d600147208e0f16fe1d2c360821f216e386c02b80b91a3a00b45e48483056a36e43a787bb1046011c85885d71ea60ff43218e3d1c6e03c420f89c118c20d1c028865311b60d548ea8dff00ea0d142e54081800e0b0402b406b800e0014720821f00ae0b0472284ad00ae001c05c8d1d005a0014720865306f2134470d4007800a32cc0038e1b06f201aa003c0071afa0014720865302a1001e0028cb300d60e74712805100ae35f40188e4101421e1c00387010f16386a035c0811af9009e15d8dec800b01441bf8e0f006613ac02b801d06fa391470d84b900a6009c1ac820b0e921d4c06f86e300d602e415d91691a3a194c6f682550c7a16bc0028b2480d70dfc27585df004d015e00c8d3f19ae04fc0418057043e084c7208db9003a007c217837f1c1e148402891f900d5015e04180570116015c69f8cd7027e00bc1bc8e1b222a1b5c36d86f10f5e08e472282bd0cca37b202bcd3f19ae04fc7078057011f025c3a9408b86fe3902041cd7d0106390469f8cd7027e086c0ba8e1b0e121d441bc80568107335c69f813f003a391484c805306fa386a040cc651c1d015e7078d3f007a3b64722801d1c82208c1ac40279c82014c7078033003a391425c811f17c20d643a9870b056616446be80b90ca50066045837f0182015c34d801d04e6006409383b109fa141c0418027011e3ebc3f28f6d092e0aac0404027836a007402b822304e6030428780510106047433082931aba009a139d0a7018102062878051010604740eb83d7010107f60f181e503fa220a05ac0b501a909be6be8d6d0c9235fa06bc0d7068a0b8c18f82e8824f1394093426d803a0b2a093c9210116049c218415584da0b2a075c0eb1d5101f6116809902a901e601680630d8500462b680b7065606cc61f805d2012241c8f980d30f1a1e6403180651e263cac3ea851d00f2004403e8584802340b43638b9300221c4a03fc07f03e108367a882a8822b162408a4207a3ae09da0e5c0210851015e00c80568197122c065401b803609ba0dec113060d03ce0c680f2836b006437f419f817222ea0cbc255032d032e24d80ca82eb0874248416d82260a22087c4090ba503d624e834081a70f6c91b80d281131adc545407f87c2082202ec3db247100860288605008a06d403d8019230e022425f837d08d6297402e8f45220a0084199851904160dec7088f471c3a33647138dd5009e01fc41c8d1f16a236ec0b98d7e811305d43028045036a01ec00c88b1230e05b41c081bd06d60dbc0e58f51109601241d5829d0226043c044819f01e9072e302804500f605b41c081bd06d605d40da8019116235741f88f4f002e3e5416441bd8c0a011403d816d070205d40da8019069e0264142884b138235720b6cf91045601ec0de83810c0a01140da807b0032461c02f816d218e02220dec605003201147b191050ac605d40da807b230e00841b5836f040e08347d689c5031e06742aa8273086247941f881bc82eb1814022801911620c441be805106ae0e941c98175039509ce085876483970d5c0e5835c82eb01141888051003201c41ed829b06ae18141d291051f5a000c103819d0162158c106836f06d60e7c1be822b03d2185c789873b066e09cc0ba83b58d6e10c21d2c31100a20df400c84c91f2202641ae4311808a0c4402841b5803213140da431180320d5c010c02106220e92139c3db051d081e00c85631ec6207a0c9c3b51a79062e7739033110505a62da863f110504b6231917a824f10b406040838116144c139405786fe) (ReplayFast.packedGroup 6 0x7b4025404f808a013c35b804303da01aa027c2f505d6010c0288021008a05941ed815900ae14540d381c120ca17fc76e855d009a2714552838080870084002813b008a027412386b7040a010c1b6858f02360bd42ff82590a2a069c0e0808d056e3b7416d830104623742021c6b7008a04ec01082050236455c17a85ff04b202340e080d6804f013c0288027074e0e841c0803f01320a1405c891110fa272c20f81b8807f013c01f4027809e0084002805100860e7467c807d0b1e35ec01381088087013c010838100860eb2027c20b001a08b2021c087007e026414280b90086244402f84e717fe3aa40c8924d20960dda01fc021000a014400681590b1e00fc6bd403d850a013a006c021001900a633e8334801b02e40288005001a00041bc82bd00520cb40c9858f1d3200bc09f8e190bde1992014c043001a133c000839d01720de407b80af074e33e40028051034a011479e9095005218a40d1813302f9003600280b9015e013c028806902b206941c0805f09ce038401e8cc91a6200bc09f80971c22183c49487ad0de61b64037800d0201025e66480b91a6204fc02180af057a37c412f8dc9010a011479e816d091e0cec1248918807b001403480e10172036401e8b7f0ea61d2c360834b012e037201ecca119b200f430784090691036625580af034a02e415e80e9198e3284662803d2416038c39680d90e92120c1908bd481d313342e38b7f00661d243a9874b01b2037c36086430696182c86e80971a5e3b2469c832101d1025e09f809681c302e466a8e0d1a7a12d43e0813f011d01a600280b900a20cb40c9858f005e04fc706808f1e45013e028822b02b2013c67c80691ed2244405c8005065a064c2c7813f1c1a36dc0b7909280d308ac0278cf902b2014401080050b1e383425a81d0809f08ac0ac8051015e013c034858f0c0a0012034c25502b2383430281c4809f0144070804f1a36000419682c11b6e15bc0348d3c83a3335468d82951b6d071600284b500a2163c1968d1b0ade0fdc2e541b99aba054a0dac15100a1006600c81e0835300640ef402580320092038c01900e1056600c8158834b00640d441a380320eba084c0190211067e00c824a83170064486401f8032007a0c4c019031105f600c839482eb00643524167803223fa0b2c01906c9056e00c88a482a700641ab415180320c320a2c01923d5050e00c8232825f00645ec412780320cca08fc0191eed047600c8328821b006456241078032279a081c019161103be00c8a1a81db006413840e580322b92067c01915f5030600c89f68153006458c40a780322b52050c0190431027600c821081170064558408380322bc2040c019141101ee00c8b1680eb006450e406b80322c7a02bc01915e5014e00c8ad6809700645a14031803200c468c83fb00f6001400e8d1b05ba01c2018c01909960f7c07d807b000a007464d80511a3612ac027839900e2344c1b083790a36344407b80530776134c018812f121e119432180750b560f8c2f583a3165500c62c7851b0eae1b9429d40018002015c018807b000900c67218cd50b221c2437985350096346c1ce83a71c7600c469e8407027e040a025ce4300a214d466a85910e121b8437980950ade30f4004804b1c460e6471d4057803200040e88099045a0564028804f81c200de2c78004800300dc02880e1000a0f542c7804f0002336410f83791c3a014c14c8bad1a821eb405c86d91a3e28948de4001809e014401b80e1000a163c1ea8379000202e402b8ccb1a22183c10f834b0f521ed47728df280af02e402880e1000a163c26980571936183c27987a90f6a3b9466340578172014c02880e1000a163c307821f04721e943d687ab0f521afc36c87bb0f6a1d5c03580570732470c689406b8c8e14ec24285d680af34640e291bc80030064028803701c200142c7807106f20f5402b806b000209d46508d3309ee08e420a87a50f560fc435f87bb1a5a1d5c2d78d350bae0e64126400180320384002858f00e20de420380811c2e332c307821f027e0e9c1a58d110f5a033c000408181c200142c784d30102334c3078399074e13cc6668c9b0f4a0eec8974081843e0384002858f053101ae6688e151a72087c14c405780a2038400283df08020fe46508d3307320e9c0e18d3507ba33fa027c051006e038400280398b1e01f201bcd7b06f2386401b807b19aa014401c8145074e0e6468d804f1c4500e60288cd506f23864029807b000a00dc01c8d1b0ade013c11f91bd1c46374436b86d507321bc436f8e3b00960aec336864b03ba0962025ce431a7a101c083403999aa390c1d380b91c7634f4203813f034900de66a804b099e082c0f380af1a3600b412a8e4300f600146fe8f3d0ade0f5432481431c460e648c1820505ea04641524007800e02e401b802104f6130c1be837f003a0edc1d887e701220aec01c833f0a02059c0c582170fca111c18940398032001c023802106fe02e41db803704f61f9c261801f076202441be81dd19f60f9c5c181a30862043411b839b033d00de00c8021000e02e41bf800500a2011c1be84eb1e3a0aec11085151e7a0ec43258831035216340ec8c8b0709001e00c805106fa00841bf801d0072001c0228171006e35e409a8d7f1ade015c2018dd300e20a6c0e78244800f095401c805106fa))) (q (q (ReplayFast.packedGroup 6 0x174410582c101d633645128086801f0084002800d001e326c68783790732087c688862d1a25003e0108005001a003c66483790732332c1588ccc801f00840188029043e07740ac400b8042017405c8051000e0aec002800d19aa346c6f5802d0ade002c70683790732386430c8e22801702e468d8cd5001a12d42e580690016003c3a4863d17c2037c177875d0582390a034cbbf0f82326a02ec021000e014403e8099005235ec00483a7007d012e23d8088806701e40ad81ed06d1004601981cb002200cc00680510312012c1ed806b0152059c172862500e21e443c6877d0f0210ac03d811f030602fc8ee843b06c60394067838322720f2a025c3b9028603b410281f104ae1894147804b055e10bc2b6812908e61e3478987810856082403f91dd08763ea436481850515012e0f88625079e41cc8cd838306c6082403f843d087605fc0254011801a0214008808105d2118c05780831a3100460088069040a019c02e8a0c810300cc008806900ce01441ed842f01010216010809508c601442be818880bb10bc0194011828602147f3801100ba1664081405d810a00440a18fe7036600348cf83db00ba1e443c981870dee1b9c068809508c616641848a89140a49040a04011806602140478021001a10bc04681a510fe21ec4e78a7107b60042047c06b159202dc02e408d82863f9c05784630766334c1c6845d160d0216102846319a6020e22e828e80f3003444481190ff100ce0288033001a069408c815a80670f6c00682e9031201a41b481d7051e04ac647807900660ae40d480c9018e187c14240338912079404c818b000e00ca03cc35f0572063c06180c70216051a019c0331ab901be05986c280db06140a5814f01a601e402e406982b207b418d40599d96016201bc03706a2013a02bc0ab0a5901562f9845a809f01141528f3d065e013c7cf820e809f083c192811d0d3a0c8c18f82ff05ae0084094845d00aa013c0be82ad08ea15ac205878d1dbe1914789879f09d6183412d8123045e08ec7758266809f015422e804f041e0c7c16b832305fe416c01082b903ca09fa02ac20f064602bc17f404f841e0c8c17f80af031e02c4094820f063e0b5c192811d0d3a3e643b6814d022e099c1cb856d02fa11d4661878d0c8a3c4c3cf828d03d20b443ba825c8097454c3c240498ada1c8c3e187d50b2e07a4275822a808f08bc7ff40438d5615b40a487d5043e0bf2013d207004d0106060825d014a276a01cc08305de03ba01bc25b05de08f2019c293059100c60068037034900be00681a48053008401b402780523e4a009c0af06fe009a006c021001a00740098030801b00c4002800d006605c479e8135005e012c024402f805e011402b8b1505f2010a006c00d0067012c019400d806200346e9808504aa01040b880f102ba065c0b5888702623af422880c5034100ce0028045006601c429c829b03da01c2019c00d07ea001445f82651f4500c60068826805f0034010800500a200bc01c8104805f0dfc089800d003a01440108dd304aa04442168153002f226c163401384aa009a006c00d0582004c0008381002600f400680b900be139c010883104aa0b040098001008e0aec1d887e71e7e024427d815f040e0c5c1a38639119a1a140bb401581720eda009c007001b008400a8013000a0954006801d102205cc1bf8f3d0416145402882c7006200bc69780170c5100be09f802f03361b4436b86db0d7e1c343dd87531e4637c47018e111b5e199c60590c1059a38241dc829302f100c60288255198e097c6608017839e01140d1400d8026001412a8017001a082c67c891107aa00c40198cd51992168466c4033827e087c706810f1c8500c6650821f1a7900360068012802f004c0f5800c802b004c12a837d004d004e0028013006200cc00b806f027e005468d84ab06f2245c04787c0802b0014037801504d237f4255800500de0de41e28bfd122d00ce0028031002600cc02782691935013e6638033800a00540198dfd0956128414c4033802a001441584ab05ba0a62018cd2f04d233fa00ac92f03d5004e009800506fa0dfc4548917096a01bc00b83590ea61b6c00f837d1b62014400a813f0f3a18f41098d04802f34441348df2802b007c1be82e1038636c403640138d6e209c0198255000a20c415e84cd0582179400e804f19f23fcc0098015002e00c4142914902b214e44cf82528063178400e825517ea074c07a849309ce06b412891d707e610bc2158031027207241348386809f00cc41882c1003a082c115804f062a04ba027c83100660074305800501ea139c0188269006a37f46638d2f1be612ac8684033904e0014027803304d5013e12a8cf90002088402a4033904e245c305800500d200cc12a84c30a2a10ac0038f1d030220c400a8319044900ce259804f0f9a1d441a1835b0066326a027c04f08f900c629a804504aa023416084cd057a33fc4188d0b013a00c41bc8d170c96025c1d9409d858233fc07185351062133400e8d1b0956343c454864f1a32025c68b83ff06b6038c62e409781e616dc86e842b226a09e4106802306e206ea046c535104d01a629a891700de14d4135806900a22dfc3a586c1043e183c494408787721ce2037cc9b04d2331a034c82b1bf9015e50b804f8a7201c2025c37f0001010e0218045009e) (ReplayFast.packedGroup 6 0x6340c78005004a01842e6802d04060a5c02a8020805b00dc01d4029805207740098007006500a601480139e7a004a010c69d004208541098041005a00c2010c56d06562edc01787d50c8a07ec0e640138012004c02c81cb00ca019c05781dd007600440f5842b032a014c00b82bd23ca06fc010806280a7019c02c81dd00ca00ec02986051ffe017402f883e80cf019402c8099234600ea009c00900ca016400991a3017a00ec00881e500a200042f089bf05720bd40be4065885e016686a803280a708ac029400585020012001c05900050106140804080170a04005403d850200f2010c28100410176140805c8037006c00140638332000a02fc1f90005016e14083ea808f069c00140458f06000a021c235000500fe8398002806b07cc001402f835600ba014c00904d9003e09485c7034a0dcc15181cb0bce10ac0dd919f106e188c19e81690f3211748298745001e00a2017c0bb02410086008803b00160bd4027400b8006001401d80b707b615b40218213042a028a002c05b0006008401d802f001600440028009008a017c02780b7039601d40238007007e0a143c68799015e07a4789874519360a1c169803504c1011e0e58075009e02dc0108213007e1e347898047050d017e17a803a808b0bd4077400b80160ed201fc03f189601c2005c42b0016017c02d8003007e00ec05081210dce1e4c022819e8017016c215800b024d017e02d842b01dd016e028806302fa017c30584310017016c005406385f600ea02fc03b00be0f6c17d804e80bf00fc001856d007613c47dc4053850a00ee79e8159001a014c028805f004200ec0ac83db0716055c8198ee707222e2c3ba81fd1351017e008803b02b201441ed82591f3e0a8201dc1cb00be00ec17c8fa50021017e0ac81ed009d0176028820b050a2ffc01081e503c6072c0578fff00ba0b0415e85e102f6054c04b80f880bb00041c0405b98620dac0ff91d080ab0f6c005405383da0c7201ec04500790126000800902dd00f679e802f001a000c0138113085e06dc3b2838502ea00e61ed919f0f2a0122013c42f0065000e01380550d6e009c001803d007201548d1806a804f000c01380651591000e02d842f0396003401e8039000629dc4f5805d01b604da001c003085e072c006803d007201740298067038244c2029c05f00a6467c3c887310efa072c006805d007a00e4215842f0a2a077406d822903d2018c4ed89e3024a17dc05f82d9061e2792031c45d00a60bac44c8895233e1e4c37387910eee1bdc3cc83db03620034192806280bf072c006803d00720b5402e842f009e036c17582ce80a7017c0298065804200f401c849900b5017e02f81070c86003401e803900ba01540e082eb0115017e217805480bb017c013802f05220b54127806a804f1adc013804500b9018e0578d1500d201b406a806300ca04f437c807701361b0c37180e70ea6103420784b90f8101b60c380cd028101a609f80fd01fe035406880b500dd017602a8ad880b7017c01781ed00b5009e02a8fa5004e426c4f5402780ba01547d2802105e62ad401e8027007101767d28055001a29da02dc055008a0ada02ac05500b6003416a405b80aa098c02d82af02320be4027405b80b6426c027405b807a00e401081dd1f26016c17992070cfa02b419a82ce80ab3cf402a805d0232003453a405d80aa2b1c053803d0072093c193831f06462aec53a82a7171615fc1a683a880ab3cf40348055020e0be408640559e7a017403583db1e7a01a402e89dd17d61e3439987910eee06cc34f8643007a00e412a81dd05e62ab40018c7f08ba01cc0e384ef09da14dc2c5806d01f6104c2078c2900f22adc2ea8055054e360203cc60d215501b601e803903ba0084057827d045e095444f88a3058615fc096829f156e0b9c036830a80bb017400140699e7a01a48cf87990e8a222403c82d3066e0bb45368aab037a44f203cc11900d700345384069821a044c0db82ed0eca022a033c00d1391017e010803d20ca00e2013c1dd00b602b4013405d864a0f6c0d9869f0ba2312c22e824f038e01cc3c6860d0c8a162c3cf40559e4e1e343c087910efa2b1c3ca83db03661a7c321800318fe071c03986450b1646845568c7302c62b0402a8ac2807b082c01e404185f60bc4020403d9e7a00f201fc1b3035e013a01ec03f002200e401e82f5085e013a01ec1ed007900fe01e801100720bdc0f68262807b004401c803d05ee029a01ec011007210bc17a810680733cf401980030d6e004401c842f136d00e601c8021008a28e40578f9f063e0bac7ff8a2f145a090c464824104fe1dd477381fc807300345104031816e2e844fc8067014900b62b68f130f7a15c2003c02d0042001c7ff402d885e003428a837d00a205440659073067e173c35b8672800f003400381110369001e141800702aa0b1c141837f06fa10ac02887e707e20cfc6ae81d5042e054a007c00f0b4d00a60b08a8a801f0b4c1758a788017056401c82fb05e20302004c009000e003c00480b9001600841db40098012001c116809902b2005601480508013001c005802100120054007c2c1000100260108007013235ec0048013007d002e003800d0042001402e80b90576014401e800b005212ac038800f06a601a41c0874b0e9a017c36087b50a8214fc24084f309ea)) (q (ReplayFast.packedGroup 3 0x1400682a3071e069408a80391916011c2b5809e8007001c000c005001a06940008115071e0a8c01c804280030014115800d0002005402180350006003c0094015800208b40e5822b002a0014006801d03490056002861b0c2a0af400481f503ee01348f28341004606340ce838900ae016c04940018856003400a8043002600040048016802b00140e5800d034a005400ec373106e1a7401c4015800a00340d2853118a216f434c801d002a012200ec005001a069401c8304803300fc0a8401380960016009801d001200a400980070c0a469416582c7028a00640f281e3003e137408c803b1f4a0ce47ff804506ea) (ReplayFast.packedGroup 2 0xf3d0002009c0008009001a003c008803b0026013c005824f000a000c0e585ff0036001c01581952449004e00082f5002100160028848801f00140d24007800a169a001c0050ce500060028003001a00041be803d00320142001c005000200f4021842f000a00340d281ed07090006001800109d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25967 : (runProg 6 (evenMask 217) (s25967,get4 s25967 0) p25967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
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
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h24 h28 h48 h68 h78 h88 h90 h92 h94 h100 h102 h104 h106 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s25967 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3986,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z964,Z5000,Z964,Z964⟩,⟨Z2146,(R (R Z6350 u24 24) u88 88),Z2146,Z2146⟩,⟨(R u127 Z3056 127),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4272,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1129,Z5350,Z1129,Z1129⟩,⟨(R u49 Z2514 49),(R Z6652 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3251 127),(R Z7802 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4548,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1457,(R Z5692 u106 106),Z1457,Z1457⟩,⟨(R u100 Z2681 100),(R (R Z6903 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3488⟩,⟨⟨(R u15 Z728 15),Z4827,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u104 104),(R Z6060 u94 94),(R (R u100 (R Z1867 u68 68) 100) u104 104),(R (R u100 (R Z1867 u68 68) 100) u104 104)⟩,⟨(R u127 Z2849 127),(R Z7216 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4044,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1000,Z5193,Z1000,Z1000⟩,⟨(R u108 Z2218 108),(R (R Z6392 u24 24) u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3119 u92 92),(R (R Z7542 u24 24) u88 88),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u102 (R u78 Z282 78) 102),Z4326,(R u102 (R u78 Z282 78) 102),(R u102 (R u78 Z282 78) 102)⟩,⟨(R Z1256 u26 26),Z5405,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u113 Z2537 113),(R (R (R Z6734 u24 24) u68 68) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z519 15),(R Z4668 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1509,Z5752,Z1509,Z1509⟩,⟨(R u113 Z2727 113),Z7026,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3536⟩,⟨⟨(R u79 Z753 79),(R Z4884 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1959 102),Z6120,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2907 u88 88),Z7289,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4110,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1057,(R Z5240 u106 106),Z1057,Z1057⟩,⟨Z2326,(R Z6528 u94 94),Z2326,Z2326⟩,⟨(R u127 Z3166 127),(R (R Z7564 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4440,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1334 90),Z5458,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2569 113),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3320⟩,⟨⟨(R Z587 u44 44),Z4736,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1659,Z5868,Z1659,Z1659⟩,⟨(R Z2777 u38 38),(R (R Z7094 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4930 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1989,Z6196,Z1989,Z1989⟩,⟨(R u113 Z2956 113),Z7392,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3830⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4228 u106 106),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1086,(R Z5296 u106 106),Z1086,Z1086⟩,⟨(R u102 Z2382 102),Z6570,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3217,(R Z7741 u104 104),Z3217,Z3217⟩⟩,⟨⟨Z406,Z4494,Z406,Z406⟩,⟨(R Z1389 u92 92),Z5600,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2633 113),(R (R (R Z6832 u68 68) u94 94) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3378⟩,⟨⟨(R u79 Z659 79),Z4782,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5998 u68 68),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u102 Z2799 102),Z7184,(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3663⟩,⟨⟨(R u90 Z905 90),(R Z4959 u106 106),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2084,Z6272,Z2084,Z2084⟩,⟨(R u90 Z2995 90),Z7485,(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4002,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,Z5009,Z969,Z969⟩,⟨Z2156,(R (R Z6364 u24 24) u88 88),Z2156,Z2156⟩,⟨(R u127 Z3063 127),(R (R Z7525 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4294,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1151 u24 24),Z5365,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u113 Z2525 113),Z6669,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3255 127),(R Z7822 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4628,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1471,Z5729,Z1471,Z1471⟩,⟨(R u100 Z2687 100),(R (R Z6932 u24 24) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3495⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4838,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1894 u38 38),Z6068,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2859,(R Z7245 u94 94),Z2859,Z2859⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4060,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1020 u68 68) u92 92),Z5205,(R (R Z1020 u68 68) u92 92),(R (R Z1020 u68 68) u92 92)⟩,⟨Z2241,(R (R Z6400 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u63 Z3136 63),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4344 u106 106),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u90 Z1264 90),Z5416,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2541,(R Z6754 u68 68),Z2541,Z2541⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u79 Z543 79),Z4688,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5822 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2738 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3555⟩,⟨⟨Z758,Z4891,Z758,Z758⟩,⟨(R u102 Z1969 102),Z6140,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2911 u88 88) u104 104),Z7304,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4118,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1064,Z5247,Z1064,Z1064⟩,⟨Z2330,Z6540,Z2330,Z2330⟩,⟨Z3195,(R Z7612 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z346 79),Z4460,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u90 Z1338 90) u92 92),Z5463,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u113 Z2574 113),(R (R (R Z6796 u24 24) u68 68) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3326⟩,⟨⟨Z618,Z4743,Z618,Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5960 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u102 Z2782 102),(R Z7130 u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4937,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2016,(R Z6208 u104 104),Z2016,Z2016⟩,⟨Z2966,(R (R Z7401 u24 24) u88 88),Z2966,Z2966⟩,Z3843⟩⟩,⟨⟨⟨Z162,Z4244,Z162,Z162⟩,⟨Z1096,Z5311,Z1096,Z1096⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6580,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3226 u94 94),(R Z7750 u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u1 Z426 1),Z4510,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u28 Z1399 28),Z5607,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2645,(R Z6847 u68 68),Z2645,Z2645⟩,Z3397⟩,⟨⟨(R u78 Z706 78),Z4787,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R Z1789 u36 36),(R Z6008 u68 68),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2811 63),Z7198,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3683⟩,⟨⟨Z917,Z4964,Z917,Z917⟩,⟨Z2102,(R (R Z6294 u24 24) u88 88),Z2102,Z2102⟩,⟨(R u90 Z3009 90),(R (R Z7497 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4018,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z974,Z5034,Z974,Z974⟩,⟨(R Z2160 u44 44),(R (R Z6372 u24 24) u88 88),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z3092 u44 44),(R (R Z7530 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z239 65),Z4308,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1168,Z5370,Z1168,Z1168⟩,⟨(R u113 Z2529 113),Z6700,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3259 127),Z7839,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u78 Z496 78),Z4638,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1493,(R Z5735 u106 106),Z1493,Z1493⟩,⟨Z2691,(R (R Z6950 u24 24) u88 88),Z2691,Z2691⟩,Z3501⟩,⟨⟨(R u79 Z745 79),Z4853,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1901 102),Z6094,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2880,(R Z7265 u104 104),Z2880,Z2880⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4076,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1025,Z5211,Z1025,Z1025⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u112 112),Z6436,(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R u108 (R Z2291 u106 106) 108) u112 112)⟩,⟨(R u127 Z3151 127),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z300,Z4362,Z300,Z300⟩,⟨(R u90 Z1271 90),Z5440,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u49 Z2545 49),(R Z6761 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z551 79),Z4708,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5835,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2745 113),(R (R Z7085 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3575⟩,⟨⟨(R u15 Z766 15),Z4902,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6168,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u49 Z2932 49),(R (R Z7311 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4196,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1074,(R Z5261 u106 106),Z1074,Z1074⟩,⟨Z2345,Z6548,Z2345,Z2345⟩,⟨Z3199,(R (R Z7698 u94 94) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R Z376 u24 24),Z4468,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u28 Z1350 28),(R Z5492 u106 106),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2594,(R (R (R Z6800 u24 24) u68 68) u88 88),Z2594,Z2594⟩,Z3351⟩,⟨⟨(R u15 Z634 15),Z4750,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5970 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2790,(R Z7152 u104 104),Z2790,Z2790⟩,Z3639⟩,⟨⟨Z864,Z4944,Z864,Z864⟩,⟨(R Z2028 u104 104),Z6222,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2977,(R (R Z7408 u24 24) u88 88),Z2977,Z2977⟩,Z3860⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4252,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1112,Z5316,Z1112,Z1112⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),Z6597,(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩,⟨(R u63 Z3234 63),Z7765,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4528 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u28 Z1403 28),Z5650,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2665,(R (R Z6868 u68 68) u104 104),Z2665,Z2665⟩,Z3417⟩,⟨⟨(R u78 Z715 78),Z4796,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u100 Z1799 100),Z6034,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2823 63),(R (R Z7206 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3691⟩,⟨⟨Z949,Z4983,Z949,Z949⟩,⟨(R Z2133 u106 106),Z6312,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3023 63),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4032,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z984 28),Z5045,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z2211 u44 44) u47 47),(R (R Z6380 u24 24) u88 88),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3108,(R (R Z7536 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R Z270 u38 38),Z4319,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1179 u88 88),Z5395,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u113 Z2533 113),(R Z6715 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3264⟩,⟨⟨Z512,Z4648,Z512,Z512⟩,⟨(R Z1497 u94 94),Z5744,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2700,(R (R Z6955 u24 24) u88 88),Z2700,Z2700⟩,Z3519⟩,⟨⟨(R u79 Z749 79),Z4858,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1955 102),Z6108,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2885 u24 24),Z7279,(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4096 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1048,Z5221,Z1048,Z1048⟩,⟨Z2313,(R Z6500 u94 94),Z2313,Z2313⟩,⟨(R u127 Z3162 127),(R (R Z7556 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4424,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1287,(R Z5447 u106 106),Z1287,Z1287⟩,⟨(R u49 Z2549 49),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3299 127)⟩,⟨⟨Z562,Z4730,Z562,Z562⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R Z5846 u106 106),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨Z2768,(R (R Z7089 u24 24) u88 88),Z2768,Z2768⟩,Z3613⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4924,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1977,(R (R Z6178 u24 24) u88 88),Z1977,Z1977⟩,⟨(R u113 Z2947 113),(R (R Z7318 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4208,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1082,(R Z5285 u106 106),Z1082,Z1082⟩,⟨(R u48 Z2351 48),Z6562,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3209,(R Z7729 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4484,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1367,Z5508,Z1367,Z1367⟩,⟨(R u113 Z2621 113),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3357⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4773,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5990 u68 68),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2794,(R (R Z7174 u24 24) u88 88),Z2794,Z2794⟩,Z3645⟩,⟨⟨(R Z888 u26 26),Z4951,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2040,(R (R Z6240 u24 24) u88 88),Z2040,Z2040⟩,⟨(R Z2988 u26 26),(R Z7440 u94 94),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4266,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1125 u88 88),Z5340,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u49 Z2509 49),Z6624,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7783,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z455,Z4536,Z455,Z455⟩,⟨(R u28 Z1413 28),Z5658,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R Z2672 u36 36),(R Z6880 u68 68),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3460⟩,⟨⟨(R (R u78 Z721 78) u94 94),Z4802,(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6044,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u127 Z2840 127),(R (R Z7211 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3716⟩,⟨⟨Z960,Z4989,Z960,Z960⟩,⟨Z2142,Z6336,Z2142,Z2142⟩,⟨(R u127 Z3045 127),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3990,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z965,Z5001,Z965,Z965⟩,⟨Z2153,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2153,Z2153⟩,⟨(R u127 Z3057 127),(R (R Z7522 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4282,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1141,Z5351,Z1141,Z1141⟩,⟨(R u49 Z2515 49),Z6658,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3252 127),Z7804,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z4550,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1464,Z5706,Z1464,Z1464⟩,⟨Z2682,Z6907,Z2682,Z2682⟩,Z3489⟩,⟨⟨(R u15 Z731 15),(R Z4831 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1871,Z6062,Z1871,Z1871⟩,⟨(R u127 Z2850 127),(R Z7220 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4048,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1017 u68 68) u88 88) u92 92),Z5195,(R (R (R Z1017 u68 68) u88 88) u92 92),(R (R (R Z1017 u68 68) u88 88) u92 92)⟩,⟨(R u108 Z2219 108),(R (R Z6394 u24 24) u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3124,(R (R Z7543 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u102 Z283 102),Z4327,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1259 u26 26),Z5409,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2538 113),(R (R (R Z6750 u24 24) u68 68) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z525 15),(R Z4672 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1515,(R Z5818 u106 106),Z1515,Z1515⟩,⟨(R u113 Z2731 113),(R (R Z7039 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3542⟩,⟨⟨(R u79 Z754 79),(R Z4886 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1960 102),Z6130,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2908 u88 88) u104 104),Z7290,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4112,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1058,Z5244,Z1058,Z1058⟩,⟨Z2327,(R Z6532 u94 94),Z2327,Z2327⟩,⟨Z3177,(R (R Z7565 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z341 79),(R Z4444 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R (R u90 Z1335 90) u92 92) u94 94),Z5459,(R (R (R u90 Z1335 90) u92 92) u94 94),(R (R (R u90 Z1335 90) u92 92) u94 94)⟩,⟨(R u113 Z2571 113),(R Z6790 u68 68),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3321⟩,⟨⟨(R u108 Z595 108),Z4738,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5872,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2778 u38 38),(R Z7127 u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3618⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4934,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1990,Z6200,Z1990,Z1990⟩,⟨(R u113 Z2958 113),Z7395,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3831⟩⟩,⟨⟨⟨Z146,Z4232,Z146,Z146⟩,⟨Z1093,(R Z5297 u106 106),Z1093,Z1093⟩,⟨(R u102 (R u78 Z2383 78) 102),Z6572,(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨Z3220,Z7742,Z3220,Z3220⟩⟩,⟨⟨(R u1 Z414 1),Z4496,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1390 u92 92),(R Z5601 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2634 113),(R (R Z6836 u68 68) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3380⟩,⟨⟨(R u79 Z660 79),Z4783,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1765,(R Z6000 u68 68),Z1765,Z1765⟩,⟨Z2801,Z7186,Z2801,Z2801⟩,Z3665⟩,⟨⟨(R u90 Z907 90),Z4960,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2086,Z6280,Z2086,Z2086⟩,⟨(R u90 Z2998 90),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4004,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,Z5010,Z970,Z970⟩,⟨(R Z2157 u44 44),(R (R Z6366 u24 24) u88 88),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3071,(R (R Z7527 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z233 65),Z4296,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),(R Z5366 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u113 Z2526 113),Z6670,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3256 127),(R Z7827 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u78 Z486 78),Z4630,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1473,Z5730,Z1473,Z1473⟩,⟨Z2688,(R (R Z6946 u24 24) u88 88),Z2688,Z2688⟩,Z3496⟩,⟨⟨(R u79 Z742 79),Z4848,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1896 u38 38),Z6070,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2860,Z7251,Z2860,Z2860⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4062,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u92 92),Z5206,(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R (R Z1021 u68 68) u88 88) u92 92)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6412,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3137 63),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4348,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u90 Z1265 90),Z5431,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2542 49),(R Z6755 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z544 79),Z4692,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5825,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2739 113),(R (R Z7068 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3557⟩,⟨⟨(R u15 Z763 15),Z4895,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1970 102),(R Z6144 u104 104),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2912,(R (R Z7307 u24 24) u88 88),Z2912,Z2912⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4120,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1070,Z5255,Z1070,Z1070⟩,⟨Z2342,(R Z6542 u104 104),Z2342,Z2342⟩,⟨Z3196,Z7629,Z3196,Z3196⟩⟩,⟨⟨Z353,Z4462,Z353,Z353⟩,⟨(R (R (R u90 Z1340 90) u92 92) u94 94),(R Z5481 u106 106),(R (R (R u90 Z1340 90) u92 92) u94 94),(R (R (R u90 Z1340 90) u92 92) u94 94)⟩,⟨(R u113 Z2575 113),(R (R (R Z6797 u24 24) u68 68) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3328⟩,⟨⟨(R u15 Z630 15),(R Z4744 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5962 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2783,Z7139,Z2783,Z2783⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4939,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2024 u104 104),Z6210,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2968,(R (R (R Z7404 u24 24) u88 88) u104 104),Z2968,Z2968⟩,Z3847⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4246,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1098 u24 24),Z5312,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6588,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3227 u94 94),(R Z7753 u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u65 Z434 65),Z4512,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1400 28),Z5630,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2647,(R Z6855 u68 68),Z2647,Z2647⟩,Z3399⟩,⟨⟨(R u78 Z708 78),Z4788,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u100 Z1796 100),(R Z6016 u68 68),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2814 63),(R (R Z7202 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3684⟩,⟨⟨Z922,Z4965,Z922,Z922⟩,⟨Z2108,(R (R Z6296 u24 24) u88 88),Z2108,Z2108⟩,⟨(R Z3012 u106 106),(R (R Z7498 u24 24) u88 88),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4020,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z978 28),(R Z5039 u106 106),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2162 u44 44),(R (R (R Z6374 u24 24) u88 88) u104 104),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3099,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3099,Z3099⟩⟩,⟨⟨Z244,Z4310,Z244,Z244⟩,⟨Z1171,Z5371,Z1171,Z1171⟩,⟨(R u113 Z2530 113),Z6702,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4640,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1494 u94 94),(R Z5736 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u100 Z2692 100),(R (R Z6951 u24 24) u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3505⟩,⟨⟨(R u79 Z746 79),Z4854,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1905 102),Z6096,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2882 u24 24),(R Z7272 u104 104),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4078,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1026,(R Z5215 u106 106),Z1026,Z1026⟩,⟨Z2295,Z6448,Z2295,Z2295⟩,⟨(R u127 Z3152 127),(R (R Z7553 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4364,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1273,Z5441,Z1273,Z1273⟩,⟨(R u49 Z2546 49),(R Z6762 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z555 79),Z4722,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5836,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2750,(R (R Z7086 u24 24) u88 88),Z2750,Z2750⟩,Z3589⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4903,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6172,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u113 Z2940 113),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4202,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1075,Z5265,Z1075,Z1075⟩,⟨Z2347,Z6554,Z2347,Z2347⟩,⟨Z3200,(R Z7704 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R Z377 u24 24),Z4470,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1355,(R Z5493 u106 106),Z1355,Z1355⟩,⟨(R u49 Z2597 49),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3352⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4768,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1712,(R (R (R Z5974 u24 24) u68 68) u88 88),Z1712,Z1712⟩,⟨(R u102 Z2791 102),(R Z7157 u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3641⟩,⟨⟨(R Z885 u26 26),(R Z4945 u106 106),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2029,Z6226,Z2029,Z2029⟩,⟨Z2979,(R (R Z7409 u24 24) u88 88),Z2979,Z2979⟩,Z3861⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4254,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1121,(R Z5320 u106 106),Z1121,Z1121⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z6600,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u63 Z3237 63),(R Z7776 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4530,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u28 Z1404 28),Z5651,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2668 u36 36),(R Z6870 u68 68),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3418⟩,⟨⟨(R (R u78 Z718 78) u94 94),Z4797,(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨(R u100 Z1800 100),Z6036,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2826 63),(R (R Z7207 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3697⟩,⟨⟨Z950,(R Z4984 u106 106),Z950,Z950⟩,⟨(R Z2134 u106 106),Z6314,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3024 63),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z3946 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4038,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u28 Z985 28),Z5054,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z6386 u24 24) u88 88),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u108 Z3109 108),(R (R Z7537 u24 24) u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4320,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R Z1180 u88 88),(R Z5398 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u113 Z2534 113),(R (R (R Z6717 u24 24) u68 68) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z513 15),(R Z4652 u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1499,Z5746,Z1499,Z1499⟩,⟨(R u49 Z2706 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3521⟩,⟨⟨(R u79 Z750 79),(R Z4876 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1956 102),Z6110,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2886,Z7282,Z2886,Z2886⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4098,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1051,Z5235,Z1051,Z1051⟩,⟨(R Z2316 u47 47),(R (R Z6508 u94 94) u104 104),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3163 127),(R (R Z7561 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4426,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1322 90),Z5452,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u49 Z2550 49),(R (R Z6768 u68 68) u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R Z3316 u112 112)⟩,⟨⟨Z565,Z4732,Z565,Z565⟩,⟨(R (R Z1655 u92 92) u94 94),(R Z5850 u106 106),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R Z2774 u38 38),(R (R Z7091 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3614⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z4925,(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1978,(R (R Z6180 u24 24) u88 88),Z1978,Z1978⟩,⟨(R u113 Z2952 113),(R (R Z7319 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4210,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1083,Z5289,Z1083,Z1083⟩,⟨Z2354,Z6564,Z2354,Z2354⟩,⟨Z3211,(R Z7734 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R Z4486 u106 106),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1381,Z5587,Z1381,Z1381⟩,⟨(R u113 Z2622 113),(R Z6812 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3359⟩,⟨⟨(R u79 Z656 79),Z4776,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1736 u36 36),(R Z5992 u68 68),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u102 Z2795 102),Z7175,(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3649⟩,⟨⟨(R Z889 u26 26),Z4953,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u48 Z2050 48),Z6244,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2989 u26 26),(R Z7446 u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4269,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5341,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u49 Z2510 49),Z6628,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3248 127),Z7786,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z459,Z4542,Z459,Z459⟩,⟨(R u28 Z1414 28),Z5660,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2673 u36 36),(R Z6881 u68 68),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3464⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R Z4806 u106 106),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R u100 Z1847 100),(R (R Z6046 u24 24) u88 88),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u127 Z2841 127),(R (R Z7212 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3718⟩,⟨⟨Z961,Z4990,Z961,Z961⟩,⟨Z2143,Z6342,Z2143,Z2143⟩,⟨(R u127 Z3049 127),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3992,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z966,Z5004,Z966,Z966⟩,⟨Z2154,(R (R (R Z6360 u24 24) u88 88) u94 94),Z2154,Z2154⟩,⟨(R u127 Z3061 127),(R (R Z7523 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4288 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1142,Z5352,Z1142,Z1142⟩,⟨(R u49 Z2518 49),Z6666,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),(R Z7819 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4552,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1465,Z5707,Z1465,Z1465⟩,⟨(R u100 Z2683 100),(R (R Z6918 u24 24) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3491⟩,⟨⟨(R u15 Z732 15),Z4836,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1885,Z6064,Z1885,Z1885⟩,⟨(R u127 Z2852 127),Z7224,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4056,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1018 u88 88) u92 92),Z5197,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u108 Z2223 108),(R (R Z6396 u24 24) u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3127 63),(R (R Z7544 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4328,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R Z1260 u26 26),Z5411,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2539 113),(R Z6751 u68 68),(R u113 Z2539 113),(R u113 Z2539 113)⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u15 Z531 15),Z4676,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5820 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2732 113),Z7047,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3543⟩,⟨⟨(R u79 Z755 79),(R Z4887 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1967 102),Z6132,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7293 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4114,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1059,Z5245,Z1059,Z1059⟩,⟨Z2328,Z6534,Z2328,Z2328⟩,⟨Z3186,(R (R Z7566 u24 24) u88 88),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z343 79),Z4448,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u94 94),Z5461,(R (R (R u90 Z1336 90) u92 92) u94 94),(R (R (R u90 Z1336 90) u92 92) u94 94)⟩,⟨(R u113 Z2572 113),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3324⟩,⟨⟨(R u108 Z604 108),Z4739,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5954 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2779 u38 38),Z7128,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4935,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2001 u47 47),Z6202,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2961,(R (R Z7398 u24 24) u88 88),Z2961,Z2961⟩,Z3832⟩⟩,⟨⟨⟨Z152,Z4236,Z152,Z152⟩,⟨Z1094,Z5304,Z1094,Z1094⟩,⟨(R u78 Z2384 78),(R Z6574 u104 104),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3224,Z7747,Z3224,Z3224⟩⟩,⟨⟨(R u1 Z415 1),Z4502,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1392 u92 92),Z5605,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2635 113),(R Z6842 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3392⟩,⟨⟨(R u78 Z702 78),Z4784,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1782,(R (R Z6002 u68 68) u104 104),Z1782,Z1782⟩,⟨Z2806,(R (R Z7188 u24 24) u88 88),Z2806,Z2806⟩,Z3668⟩,⟨⟨(R u90 Z908 90),Z4961,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2087,Z6288,Z2087,Z2087⟩,⟨(R u90 Z3004 90),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4006,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u28 Z972 28),Z5011,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z2158 u44 44),(R (R Z6368 u24 24) u88 88),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u28 Z3080 28),(R (R Z7528 u24 24) u88 88),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u65 Z237 65),Z4302,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),Z5367,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u113 Z2527 113),Z6672,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),(R Z7829 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4632,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1490,Z5731,Z1490,Z1490⟩,⟨(R u100 Z2689 100),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3498⟩,⟨⟨(R u79 Z743 79),Z4851,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1899 102),Z6072,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2862,Z7253,Z2862,Z2862⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4064,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u92 92),Z5209,(R (R (R Z1022 u68 68) u88 88) u92 92),(R (R (R Z1022 u68 68) u88 88) u92 92)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6416,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u63 Z3139 63),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u102 Z292 102),Z4352,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u90 Z1267 90),Z5432,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2543 49),(R Z6758 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u79 Z545 79),Z4700,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5829,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2743 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3559⟩,⟨⟨(R u15 Z764 15),Z4897,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6148,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u49 Z2920 49),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3799⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4190,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1071,Z5256,Z1071,Z1071⟩,⟨Z2343,(R Z6544 u104 104),Z2343,Z2343⟩,⟨Z3197,(R (R Z7690 u94 94) u104 104),Z3197,Z3197⟩⟩,⟨⟨Z354,Z4464,Z354,Z354⟩,⟨Z1341,Z5486,Z1341,Z1341⟩,⟨(R u113 Z2576 113),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3333⟩,⟨⟨(R u15 Z631 15),Z4748,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5964 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u102 Z2787 102),Z7144,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3635⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4940,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2025 u104 104),Z6212,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2971,(R (R Z7405 u24 24) u88 88),Z2971,Z2971⟩,Z3848⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4248,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1108,Z5314,Z1108,Z1108⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6594,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3228 u94 94),Z7755,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u65 Z437 65),Z4524,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u28 Z1401 28),(R Z5635 u106 106),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2652,(R (R Z6863 u68 68) u104 104),Z2652,Z2652⟩,Z3412⟩,⟨⟨(R u78 Z710 78),Z4791,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u100 Z1797 100),(R Z6022 u68 68),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z2815 63),(R (R (R Z7204 u24 24) u88 88) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3686⟩,⟨⟨Z941,Z4979,Z941,Z941⟩,⟨(R Z2130 u106 106),(R Z6308 u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3018,(R (R Z7499 u24 24) u88 88),Z3018,Z3018⟩,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4024 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z979 28),(R Z5040 u106 106),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2189,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2189,Z2189⟩,⟨(R u108 Z3100 108),(R (R Z7533 u24 24) u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z247,Z4317,Z247,Z247⟩,⟨(R Z1176 u88 88),Z5372,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u113 Z2531 113),Z6712,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u90 Z499 90),Z4644,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1495 u94 94),(R Z5737 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u100 Z2693 100),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3506⟩,⟨⟨(R u79 Z747 79),Z4856,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1913,Z6100,Z1913,Z1913⟩,⟨(R Z2883 u24 24),(R Z7274 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4080,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1027,Z5219,Z1027,Z1027⟩,⟨Z2300,(R Z6494 u94 94),Z2300,Z2300⟩,⟨(R u127 Z3153 127),(R (R Z7554 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4366,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1277,Z5442,Z1277,Z1277⟩,⟨(R u49 Z2547 49),(R Z6763 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z556 79),Z4724,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1606,(R Z5840 u106 106),Z1606,Z1606⟩,⟨Z2753,(R (R Z7087 u24 24) u88 88),Z2753,Z2753⟩,Z3591⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4921,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u102 Z1975 102),Z6174,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2943 113),(R (R Z7314 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4204,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1076,Z5266,Z1076,Z1076⟩,⟨Z2348,Z6556,Z2348,Z2348⟩,⟨Z3201,(R (R Z7715 u94 94) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R Z378 u24 24),Z4472,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1356,Z5506,Z1356,Z1356⟩,⟨(R u49 Z2598 49),(R (R (R Z6803 u24 24) u68 68) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3353⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4771,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z5976 u24 24) u68 68) u88 88),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2792,Z7159,Z2792,Z2792⟩,Z3642⟩,⟨⟨(R Z886 u26 26),Z4949,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u48 Z2038 48),Z6228,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2986,(R (R Z7410 u24 24) u88 88),Z2986,Z2986⟩,Z3866⟩⟩,⟨⟨⟨Z194,Z4262,Z194,Z194⟩,⟨(R (R Z1123 u88 88) u94 94),Z5325,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6616,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u63 Z3238 63),(R Z7778 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4532,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u28 Z1411 28),Z5652,(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R Z2670 u36 36),(R Z6873 u68 68),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3420⟩,⟨⟨(R u78 Z719 78),Z4798,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1809,Z6040,Z1809,Z1809⟩,⟨(R u127 Z2834 127),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3708⟩,⟨⟨Z951,Z4985,Z951,Z951⟩,⟨Z2135,Z6326,Z2135,Z2135⟩,⟨(R u63 Z3025 63),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4040,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,Z5055,Z986,Z986⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z6388 u24 24) u88 88),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u108 Z3111 108),(R (R Z7538 u24 24) u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),Z4322,(R (R Z273 u14 14) u38 38),(R (R Z273 u14 14) u38 38)⟩,⟨Z1181,(R Z5400 u106 106),Z1181,Z1181⟩,⟨(R u113 Z2535 113),(R Z6721 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z517 15),(R Z4656 u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1502,Z5750,Z1502,Z1502⟩,⟨(R u49 Z2707 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3524⟩,⟨⟨(R u79 Z751 79),Z4881,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1957 102),(R (R Z6114 u24 24) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2896,Z7287,Z2896,Z2896⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4100,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1052,Z5236,Z1052,Z1052⟩,⟨(R Z2318 u47 47),(R Z6510 u94 94),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3164 127),(R (R Z7562 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4428,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1323 90),Z5456,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u49 Z2551 49),(R Z6775 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3317⟩,⟨⟨(R u28 Z573 28),Z4734,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5851 u106 106),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2775,(R (R Z7092 u24 24) u88 88),Z2775,Z2775⟩,Z3615⟩,⟨⟨(R u79 Z790 79),Z4926,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1980,Z6184,Z1980,Z1980⟩,⟨(R u113 Z2953 113),(R Z7350 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4212,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1084,Z5290,Z1084,Z1084⟩,⟨(R u48 Z2360 48),Z6566,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3214,Z7735,Z3214,Z3214⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R Z4488 u106 106),(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1382,Z5596,Z1382,Z1382⟩,⟨(R u113 Z2623 113),(R Z6814 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3372⟩,⟨⟨(R u79 Z657 79),(R Z4777 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1737 u38 38),(R Z5994 u68 68),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u102 Z2796 102),(R Z7177 u94 94),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3651⟩,⟨⟨(R u90 Z901 90),Z4955,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6256,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2990 u26 26),Z7475,(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4270,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1127 u94 94),(R Z5345 u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u49 Z2511 49),(R Z6646 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3249 127),Z7793,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z463,Z4544,Z463,Z463⟩,⟨Z1447,Z5661,Z1447,Z1447⟩,⟨(R u100 Z2679 100),(R Z6882 u68 68),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3465⟩,⟨⟨(R (R u78 Z723 78) u94 94),Z4811,(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z6048 u24 24) u88 88),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u127 Z2846 127),(R (R Z7213 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3719⟩,⟨⟨Z962,Z4991,Z962,Z962⟩,⟨Z2144,Z6344,Z2144,Z2144⟩,⟨(R u127 Z3050 127),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4000,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z967,(R Z5005 u106 106),Z967,Z967⟩,⟨Z2155,(R (R Z6362 u24 24) u88 88),Z2155,Z2155⟩,⟨(R u127 Z3062 127),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4292,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1150 u24 24),Z5360,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u49 Z2524 49),Z6668,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3254 127),(R Z7820 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4624 u106 106),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1470,(R Z5725 u106 106),Z1470,Z1470⟩,⟨(R u100 Z2685 100),Z6929,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3493⟩,⟨⟨(R u15 Z735 15),Z4837,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1886,Z6066,Z1886,Z1886⟩,⟨Z2855,(R (R Z7241 u94 94) u104 104),Z2855,Z2855⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4058,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1019 u68 68) u88 88),Z5200,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R u108 Z2224 108),(R (R Z6398 u24 24) u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3128 63),(R (R Z7545 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u102 Z289 102),Z4340,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u90 Z1262 90),Z5415,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2540 113),(R (R Z6753 u68 68) u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z539 79),Z4684,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5821 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2733 113),Z7049,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3553⟩,⟨⟨(R u79 Z757 79),(R Z4888 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1968 102),Z6136,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7296 u94 94),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4116,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1063,Z5246,Z1063,Z1063⟩,⟨Z2329,Z6536,Z2329,Z2329⟩,⟨Z3194,(R Z7590 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z344 79),Z4452,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u94 94),Z5462,(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R (R u90 Z1337 90) u92 92) u94 94)⟩,⟨(R u113 Z2573 113),(R (R (R (R Z6795 u24 24) u68 68) u88 88) u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3325⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4740,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5956 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2781,Z7129,Z2781,Z2781⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4936,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2002 u47 47),Z6204,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2965,(R (R (R Z7400 u24 24) u88 88) u94 94),Z2965,Z2965⟩,Z3842⟩⟩,⟨⟨⟨Z158,Z4242,Z158,Z158⟩,⟨Z1095,Z5310,Z1095,Z1095⟩,⟨(R u102 (R u78 Z2394 78) 102),(R Z6576 u104 104),(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,⟨(R Z3225 u94 94),(R Z7748 u104 104),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u1 Z424 1),Z4508,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1393,Z5606,Z1393,Z1393⟩,⟨(R u113 Z2636 113),(R Z6844 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3395⟩,⟨⟨(R u78 Z704 78),Z4786,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1788 u36 36),(R (R Z6004 u68 68) u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2808 63),(R Z7195 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3680⟩,⟨⟨Z913,Z4963,Z913,Z913⟩,⟨Z2095,Z6292,Z2095,Z2095⟩,⟨(R u90 Z3006 90),(R (R Z7495 u24 24) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4008,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z973,Z5033,Z973,Z973⟩,⟨(R Z2159 u44 44),(R (R Z6370 u24 24) u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u28 Z3086 28),(R (R Z7529 u24 24) u88 88),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u65 Z238 65),Z4306,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1167,Z5368,Z1167,Z1167⟩,⟨(R u113 Z2528 113),Z6696,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3258 127),(R Z7831 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4637,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1491,(R Z5733 u106 106),Z1491,Z1491⟩,⟨(R u100 Z2690 100),(R (R Z6949 u24 24) u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3500⟩,⟨⟨(R u79 Z744 79),(R Z4852 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1900 102),Z6088,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2871,Z7256,Z2871,Z2871⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4072,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,Z5210,Z1023,Z1023⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6428,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u63 Z3140 63),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4360,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u90 Z1268 90),(R Z5436 u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2544 49),(R Z6760 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z550 79),Z4704,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5831,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2744 113),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3561⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4901,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6164,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u49 Z2921 49),(R (R Z7310 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3800⟩⟩,⟨⟨⟨Z88,Z4192,Z88,Z88⟩,⟨Z1072,Z5260,Z1072,Z1072⟩,⟨Z2344,Z6546,Z2344,Z2344⟩,⟨Z3198,(R Z7696 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z366,Z4466,Z366,Z366⟩,⟨(R u28 Z1343 28),(R Z5491 u106 106),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u113 Z2577 113),(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3341⟩,⟨⟨(R u15 Z632 15),Z4749,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5968 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u102 Z2789 102),Z7146,(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3637⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4941,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2027 u104 104),Z6220,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2976,(R (R Z7407 u24 24) u88 88),Z2976,Z2976⟩,Z3854⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4250,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1109,Z5315,Z1109,Z1109⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),Z6596,(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩,⟨(R Z3229 u94 94),Z7758,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4526 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 Z1402 28),(R Z5636 u106 106),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2658,(R (R Z6865 u68 68) u104 104),Z2658,Z2658⟩,Z3413⟩,⟨⟨(R u78 Z712 78),(R Z4792 u106 106),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u100 Z1798 100),(R Z6024 u68 68),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z2820 63),(R (R Z7205 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3690⟩,⟨⟨Z948,Z4980,Z948,Z948⟩,⟨(R Z2131 u106 106),Z6310,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3019 63),(R (R Z7500 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4028,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,(R Z5041 u106 106),Z980,Z980⟩,⟨(R (R Z2210 u44 44) u47 47),(R (R Z6378 u24 24) u88 88),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u108 Z3105 108),(R (R Z7535 u24 24) u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4318,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R Z1177 u88 88),Z5394,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u113 Z2532 113),(R Z6714 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4646,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R Z1496 u94 94),Z5740,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2695,(R (R Z6953 u24 24) u88 88),Z2695,Z2695⟩,Z3517⟩,⟨⟨(R u79 Z748 79),Z4857,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1923,Z6102,Z1923,Z1923⟩,⟨(R Z2884 u24 24),(R Z7277 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4092,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,Z5220,Z1046,Z1046⟩,⟨Z2312,(R Z6496 u94 94),Z2312,Z2312⟩,⟨(R u127 Z3154 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4368,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1280,Z5443,Z1280,Z1280⟩,⟨(R u49 Z2548 49),(R Z6764 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z557 79),Z4728,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1630 u24 24),(R Z5844 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2755,(R (R (R Z7088 u24 24) u88 88) u104 104),Z2755,Z2755⟩,Z3595⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4922,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6176,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u113 Z2946 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4206,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1081,Z5267,Z1081,Z1081⟩,⟨(R u48 Z2349 48),Z6558,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3208,(R Z7722 u94 94),Z3208,Z3208⟩⟩,⟨⟨(R Z379 u24 24),Z4482,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1357,Z5507,Z1357,Z1357⟩,⟨(R u49 Z2610 49),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3355⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4772,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5980 u68 68),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u102 Z2793 102),Z7162,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3644⟩,⟨⟨Z887,Z4950,Z887,Z887⟩,⟨(R u48 Z2039 48),(R (R Z6238 u24 24) u88 88),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2987 u26 26),(R Z7412 u94 94),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4264,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5326,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),Z6622,(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩,⟨(R u63 Z3241 63),(R Z7781 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4534,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u28 Z1412 28),Z5655,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2671 u36 36),(R Z6878 u68 68),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3434⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4800,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1817,Z6042,Z1817,Z1817⟩,⟨(R u127 Z2837 127),(R (R Z7209 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3710⟩,⟨⟨Z952,Z4988,Z952,Z952⟩,⟨Z2141,Z6328,Z2141,Z2141⟩,⟨(R u63 Z3037 63),(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4042,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z990 28),Z5056,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u108 Z2217 108),(R (R Z6390 u24 24) u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3114 108),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u78 Z281 78),Z4325,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1235,(R Z5402 u106 106),Z1235,Z1235⟩,⟨(R u113 Z2536 113),(R Z6728 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u15 Z518 15),(R Z4664 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1504,Z5751,Z1504,Z1504⟩,⟨(R u49 Z2719 49),(R (R Z6958 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3528⟩,⟨⟨(R u79 Z752 79),Z4882,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1958 102),(R (R Z6116 u24 24) u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2906 u104 104),Z7288,(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4104,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1053,Z5239,Z1053,Z1053⟩,⟨(R Z2319 u47 47),(R Z6520 u94 94),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3165 127),(R (R Z7563 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4438,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1324 90),(R Z5457 u106 106),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2568 113),(R Z6777 u68 68),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3318⟩,⟨⟨(R u28 Z579 28),Z4735,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5852 u106 106),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R Z2776 u38 38),(R (R Z7093 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3616⟩,⟨⟨(R u79 Z792 79),Z4929,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1983,Z6194,Z1983,Z1983⟩,⟨(R u113 Z2955 113),Z7387,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4224,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1085,(R Z5295 u106 106),Z1085,Z1085⟩,⟨(R (R Z2373 u14 14) u38 38),Z6568,(R (R Z2373 u14 14) u38 38),(R (R Z2373 u14 14) u38 38)⟩,⟨Z3215,Z7740,Z3215,Z3215⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z4492,(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨(R Z1388 u92 92),Z5597,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2624 113),(R Z6817 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3375⟩,⟨⟨(R u79 Z658 79),Z4781,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5996 u68 68),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u102 Z2798 102),Z7178,(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3661⟩,⟨⟨(R u90 Z904 90),Z4958,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2083,Z6260,Z2083,Z2083⟩,⟨(R Z2991 u26 26),Z7484,(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4271,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5349,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u49 Z2512 49),(R Z6648 u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3250 127),(R Z7797 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z474,Z4546,Z474,Z474⟩,⟨Z1452,Z5686,Z1452,Z1452⟩,⟨Z2680,(R (R Z6887 u24 24) u88 88),Z2680,Z2680⟩,Z3467⟩,⟨⟨(R u15 Z727 15),Z4812,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6052,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u127 Z2847 127),(R (R Z7214 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3722⟩,⟨⟨Z963,(R Z4995 u106 106),Z963,Z963⟩,⟨Z2145,Z6348,Z2145,Z2145⟩,⟨(R u127 Z3051 127),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3984⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25967 ok25967)
