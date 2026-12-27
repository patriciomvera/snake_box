import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s35608 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 8560280133385698639910) (lf 57349)) (node (lf 1564815) (lf 900818891721572376) (lf 1564815) (lf 1564815)) (node (lf 15369543813) (lf 1135024762163740736) (lf 15369543813) (lf 15369543813)) (node (lf 1957999) (lf 12818514000) (lf 1957999) (lf 1957999))) (node (node (lf 84122371432581) (lf 819744752848519196) (lf 945857082321141816) (lf 84122371432581)) (node (lf 102816082649227) (lf 109961632284700) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929465358) (lf 1044940126038065160) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023655) (lf 9002758780282980319240) (lf 2023655) (lf 2023655))) (node (node (lf 10035389081661512728588) (lf 963869282075697204) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64324987412501) (lf 1008923970718318632) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278219) (lf 134153237331988) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056415) (lf 747674509326467084) (lf 2056415) (lf 2056415))) (node (node (lf 828750302635278472) (lf 702640709660016656) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138001260109979) (lf 963880283097710638) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 1099000916973879352) (lf 1925349) (lf 1925349)) (node (lf 3162411) (lf 846777889042399252) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 3342701) (lf 9002893906963499352106) (lf 1204363)) (node (lf 10805780625) (lf 1008889885857677336) (lf 10805780625) (lf 10805780625)) (node (lf 8486466157489772093634) (lf 1135030264822464608) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1974385) (lf 1044957723190165586) (lf 1974385) (lf 1974385))) (node (node (lf 10403029131) (lf 10939269160) (lf 103359999246396) (lf 10403029131)) (node (lf 368653) (lf 8265123215508996046876) (lf 368653) (lf 368653)) (node (lf 7584096337) (lf 860290892316508172) (lf 7584096337) (lf 7584096337)) (node (lf 1153056760913526968) (lf 6936804508817045258248) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14161207443) (lf 963872585778118714) (lf 14161207443) (lf 14161207443)) (node (lf 134153036562613) (lf 819754091852234796) (lf 134153036562613) (lf 134153036562613)) (node (lf 9224371956933029609626) (lf 1004418176765280294) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050849) (lf 6936804511016068513804) (lf 17249050849) (lf 17249050849))) (node (node (lf 8043618171440365453450) (lf 109960826978320) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 1080962874132135988) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241477) (lf 1004411581708681284) (lf 15638241477) (lf 15638241477)) (node (lf 3244349) (lf 1098981670956531732) (lf 3244349) (lf 3244349)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 8117414167024857743410) (lf 9463472261)) (node (lf 56628540153895) (lf 8855446045267516456984) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107553867) (lf 8855446081551400173658) (lf 6107553867) (lf 6107553867)) (node (lf 16443662515) (lf 630578715964833800) (lf 16443662515) (lf 16443662515))) (node (node (lf 80999653353768227677749252) (lf 100060054863916) (lf 990899676335702084) (lf 80999653353768227677749252)) (node (lf 16174669969) (lf 109962840096808) (lf 16174669969) (lf 16174669969)) (node (lf 133605361344659) (lf 990868890211549196) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846250171) (lf 8117414143935113560072) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691175955) (lf 138549404860480) (lf 3691175955) (lf 3691175955)) (node (lf 1515577) (lf 102258876825644) (lf 1515577) (lf 1515577)) (node (lf 16980353243) (lf 122606955724842) (lf 16980353243) (lf 16980353243)) (node (lf 3326217) (lf 882782498684698636) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230797) (lf 8855446040869469945872) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100906021021) (lf 8855419039062914973748) (lf 139100906021021) (lf 139100906021021)) (node (lf 9076870068535266164902) (lf 1044942872669577284) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211591) (lf 7231889380094826070054) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355835527) (lf 89620398571544) (lf 1098976173398556722) (lf 13355835527)) (node (lf 2751782921) (lf 927827290380140572) (lf 2751782921) (lf 2751782921)) (node (lf 614469) (lf 860290892048072712) (lf 614469) (lf 614469)) (node (lf 16980549875) (lf 828737101985120264) (lf 16980549875) (lf 16980549875))) (node (node (lf 5301723143) (lf 95668450885678) (lf 5301723143) (lf 5301723143)) (node (lf 102816485367955) (lf 1080966172666970152) (lf 102816485367955) (lf 102816485367955)) (node (lf 47834326425623) (lf 122608700391444) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445872513900345000124) (lf 1098953083654373384) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 48930482233365) (lf 1135020366734786638) (lf 48930482233365) (lf 48930482233365)) (node (lf 101717040857240) (lf 131954818023468) (lf 101717040857240) (lf 101717040857240)) (node (lf 1827023) (lf 990896933328093234) (lf 1827023) (lf 1827023)) (node (lf 3391773) (lf 846767993437601812) (lf 3391773) (lf 3391773))) (node (node (lf 221199) (lf 1134990677302902808) (lf 221199) (lf 221199)) (node (lf 11806492703664705601592) (lf 1008916280176803898) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 876619) (lf 1098987168514957382) (lf 876619) (lf 876619)) (node (lf 3178841) (lf 7231970444888118886438) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 155655) (lf 3228003) (lf 828755795293700138) (lf 155655)) (node (lf 2214830097) (lf 8855247886883911794712) (lf 2214830097) (lf 2214830097)) (node (lf 47834057990151) (lf 963883583377424462) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584210991) (lf 122610311200848) (lf 7584210991) (lf 7584210991))) (node (node (lf 684626317392527492) (lf 109964250284060) (lf 1098979471933440056) (lf 684626317392527492)) (node (lf 837765199679471754) (lf 1134992876326354972) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405532717199) (lf 1098983321566609416) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880247) (lf 7305676339897124077576) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956877) (lf 1135006070465912884) (lf 9731956877) (lf 9731956877)) (node (lf 64325255864341) (lf 1080983764853276712) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825607806998102042) (lf 1004396186532397094) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2023615) (lf 6789167508031340363788) (lf 2023615) (lf 2023615))) (node (node (lf 6107144219) (lf 927820693310341136) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 6863008549512073887796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 1004411581171810364) (lf 1925351) (lf 1925351)) (node (lf 3359023) (lf 101160438923284) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597587) (lf 3506545) (lf 93464394596394) (lf 1597587)) (node (lf 1400995) (lf 963880281621315608) (lf 1400995) (lf 1400995)) (node (lf 8486466157489704943750) (lf 8855401038958056620110) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194345) (lf 120952655151192) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624270987) (lf 113260637044776) (lf 8560235109484052758588) (lf 13624270987)) (node (lf 61026049810471) (lf 95660598984744) (lf 61026049810471) (lf 61026049810471)) (node (lf 12396716473473078771728) (lf 1004410478438940684) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140753864818872) (lf 828737103596027912) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 945853788618670227) (lf 1080966176089964602) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 93696104730989123407757334) (lf 927840484519739436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 1098983323579875366) (lf 68725987057755) (lf 68725987057755)) (node (lf 3162371) (lf 828739303156154380) (lf 3162371) (lf 3162371))) (node (node (lf 18143888187405) (lf 981894679593959440) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738221912093) (lf 981894682009878580) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047274567) (lf 107757508788287) (lf 7047274567) (lf 7047274567)) (node (lf 3408193) (lf 1098987168514752532) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 3408255) (lf 9002893911361545863218) (lf 1105927)) (node (lf 56628540137479) (lf 810733698323644444) (lf 56628540137479) (lf 56628540137479)) (node (lf 129207314800843) (lf 122608700391487) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315699) (lf 6789032397843495747592) (lf 16846315699) (lf 16846315699))) (node (node (lf 702640716170477700) (lf 13086752812) (lf 111056580640842) (lf 702640716170477700)) (node (lf 16107552912) (lf 927840484519739432) (lf 16107552912) (lf 16107552912)) (node (lf 16443400389) (lf 1098983321835044876) (lf 16443400389) (lf 16443400389)) (node (lf 8389566557) (lf 882780299124572168) (lf 8389566557) (lf 8389566557))) (node (node (lf 12282175639) (lf 117661167542358) (lf 12282175639) (lf 12282175639)) (node (lf 35737953558569) (lf 1080966172666970156) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101304989) (lf 860290894866645042) (lf 15101304989) (lf 15101304989)) (node (lf 3408145) (lf 8560181039900245147660) (lf 3408145) (lf 3408145))) (node (node (lf 121508719763613) (lf 8043483061248158040088) (lf 121508719763613) (lf 121508719763613)) (node (lf 1135011022429913244) (lf 109963377115190) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1621357445551800360) (lf 1099000917779185732) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3244363) (lf 8117333095634495160358) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7305658333200028598407) (lf 810731500307120152) (lf 9003056040948131495986) (lf 7305658333200028598407)) (node (lf 3825541129) (lf 1080949679992438812) (lf 3825541129) (lf 3825541129)) (node (lf 663621) (lf 1004410478170505224) (lf 663621) (lf 663621)) (node (lf 2072821) (lf 909801896485748744) (lf 2072821) (lf 2072821))) (node (node (lf 11745239183) (lf 927837191689322542) (lf 11745239183) (lf 11745239183)) (node (lf 133603213598867) (lf 117653516058664) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804116066455) (lf 6375997460) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056891) (lf 9003001974662858768392) (lf 1056891) (lf 1056891))) (node (node (lf 48932092846089) (lf 1080981569252753494) (lf 48932092846089) (lf 48932092846089)) (node (lf 32439015923739) (lf 1080977167783411756) (lf 32439015923739) (lf 32439015923739)) (node (lf 106390194929471084095471648) (lf 1004406083345154104) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3473695) (lf 1098969576328445972) (lf 3473695) (lf 3473695))) (node (node (lf 1319067) (lf 837753097467297816) (lf 1319067) (lf 1319067)) (node (lf 565315) (lf 9298167921729048674362) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 1004418179181199434) (lf 16040943787) (lf 16040943787)) (node (lf 3342681) (lf 8560136018197622521894) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 7305757423382114566186) (lf 1138821)) (node (lf 4362346521) (lf 837753097870065688) (lf 4362346521) (lf 4362346521)) (node (lf 12027736546106338197510) (lf 1135020369217814606) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194319) (lf 134148203995216) (lf 16175194319) (lf 16175194319))) (node (node (lf 900803498022609030) (lf 1008895937198424092) (lf 1098979471933505592) (lf 900803498022609030)) (node (lf 8633913991695749628042) (lf 1008916278163537948) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998018190) (lf 76972189450252) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577896681) (lf 8117333079141820743688) (lf 16577896681) (lf 16577896681))) (node (node (lf 10805715085) (lf 963870386754863158) (lf 10805715085) (lf 10805715085)) (node (lf 7852171285) (lf 1135039055815114792) (lf 7852171285) (lf 7852171285)) (node (lf 138003542139083) (lf 1004403883113906214) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105473) (lf 7453250294686092181516) (lf 2105473) (lf 2105473))) (node (node (lf 10537361547) (lf 79169132527632) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026797) (lf 9297978767246163886132) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990891) (lf 105015977639996) (lf 1990891) (lf 1990891)) (node (lf 3277107) (lf 1044936275599491092) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1409359877) (lf 3277173) (lf 1044928579018358826) (lf 1409359877)) (node (lf 160532187676712) (lf 1135017067461705752) (lf 160532187676712) (lf 160532187676712)) (node (lf 128106595131529) (lf 8855446074954330406990) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852679251) (lf 127558314950744) (lf 7852679251) (lf 7852679251))) (node (node (lf 7453250302387237781643) (lf 123156241842216) (lf 9003002003250161090620) (lf 7453250302387237781643)) (node (lf 11745452175) (lf 4295327784) (lf 11745452175) (lf 11745452175)) (node (lf 12470512451469747699730) (lf 122604942393356) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255135803) (lf 8560117987306438590472) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182728842672787832836) (lf 113260637044800) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101717107859607) (lf 1080962874132037676) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605853) (lf 882810541734133802) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293443) (lf 7231970430594467725324) (lf 3293443) (lf 3293443))) (node (node (lf 51131384569869) (lf 7896134284241535614992) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810925) (lf 7896134304032744914996) (lf 68723570810925) (lf 68723570810925)) (node (lf 16577798375) (lf 945863680263340100) (lf 16577798375) (lf 16577798375)) (node (lf 3522881) (lf 127550328799252) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764803079) (lf 107212047908880) (lf 909824986633027634) (lf 4764803079)) (node (lf 100617059360903) (lf 1008892084880736284) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053962173398212802) (lf 630578720997998600) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 204517485224050) (lf 7453115184498247565320) (lf 204517485224050) (lf 204517485224050))) (node (node (lf 85771571798148) (lf 117658683621420) (lf 127550328864848) (lf 85771571798148)) (node (lf 32439284441139) (lf 1080962874132037672) (lf 32439284441139) (lf 32439284441139)) (node (lf 16376365266) (lf 122606955347988) (lf 16376365266) (lf 16376365266)) (node (lf 114852675792889672658288700) (lf 891787498916200456) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282159239) (lf 131954818703472) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542169) (lf 117653516058668) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826911) (lf 1004410480989077554) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 945832893065330700) (lf 3178773) (lf 3178773))) (node (node (lf 990895282853224602) (lf 810731499300388888) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 532543) (lf 8265123229802647207990) (lf 532543) (lf 532543)) (node (lf 132506789404873) (lf 945864779774967878) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490127) (lf 801731998506172454) (lf 3490127) (lf 3490127)))) (node (node (node (lf 79790579942186610048679940) (lf 109964250251288) (lf 8560136028093227171896) (lf 79790579942186610048679940)) (node (lf 10920940896786378440712) (lf 8855247889082935050268) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 663565) (lf 74773166686216) (lf 663565) (lf 663565)) (node (lf 2007221) (lf 1098953083653881864) (lf 2007221) (lf 2007221))) (node (node (lf 11745222791) (lf 1135002774548742190) (lf 11745222791) (lf 11745222791)) (node (lf 8929061900174174208146) (lf 113263120072744) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1108007568553853078) (lf 12818513940) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 115457138689183988937637950) (lf 846753699786293260) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84628054252200188107210760) (lf 1008926176385433690) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103916399648939) (lf 1135024762163740716) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564941984) (lf 1004411580903374904) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195173) (lf 990885382684229652) (lf 3195173) (lf 3195173))) (node (node (lf 1826977) (lf 963853888912719896) (lf 1826977) (lf 1826977)) (node (lf 1614019) (lf 123158724870208) (lf 1614019) (lf 1614019)) (node (lf 1126030764498567338) (lf 990902975072010314) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3490139) (lf 9002893904764476096550) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 8560136020396645777450) (lf 1138823)) (node (lf 6510092321) (lf 109961363849240) (lf 6510092321) (lf 6510092321)) (node (lf 113812943986823) (lf 1008926176720978010) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911055) (lf 122609640079442) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033271307) (lf 95668450738216) (lf 882808886426894396) (lf 5033271307)) (node (lf 4094009387) (lf 8265069172313467502620) (lf 4094009387) (lf 4094009387)) (node (lf 5436465169) (lf 860280996711710732) (lf 5436465169) (lf 5436465169)) (node (lf 17248985273) (lf 6936777487219280986120) (lf 17248985273) (lf 17248985273))) (node (node (lf 3422724115) (lf 1135007172595253302) (lf 3422724115) (lf 3422724115)) (node (lf 134702859493557) (lf 95661806960684) (lf 134702859493557) (lf 134702859493557)) (node (lf 138003407790235) (lf 1004411579695415334) (lf 138003407790235) (lf 138003407790235)) (node (lf 8657969217) (lf 8560054939110678544396) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111123) (lf 1080943082922672144) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504349) (lf 927840484519837748) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990819) (lf 1044938474623066172) (lf 1990819) (lf 1990819)) (node (lf 3277113) (lf 103359462211604) (lf 3277113) (lf 3277113)))) (node (node (node (lf 106501) (lf 3449251) (lf 828760193877082162) (lf 106501)) (node (lf 1368103) (lf 8043744270026546003992) (lf 1368103) (lf 1368103)) (node (lf 1044945627757707400) (lf 9298140915524447191126) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7718199347) (lf 1044956066809110620) (lf 7718199347) (lf 7718199347))) (node (node (lf 24740957921293) (lf 95662008287276) (lf 909834882774548548) (lf 24740957921293)) (node (lf 16040452239) (lf 119852807585832) (lf 16040452239) (lf 16040452239)) (node (lf 14430134419) (lf 105012756414476) (lf 14430134419) (lf 14430134419)) (node (lf 16980598971) (lf 7453331357280361742344) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182836931263069331460) (lf 123156241842240) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9076653869361651925158) (lf 109963377033260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369885) (lf 909820589593149482) (lf 8389369885) (lf 8389369885)) (node (lf 3178761) (lf 8117414146134136815628) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280076) (lf 8043744265628499492880) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 95509714830349899919687724) (lf 8265105214304626065460) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16040911015) (lf 122608700555332) (lf 16040911015) (lf 16040911015)) (node (lf 3260741) (lf 1099005860212703252) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10134560903) (lf 1008895936393117712) (lf 945853783786258482) (lf 10134560903)) (node (lf 1035923583015338118) (lf 819740897712635932) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478159274122) (lf 860280996443275272) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 204517485223988) (lf 9002641686692668473352) (lf 204517485223988) (lf 204517485223988))) (node (node (lf 3154255887) (lf 131952334995500) (lf 3154255887) (lf 3154255887)) (node (lf 11289920815357093109778) (lf 1080963973643681832) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1761367) (lf 105015977410580) (lf 1761367) (lf 1761367)) (node (lf 141304224522429) (lf 945830694042075144) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1253401) (lf 981897979403911246) (lf 1253401) (lf 1253401)) (node (lf 101717107974297) (lf 113263120072748) (lf 101717107974297) (lf 101717107974297)) (node (lf 778319) (lf 122607492530226) (lf 778319) (lf 778319)) (node (lf 3326229) (lf 1098955282677628940) (lf 3326229) (lf 3326229))) (node (node (lf 270359) (lf 963853888912687128) (lf 270359) (lf 270359)) (node (lf 1564859) (lf 1008908577555349562) (lf 1564859) (lf 1564859)) (node (lf 15638241481) (lf 990900776048754758) (lf 15638241481) (lf 15638241481)) (node (lf 3227987) (lf 828753596270444582) (lf 3227987) (lf 3227987)))) (node (node (node (lf 9740061028098951421956) (lf 1080971123154092056) (lf 8117450199120411656248) (lf 9740061028098951421956)) (node (lf 10994736881380318609451) (lf 7600896313666168111132) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 761869) (lf 74773166751752) (lf 761869) (lf 761869)) (node (lf 16443547829) (lf 747672310303211528) (lf 16443547829) (lf 16443547829))) (node (node (lf 1187857) (lf 109963243708468) (lf 1187857) (lf 1187857)) (node (lf 4094074931) (lf 138551887888424) (lf 4094074931) (lf 4094074931)) (node (lf 1549291054346977304) (lf 120952655151124) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 2105567) (lf 6272640659568023879692) (lf 2105567) (lf 2105567))) (node (node (lf 828750302635278472) (lf 1135039058432458864) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138001394393259) (lf 1135030259721961516) (lf 138001394393259) (lf 138001394393259)) (node (lf 843843) (lf 1004418177973239864) (lf 843843) (lf 843843)) (node (lf 3326245) (lf 846774590507466772) (lf 3326245) (lf 3326245))) (node (node (lf 1826971) (lf 1134990677302935576) (lf 1826971) (lf 1826971)) (node (lf 1613893) (lf 1008919572671742016) (lf 1613893) (lf 1613893)) (node (lf 8389533741) (lf 1098989367538212938) (lf 8389533741) (lf 8389533741)) (node (lf 3408225) (lf 91265371340838) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 9002812842170206535722) (lf 90117)) (node (lf 1826959) (lf 7600869289869380583448) (lf 1826959) (lf 1826959)) (node (lf 1026930679425286276) (lf 1080987063388209216) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584211051) (lf 6376063056) (lf 7584211051) (lf 7584211051))) (node (node (lf 110510650499205) (lf 837759151358033948) (lf 101160975990840) (lf 110510650499205)) (node (lf 129205167055019) (lf 927827290380304412) (lf 129205167055019) (lf 129205167055019)) (node (lf 100949364644900102929432590) (lf 1044909887320743944) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023639) (lf 6789167505832317108232) (lf 2023639) (lf 2023639))) (node (node (lf 10035389081661512728584) (lf 963877534721294388) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 4094107701) (lf 1080981565829988392) (lf 4094107701) (lf 4094107701)) (node (lf 104575551798932480008470554) (lf 134148203995156) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056383) (lf 747674509863337996) (lf 2056383) (lf 2056383))) (node (node (lf 101165808427144) (lf 900805697044971536) (lf 101165808427144) (lf 101165808427144)) (node (lf 7010609527555859234970) (lf 1008916279371497518) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990885) (lf 882810542942093372) (lf 1990885) (lf 1990885)) (node (lf 3244331) (lf 882806686598234132) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3285391) (lf 891806190077001770) (lf 1335435)) (node (lf 15100813465) (lf 1080947480969347096) (lf 15100813465) (lf 15100813465)) (node (lf 7896134315035445444742) (lf 1135039060915486832) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584161873) (lf 1098993765584724050) (lf 7584161873) (lf 7584161873))) (node (node (lf 11476770955) (lf 13086752808) (lf 990895278289190972) (lf 11476770955)) (node (lf 4094009357) (lf 9298140883638609985564) (lf 4094009357) (lf 4094009357)) (node (lf 6510223377) (lf 1004406080392364044) (lf 6510223377) (lf 6510223377)) (node (lf 140753999134904) (lf 7231952413996934955016) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 12013756563) (lf 963877535123947578) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 837768490630152236) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 122606687289382) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105585) (lf 7231952416195958210572) (lf 2105585) (lf 2105585))) (node (node (lf 1286173) (lf 1008885487811166224) (lf 1286173) (lf 1286173)) (node (lf 35738221977645) (lf 1135006070465888308) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443547845) (lf 909834889686761540) (lf 16443547845) (lf 16443547845)) (node (lf 3277117) (lf 107757508788244) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13221568645) (lf 3506557) (lf 8560136024794692288562) (lf 13221568645)) (node (lf 56627600613383) (lf 9298167903037351002136) (lf 56627600613383) (lf 56627600613383)) (node (lf 7181393995) (lf 9298167939321234718810) (lf 7181393995) (lf 7181393995)) (node (lf 16577880275) (lf 6124949611188743929864) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321394720907) (lf 102265520603180) (lf 1044942872669454404) (lf 86321394720907)) (node (lf 1425552) (lf 819754091852234792) (lf 1425552) (lf 1425552)) (node (lf 8929206034056095482002) (lf 1004423672578670604) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846119099) (lf 8560136001704948105224) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838921751) (lf 138551552344128) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558581) (lf 109963645501484) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832853149) (lf 1098983323848310826) (lf 14832853149) (lf 14832853149)) (node (lf 3293453) (lf 8117450174931155845132) (lf 3293453) (lf 3293453))) (node (node (lf 121508719730843) (lf 702645107706527768) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905971869) (lf 8855446060660679245876) (lf 139100905971869) (lf 139100905971869)) (node (lf 1908841) (lf 1044957722250641476) (lf 1908841) (lf 1908841)) (node (lf 3260743) (lf 7305676356389798494246) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208417415) (lf 107212584615960) (lf 8560235103986494619698) (lf 11208417415)) (node (lf 7046766631) (lf 963856087935975452) (lf 7046766631) (lf 7046766631)) (node (lf 761931) (lf 1004406080123928584) (lf 761931) (lf 761931)) (node (lf 139104664576181) (lf 846751500763037704) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5301985295) (lf 107214061174830) (lf 5301985295) (lf 5301985295)) (node (lf 133603213615283) (lf 1135009369000722472) (lf 133603213615283) (lf 133603213615283)) (node (lf 103367511432038939215052822) (lf 122608834625556) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153060609606779068) (lf 1044909887320686600) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 31337759285257) (lf 981902379597906006) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 138551887888428) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 1004423675128807474) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 882796790993436692) (lf 3490077) (lf 3490077))) (node (node (lf 778267) (lf 783709901133545496) (lf 778267) (lf 778267)) (node (lf 96718788228421268288241696) (lf 1080973874214862906) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 876587) (lf 1099000917913403462) (lf 876587) (lf 876587)) (node (lf 3211609) (lf 846767994779959334) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 155659) (lf 3260771) (lf 828755795830571050) (lf 155659)) (node (lf 4362346525) (lf 9297969744653746339864) (lf 4362346525) (lf 4362346525)) (node (lf 56630687883271) (lf 981897981886939214) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449731119) (lf 127550328922192) (lf 7449731119) (lf 7449731119))) (node (node (lf 7379382255801213173892) (lf 927831143905607708) (lf 945857082723811384) (lf 7379382255801213173892)) (node (lf 1053944579064422562) (lf 927851484870721564) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998051014) (lf 1098953083654496264) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577781975) (lf 7453250292487068925960) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956873) (lf 837769597188259894) (lf 9731956873) (lf 9731956873)) (node (lf 4094074901) (lf 1135026961187029032) (lf 4094074901) (lf 4094074901)) (node (lf 121510733439179) (lf 860285396503117862) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958111) (lf 6936741460621285212172) (lf 1958111) (lf 1958111))) (node (node (lf 3959644179) (lf 1008885487810969616) (lf 3959644179) (lf 3959644179)) (node (lf 9224227823600260169882) (lf 819754092523339828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 909830485197799484) (lf 1990887) (lf 1990887)) (node (lf 3408175) (lf 945857082320945172) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7158066364012550996100) (lf 3539313) (lf 990885382684540970) (lf 7158066364012550996100)) (node (lf 1466531) (lf 981894680130830360) (lf 1466531) (lf 1466531)) (node (lf 128106595147973) (lf 8265123242996786741326) (lf 128106595147973) (lf 128106595147973)) (node (lf 17248952553) (lf 122610311200856) (lf 17248952553) (lf 17248952553))) (node (node (lf 11476885643) (lf 117658683621416) (lf 1044938474623008828) (lf 11476885643)) (node (lf 11142328850567594852366) (lf 98959536521256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 1004411577950584844) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 7748461248061741924360) (lf 2056315) (lf 2056315))) (node (node (lf 29139004465171) (lf 1135009371618508858) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107957927) (lf 963869282075574316) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555816989) (lf 1099000915765919782) (lf 53332555816989) (lf 53332555816989)) (node (lf 3187075) (lf 8117396131735627300876) (lf 3187075) (lf 3187075))) (node (node (lf 33537050976269) (lf 1008916277358231568) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311917) (lf 1008916279774150708) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047274535) (lf 107758515519556) (lf 7047274535) (lf 7047274535)) (node (lf 3440961) (lf 1098989367538040852) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1006706695) (lf 89619861667856) (lf 891810588123512882) (lf 1006706695)) (node (lf 10847144912193109426215) (lf 85766202261532) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 120410416439435) (lf 107764958093380) (lf 120410416439435) (lf 120410416439435)) (node (lf 16309182643) (lf 6936606350433440595976) (lf 16309182643) (lf 16309182643))) (node (node (lf 79174300680324) (lf 13423108140) (lf 990902974870585418) (lf 79174300680324)) (node (lf 16107552912) (lf 963869282075574312) (lf 16107552912) (lf 16107552912)) (node (lf 16443482309) (lf 1098955282677751820) (lf 16443482309) (lf 16443482309)) (node (lf 8389566525) (lf 882780299661443080) (lf 8389566525) (lf 8389566525))) (node (node (lf 14429659287) (lf 123158725419104) (lf 14429659287) (lf 14429659287)) (node (lf 35737953558553) (lf 1135009369000722476) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218653) (lf 1004406082942500914) (lf 139103322218653) (lf 139103322218653)) (node (lf 3457297) (lf 909804095912099852) (lf 3457297) (lf 3457297))) (node (node (lf 121508719730829) (lf 8264843990133075312664) (lf 121508719730829) (lf 121508719730829)) (node (lf 138551150198940) (lf 963880283634581558) (lf 138551150198940) (lf 138551150198940)) (node (lf 197919140266024) (lf 1004413780866187334) (lf 197919140266024) (lf 197919140266024)) (node (lf 3359055) (lf 8560054953404329705510) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1122313) (lf 819744752580083736) (lf 7453331383668640809016) (lf 1122313)) (node (lf 7046897705) (lf 1134992876326191132) (lf 7046897705) (lf 7046897705)) (node (lf 5436383245) (lf 1004411577682149384) (lf 5436383245) (lf 5436383245)) (node (lf 16980549813) (lf 74772159561736) (lf 16980549813) (lf 16980549813))) (node (node (lf 13892722831) (lf 963865988708352046) (lf 13892722831) (lf 13892722831)) (node (lf 6863008549520194945170) (lf 123151745286184) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108007568553951430) (lf 14965932052) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1056879) (lf 9003056017858387312648) (lf 1056879) (lf 1056879))) (node (node (lf 84626873552489231146975240) (lf 1080981571400237142) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 67623924949035) (lf 981902372551442476) (lf 67623924949035) (lf 67623924949035)) (node (lf 106390194929471083827036192) (lf 882810542673657912) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3490079) (lf 828755793682972692) (lf 3490079) (lf 3490079))) (node (node (lf 1319063) (lf 83567179038744) (lf 1319063) (lf 1319063)) (node (lf 581699) (lf 113263120072768) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 111063492919370) (lf 16846250187) (lf 16846250187)) (node (lf 3359067) (lf 7453367402570055188518) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 846770193803214890) (lf 1204357)) (node (lf 6509830169) (lf 900822190256504856) (lf 6509830169) (lf 6509830169)) (node (lf 12027736550504384708614) (lf 981902379933450326) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194287) (lf 134155384815696) (lf 16175194287) (lf 16175194287))) (node (node (lf 900803498022609028) (lf 1134996726765027356) (lf 8560280143281303289912) (lf 900803498022609028)) (node (lf 4094009387) (lf 1080973872201596956) (lf 4094009387) (lf 4094009387)) (node (lf 8781650092016033906830) (lf 122604941901836) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896633) (lf 8560054936911655288840) (lf 16577896633) (lf 16577896633))) (node (node (lf 10805715081) (lf 963877534855512118) (lf 10805715081) (lf 10805715081)) (node (lf 103916265447603) (lf 810743593928343596) (lf 103916265447603) (lf 103916265447603)) (node (lf 121510733373595) (lf 1004406082137194534) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067553) (lf 765688907835981836) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550643867) (lf 109960826814480) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026781) (lf 837768491032854580) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 103360469073980) (lf 1925315) (lf 1925315)) (node (lf 3309875) (lf 1098979471933243412) (lf 3309875) (lf 3309875)))) (node (node (node (lf 73733) (lf 3309941) (lf 8560280135584721895466) (lf 73733)) (node (lf 160531650772996) (lf 7896134288639582126104) (lf 160531650772996) (lf 160531650772996)) (node (lf 127556839325892) (lf 9298239990318203011150) (lf 127556839325892) (lf 127556839325892)) (node (lf 7852679219) (lf 134153237332056) (lf 7852679219) (lf 7852679219))) (node (node (lf 1155085) (lf 131952334995496) (lf 9003056046445689634876) (lf 1155085)) (node (lf 16040452267) (lf 13422133288) (lf 16040452267) (lf 16040452267)) (node (lf 12470512453668770955282) (lf 945860934504169484) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980599027) (lf 9002839845076273135624) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182836931263069331474) (lf 113262784528448) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 135802102669479) (lf 1135006070465789996) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389402717) (lf 1004410480452206634) (lf 8389402717) (lf 8389402717)) (node (lf 3318163) (lf 7453331359479384997900) (lf 3318163) (lf 3318163))) (node (node (lf 85835946946058649289785356) (lf 8043708236831480463376) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570810909) (lf 8043708256622689763380) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638257863) (lf 1004418178778546244) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 134148203872276) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 109964250185744) (lf 7748542335944778924082) (lf 4764852231)) (node (lf 127005875364007) (lf 1134992876326158364) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982089117834) (lf 105012487421960) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1675407238955417652) (lf 630578719991365640) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 1171471) (lf 119857706909740) (lf 134148203937872) (lf 1171471)) (node (lf 32439284424723) (lf 1135006070465789992) (lf 32439284424723) (lf 32439284424723)) (node (lf 16376283332) (lf 105015306240020) (lf 16376283332) (lf 16376283332)) (node (lf 139105067245757) (lf 909801896888844296) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14429642887) (lf 138551888207996) (lf 14429642887) (lf 14429642887)) (node (lf 31339638497305) (lf 123151745286188) (lf 31339638497305) (lf 31339638497305)) (node (lf 794719) (lf 1004411580500721714) (lf 794719) (lf 794719)) (node (lf 3195157) (lf 76971720179724) (lf 3195157) (lf 3195157))) (node (node (lf 990895282651873420) (lf 819738698689347608) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516155) (lf 8855446061760190873654) (lf 516155) (lf 516155)) (node (lf 15638257865) (lf 1004418178912763974) (lf 15638257865) (lf 15638257865)) (node (lf 3211601) (lf 9002812839971183280166) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9739988966106397196292) (lf 963859940656201752) (lf 9002857885863061717048) (lf 9739988966106397196292)) (node (lf 1400875) (lf 9297969746852769595420) (lf 1400875) (lf 1400875)) (node (lf 761925) (lf 945860934235734024) (lf 761925) (lf 761925)) (node (lf 16980549861) (lf 6272640657369000624136) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892706439) (lf 819754099167117364) (lf 13892706439) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 117661166649384) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 6376062996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105595) (lf 76971182817292) (lf 2105595) (lf 2105595))) (node (node (lf 84628054252200188107194376) (lf 1080987066810892384) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 103916399648923) (lf 1008926169741606956) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153045214564941984) (lf 105015709139000) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227941) (lf 1044928579017981972) (lf 3227941) (lf 3227941))) (node (node (lf 1269911) (lf 981868287690637336) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 131954818023488) (lf 1630403) (lf 1630403)) (node (lf 8389533803) (lf 1004423676739420234) (lf 8389533803) (lf 8389533803)) (node (lf 3539291) (lf 891803991053746214) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 882798990822244394) (lf 1204359)) (node (lf 10805813401) (lf 927825091357048856) (lf 10805813401) (lf 10805813401)) (node (lf 127008023060679) (lf 1080983770759037018) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911023) (lf 990907373118521426) (lf 16040911023) (lf 16040911023))) (node (node (lf 2885902347) (lf 98966985670696) (lf 8560172059089269456956) (lf 2885902347)) (node (lf 3020251149) (lf 8855364982673246896156) (lf 3020251149) (lf 3020251149)) (node (lf 62128917192783) (lf 860285394758287372) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443580601) (lf 7231925392399170682888) (lf 16443580601) (lf 16443580601))) (node (node (lf 5570207763) (lf 102265520652346) (lf 5570207763) (lf 5570207763)) (node (lf 1098981675520925874) (lf 109962840096812) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9224371956933029675210) (lf 1004413778718703654) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657838145) (lf 9002776796880513089548) (lf 8657838145) (lf 8657838145))) (node (node (lf 12550627467) (lf 900818891184701456) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 963869282075672628) (lf 68723570860085) (lf 68723570860085)) (node (lf 1597603) (lf 1098983325056270396) (lf 1597603) (lf 1597603)) (node (lf 3359035) (lf 945859281344233492) (lf 3359035) (lf 3359035)))) (node (node (node (lf 172037) (lf 3187075) (lf 8117396152626348228658) (lf 172037)) (node (lf 30239724216359) (lf 8265105198911463276568) (lf 30239724216359) (lf 30239724216359)) (node (lf 127556839325832) (lf 8855446079352376918102) (lf 127556839325832) (lf 127556839325832)) (node (lf 16577896691) (lf 1044957723861254236) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946296333) (lf 98966985670700) (lf 8117477227315245695044) (lf 1946296333)) (node (lf 131403384971407) (lf 123151745122344) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309248211) (lf 76972190007308) (lf 16309248211) (lf 16309248211)) (node (lf 16846315739) (lf 846751502105542664) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237015) (lf 123158389325888) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 963870381587218476) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 105014769614890) (lf 15101305051) (lf 15101305051)) (node (lf 3211529) (lf 8560136003903971360780) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663780156267462668) (lf 8265105194513416765456) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 95509714816837451367415836) (lf 8855401024664405458996) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16577781959) (lf 990899682979577924) (lf 16577781959) (lf 16577781959)) (node (lf 3293509) (lf 6567806593440074252326) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208302727) (lf 1080953530431176720) (lf 97862441107506) (lf 11208302727)) (node (lf 1035927981061849222) (lf 837755296490553372) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436432453) (lf 1004400582565707784) (lf 5436432453) (lf 5436432453)) (node (lf 16980549875) (lf 747672307484491784) (lf 16980549875) (lf 16980549875))) (node (node (lf 5301739535) (lf 138549404860460) (lf 5301739535) (lf 5301739535)) (node (lf 102816619602099) (lf 102258876825640) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106587207) (lf 122608163454996) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664395965) (lf 74772696924168) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 13745439023113) (lf 1008919577168183374) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639157) (lf 117661166649388) (lf 12416639157) (lf 12416639157)) (node (lf 1843423) (lf 1004418177570586674) (lf 1843423) (lf 1843423)) (node (lf 3375385) (lf 1044912086343942156) (lf 3375385) (lf 3375385))) (node (node (lf 270351) (lf 981868287690604568) (lf 270351) (lf 270351)) (node (lf 1564855) (lf 1080966172667019322) (lf 1564855) (lf 1564855)) (node (lf 16175145161) (lf 1004423676470984774) (lf 16175145161) (lf 16175145161)) (node (lf 3277139) (lf 828753596807315494) (lf 3277139) (lf 3277139)))) (node (node (node (lf 84122371432583) (lf 89620666974236) (lf 891813886658396216) (lf 84122371432583)) (node (lf 10994736874783114616842) (lf 8264979100320919928860) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1695823) (lf 122604674023432) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 747672310840082440) (lf 2023543) (lf 2023543))) (node (node (lf 44531361882121) (lf 109964250480692) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325524299827) (lf 1008919572671741992) (lf 64325524299827) (lf 64325524299827)) (node (lf 189121973370904) (lf 122610311200788) (lf 189121973370904) (lf 189121973370904)) (node (lf 2105535) (lf 6567788564747913576460) (lf 2105535) (lf 2105535))) (node (node (lf 87971199107208) (lf 684626311150501904) (lf 87971199107208) (lf 87971199107208)) (node (lf 138001394393243) (lf 1135039055815114796) (lf 138001394393243) (lf 138001394393243)) (node (lf 942187) (lf 105015709204536) (lf 942187) (lf 942187)) (node (lf 3162407) (lf 97861903990804) (lf 3162407) (lf 3162407))) (node (node (lf 1237135) (lf 900815593186639896) (lf 1237135) (lf 1237135)) (node (lf 178125514752004) (lf 1080977167783411776) (lf 178125514752004) (lf 178125514752004)) (node (lf 925741) (lf 1099000918181838922) (lf 925741) (lf 925741)) (node (lf 3440993) (lf 1044926379995037734) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 6936804527508742930474) (lf 155653)) (node (lf 8191210140627507527822) (lf 7896017195049270280216) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 1135030259721961536) (lf 1630279) (lf 1630279)) (node (lf 7584211047) (lf 14965997648) (lf 7584211047) (lf 7584211047))) (node (node (lf 110511187370117) (lf 89620667170844) (lf 990893079265935416) (lf 110511187370117)) (node (lf 129204361715851) (lf 1008892084880932892) (lf 129204361715851) (lf 129204361715851)) (node (lf 131405532717255) (lf 1044957718224109576) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023607) (lf 6936741458422261956616) (lf 2023607) (lf 2023607))) (node (node (lf 10035389081661512712200) (lf 1008905283517022260) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 3825639445) (lf 1135024762163740712) (lf 3825639445) (lf 3825639445)) (node (lf 104576584825608357357961242) (lf 134155384815636) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023663) (lf 8560036924712169029644) (lf 2023663) (lf 2023663))) (node (node (lf 1269787) (lf 79167790317584) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 1080973873409556526) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876163) (lf 882808887433527356) (lf 1876163) (lf 1876163)) (node (lf 3309867) (lf 891813885987192852) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3457393) (lf 8560181056392919564330) (lf 1597579)) (node (lf 15100813457) (lf 1134990677303099416) (lf 15100813457) (lf 15100813457)) (node (lf 8486430125394151096454) (lf 8043744299713359953998) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8657969233) (lf 1099000918718709842) (lf 8657969233) (lf 8657969233))) (node (node (lf 13624254603) (lf 13423108136) (lf 1044938474622943292) (lf 13624254603)) (node (lf 1433647) (lf 8855446047466539712540) (lf 1433647) (lf 1433647)) (node (lf 7583965201) (lf 882810539720867852) (lf 7583965201) (lf 7583965201)) (node (lf 135256306679992) (lf 7305739390291907379208) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 14161240211) (lf 981886984287633466) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 98960341893164) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 1004423674323501094) (lf 1810525) (lf 1810525)) (node (lf 2105569) (lf 7305739392490930634764) (lf 2105569) (lf 2105569))) (node (node (lf 15944730714125) (lf 927851484065415184) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738221977629) (lf 927851486481334324) (lf 35738221977629) (lf 35738221977629)) (node (lf 134155989721284) (lf 909834883244310596) (lf 134155989721284) (lf 134155989721284)) (node (lf 3350935) (lf 107758045659156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 9002857882564526833714) (lf 13221601413)) (node (lf 30239724199943) (lf 9298239960631389061144) (lf 30239724199943) (lf 30239724199943)) (node (lf 50033081278475) (lf 9298240000213807661152) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577880243) (lf 6272523563778688778248) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321394720901) (lf 102259078152236) (lf 1098986069003206724) (lf 86321394720901)) (node (lf 1966254) (lf 98960341893160) (lf 1966254) (lf 1966254)) (node (lf 14832787653) (lf 1044912086343999500) (lf 14832787653) (lf 14832787653)) (node (lf 9298289549712696230074) (lf 9002857859474782650376) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268893331) (lf 113263120769102) (lf 10268893331) (lf 10268893331)) (node (lf 31339772813353) (lf 927843783054671916) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103053766813) (lf 1099000916034355242) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326221) (lf 8560172032700990390284) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638221) (lf 6641530511643681980440) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916332548252) (lf 9298167918430513791028) (lf 103916332548252) (lf 103916332548252)) (node (lf 62129454243881) (lf 1098986074036666436) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293511) (lf 765703201487142950) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355901063) (lf 783715955561054232) (lf 9002956961756329164850) (lf 13355901063)) (node (lf 31338833174537) (lf 981870486713892892) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241738765) (lf 882810539452432392) (lf 6241738765) (lf 6241738765)) (node (lf 16443662517) (lf 882780298318872584) (lf 16443662517) (lf 16443662517))) (node (node (lf 9731956875) (lf 109962841055278) (lf 9731956875) (lf 9731956875)) (node (lf 102816619585683) (lf 13422297128) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164807) (lf 122609103093780) (lf 135804116164807) (lf 135804116164807)) (node (lf 1139548161054572732) (lf 1098953083654438920) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 48929945329673) (lf 1008923975214694486) (lf 48929945329673) (lf 48929945329673)) (node (lf 33539064487979) (lf 963883575726948396) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555800657) (lf 1098983324385181746) (lf 53332555800657) (lf 53332555800657)) (node (lf 3359007) (lf 909818389160312852) (lf 3359007) (lf 3359007))) (node (node (lf 188431) (lf 810731499300421656) (lf 188431) (lf 188431)) (node (lf 11806492703664705601568) (lf 8855419042361449857082) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7181262891) (lf 111057050402890) (lf 7181262891) (lf 7181262891)) (node (lf 3277145) (lf 846767995316830246) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 9518817189505810874372) (lf 3309923) (lf 8560118005998136262698) (lf 9518817189505810874372)) (node (lf 6509830173) (lf 819738699360550936) (lf 6509830173) (lf 6509830173)) (node (lf 12027736550504854511682) (lf 1008919579651211342) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194347) (lf 127558314950736) (lf 16175194347) (lf 16175194347))) (node (node (lf 900799099506311300) (lf 963877533110681628) (lf 990893079266000952) (lf 900799099506311300)) (node (lf 1053937981793255562) (lf 963880281889751068) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 999912930287337614) (lf 1099000913752653832) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577781943) (lf 765686708812726280) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520417976457) (lf 100066497396790) (lf 88520417976457) (lf 88520417976457)) (node (lf 7852236853) (lf 1080987063388209192) (lf 7852236853) (lf 7852236853)) (node (lf 138003542139091) (lf 1004400584578973734) (lf 138003542139091) (lf 138003542139091)) (node (lf 1958079) (lf 7231889365801174908940) (lf 1958079) (lf 1958079))) (node (node (lf 6107389979) (lf 1080943082922639376) (lf 6107389979) (lf 6107389979)) (node (lf 1548349) (lf 7896026217641687826484) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 103360469008444) (lf 1892547) (lf 1892547)) (node (lf 3506479) (lf 101160975794196) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1089541) (lf 3178869) (lf 1044928579018293290) (lf 1089541)) (node (lf 3557138473) (lf 1008916277895102488) (lf 3557138473) (lf 3557138473)) (node (lf 110514274869385) (lf 8855419053356566134862) (lf 110514274869385) (lf 110514274869385)) (node (lf 140753663541480) (lf 127556167467096) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13624369291) (lf 117660831105064) (lf 1098981670956761148) (lf 13624369291)) (node (lf 11142328850567594819598) (lf 100059182366760) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512453668972421186) (lf 909832137485139980) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8389615707) (lf 828737104132898824) (lf 8389615707) (lf 8389615707))) (node (node (lf 29139004497941) (lf 13423108160) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957911) (lf 981883680853491756) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369947) (lf 860290894329774122) (lf 8389369947) (lf 8389369947)) (node (lf 3219847) (lf 8560117989505461846028) (lf 3219847) (lf 3219847))) (node (node (lf 51129237020685) (lf 1080973871396290576) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311901) (lf 1080973873812209716) (lf 68723839311901) (lf 68723839311901)) (node (lf 6912794663) (lf 122608700489796) (lf 6912794663) (lf 6912794663)) (node (lf 3473729) (lf 5906235412) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1543577607) (lf 89619861700624) (lf 7748524321546269409330) (lf 1543577607)) (node (lf 10847144907794660253702) (lf 109961632088092) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 129206509461643) (lf 122609640030271) (lf 129206509461643) (lf 129206509461643)) (node (lf 9224480056519836713138) (lf 7231754255613330292744) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85771571798154) (lf 13423370284) (lf 1044946171204337738) (lf 85771571798154)) (node (lf 1966224) (lf 981883680853491752) (lf 1966224) (lf 1966224)) (node (lf 134155184259268) (lf 105014500835348) (lf 134155184259268) (lf 134155184259268)) (node (lf 68727329235005) (lf 9002893888271801679880) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159251) (lf 123158725681248) (lf 12282159251) (lf 12282159251)) (node (lf 31339772715033) (lf 13422297132) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353181) (lf 882810542271004722) (lf 16980353181) (lf 16980353181)) (node (lf 3490065) (lf 909804096448970764) (lf 3490065) (lf 3490065))) (node (node (lf 846764701413228684) (lf 9297861658262689251352) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1135011022429913244) (lf 1008916279908368438) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 197919610052648) (lf 108858027147334) (lf 197919610052648) (lf 197919610052648)) (node (lf 3408207) (lf 6936777503711955402790) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13745036271621) (lf 837759151089598488) (lf 846777890384609336) (lf 13745036271621)) (node (lf 7046766601) (lf 6862999529118679597084) (lf 7046766601) (lf 7046766601)) (node (lf 761937) (lf 909801897895477256) (lf 761937) (lf 761937)) (node (lf 2007269) (lf 74772696432648) (lf 2007269) (lf 2007269))) (node (node (lf 11745222795) (lf 981880387217866798) (lf 11745222795) (lf 11745222795)) (node (lf 8929061901273753084066) (lf 131948912050216) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 999917328870719638) (lf 115455096930324) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1056863) (lf 765688905285664780) (lf 1056863) (lf 1056863))) (node (node (lf 84628054252200188107210772) (lf 1135024766928781398) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 94905178124558541550665754) (lf 1008923970718318636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140752589668572) (lf 882806688410271800) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522847) (lf 846770192460890132) (lf 3522847) (lf 3522847))) (node (node (lf 1319055) (lf 109961363685400) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 117661166649408) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 111057050468426) (lf 16846250155) (lf 16846250155)) (node (lf 3391835) (lf 882796791798988838) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3260777) (lf 846770194340085802) (lf 1335429)) (node (lf 4362346513) (lf 8264979098121896673304) (lf 4362346513) (lf 4362346513)) (node (lf 118211393167559) (lf 1008923977697722454) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943823) (lf 115461539430482) (lf 16040943823) (lf 16040943823))) (node (node (lf 1138699) (lf 10939105320) (lf 9003002001051137835064) (lf 1138699)) (node (lf 3020251149) (lf 1135017067730141212) (lf 3020251149) (lf 3020251149)) (node (lf 6510223439) (lf 860278797688422412) (lf 6510223439) (lf 6510223439)) (node (lf 16577798329) (lf 9002776794681489833992) (lf 16577798329) (lf 16577798329))) (node (node (lf 720655664502898824) (lf 981884785264377910) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702591025331) (lf 819750793317302316) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003407855819) (lf 882796792805621798) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067521) (lf 765688908372852748) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698127515) (lf 927820693310373904) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311931) (lf 9297996781644673400884) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 122608163684412) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 882808885621522452) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3342709) (lf 6936804531906789441586) (lf 4630585349)) (node (lf 160532187643908) (lf 8265069170114444247064) (lf 160532187643908) (lf 160532187643908)) (node (lf 110514207752328) (lf 8265123247394833252438) (lf 110514207752328) (lf 110514207752328)) (node (lf 7986896979) (lf 134148203995224) (lf 7986896979) (lf 7986896979))) (node (node (lf 15944059559947) (lf 138549404860456) (lf 891820483728162884) (lf 15944059559947)) (node (lf 11745419407) (lf 113254932512808) (lf 11745419407) (lf 11745419407)) (node (lf 14698602707) (lf 945832893937762316) (lf 14698602707) (lf 14698602707)) (node (lf 16980599019) (lf 7231970428395444469768) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182836929063844724740) (lf 117658683621440) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 100617327796375) (lf 837769590141796396) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321693) (lf 1004411579963850794) (lf 6510321693) (lf 6510321693)) (node (lf 3326211) (lf 846753701128798220) (lf 3326211) (lf 3326211))) (node (node (lf 85837127537679366701088780) (lf 8265069165716397735952) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570745373) (lf 8265069185507607035956) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638257831) (lf 107764958036036) (lf 15638257831) (lf 15638257831)) (node (lf 3178821) (lf 134148203937812) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4765048839) (lf 927831143100301328) (lf 8117477217419641045042) (lf 4765048839)) (node (lf 819750800901554310) (lf 783712100156801052) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1053955576127045770) (lf 122604673466376) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 204517015437364) (lf 630578720528236552) (lf 204517015437364) (lf 204517015437364))) (node (node (lf 1140973579) (lf 123156241842220) (lf 1098999263142838352) (lf 1140973579)) (node (lf 11289668611578937106450) (lf 100059853537320) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 134155184259268) (lf 122607492284436) (lf 134155184259268) (lf 134155184259268)) (node (lf 139105067049149) (lf 909801897425715208) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14429905047) (lf 963883580894396494) (lf 14429905047) (lf 14429905047)) (node (lf 35737953443865) (lf 131948912050220) (lf 35737953443865) (lf 35737953443865)) (node (lf 778331) (lf 1004413779524010034) (lf 778331) (lf 778331)) (node (lf 3277077) (lf 990868890010124300) (lf 3277077) (lf 3277077))) (node (node (lf 990895282853224588) (lf 83567179005976) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 516151) (lf 109963645550650) (lf 516151) (lf 516151)) (node (lf 16175145189) (lf 108858027212870) (lf 16175145189) (lf 16175145189)) (node (lf 3162451) (lf 6936804525309719674918) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9740061023700435124228) (lf 963877532842246168) (lf 882806687403638840) (lf 9740061023700435124228)) (node (lf 32438747504683) (lf 837755296893321244) (lf 32438747504683) (lf 32438747504683)) (node (lf 6241689613) (lf 945830694914506760) (lf 6241689613) (lf 6241689613)) (node (lf 139104664461493) (lf 6789149491433807593480) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13892968591) (lf 98966985769012) (lf 13892968591) (lf 13892968591)) (node (lf 1482805) (lf 123158724870184) (lf 1482805) (lf 1482805)) (node (lf 53332287348761) (lf 14965997588) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105591) (lf 76971719688204) (lf 2105591) (lf 2105591))) (node (node (lf 101715094462601) (lf 1080987068958376032) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001394393267) (lf 1080983764853276716) (lf 138001394393267) (lf 138001394393267)) (node (lf 140752589668512) (lf 122607895183416) (lf 140752589668512) (lf 140752589668512)) (node (lf 3260709) (lf 1098971775351734292) (lf 3260709) (lf 3260709))) (node (node (lf 1269903) (lf 1008889885857513496) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 138551887888448) (lf 1663171) (lf 1663171)) (node (lf 876589) (lf 1044946171204460618) (lf 876589) (lf 876589)) (node (lf 3318163) (lf 909818389563260966) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 882798991359115306) (lf 1335431)) (node (lf 10805813393) (lf 963853888912883736) (lf 10805813393) (lf 10805813393)) (node (lf 118210990497927) (lf 1135026966287581274) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040714415) (lf 1004423677276291154) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033517067) (lf 100066497314856) (lf 891816085681651772) (lf 5033517067)) (node (lf 4094009357) (lf 8043744272225569259548) (lf 4094009357) (lf 4094009357)) (node (lf 53331750412305) (lf 1004400582834143244) (lf 53331750412305) (lf 53331750412305)) (node (lf 17248886969) (lf 801715505831755784) (lf 17248886969) (lf 17248886969))) (node (node (lf 5570453523) (lf 107214866481210) (lf 5570453523) (lf 5570453523)) (node (lf 134152768102578) (lf 963865983540641836) (lf 134152768102578) (lf 134152768102578)) (node (lf 8191345281055680184474) (lf 122606687223846) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105597) (lf 801717704855011340) (lf 2105597) (lf 2105597))) (node (node (lf 14698111115) (lf 7600869285471334072336) (lf 14698111115) (lf 14698111115)) (node (lf 33539064438813) (lf 981883680853590068) (lf 33539064438813) (lf 33539064438813)) (node (lf 8929278100447367282850) (lf 1099000917242314812) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391803) (lf 990895278289027092) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 9002839868166017318962) (lf 4630683653)) (node (lf 25841275035655) (lf 8265123213309972791320) (lf 25841275035655) (lf 25841275035655)) (node (lf 127556839309448) (lf 9298167937122211463254) (lf 127556839309448) (lf 127556839309448)) (node (lf 16846332147) (lf 1098999263142862940) (lf 16846332147) (lf 16846332147))) (node (node (lf 3020038157) (lf 98960543219756) (lf 945863679390908484) (lf 3020038157)) (node (lf 131403384938639) (lf 131948911886376) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569875) (lf 122604942458892) (lf 14698569875) (lf 14698569875)) (node (lf 16846315707) (lf 7748479262460251439112) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691192343) (lf 131952334995520) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 1008906378532012076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218715) (lf 93464864358442) (lf 139103322218715) (lf 139103322218715)) (node (lf 3260681) (lf 7453367388276404027404) (lf 3260681) (lf 3260681))) (node (node (lf 85837127663781805736230924) (lf 8855401004873196158992) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 103916399665309) (lf 9298122882434240004148) (lf 103916399665309) (lf 103916399665309)) (node (lf 16577781927) (lf 990899676537126980) (lf 16577781927) (lf 16577781927)) (node (lf 3342661) (lf 6789167522324991524902) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355786375) (lf 1134996725959720976) (lf 990889780731052082) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 85766202294300) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241787979) (lf 860288693024784392) (lf 6241787979) (lf 6241787979)) (node (lf 2007283) (lf 765686706262409224) (lf 2007283) (lf 2007283))) (node (node (lf 5301723147) (lf 810743601377476654) (lf 5301723147) (lf 5301723147)) (node (lf 100617462112403) (lf 109963645501480) (lf 100617462112403) (lf 100617462112403)) (node (lf 65426915254343) (lf 107764957872148) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153060609606975708) (lf 990866690986868744) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 31337759301653) (lf 1008919579315667022) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416639129) (lf 119860189937708) (lf 12416639129) (lf 12416639129)) (node (lf 1827035) (lf 105015306551346) (lf 1827035) (lf 1827035)) (node (lf 3424537) (lf 765703198936973332) (lf 3424537) (lf 3424537))) (node (node (lf 778273) (lf 1008889885857480728) (lf 778273) (lf 778273)) (node (lf 1564847) (lf 1135009369000771642) (lf 1564847) (lf 1564847)) (node (lf 1080992019110461640) (lf 1044943972181205062) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3342675) (lf 8117396146029278461990) (lf 3342675) (lf 3342675)))) (node (node (node (lf 110510650499207) (lf 89620667007004) (lf 891813887195267128) (lf 110510650499207)) (node (lf 10994736881380184383498) (lf 8855274910680699322396) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 44535523139655) (lf 990866691188293640) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986667575) (lf 8117315064743311228936) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035172900632860393480) (lf 927840490224205876) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 3557187605) (lf 1080977167783411752) (lf 3557187605) (lf 3557187605)) (node (lf 189122443157528) (lf 127550328922132) (lf 189122443157528) (lf 189122443157528)) (node (lf 2056439) (lf 6789149493632830849036) (lf 2056439) (lf 2056439))) (node (node (lf 101165808427158) (lf 900803498021683216) (lf 101165808427158) (lf 101165808427158)) (node (lf 102816351084699) (lf 6715425586424339398702) (lf 102816351084699) (lf 102816351084699)) (node (lf 1594336947366314050) (lf 122607895248952) (lf 1594336947366314050) (lf 1594336947366314050)) (node (lf 3326247) (lf 97862440861716) (lf 3326247) (lf 3326247))) (node (node (lf 1564823) (lf 6715425574329711493144) (lf 1564823) (lf 1564823)) (node (lf 15369576645) (lf 981902372551442496) (lf 15369576645) (lf 15369576645)) (node (lf 1024045) (lf 115455096930384) (lf 1024045) (lf 1024045)) (node (lf 3473761) (lf 1098969576328790054) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 90119) (lf 3195235) (lf 7231952432688632627242) (lf 90119)) (node (lf 2214830105) (lf 8264952076524132401176) (lf 2214830105) (lf 2214830105)) (node (lf 56630687948871) (lf 1135039055815114816) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584211023) (lf 120952655151184) (lf 7584211023) (lf 7584211023))) (node (node (lf 110511187435657) (lf 107212853215260) (lf 1044936275599687736) (lf 110511187435657)) (node (lf 129205167022219) (lf 1080949679992602652) (lf 129205167022219) (lf 129205167022219)) (node (lf 113813078204559) (lf 1098953083654234120) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880279) (lf 7231889363602151653384) (lf 16577880279) (lf 16577880279))) (node (node (lf 79724190736521) (lf 1008905279020490804) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852204085) (lf 1008926169741606952) (lf 7852204085) (lf 7852204085)) (node (lf 104576584825608357357895706) (lf 860280998456541222) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023647) (lf 9002758782482003574796) (lf 2023647) (lf 2023647))) (node (node (lf 3959660571) (lf 109960826781712) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 8265123225404600696878) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876131) (lf 1004410481660166204) (lf 1876131) (lf 1876131)) (node (lf 3326251) (lf 909828284765110292) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335443) (lf 3482023) (lf 8560199070791429079082) (lf 1335443)) (node (lf 1368227) (lf 927851484602286104) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 8265105228598277226574) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13577380161132323209296) (lf 120959097602136) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 11476787339) (lf 13423370280) (lf 1098981670956695612) (lf 11476787339)) (node (lf 25841409253391) (lf 9298167905236374257692) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192721) (lf 882782499154460684) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753999036600) (lf 7453313342881852227592) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 14161436819) (lf 1008908582051905594) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 109963242799148) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321755) (lf 1044926379995160614) (lf 6510321755) (lf 6510321755)) (node (lf 17248952545) (lf 828739302619283468) (lf 17248952545) (lf 17248952545))) (node (node (lf 51131384569883) (lf 963880281084444688) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311925) (lf 963880283500363828) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892455) (lf 1004413780731969604) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 1098986069003108372) (lf 3375425) (lf 3375425)))) (node (node (node (lf 107761535877253) (lf 3383707) (lf 882803388868755506) (lf 107761535877253)) (node (lf 56628540203047) (lf 85764860084252) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 122604673818632) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846315731) (lf 6567671468958578475016) (lf 16846315731) (lf 16846315731))) (node (node (lf 702640716170477700) (lf 10939269164) (lf 108857557385286) (lf 702640716170477700)) (node (lf 16107552912) (lf 109963242799144) (lf 16107552912) (lf 16107552912)) (node (lf 16443482323) (lf 1044957718492545036) (lf 16443482323) (lf 16443482323)) (node (lf 2072701) (lf 7453367386077380771848) (lf 2072701) (lf 2072701))) (node (node (lf 10268893319) (lf 113263121031246) (lf 10268893319) (lf 10268893319)) (node (lf 31339772813337) (lf 1008908577555300396) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980386013) (lf 1004403883919212594) (lf 16980386013) (lf 16980386013)) (node (lf 3375377) (lf 891789697402585100) (lf 3375377) (lf 3375377))) (node (node (lf 121506840682637) (lf 702645109048705048) (lf 121506840682637) (lf 121506840682637)) (node (lf 138551150198964) (lf 9298239976024551850036) (lf 138551150198964) (lf 138551150198964)) (node (lf 197919610052710) (lf 1098986069003329604) (lf 197919610052710) (lf 197919610052710)) (node (lf 3342663) (lf 765703202024013862) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13356032135) (lf 810737553325326360) (lf 1098976173398622258) (lf 13356032135)) (node (lf 57727112241161) (lf 1008892084880769052) (lf 57727112241161) (lf 57727112241161)) (node (lf 614413) (lf 882780300131205128) (lf 614413) (lf 614413)) (node (lf 16980549861) (lf 891787497707831304) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731956871) (lf 109964250431534) (lf 9731956871) (lf 9731956871)) (node (lf 133603213631667) (lf 113254932676648) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211661586583) (lf 12818448404) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609204125884) (lf 8560280116893024223240) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 48932092846101) (lf 1008923977362178134) (lf 48932092846101) (lf 48932092846101)) (node (lf 33539064422427) (lf 1008919572671741996) (lf 33539064422427) (lf 33539064422427)) (node (lf 106390194929471084095537184) (lf 1099000916571226162) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3408159) (lf 91264834125844) (lf 3408159) (lf 3408159))) (node (node (lf 86441664369572614215221262) (lf 819738698689380376) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705568800) (lf 8855446063959214129210) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943819) (lf 122609103142986) (lf 16040943819) (lf 16040943819)) (node (lf 3293529) (lf 8117414160427787976742) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 7231970447087142141994) (lf 1106053)) (node (lf 2214797329) (lf 900819991233216536) (lf 2214797329) (lf 2214797329)) (node (lf 12027664488512300269574) (lf 1080977173689270350) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194343) (lf 134153237332048) (lf 16175194343) (lf 16175194343))) (node (node (lf 900803497552822404) (lf 981874339434151964) (lf 1044936275599753272) (lf 900803497552822404)) (node (lf 1053944578863022218) (lf 981894680399265820) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998050958) (lf 105012755857420) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577650871) (lf 765686709349597192) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940489) (lf 109964250497078) (lf 9731940489) (lf 9731940489)) (node (lf 64325524299797) (lf 1135030259721961512) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439131) (lf 860288695038050342) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445859000902036996286) (lf 7305676342096147333132) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361555) (lf 810727101253910544) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026805) (lf 8264961099116549947444) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892515) (lf 1004418178241675324) (lf 1892515) (lf 1892515)) (node (lf 3162419) (lf 990893079265738772) (lf 3162419) (lf 3162419)))) (node (node (node (lf 872488965) (lf 3195253) (lf 1098971775352045610) (lf 872488965)) (node (lf 1315079681447624708) (lf 1080973871933161496) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 128106595147913) (lf 9298140911126400680014) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990771) (lf 127550328922200) (lf 1990771) (lf 1990771))) (node (node (lf 13624500363) (lf 119857706909736) (lf 8560280145480326545468) (lf 13624500363)) (node (lf 11745452199) (lf 102258474057768) (lf 11745452199) (lf 11745452199)) (node (lf 12470404365078690807826) (lf 76972189941772) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389615675) (lf 8117396129536604045320) (lf 8389615675) (lf 8389615675))) (node (node (lf 83417800140907063963435012) (lf 13423370304) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802102669491) (lf 1008905279020367916) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241869853) (lf 1004406082405629994) (lf 6241869853) (lf 6241869853)) (node (lf 3285391) (lf 9002839847275296391180) (lf 3285391) (lf 3285391))) (node (node (lf 51131384569877) (lf 1135017066924834832) (lf 51131384569877) (lf 51131384569877)) (node (lf 33538661785629) (lf 1135017069340753972) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040927463) (lf 945863686705791044) (lf 16040927463) (lf 16040927463)) (node (lf 3506497) (lf 120952453726228) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617319431) (lf 783715955024183312) (lf 9002902918560800620594) (lf 2617319431)) (node (lf 10847144912192706764806) (lf 981870486713860124) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 129207314768011) (lf 14965997631) (lf 129207314768011) (lf 129207314768011)) (node (lf 2007157) (lf 7305541231908302716936) (lf 2007157) (lf 2007157))) (node (node (lf 85771370446980) (lf 113260637044780) (lf 990902974870650954) (lf 85771370446980)) (node (lf 1466419) (lf 1008905279020367912) (lf 1466419) (lf 1466419)) (node (lf 14765670596) (lf 122606686879764) (lf 14765670596) (lf 14765670596)) (node (lf 8389369917) (lf 7453376393276635529224) (lf 8389369917) (lf 8389369917))) (node (node (lf 14429642899) (lf 131954818441328) (lf 14429642899) (lf 14429642899)) (node (lf 35737953542185) (lf 113254932676652) (lf 35737953542185) (lf 35737953542185)) (node (lf 1135030266232520860) (lf 882803389875388466) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3522833) (lf 8560199054298754662412) (lf 3522833) (lf 3522833))) (node (node (lf 990879889489084556) (lf 83565836828696) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 138551150149788) (lf 8265069186607118663734) (lf 138551150149788) (lf 138551150149788)) (node (lf 16175145191) (lf 122608834707526) (lf 16175145191) (lf 16175145191)) (node (lf 3457359) (lf 7231925408891845099558) (lf 3457359) (lf 3457359)))) (node (node (node (lf 22541666230281) (lf 89620398735384) (lf 846777890921480248) (lf 22541666230281)) (node (lf 57728185999369) (lf 810733699129049116) (lf 57728185999369) (lf 57728185999369)) (node (lf 6241787917) (lf 1004413776705437704) (lf 6241787917) (lf 6241787917)) (node (lf 16443547829) (lf 1044909887320129544) (lf 16443547829) (lf 16443547829))) (node (node (lf 13892706443) (lf 1008901984982138926) (lf 13892706443) (lf 13892706443)) (node (lf 8929043885775664726162) (lf 138546787123240) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553951382) (lf 122609640030228) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007711) (lf 828739301008375820) (lf 1007711) (lf 1007711))) (node (node (lf 84628054252196339615170568) (lf 1008926174237950042) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 94905178124558541550600218) (lf 1080981565829988396) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709958095008) (lf 1004410481391730744) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178789) (lf 93463857414164) (lf 3178789) (lf 3178789))) (node (node (lf 1564833) (lf 927825091356885016) (lf 1564833) (lf 1564833)) (node (lf 680003) (lf 119860189937728) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 122609103208522) (lf 15772246187) (lf 15772246187)) (node (lf 3473755) (lf 882796792335859750) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 8117414162626811232298) (lf 1597573)) (node (lf 6509830161) (lf 9297996766251510611992) (lf 6509830161) (lf 6509830161)) (node (lf 127007486189767) (lf 1080981571735781462) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943791) (lf 115455096979538) (lf 16040943791) (lf 16040943791))) (node (node (lf 2885787659) (lf 4496654376) (lf 7453367414664683094076) (lf 2885787659)) (node (lf 368683) (lf 8043708243428550230044) (lf 368683) (lf 368683)) (node (lf 7583965263) (lf 1004393985764278284) (lf 7583965263) (lf 7583965263)) (node (lf 17248985321) (lf 6789203534629336137736) (lf 17248985321) (lf 17248985321))) (node (node (lf 1204243) (lf 1008906383028650038) (lf 1204243) (lf 1204243)) (node (lf 134702859460787) (lf 837765192095219756) (lf 134702859460787) (lf 134702859460787)) (node (lf 120410684874907) (lf 1004410480183771174) (lf 120410684874907) (lf 120410684874907)) (node (lf 8657969249) (lf 8117333081340843999244) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627475) (lf 1008885487811002384) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504365) (lf 109963242897460) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990851) (lf 990895278490615868) (lf 1990851) (lf 1990851)) (node (lf 3506487) (lf 909830483788398612) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 828760193340211250) (lf 1409392645)) (node (lf 160532187676676) (lf 8855364980474223640600) (lf 160532187676676) (lf 160532187676676)) (node (lf 1044945627757707400) (lf 8855419057754612645974) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8255332435) (lf 134155384815704) (lf 8255332435) (lf 8255332435))) (node (node (lf 1946263563) (lf 95668450738220) (lf 909834882237677636) (lf 1946263563)) (node (lf 16040452263) (lf 117653515894824) (lf 16040452263) (lf 16040452263)) (node (lf 16309215443) (lf 1004418175020449804) (lf 16309215443) (lf 16309215443)) (node (lf 16980599003) (lf 7305757404690416893960) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182836931262867980292) (lf 119859854393408) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 100059853537324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 909832139498405930) (lf 68725987057693) (lf 68725987057693)) (node (lf 3350935) (lf 846753701665669132) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280084) (lf 8855364976076177129488) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 95507501207548606221221916) (lf 8855364995867386429492) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16040911047) (lf 107758515585092) (lf 16040911047) (lf 16040911047)) (node (lf 3195205) (lf 1098999263142838292) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9597689991) (lf 963877532305375248) (lf 9002920932959310135346) (lf 9597689991)) (node (lf 1035927981531652258) (lf 810733698323677212) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1053962173196812426) (lf 1004393985495842824) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1675407238955417652) (lf 8559919828922833928200) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 1140973575) (lf 123158389325868) (lf 1140973575) (lf 1140973575)) (node (lf 11289920813158069854226) (lf 109963377033256) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 16376365252) (lf 122607894986772) (lf 16376365252) (lf 16376365252)) (node (lf 141304224719037) (lf 9002920909869565952008) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 7896026202252887867526) (lf 963883583041880142) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11511025036863824265240) (lf 138546787123244) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 778327) (lf 105015306485810) (lf 778327) (lf 778327)) (node (lf 3293461) (lf 1044912086343876620) (lf 3293461) (lf 3293461))) (node (node (lf 270363) (lf 109961363652632) (lf 270363) (lf 270363)) (node (lf 516143) (lf 927843783054721082) (lf 516143) (lf 516143)) (node (lf 132506789388489) (lf 122608834773062) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195219) (lf 7231952430489609371686) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9740061028098481635332) (lf 1008895936929988632) (lf 882806687940509752) (lf 9740061028098481635332)) (node (lf 58827026571307) (lf 900822190524940316) (lf 58827026571307) (lf 58827026571307)) (node (lf 565261) (lf 1004418174752014344) (lf 565261) (lf 565261)) (node (lf 16980549813) (lf 6936723444023752441864) (lf 16980549813) (lf 16980549813))) (node (node (lf 7600842263877932630150) (lf 107214463828020) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825639475) (lf 131954818023464) (lf 3825639475) (lf 3825639475)) (node (lf 189122443157590) (lf 120959097602068) (lf 189122443157590) (lf 189122443157590)) (node (lf 2105583) (lf 1098955282677137420) (lf 2105583) (lf 2105583))) (node (node (lf 101715631349897) (lf 1135030262339436640) (lf 101715631349897) (lf 101715631349897)) (node (lf 103916399583387) (lf 1080987063388209196) (lf 103916399583387) (lf 103916399583387)) (node (lf 942183) (lf 945860937456959544) (lf 942183) (lf 942183)) (node (lf 3309861) (lf 828760191729549332) (lf 3309861) (lf 3309861))) (node (node (lf 1564827) (lf 1080947480969183256) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 981897974504865856) (lf 1728707) (lf 1728707)) (node (lf 1024113) (lf 1044957722653294666) (lf 1024113) (lf 1024113)) (node (lf 3375457) (lf 945847186716491814) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597575) (lf 3260781) (lf 8117450191423830261802) (lf 1597575)) (node (lf 15100813469) (lf 981868287690801176) (lf 15100813469) (lf 15100813469)) (node (lf 127008023109831) (lf 1080987069293920352) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855513644349823500462) (lf 1044950569250971730) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9597722763) (lf 102265520603176) (lf 945859281344397372) (lf 9597722763)) (node (lf 499757) (lf 8265105201110486532124) (lf 499757) (lf 499757)) (node (lf 62127843434513) (lf 860288693293219852) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753999134952) (lf 9002812823478508863496) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 12013723795) (lf 927843788759089210) (lf 12013723795) (lf 12013723795)) (node (lf 134153036538034) (lf 1008901980485435436) (lf 134153036538034) (lf 134153036538034)) (node (lf 9224371956933029675162) (lf 945860936248999974) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050865) (lf 9002812825677532119052) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698373275) (lf 8855247882485865283600) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860077) (lf 1008905279020466228) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443580645) (lf 891820484734795844) (lf 16443580645) (lf 16443580645)) (node (lf 3506491) (lf 1044938474622779412) (lf 3506491) (lf 3506491)))) (node (node (node (lf 565253) (lf 3391869) (lf 846774591849726002) (lf 565253)) (node (lf 30239321546759) (lf 9298140881439586730008) (lf 30239321546759) (lf 30239321546759)) (node (lf 1663051) (lf 9298239994716249522262) (lf 1663051) (lf 1663051)) (node (lf 16443662547) (lf 1099005860212703327) (lf 16443662547) (lf 16443662547))) (node (node (lf 3020136461) (lf 100066497314860) (lf 107758045757508) (lf 3020136461)) (node (lf 8781505959233624260750) (lf 138546786959400) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361377491) (lf 990896930777956364) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846250203) (lf 846751502642413576) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838675991) (lf 131954482479168) (lf 5838675991) (lf 5838675991)) (node (lf 9076653868811560468630) (lf 1080963973643681836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890977949) (lf 105014769680426) (lf 123709890977949) (lf 123709890977949)) (node (lf 3293449) (lf 882782498147827724) (lf 3293449) (lf 3293449))) (node (node (lf 103914386186381) (lf 9298122862643030704144) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021045) (lf 8265123228703135580212) (lf 139100906021045) (lf 139100906021045)) (node (lf 15503777959) (lf 1004423676336767044) (lf 15503777959) (lf 15503777959)) (node (lf 3162439) (lf 6936741474914936373286) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208351879) (lf 89620398538776) (lf 1044932977064804402) (lf 11208351879)) (node (lf 3825541159) (lf 109961632120860) (lf 3825541159) (lf 3825541159)) (node (lf 663627) (lf 1004403881100640264) (lf 663627) (lf 663627)) (node (lf 16443662517) (lf 801715503818244104) (lf 16443662517) (lf 16443662517))) (node (node (lf 3154239495) (lf 837765199141748782) (lf 3154239495) (lf 3154239495)) (node (lf 133602945179827) (lf 1008908577555300392) (lf 133602945179827) (lf 133602945179827)) (node (lf 48934106488855) (lf 107758515421204) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153060609606975676) (lf 1044909887320621064) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 48929945346069) (lf 1080977171206242382) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416622745) (lf 123158724870188) (lf 12416622745) (lf 12416622745)) (node (lf 1827031) (lf 122607492595762) (lf 1827031) (lf 1827031)) (node (lf 3490073) (lf 828753594659684372) (lf 3490073) (lf 3490073))) (node (node (lf 221207) (lf 1080947480969150488) (lf 221207) (lf 221207)) (node (lf 11806208975238779568160) (lf 981894682412531770) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925227) (lf 1044957722384859206) (lf 1925227) (lf 1925227)) (node (lf 3490135) (lf 8560118003799113007142) (lf 3490135) (lf 3490135)))) (node (node (node (lf 110511187370119) (lf 85766403620892) (lf 909828285704781880) (lf 110511187370119)) (node (lf 10994736881380318601226) (lf 9297996768450533867548) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 61028331806791) (lf 1004423672310235144) (lf 61028331806791) (lf 61028331806791)) (node (lf 2023667) (lf 8560036922513145774088) (lf 2023667) (lf 2023667))) (node (node (lf 10035389073414974177288) (lf 963869287243235380) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7852171315) (lf 1135020364117164072) (lf 7852171315) (lf 7852171315)) (node (lf 1794139) (lf 127558314950676) (lf 1794139) (lf 1794139)) (node (lf 2056431) (lf 7305658327697637818380) (lf 2056431) (lf 2056431))) (node (node (lf 101165338640520) (lf 702640709391581200) (lf 101165338640520) (lf 101165338640520)) (node (lf 138001260109995) (lf 9297969756748374245422) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 1098983324787834936) (lf 1892581) (lf 1892581)) (node (lf 3424553) (lf 1098976173398310932) (lf 3424553) (lf 3424553))) (node (node (lf 1826967) (lf 810731500105793560) (lf 1826967) (lf 1826967)) (node (lf 13490495621) (lf 1080981565829988416) (lf 13490495621) (lf 13490495621)) (node (lf 1639378441600843820) (lf 122609640030288) (lf 1639378441600843820) (lf 1639378441600843820)) (node (lf 3490145) (lf 1044926379995103270) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p35608 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bf437986a6a393052c27751c783d207cc0bd51c5813a09f23ddc7f50f75470e0f481f30301470608d803b0622449c8dfd11d02691d5e3fa8756a37b18ac314870ea37720b432a51b98f7a1d663d28758a36f16242c586c4a1db16fc87651b58c120f5c06c82aa87cb1c4c1e8821907560f928d9c71507c546c62a98717094e15a28d7c5e3012e456413d91ada20e1dba8d5c633023204d416b878f0ea146a6068871d0e1d469e1f985610abe10a28d2c6950d3a1c3a8d1c09d04f51e3e41d878ea34317ec2fb8b78a33f08847ebc0eb0229060e13482611fad05fe0bf81eb0305467609384c2864f0f54193519b8e761eda8b4c3d122d1466619590eca32f42fc23b8f52a32b02942295193832a064422951918abe43d4015818f0409463e3d38789908e1e228c6c1ef040204520dac5530ad206d43fc876190821d82068c6b50d661672066c0cd0022034212cc22704b1462e0528454a1db089c8765189a30e45f485b518788c211dc7a551858bd6115422880230d7616728c1cec908c23b4a8c0c1e1020145fe0c48506a2fb119c2308f3ea2f71824313448f8ac203d42475179814a115a8bbc6bb0976147a8bacec908ee394a8b9c47308f23cfa8b8cf5508ee43028b7c553043245a42b4916d8f5e1ffe40087fea2d70f541a4916984320f9a8b3c3d50476182415681e506514596358818d06d9458e1ec86c122c31834387515f8ab615242b8515d8aba0f64361870ea293174c34f51458cd21b820eac64b024e0bba0e9c1d303d2075289cc301023204da89bc5ad00aa104a89ac0ab0b1e16342c48291032e00aa897c261225b08cc891c0750f031dc439dc83d0e751cae186829f046d000e001908f0b4244d2001c0031d5a00cc395878120fd204e23e90828e6f03e416346a98d721c3a352c6a90dea1a92397c1cb019d1cae39785850b021cac1f7908b08ae142c846846d21051cb638f86dc8e57000c75691372122448c83b826d0e563ca402291490ef21cdc3ee90830c4616142c0872f08ae13fc2c387710e5a204c2e485770b5216ac83e8fdb00ce00ac08b846d211a142c259908a8fb709b4119400380061e0622f9082800741fc001872f814a3ca4395c4712105000e89b90910b0e16142c08003228e451483b804300563e3401d915d0f023f6c2d591390ede1dd4395872f100a1f6c1f685e10af91e0689b90910006161c2c29147228a41dc021802b22ba3e3401d85810afe44b4897825920160a942f18297046e1dbc3ba872b0e5e1e0413d809d0fb71f6c83f515d8c6218cc84581272071456e3648656a25b3e3401d91372122000c8a382350ede1cac40287810eea1cbc2c38585228a41dc021802b0afe35f4896900b0bc60a5c8ad907f07da02742be827b0b520a9483e825d085a109c25c9124a2b716142c087db8fb6115a896c0030b0e15fc896515980720a8411b5145a28a455e3bb87338e661eec8aac03f22970fa41fd5145807e000c11a8237225e402c14a8f29228301048a1477b834604da17dc21b02f9000e8a280391e52000c8a5906e80074504805914500ba41f42d4805b1fb6012400d82990bc6000c89b90910b0e160c131830d04621dbc395877b0f021e3c127827d05f60c8c1b182f32071450602d8fdb226e4244131830d22820a7c118515386ee08128a2d14500b644e47ed481d906e20728a8c0f90c420b1a8a5c05900ae003c6bd8d7d2295453e08780c6a29b071408680c6a297043c06381c5037e08128a4c235228f0c447c65139a26e42442c3858104c608cc11a8297053e0bfc89c900aa28b006c024805d20fa1dbc39588050f021dec02d8fdb0b520fac00791372122161c2c18263049e0c8c8a0900b0bc60a5c2be863320720bcc1b1827d012e3ca48a1c10f019545062c0858700ba41f42d4805b1fb61dbc395877b0092098c12682a5051944fe186913d8d96195a89dc4771e5144e6147906f06e240e2897c5870afe098c89751378b4644d683b912388d2420a3edc7db1062448c32b86c9211944ce39788310cad44c63478155067544be7ed912d855e0962895c6490d860bc2894c11b026d449e1888236a24b1a3c0aa84eea24713fc285908b22430fbc318811b0965447e09b911d8eea1d5641187548ecf079c3f688410ecd446e34886970e1d44660228402a22f1adc28f40938146031a048c093001e024288ac55b0ae944461fa9110a22716d4198806304b544462f780af08a9443e3608384a21b028c157828ca2131e3c41d882c8dcf44243bd448f8c3a123a372c6e50de61b9a885c065005543f62b0848e8efb1cdc3be47c58fea1f123dfc72b0f7d0bee00282fb21f9442641d8810a20f20ec3c0510582960812881c72f0fb544063968812a1ff172c2bb8650a1fb0d9431982d88f231cbc3c847c18e5a1f0287dc83b0ef51e0e41b8782a1f3041487bc7fd0e97209c3a550f5829e054c01550f382a2053401550f1828e051401550ef8d6e065428f50ed80ce096a875c3d107c943a62398edca1cf05240c050e58322065422b509788ee425a871c2270b160b9c12e5035a1c6439481a50dda1ba0c0c17b903ea1cb0c1c17b9044a1c70c0c8715035a06a438e18682f9207940d681a82ff20e5438660f84a31359437e25084971819437681b82f920d9436e02f806304094366019803b0072390286bc21907c5) (ReplayFast.packedGroup 6 0x16fc2135265843e15ba931c1f5022949860c485310d5a141a92fc5250add497610f85490add496e043919ea4b3086c0e75257880a10d292ac4150919494e20a84910e0a13c2928c20b0e3243aa927c225222949363a687aea473152c91c524b8e3643aa924c71b21d6491e8b68412a48b1d2c08152439046189a920c187037148fe05280cea47b08942b9523b844a15c291cc21f0ae548de3af87aea46b43e404652338c0e189a918c7ff105148be3e58746a45b182c156522b8b6a47a2908c1030e9f1d3c31351ff8c420b328fec80f0ff147c61119114a3db05240be51d78f0e1db287cc05700b20812415c4a721f246c23a7c74f105546ce3088490a35f006404451a3901a15f28c2c21b02f545fe308862ca2fb1054278517381b6040a8b8c1550d1e449425b833f024e0bc28b7c7130a6e159a8b5c79b06d94586093864b05e1453611391fca29308ac8f642bd87ba0af28a2c22723fd44e611391f0836b08340da512f806644ba893c3d122dd44368b991708ae3156c2b850d78aba48421fdc03507f5212635a9160908f0f5c8eb484587a246ca420c2a1235d20fe2f291a2907b15548bf483b8076449a41bc71b22d520c622f917c904f01048a6482587ea4612400c03d22711fd634091488fe31c748a24569845244321f3c3d107cd0aae1eb82aa888f0fb422344138aa615a2206c3eb08190f561f5841286530f5419442ad87ae0ab23d9c3d121ad0f8e1e883e287c30f441f043df87a20f7a258c3ef0961103e1f5840e88230fac20844ad87de12b2257c3ef095d140e2aa85028a0f155428344818ab212023b2c7b30ec91ec63d987b08e9f1ecc3a741e79002079a3b1c8010ec51f4640087d08f4b20043f8474d90021d323afc8010ebd00363d2800c8ef31e943bc47458f4a1d123a0c7a50e811cc63fa87308fcf1fd43f347438fea1d0a411c82710491f3e41387ce901f210441f47ed90821fb23cec8410f39202e423880a8e6b211c39a47eb908e1faa3e5c8470f951e6e423879a901b208c41847e590461f923d1c8230f451e6641187988f9320dc3e447a1906e1e823f1c83d0fc51f4e41e87d2900b20ec402472990761ca23eac83b0fa91bc642486f090172114378457d901615f2404c8090af9201e403857c900b20142be476d901e15f23b5c80d0af9079e3b581e68ed31da40f347658eda079a39ac76503cd003639a800c8e631cc400647298e5200321b6c3d306d90dbe1e9836e8a13155428445058aaa1412271c55709c5120e2ac848289670fbc25945678aa6159a90ac2192429483e1ec920ea22f157488b45758ab615d28fac55b23e947ae37f91eaa3d3089c8f451c98abe47228fcc22923f1478e1ec91e2a33316fc8cc51b1842e46c28b4c71b22d147162f291c4a3270fd48c9519587ea46528cec64b233945e61fa9178a437087c8af512b845644aa8b2c3d322c9462e1fa918aa26f0fac89b511987e244628bbc55d22ed443e1ec910ea1df151487742bf87ba0afa249c56109250a261148288851b08a4146428b84520a2a201c3f10805146e2ae851a88b30fd422c445387ea114a228c3f508a112362b0848c8917158424544918ac2124219cc3db06710cf61ed833c867f0f6c19f438b87b20e2a1c2c3d907090e0e1ec838284b7089c12d4257844e095a12ec22704b90a3e114828e85d708ac17542ef84560bba261c3f7098509561138254884f0fcc21344f38abe13ca278c55f09e113be2af84ee866f0f6c19b433b87b60cea179c22b05e50bb611582ec85e308ac178429184520a42214c3f3085110961f9842488430fcc210442387e6108a22ac3f508a9115e1fa845689d7157c27544ed8abe13b2291c55d0a45147e2ae851e8a3b157428e45218aba1482872c3f521c915be2ad856e8adb156c2b645738ab615ca90bc3f3243547de1ae9216a3a708a48e9459b8b3647da892c55f2249075611581d4a2630f6c8985113844e444a41cc7fb0ebb20e43ae5229807a452a913c11b24091dfe41c877ea3ff052c8ff817a8fbf20043ef479590721e52912c05f0409488e32a9221a2961eec419521f8232481290ec75710650af638782bd0409486e03385bf08511ace11586b90d660bca078c0f101da00aa90cc58d003e096290bc3db0d0a052419d52158aa61c6c2b345718a8e15c28f0d20d0c592f265e491e113ae0d2c56b51e186aa47825e4ca1917920d34572521384160e4c0c381b6a42306740728204a3f708648fd520f8d720e122b5c5530ad54836307860d0b39482e1ed8149066d482615b86290589481e37a86fd0db948161f4803d026a46e41fd520387ee0fc426952018abe1a2c20d84f0a3ff157c87691e90d1613c28fec71f22c2479c2ce51fb8aa61c6c2b3916d21d547e61fa85ef0b3947de2c6801f04b50e1e1ec8386a3eb088c2b847878f4a1e1a8f9c017003e02228f8d1e723d147be00d8088a3db0bcc015828103360e228f5c6f70dc547a602d825aa3cf16f42dc870ea3cb086c0bc51e38d720e1a8b0c71f22c1478650783491431477e03b91dd902e1cfe3fa873ea3b708840c051d9844e16d412b51d781b20ab21c4c3d9071147561ec86b90711474e2f780af051d474630d86170b3913ee26d84faa39f025c13e45758e4e15d277acef502d205947774ef59e52058c77a51cd9d063dac0b2900aa397)) (q (ReplayFast.packedGroup 6 0x32b664c93cb19594f9e2d485c8a7cb046c09a53e38c7e16729f0c6310ca94f7e04b80991a624f2c6d153dd806a452c8cd8074a7b71efc3da914aa3af17948eb91c4a7b302dc394537b87ba0b0a561d37b15854f5e0288076a7ab00ec0b1826926ad4f4e01f93d1a53a08d29e7c2ed05d6162c00d825ca72f0f641ed8dc5272e35329e6d29d0465454603a91510b914f2e1ec83dd279317bc0578290a5fb4bf42e553c7a56e17229d9c5e310092df69d98b7ca78b003c20153c386024e129e0d1030f854efe95c8234a77b1e0411953bb8ab2038c0f353b98ce21a7a9c3c11905fa4e1a9dbc7310eed26964d28c0d093226aa9dac5bf00ce09729d9c3db07ba47629d8c03b060a058c9c353af8bb61a7a9d6c01901914eae0b48076a74316a420653818a1645e2694c05d084d347e0e583ca9a17068c9d04d0787422d02666c3dd27013256899877496fb2df464a82971a0d32569cd8c9496fb3334694867116f933365be82f5199a00ec11b8775101a4eac3198d1f1a154eae5be82f50ca94ea61ec83db274f049c32582f2a74b10c49d1c04308054e8636383ca9a3f0f641ed862f0c620bcc0938d1ea73f20742ff539d821e0b0a9cdc3d907ba4e328ddc63302324e6c16b878f23754e6e1a69399826a487432a53978c820bb29cac39317294e4e87e8428a72307340d5938f94de29b41ca8a72a71b028c144538b8b5201441ea538980764e1e09a911d04694e0e2d485caa6ff16cc213537d8c720474258537182ce04d25c4d37504692df65c48d0b26e22df29bbc23726eb1954687c80d0ee92e269ba8b7d87b60f746878b7d07b22e2459082751a0e0a240518c9585423252687c3db1a1e0d84666937d007605649bb81350eae20cc9bf8d0b270634a49c2c6330ca94e0e687870d0df60f7434d93818c5a0b129bfc3d907b60bb431786410caa34a29bec3d907b6045c08c82eb1a15343e9bb8d0f26f607f40f7817ca6f74dec1a4834d13fd4dee4e8834b15894de637d87090d3d4dde9b88d0b26eb0bf4666537187b20f6c9b8537383fa07bc0bd537185da190466683111a514dbe1af817ca6db0f6c1ee805b04a94dae1d3884487a70f4c357880aa6d31c64944c215251119163248644a6cf00ec1175365817608240dc53638b4644629b0c72724794d7e330867323a14d760f98522a57b038c95e457da20615f29adc14b02f547f629486ad0e26083495383b323f94c6610b80db263215aa9acc03304d20c1c9abc07726ab1e0411a510b840a04848855353833e1b0c28f53518e3a19a4351534f8e4a1a8a9a6c0e501ce00aa0c8c191031e4d2e040807b0055493692683e6a693061c357836ca68f1c4c2948412a68b149c220849521954d0e3929114a5af085c24e92d6a68319f40a18328a67f14dc0dc42dda1e600ac16e833aa6774cec8d0d1a116ed4cf624d8a92a67746842fe8c449073084c41c49cd8a52273299cc21302e149be109926ea66f16241474121824a04841024aa38a6614d42938aa2a66b27e42fb89f6948b17ec5225333896a13aa5f2c6af0d5a2f92998c193077a0732997c211074e1c541a883e2a65b0f640c98204a657064c1c453298c3a03d4248530b82864c2a925c21906df09d41c886b1031a492c1b7879d0f510aae8c782aaa3ab0f048ea53278432492a940c6b12501269624a84a3134946060c991e28e9b08243a6876323014c9606d8209093a4c8e95390f7a1ee0402964d2c902014c8602080c6a63f12d4277531d809e093a98dc5ed051d4c6624093178f9e1ff298ac18f039d4c4e09f81e6a623055427851fda3fa1b42987c4b50dfa147a986c3f707ea1472985c67d064d4c263fb8412a60f066410253058de61bdc981c521260307d487e52ff83ea148297ed101100d4bee25a9124a5f31cc43c252a5843e4a9297bd0f901114bd676082611fcd4bce1d492daa5e31d743d583e6a5df08942ba52ed8e4e15b2975c76103714ba6876843aa5cf089495752e5844a15ba971c29720254b8638f86e2a5bf3b7c1318e78a5bb1fb43fc515f843e1c9c8af52dba1d606e496cc7630f5d4b5e06d8100a5ab06b47cc529da53a452a969c6b110794b460c981d0a59f03148c852cd831e064401552cb840a0cd415f52c98e961da2963c7ed0f9947560c991d4a58b063c0e852c3880a120a960c6f50dfa1b8a950c71507564a8295fc441257b182c24046458c8a1c3a95dc60b05554ae62e592b7a2021dc295ac7af0ffe15aa959c6c107114ac635b853d0dc54abe3908570a55b061c1c981b8a4db0eb493652ab81b20402954c705057d4a9e29b917b8e26104a304c7fd10461d2c3fb878901b218248bd884704ce040a952c7270ae544162af9104a547203c3d452a1842a02f494452398e4248e2924c21924914a7e10c838d249120e62b5883902e14a763bc87bca53743dc2b552998f121d1a94bc6b10882141a94ad0f306794a4e3618522a52308e4194528f896a148a271c67d0286138a946c4a724914a2e0a4833aa51343ac926810085d31af40cb82e907154a1e1508f12a50b0a8478a52838cc21b72940c18d0a0d49fe0f681fb02f549f60a4833ca4f716d493b5279882e167293bc05b04b146068c081b8a4eb075c1b7523b8e4e48ea939c6130c5949c62da8258a4df04fc0b8526d8e2a43aa935c1950a4149a63038480a4cf) (q (ReplayFast.packedGroup 6 0xc147758e9f1d6650a40af85e70bd646920afcc89191a115422b86112256469206fc043005a39c408d940b1d8a119c76b80130022441c3ea80df05ea0bf474f815f08ae13fc259862f2849057e2c885ef05e23a541b18cf681bf1f548838043005a39c408d940b1d8a119c76b8c8719160ffc00883ef283e326c0d481a5035a3ba4772815f02ce3acc65684570bde3a5404b8cf710821ca406f81e70eca1e7c3f9836d25a612ca656c4ff0a7632b42578e9f09ea0c4c5d5436d8c6e18e41b654298bba162c2d782f106ea4692a12c2f106c60dc4a1254278b661092a12ccf71d29502e14e940aa8470bc4a10c591051d507e88f9158a83b109c733541b8e46505e34f94158e0a18b2a08c371051d503e35b851a9d030efc1474cb3846e08cc17e830504c63a7c7598e81065632cc2c5825aa8170c2c0d5911f046d4ffe32893f58bee171a9cec5ef08ad4a769f68dbba56e08ca6b0c31305e20d8c1b88cf71cb9350e187913d035620cc3ab912899ef178c66cc29b239d334e195825a99931ae436f4cbf8b564c72659c2f5060a0bbc1958eb2994310349e084ae993f0cac1774c9ba37e4562647c6750dbd320605680af07113166210842900ba10f23d0c03f046d0eee11b83bb0f421dca3b6c0390066393216ac11d05f20b64a0c8236852331cc16a803f052231646408c9b191e328414f82fd023208dc3b787770f1e1d5c09b81af0eda32fc16c84c70c7232ca640cc811a860be417e8cd8990300fc6698d490616320262cc03f27ea3164640d29d280d31669fa803f1936323c650829f1992046411b86330ede1ddc3ba878f0eae203416c88010742195a148c2d518e631641488c8127ea0c7401f83d9193e1ddc3ab93ff0e060f6437d8cf70dba0f240d1813702323582640c03f1902350c17a940f2739350e8ab8c9f807e501a640cb7d1936323c64f811905fa097c11a87770eae350a62cc2d518e63164148cc9b191e0bf401f929d046e0a5c1484c5985aa31cc6408dbb27ea502c62c84691c1d316608c803f0c663164a0a823698b30f7462c9416a81711a46ab53f5a822334c1888d64a73b33dc17e8d6099ef11cc67b4dbb86320f6433483c685ab31cc5be83d91a9a329466e803b05fa046416a83251ad636ec9cd8d31052e08dc3bb8757026e068c9ce8dc5063219a41e4539d807631cc6a6811905fa32949cd8d31052e08dc31994149b7735345be8cdd05aa0c946b582fd0076501c6a68cdd02320bf401d87770eae04d40ac83db06c23196338831e85ab2df41ee82d504c24e7463242d582320bf401d941b1b8a36d416a8d831b76502c1174dbb82321dbc3bb878f0eae0b5c09b8639035e36bc2638dba85ab00ec17e8119283637145be93f507b64e6c69882350ede1ddc3c7875705aa04d413a816716420c646b5541b8c6608d416b94198f1e1dba9fad3f50ede08d29fad0fb0f1e4fd2a0bc03b282a08d296dc20b25b550561ec94138eee1dd43ab880d026e342c32b541185fe0bf46804cad823a32b26b0c4731ac1503e1ec81cb0db60f22656c63909651db61b2829188c232b2123cb7d07b20f7412382450eda1ca42ef8095052150361ec8b23164a0e4c52b540b85264e6c698540982ca01daa03c3dd046a08dc62ccc59058550161ca8b24a8070eb45a5540183460f129ffc1cb07894ff63be87bca7eb092c2bb82d6a7e7027497c883ea7bb43ec1264d7f885e109a639cc7326f535de00c80ca9933004c01080c8990311a46734c73a7e62df4640825f18e632646474c7396fa320412f80f927e600fc18282350eee1dd439f880d27ea35dc6bf8b7d007e03e412f8305046a1ddc39f93f50eae0c1401f810f27520f641ed8c731912046c320813705e6068c9e8c0130042033a6bfd3a9021e4f846394d7796fa00fc12f8305046a1ddc3ab93a91966046c6a1c13502ce32e2640d3f3007e350c9d48c811aee32cc6478c9f27ba4fdc6644d77993200fc9d483d907b64ff46bb93dd1afe190417682f527a14ff69d493f709a54f7618893fb0469326607c8b7d021e314c02793dc99032df41308c81191e043c6294c81a75232046598c9f19324fdc66493f986224fec41d53f787b20f6c9fc4c9987b20f6c1ee829f052e328464c8313051200841754c8196fa0984640831127ed32060878c80a7f3190418a82ec99033174644869b19014fde5be8261007e4ea462c8237021e4fec6394c59a7362df4130810f18b14fce9d482cf16fa32946d78cdd00764fcc9bd93f927f608d413093f6a7f718c49ba53f981f20b3c9f9803b16fa4e5c6e283151ad6097c11a87770e7e4fd49fbc10f18c94fd6027816300e14fce17a93f186224e5a89ec631227945462f185fe9a8745446a18c8f07d22df42d5826327e2314c1fd87b72202172a9f8c03f16fa16ac131914b0f6e44049f885c89a8745446a1803f16fa098c9e84d43a2a200fc5be85ab04c60f641ed83dd05ea0c4417582ed004218bc2c886410522350c9f9829704654fce1f493b30edd4546167915105ea4e5c1888cdca2a32df41319151046a00ec66e5151994a454463283dd27394fc631083dd021e0b228a8c77122021ddc39f8b7d0b56098c1ee804f006645429f7c2a1046533362d480510b9201d424f841096fb1c3437d8b7d19994fb62d486230b914fae03a93e9a3ba172262cc29718b1) (ReplayFast.packedGroup 6 0x34648f4805b19a60c8c6a9811d05ae1e4c3ab94519882513e01d8134a89b1714a2485a90b5615dc2d38315063238ec01d811b289604d43a887550f1e1dd411a826d2886507468c8d53196732cc8f4544b807605640b29443283a010c68c8d8900b6502c044810f191117162bb8e0d1c76046c01e920522961ed43ea84b109ea19c438586f90ab6170ca2685c5289551362ad8acea89718b45e154498e0e170c37c86a6a88f354c90b8d0c9ba7157c2b08d21242e374aa22d1a7009201daa21c55f0ac231ac90b8c56a883193c37c87070b861a7a688c55f0ac235c490b8d109913157c2b08c88a87f43ec39c543b84c609b462b54398cae00fc910543781460a329abc10f011133ee027935699270cac1764c41a852324c2ae85612876310451b8ceb19f638ec682943707da201c88086230b8d4a6e2ae8561014a116267dc5e10bc64a6c6724c41988233bc26384c919f611cc6704c41a852324c51b870b0df2156c2ae943919c2132c67d943d19ca14043168ceb0c4631042b28cf4a87b15742b09194a87315742b09438a87746546725439a32a118467254378abe15743188633286b33bc66c8cd4a86720442e3543188fa303a415c217105550be192824aa85b0d440b6923707c517ce2f985c6a85716ac2d48dd6a85311c4675512f809e44ba94dd2d319a1499e2d5804f04ce09328f7c5770ca93bae10c871b07ce45b490a4e69898a33ba71dc55f0ac216ac2d48ccf242e338a718c55f0ac216ac2d48d1b242e372a710c49d01b6085c94d81029c1b157c2b085ab0b52377e68b92171b41375e2af85611a46485c6eb4dc380b6023a67fc55f0ac234ac90b8de2998f004c8f74c858ab6157c60a849b182d28de6e19425099238847188a3719fe0594642941d1bbe136c2658e3b1c1a1594734846f198d104602a85ad082128fe3188a3f2251370e6e18eeb24cd509637c921d8e0e1a7a737c05d234d28de51b8dc3243a499a6fbc1cb0dbd28de6fb8e21146e39bc0ff81f11c6205ec26d941d1bbd37de90e8df7098a118c71d541d8abe158402e842d0845504607c82c2a43b4874710855f0aba1584229845100424cf62c884c2a43b15742b0921d232a331a969c55d0ac202bc2f78458a5771904178521d946e39bc0ff81f11c6205ec26d8ddf243a10b423b8dc2a5471b1c2a74a37946e3832933c4611bed28de38586f90ab618b451b8495092e290251bc55b0ac228d4070c4a1146d037606e80e10e51498e1b883c6a487157c2ae8cd8a43b157c2ae85610842108c2c4801908b1478e09a8a3fa43a195a51ec6e306321b72354c6a923c628f429b8a3ea3c714ac2988a42a3af038c95d4e698abe15742ad8c350ac2309c8ca8e68a39f08348dcce95082544ae8dc81309dcb13e43f187b69cdf39bc77242ab81c6182c1554eeb8aba15848ca8477198d3ba62ad855f0ac23ba44dd849513613ba6251855b0abe158424c8c269dcb3b942ad855f0ac23ba461384971c193ba677284a11c193b962ad855f0ac230ec61484951c193b5e73683e69d9f1c5c25391b11d2b48c43134e6f8e161be43164e6da4861eb2734c4411bed399e10c871b0d5a14a41d3936b1cbf4a8c3684e5da77a01e272dc433011d3586195836099b30fdc8ce4cb386460b5a656c311046932266559217192d314e02e8422939b021c16649c98d86067c1c447f380ce499a3c3c3bf23c51cc699e8a8a8d5327244e689ca88871c8c353440b8e3e1aa20d4c1e924c5037e18881a8816f08949a1402d805a037c05b8243862218c49fc865510661d5c05f9128834b015412640b781be18c4021802d016e06941509376816f037c05b8631008600b400887310486398418393768487004402180b70e621fcc06f863107fe100401680150026003c1f8824304661dbc3ba91070faa203425884d91cda136c73384270b16102a121cc5518a6110c2ce864919a6090c72d44438e6218c41f7858b0b4e1e1c22b8e6919120bd411b876f0faa201422184b29913169c2c58c5518a60bc417783630656475c72d8e5d04c60dfc73785af23491e1e31884ff09661f743ea8787105a102a643c5dd0c224692404c5b519a51fce021811b08e239aa398c29d052a398ca088e5c881744fc6b08e62816f037c31883ff0802010c01680130bbe164405b811d0236397c205876f0eea441c406865505ea0c341788e6306c60dc466c8e5c8817315462985910b12456417a830d060e0bc41778e631cc20dc41ba832b1cba396c14a82330487098c73785dd02bf18a48d240b781be057c2c885df0c620ffc021802d0026003c1f780b71cd20264205876f22b20bd40d2830d060e0bc41778e631cc20d8c1b8832b1cba396c14a91cf0466475c3c282430e61102e2c485df07de1f54402872909621364205941c816f02dc06f4783855e096205bc5df0c620fbc3c180b710091e0e3b7836d854220ea05bc02d02be162431883ff0086003c1f787d50962136421380b706da1ca205bc311016e507a1b6c40b08ce3b3a0afc0130086057c0d4c63126ea45620afc15f034b0bfc1888e5e82bf0bd42c8863107de0bc4177836307b217bc2f585e70bbe0c441838c551cba398467b832b0f06396c40485ab234a39ba06fc3ff0802010c01680130022003c7388c8d1912046c2338ed70542502c76280df0ede456465982f505fa)))) (q (q (ReplayFast.packedGroup 6 0x4c431f8117098509fe2b4840503fe156c2af81f10aba170c6dc8cb304fe31a421c817b02ca28a45158a2d09b636cc33484c7146214a46df427f9966157c2ae8b891b6618fc2618013151a016c2b484050b8609fc6928c9b1952043c219808c993700ec08b8c9a9a4b2a3402d8569080a170c0ac8e5a971332cc6dc8569080a157c2e184db023600ec13f8b892816361c69281671ade0c642198ba69a4b046c691c03b19352e26546805b19522e248d38569080a170c2194d1d8076447c11a4d1b860a2aaa68cc2a12539325e1828234984b010402d9356951b348c2e18c25192e345c5468c40992f170c620803f22961edc8808c971a4a30942b485790ab6157c2b085c30b8e34646048c150936347268cc6f90e0e136c69084c70d3d325e612855b0abe157464b8c130a4e305264bc525007e15a48a587bd0eb20fe4612855b0abe157426d8d2107ee467468684d7023218fc26180130036325c6848d1385fa4812684c4f5025a19c45d54c97823204c40ac8165011e315a612c569080a170c6128432991300048a54c258df21c1c2e18c89184a3492644cd350ad20fac20285790b864b4c684943d192e50a464485e30866132c2628d2b1a42046c26d86310afb15f42584c899a4a50f46444a8d951a1be438385c3184b132c34f4a8d8ad2157c0f881f91a4a51046958c250992325c0e78d21035a136c5464c25a87a346c2658d2508ba34725c4c041008632a24edc83b235a20fa13fc6f90e0e170c34f82fd060a0c2c17a85690aba15844ed8b891a2e361c6b78d5100b60cac66992430c820bbc17682550b1236cc010836306e20a9422c8d611a66369c0ac809d0bca09fc3c287e709f52e2637c87070b861a9c2b482fd06160bd438081f90992132c61286411712344c02d832b05da09541578388984b156c2af81f103f2358c6ad84db184a3554a1e81cf193a06b454f85651ab130962af855d0ac21404612847d1ab12e262658b890656349468c943d1a6b118c68d4d199a4a322623c8c969713190417780210996010c334914303e207e40e783ce93b70bf4182830b05ea00ec2ae85611afa348c6ca8d5f00b6490c320832b19a6095470c82ef05da1624152811b00420d8c1b884591a8237bc2f2809d06c209fc0ac87850eae515409845698b8615a462045c58abe15846ef45699bae15a4a2189db0b8a34424edc26d060a4ec400493d48b8b15a4a21816504da170c0f881ff02f60d0437c855b0e0e15744ee89db13aa1a7c338864f0cd2274473389e08ad3354c6e78d53171215e42e186231ba636242b482f506323104688803b04d64f1c11a45699aa634647068c890b8a16242b48d350c461c2c37c85c30c5a0a5c71d8cb29c1b354c68c86230e161be42e194291c1a18b41508e3b8ab615845988b7716d20bf4182849d288e34445b089990656021c1b04e0d9aa62e2468c8dd31b12016c0ff870705ea0c6418b833b04aa0a9415788411a69374e7068c890b8a162c6e94e0d9aa617142c4929b08be372a6e9d4291ba600eca054dd38abe157408b811b0986374a6a9c5610abe485ca0e8d171a3a354c087846b1911354e2b0855f242e347470692d31aa538363858203057e0b0a6a9c45f1a352e262e2858d0abe15842e18cff1aa62e2490b941d1a2e33fc6a9855f0aba3104269803d233a488c18094469aa7157c2ae86310c66374c8ce94469713170c6208cff00760c446a98d1104d62e226a9cd1900b633fc71d878f0622354c12a82af1a6a195441a8779052e383271dc82d19660c4432a4e0d8b8620ec62045c59cde34642e185c51c1a31022e2c5c318821714a2392431ba638ec688803b04d608d43bb87571bae376e08d93708b8b39bc68c805b03fe1c1c16785c50676096a2e2ce6f1a3247a493b8cb305fa17141528d1900b60abc69a8ddb191246ae02091a7821e02326edc03b1bb51716659803b05fa0a9468c85c519120abc69a8ddb852a025c11b876f220e1e3c13d857b1aa51716020803b05fa0c8c68c805b0b86373c087808902b210cc8d5943d19fe372c265845d1bb515e62e185a70b5616a42bc94431cde17146204e3b9cde38ea2e2c5ab0b5215e4a2185c50b4e3464706c2fd060a511c7068d108af309b42bc4e318986134a2bcc5ab0b5215e4a2385c50b860bf462045798df21c1c2e186a70df21c1c2e1869f19661714320830b0b5616a49218dd31966046ca1581650062171417a85790b4e157c2b09451242e469ca228e311a26012400d873919121ca4178809706e23422a28cd19289b0cac177801b19a538c62d585a92486374c08d942b02ca00c42e282f50af2169c2af8561242e469ca228d130092006c39c872905e20dc4684809d287a38c2a23c55f0ac2511a2e2c5a90b5617146eb544b84da08d2a24c01b04b5354e191832b1aa6046416b45c58b5216ac2e2944119fd38ee68c8e0d80b6334a659c5c3188117162d485ab0aee169c2af855d0b8a374c1fb919d099218fc71d8e0d098600f408b801b229648148d387b502ca34646358d530f1e32ca2e2d4490b5216ac2bb85a70b861714a2694511882046c01d81652886507468c91e906460cac6a982d728961e4c3ab813728ab068ca29c669079d51462e294530b5616a4a2185c3006609b411a87770eae1cfc03b800928a1514ea2485a90b5615dc2d385c3283a) (ReplayFast.packedGroup 6 0x13d460b545b833e0e2aa1fc06704b12706031943e8dcf16ac93386e70b9126de4db849513814eee37f86f7277551660cf81950799515e1b982f0a8ab131c275545180220064047544780b6016419f53ad801e4eb2a22c351156151060df80c6a87f0cc412d542b82ea13c295ac219256950a605081bf019d507e3d58795268150761bb828ea81717dc59941b382da077c0d953ef839603329eac54d01994f1e90a916d0f654ad638d92b50f6547768ee8074a777151c36e53b18242130a9d2cabb139e13d455b5387885e0174a13537d893a2da25a5d37d074e0e3c5a5537d96820e6c5ab537195622afc1ca8aae9e633ccc2308f30a693028c065533fa87e01d298cc21d03994c5e55e85fd16212b6e577839f15b54c4601e863324454c2602e8424a60f2c441d58aeca5e718cc08c82d8a57f2bbc1da8a4aa55b2afc52383ad15614a9e00c828c85ab18e416a51bb8072507a184c3092375346601c8d18a27b0c3c89e529d80764e1a94dc49d26314a3618293d4a4db083499f5139a6da44e264ec217193918d62958634a47f043c990522580724fba64bc03b192d102e1ec840aa40b0f5c9dd51fd81c64afa8d3c18d252d37a610b928c85370a6c6f447db80661f6a65fc267197d1db601f876ca33b0e849a45127841649b288fc20d254d0fee1f483fa8f671c6c3d950ef81d646ca737c55d21dd396e72d8e6f12560e4c4494e6f872a0eb44414e5b923625041d088849c7708ac1148e2b878e38761e78e1983260e2a706c045247d37a604b85e304f5377e28584569baf1a3c9884dd38b5e16c438747838b6a1e0a6dfc5a1274936262d091189abf150c6af4d638a7e4a92241c413262e120a6afc4b51ab3065428f4d5583e607ac0e74d538b6e10926a0c061040934d610e80e7040934961ad82569a273a344208e529a13342417e831120c134267d982ff1ef533368f3825b028e4892661c64505e132de2b080eb040921d6108816c90e721cc43a859c996718542ce4c9f8dfe43f264ec0d9094e43dc8d84c9b841a1c6c9794c7f8e36449a637c0ad0a26115a627c0a3051d313637b86ff0db9311e38e869e9827088486b934b171315749834a8d8ce21a9251fc6071d9d18d60c48634947308340db4767842e12749a34635841a06e2280c20b2559138640187b122d109fe01d8311147d04ae31982d680a7014c095827f197a132c23c8e2a84ff014c095827f0996111666184711c1109fe2b4812b0ab6157c0f881f90aba149413f84db039e111429a852f186911162ad855f0aba2a742938a9e84ff04ac02984c9196e11bc6ff412b80a613242b485c3287a132c0959363088a09fc6f4845d1bfd09fe26484cb26c61114620943d09b6138413f84fd88c6379a270c1ff0ab6157c0f8855d02f6138463781651472149c51d44e18ab6157c2ae8501186a14cc3348c38888b387426d84050876382413fc10f1dd104ae02984cb1c5650f46f7845d1c09014e2e180531881037626d937c80a709fc2b48a8d080a170c01e914b0f7a1d643bc80530c6a10cc06e92430c8213f408b811b09c204ac11a826b088a35e231bc31505dd13f6921803d22961edc88087b90fca15a42bc9205270613ec27e85c7045a37fc2b084df89362d6206ec569080a170c31a843300a6037413f803d22961ee43f287bd0eb2137c90284df151a016c2b482fd0ecd137e08b84df0c6d1d9e098876709f6356a3b3c4c709be358c00981ad011a043c64e463580a609fc3b386351abd1d9e0298a8d01ba016c13f8569007a452c3db91010f6a441c2ae85612486190470c811b240a0bd4182830b1afa36541958cd304aa0bbc176858927060a94010837108b208b46a0883f1bdd18de08d81191ab518d608c8d1289c304e409882f5022e046426f8d5b0c820bbc182832b1af1137e2af855d081318fc2614053951a03742b484050abe15742e1815900a618fc261801300b6396a029c27f007a452c3db910100a605862bc85c680a7014c3118e0480a7056406e827f0ad22a3402984db184a32dc2358dfe80a7102413f8569080a156c2af85c300a610cc60a4053807a452c3db910102c21ed43df8579081a0f54029855f0aba170c2e3860709361c5c20987f70f96120426f84411825137e20284328813149426740dd84fe15a401e914b0f7a1de43ac84050b8610e406e84090a4a133c2af855d07ee467426f8c7b1abe0bf4a2544df8aba18fc2af84c3022e0fdc8ce855b02ce059462f8c5b05fa04dc0d78d0918c60c645d3440981ba10242638e2b02ca31fa204c0dd0ad210142e1843904fe00f48a587b722021ef43a087b50faa1efc2ad855f09be059463b84db0236102460a44df8f7e00f42b48c7b04da33347024409842615e42a8816509ea171c63b8c47081a12c4303849b0e2e18d431b880b261103760f881ff02f615a420285c3087209fc01e914b0f7a1d043ac87b5151a1be42ad855f0e0e15742b08a291456289c51684091712326c06e8117023604646ad86410d4e11163388c9e81bb10241f5855102620374394820d0312111426f8c4f18f6386403984e1093a02d496444df8aa2137c26d8c4d0ece140a64dc1f103fe05ec2ad8a2d0ac2289c2ae8a2b0abe00f48a587bd0e821d6432784c70c7e130c63f811700e648140988669093a47f45184b898abe1574292852b099e)) (q (ReplayFast.packedGroup 6 0x1bfc37b86df02e6198c9dd914d25be54c48dc8945092a252a8a6c70d0dfe1c2c382921922994eee45288a72371490691d8500a3731bfc37b86df02e62f7e331920c8e630e4cab3463584da3b6a280d3bb01661bfc37b86010e0a0b1430e866b0d460d7ca6386df0dba311c1a08bfb2a320e3429285c30a8246e4ab6949707be1ebc3b185010e6218d49208bdeaad72d5463f8b76a3735634ab58717237155ae548956b17e156365f9958b98fe307aac4cedb04c23fe2ac1d5812b05561e55d91fb1561561658691fb15d956061349580ab073f641308ea8aaef18548bc9522a5bf55dc96f558184be39e2abfc495181d55f63358c46aaf70adc162557984da09847e5557784da09847fd4e45852e3912abad5712ae70a5c77c5285852e4a12ab8c04f224555be37b87052aa5448e019912304692f660c48c9a80f300cc03c4a8597b22a12aa5c2971d05401e14b90069fe701440278ff297ab19d42d24a7794ee2a045a6839d17a92feeaa58bfa947b1bfc37b8a3c9d2b1c5c74a556d97e612845f8556ba1be39b638c8e6d24a155a63c491d697b32f641ce8b5282f30884aa7817894ef29dc1d48393168529de52f839114ed559e0c392daaa331bfc37b83bf29d12feea8c8bfa9e770a8479d4b498dee493a53ecb4914d20e4453e5565802a008c0675563843208445164be1a1be307a280ca910a022f82ab0c4a118fd557e10c821110ed557623e8946a9d71bfc38294eaaab71c641f355598432554638d856b22da4c9a53dd55114f60e44533555782ca3e02aaac66b0d41554e33586a296930ea41c98b48aaa30ea41c98b46aa9f07ac0fd8114aa9b0fcc1f88434aa975464108820b13952fa65f48395075a29ea5f4cbe907262a9aaa4c12709a5551e35681890a621412aa2d31f0a9d549e0cc9526aa8707cc0fd80b121e155062a086dcaa7f11047a5553d80aa093a1cdc39907362a220dec12d037954ee24c8c30aa730c2c7d95537843215aaa3bc71b28ed54d629e86dcaa6707a42b941b3840e04b40d953bda77a01daa61c705298632ca034c41900d1545676d951521054a0e37f86f7250554c64a68495128d527637f8705293953b6a768a2caa5f2a145ec83a1180954b617c9060aa5740fc17f90a6aa5316dc2145527897a148aa92c64105dd548e075848caa43125c54c551f830e2842a8ec0e700d144b6019912caa3712e427755198432083410989c6aa2f2ebc5d58529175154560b18facaa2716dc210551181ce054403454fd827e04f45e554aba96a52aa96cc38f074a0e9c53f4bfb9442081c54243e38c8253f20dec3a507c64b640de4bf997f6128424b8bf8aa1f19cc626550d8bce1152444c92f11120e9447d550b8142027c1024989894612544c451538e1a1c2ca7894a122a554262f4828caa0f0b44985542ba61250aaa82c0ab04091e1e16d878703e60ceaa81c5e7231554061fb83f1099953fe0078019019d53f632584d2a9f724ec24a8932a9f30554325833e88bb3e5c22e8f9ca9ef07d41c554f58a924d822a5c54b26c153ce00c8424a9e317a414554ef80b2055aa76c49b144d52e62a194b8a9d7198c32654e98cee1b7aa73c22b067d316662c8432a9cb2334465859ca9c7475455754e184764d02a6fc38f155d537637b8705275d536e2d785dca9b3007421243e384160e941f154d78a8245da52dca5b14ae0e4c59154d58e1a1bfc3858705241a4534114822b299d296e1d2838f14b5534e19d833902a209620dbc713025a14dc0db45678ff6159aa68c6ff0e0a0b9ca67d4cf067d445e0f99116887313ac2648438a99f07cc1c554cd85b60e1a9ddc6772775532e113822b067153262f49436836f081c2b387fb0ff21d743b081b702d9531e37f86f707861b7a378c7ed0de1531601991230fb5530e20a94a89967186465954c185c60e1aa5fca69075a2deaa5ec017004a033aa5dc3b314b952e625d8d58a27744ec83b46658dfe1c1425b86650c9952de25b84ef09d6054c21254b587ee0fcc275464b84560fdc325859ca9672184431859c91af235446b859ca963070406754af82920d748ed54ad8dee1c1432f835b0d4552ae87a84f0a95312dc27554a7896e4492a52c2230ae9491e10c871b0a66491c1a7936aa94702fc280547784320e94a3b54a1814e0a32a4fc49518214b1e8d392c723f9527629181f309e5526e08d8d1ca9330eb4533549796be12545ac54958e3608442999247265d49ae2a2926aa9270dc4145549185b644c2a47c155067d523629a80bb1ea9522e37b87050d3d522624d8994a90f084c107898aa90b0174246548383d2147aa40c21d196d51fe29b83ad278d51f616d8786a8f707cc19f5241841a0e7492054778a6a51daa3cc71b28ef491c3d954758e2e15aaa39c13d02d951c629e8520a6ab1e541944071a6aa01c2a37c5a9277d477602891dd27cd51b61fe86790b4939760198e5ca8d7048c102546982aa0cf29eed3dd0edd519e00d808aa8cb028c746539fa73e1dca0d2c5ad0349515e0919456908b082c1d68844991f126c55d41dfa8b214820ebc371063906ee0dd81d70379076601d823282e71bfc37b8c8e82df05cc0ec816e836f077c0db499f976e267c24e8bc2931b26344c494638936262aa30c06304b52b664ef8aed06962b62a20c0a12881517e8b0833e97f7300c24a8bfaa8bb) (q (ReplayFast.packedGroup 6 0x38c9164d7b9afa35ec10255fb8ec21ea41ef55f98d0219fc2ce5211842a036c38c8607093e484293ec35d24f957de2a3856cabeb1a0c34f55f38e3a19a42ed94dd0c5957c634195ef882a45f4af6c1fb092157ae2ed8442abcb0854037924d0205578e20a843aab9f1874ae7848ea797174c9e548218e2e20829e5c5d901a137de38e86dc909310549944821842e129c2b547458c221c7c31680eb2bc643bc6fb95eb07e6184487e85610e3e188407c85b31a521d14410859f0d06446c42491a90d6e45460118456904308749e58821039e454436e53cba6321b7c8a8c6b521c9208636a81c30e1e13a410247459b7e1b1c0d193cb05221d142388d3a8e8b0a4401c8295012e03043a2882122a1578e0878df7abd603ac30890fd043a04546fb85610c22579438f862d1b12578a6fbc6fd0e3e18b43488df70db957ae30895e98e3e579e2ed862cabcb1c7c424870f0d6e45e2af1c0b30521578632d8c469c5b2df41318e2cabbf40e417f9090abbb139c0328426abb71a0c27844c18982148aaecc3bd2655575e392856cabab1084a8995d38b761c3aae8c227057d573e8e982be88474aa419f440989ae1024267406180c2108aae6c21521d5447601d8235223a04baae5d5bf091553662c794d8ab932c9c5a683a716c5571eae38b9707562ebaae3c3a307622fd2ae2c3f7099d570e46588cd00555706046805700ba12429b4c49f26d156fe213806121f950165919405166556f602e808cab770e9c38a8e5f265d56e62f58450ab6f19a4adac54d0dc956ce37f86f30c5956c62e885d701a1517e0aa8dd7224a50fca2f55af8cee1b92ac9c669188d55f62ea85cf01a14af68eb92bd0fa21e32155c2ab264d014e0298a36aadf088c9a14139844205f2099c139000a04caa97c5b3085e17729dbd3b7045d473e38b91ce97d32fa4a97556b844206440e65567829605f26a1c0371a8551c635b9470a9531a1ca544571844615c2a25c033289552e635d94b8a4d71adc93554698d1e51a2a1fc5bf287d46061e09180a2170fcc8854c878ac2321a965c3dd2595531ead19082a77719dc19052f9aa1a40928c4c61d0c220b1274ace9528e905ce0b9956ea04b4624418c46910613f6684382631fb13c8e812846908e23c8a812cf2708ee41d2800c45101613f7e12f8ffa82e74eec0b94e598026006c0474a3d852e40920b9d5670cee05cc51e8fdf0b5e16842ee417386be1bdc0b98a3d1cb2043c36382f528a2493ca869001292e462251ed56714793cf62ce94b311ae13d44684a3d8e0a05cc51e84312af939b6250849712b528f637b924f02e6021c51e852506821b1c17a86ff0c021c1497c85c30d3610bc36f94c7071a176408782c51cb23cf4ac98f072ad639b44648b5313d6231c27a91d129522d42736cc7f1cda299a79ec6c705ea1504ad590010f4220c641884711e794006786829705423bb48008f1a9e1b0a8414b8f0cab5b1dfc3d555a7853e569aad5c5e708a156a615082971e31569e15082971e1556961318f569e77188c79d55a395ee128457a54f9a9f24492ad0c015003a023aacfc05d1aa556767fc826321a1566e0ba8204ab3316bc30f5597882a375aacad0ab04c63f92ac9cfad217e400486955919fc6098c852557b82e248de91b83deaaeb016cab652878dfe1c14279922183e6147a647cc8f157944ce7f682632185400601e92210cb105ce38281730c5255f2773cee704da098480045b98b72095a5ffc4f517fd3eee7f282611d7d137e5b084df16bd3c1e14b92869df72d3463f8b5e9d1f2b9463f8af49cb30acc162417382e655ba723cee304c639ea0b9c1730d8e0bd407c86ff0dee55ec927866b0dbe0b1418982a505664364aba8e8f2ae63bec68984711cb23904723913310753bee17a8efb04c221047ae8fbb02ca04646914efb85ea098411b8f071df644ce3ba8633226555ce7818e4585423912781c2a104c255ca747d5891e0639544208e8e9e0711c433a8f0296d32ddc24a8b68aaeb0a9451e852506820bd4ac88d132aea2ac463f8abaaaeb0a84aba55918c3a563eac785fb191d563e57e84951619323e6478ab4950b11c422f8f4c94f729ec542558d8432083452554eda9da28baab8ca7d16a953ae79b829520293b9e73e82631dcd455e1308f049caf390c1318e568f43455c3d054e989ea30a2a5ec85f115613d4458417382e64eee38686ff0e161c148de92f98cee3f7e3828c469d630f0c0674bd586420cac18f46e382364be2332c03300e61e0411b41738dfe1bdc0b986650dbe132c37146658cee05cc1e183f117aa1bfc37b87050dba559426286a3062653acab841738dee1bfca74866b07862f540b986f70e0a1a8c189956529fe52f421a82c50c3a474433295289cff3f7c758826b04be39fa758d3bb1d613f7e134826d04c23f7a8c1c469230555c68e882c4aadb16e412c55678c3a0b12a8cc5b9056e09629ddc2631ce9490613193bea37300d49114bd582e60ff40b985d917a9453614b8fbc9d2718cc32b4bdf9d26098c7394a2b901a284e3188656928b251476182631ced2516130826d1fd119d6130957086df28b44f68a19142627ec1b78a2a8cc731fc50c45019d5a09847ed41738e1a1bfc38587050a0246f4160924102e60f0cab294bd0cc619d45ef46638a021bfc382870d0e1646f462341738c22) (ReplayFast.packedGroup 6 0x38bc6418e1f1c7e33f2628c199005530be617825c98730d7c0bf4c3786be1a8a617c5530ab2155c6178c26983b15642a98557184e133412e8653183a30be25a84d2983b15642a9895d12b6155c613842d0086113e25a94a9266613b437e868b03e643d42ce844f0a4513362ac8553181a097426684b50fa52ff6659848b092211240fd84f10b3913362ab8553099a30525fbc1f303f6327c29144cd84ba25bc26687050d0f1bfc242935d09dd13364b7841f07e60974329868703f643f45fb851119e6005420184cc97ef1a1c12e865309a6154c0a58a2d22324e8c6af954f152226ac05d8cbb19220594628468792de107c1f9825d0ca6154c27786fd0d0e25c487e8b878892252c2ce497183ea121c291496f89da13ac0fd8705092109762a98555170e25bc2ac8c2b0aae30d44b8825d0ca62fdc67c94c32bda13b25fbcb8717df15542a98c1897a308747eb4b87952e2e1c4dcc5570aaa26e461c4b8784ba2a7634184ef03d64d0a4d9d1510b3909762aa855704ba26cc54e8a9718712a764d9825d137326e42ab85550e4e17dc61b49b98aae15545fe856d249e486c29289b9153a0eb45c387610f52449a5c3c1e326c926ce5c3825d17a210542ac8555136630bc54bc7212bed26ce2ac8b8704ba2f4420a855524ba2a5c5fb83ad17de08944d981e30dda02ec29c92da97df156420a85550aea4abc61685f7185d2f469a181eb2bb52e1e12e872504ba15b4927921b2bee1494547c55503c61bb45f78c1d151e26a41d680bb25b509762aa85531832154c2aa896f0ab230ac2ab8c3507ee194c67c8dd726522f445c384b92986122c24881fb015203cc278802b04ba0ffc583823b08d234526ccc48b091a1c140fd84f29b27122c24686ff25fd362e28d851d0dfe4c026c2c19f252534e63908d389adb37d422d8dc09a7314f4a9994709a0752742454cf38d761afc2ce4cc58c2243f2660c6cd061a284a65ac4691b7931f64dd84a5187530c607584908fd301446a793c1081d1f4e2ab855318291796382848509e516c62d886870b3912a6157943e888f11a43118447095211b42f28d99098a367a2f2cd991bb112a62238c7d08dd111e2378469088e1794254846d186117962ab85531b6e36c43f484f68953111c311846f0ab2154c22f85e51c2e37b46798d4f0fae1f543e9882d095244f423880f91b2632ec0e587e1808a029406445e588de188c71187e10fca1f8c3ea8815105e353c2e385770caa0c446764447996a11bc2348447198a337a223c47108da111c2628cc0888f11b42378cb50ca6446421684470bca388a65ac4691b6e11b42628e28991703cc0154c7d98fa1f847118dd5196a385a63ec7bf0faa4e846a78dd0986338a470d8e230fd338f46a745e58fc21fa43ea87791a9e17942628c308bcb371c676444798f231f471184c50fc2322c63a409d8ab2155404e85e5088d33e62ac85550aae154c61a84151855331601d83111c461f843f487e30f7e1de441793a12c4608d49e18d9f1ada098c6814cb5a7421f0c8818d4e9863512c1888cf88ca736142d0865318621c9ca0b4c319b0a194c2d0881b0ab2155c2a98c270c22207e391862c90371c8cafa4653998a11bc6c28623196a16842bf85590aae154c329881b183e30ecaf18c30903701142ab881b0876522c05b93430e4a07b410f869f01924eb434180a52725206e60b87252be9194e2378d85198a32d4311846d08be38e46f8810f27de362c14f86cb061a45040518d390bc617fc40f881b101a440432985770b8d38e605291409c6b0174216808e996b11c471a87d51a9e32d4262846d198138d62ab85530fc213dc65d4d998b524e843df9432998b36142d08d9908e233126cccd850b4216042378e35034611b422f8e391bea4e040e58e1f19fa3664365827e9c6b361402285a1019e029422f8df49b0b160423785590aa611a46fc847108be329c6d293811b62353c3ee87d70faa1de43e9882d1b0a12a42fd883b19bd361607c8581270236c46c280cc9c47155c2a984f69bf311a42368dbc9bc302940654dc78622512a086c10d196d36160e58cdf227a36126a7c6310aaa155c2564c8b8c6215542ab8c8a9a07353c8cc8d14999702940154c8b8faa12b2237c46f08d2371a237cd031bf236fc6458de1199611bc7114de19b7e322c2d085590aae154c88c8e35085605946f0914f89f201443f087bf081d37e66fc8c8b1a06453c711ce231c6a38fe2ab855302ca13e4b108e3d8faa1f82237c46f098a38f26fcce3f1a0637e49d1962d1c46453e262961a9bf3010c2c0847108da117c6658e3d1bf202948bc8543229d58b62168de127424f04b10562b8fca1f0ab14c09f014a43f29d0c5590aae4e82b13c04308620232b12c7e509f1588e1358c96ac4315542ab811b095d587e393917eac3b0144207561b88da38f20c5d107013609f40c5872885af18e416b561980f6476ab0bc7170825585636585feac27129c24f8bb4a8f30864a3c56118cb6199c659560f87b61a14387539d815e4e72b03c0672c0d088e111856eac1b0f0c372560b8baa173c2ce5609802a008c06550dba1b60972b03c5bf08494c6e8d6823689e31a2c278437986f24c6ab02c64505d9190e32386430e1d580e2da825aac0318f431d870eabff1ae41c555fd842a0eac875522d80d601bc0bd8a3a9afb))))) (q (q (q (ReplayFast.packedGroup 6 0x117c6f9463b894e2bea2f2c47d09b630222b6c115134914fe26d938a89e7028c8a144e98942585a259c631096513360cc8128897709b43ed92b7270512269ee8232890f20848b6955a890b036496444478d0613aa20fc66d0cba167212ec3dd0c361c3a0f1c5b30841077612e81dd0996078a0eec44703ba194c8ca841e83c7575c0f1444f8a7e4992223c1e30a7637e20f1c48903ba15642aa8553185625744ad8557184e113c0f1841b19e6111c54c825d0d0612d4338931f23922ed40f98a35025a26fc28f419d833a3142237c0411995113e0ee85590aa6155c61386830ab2154c2ab8c270aaa4ccc615441f88e2107a223c1dd0ab215542a98c2b0a86111a225c14b2309111e6fc84890ab2154c0ee895d12b6155c61385551856111c88c80451abe113c20d8cf2888f15642a981dd0aaa30ac0ca848912ba256c2ab8c27039e355410e89a5240233cc6af441f88d2329a0f1c1dd0ab2154c60641dd83c609742d181dd0dea121c25f846f090a1bcc2238df90a1647246af8679083d111e22581e383ba1bd424394b5090a12ec25f846f088e1bdc3798553096a2e1c0f144878aae154c237848912ca259c242844703ba133498284490b3a1fa461d871f03ba133424286f304ba121c3768d58890f097426684850dde121a266c4890aae11bc2a9896512ce121422381dd0dee1bcc12e84cb098e078c224859d182a11bc0ee86f70aae154c20b8491086603ac2e88c7c891319b412e44878aa611bc5f48557153e2c0461e448583ba12142aa85570aa61c9461a448588de077437b85550aa657c460c446f8e4a0772223c65d04b9107e2a989bf152228b40968baa83c7122c4b890fc83bb09742b681dd03c618fc31d841f1b3210545f78bf709dd107e12e81e30c7e07742a8846f090a25ba0f1c48908960974244859f22fe161c2c0857f083e078c0ee856d0aa2154c28585130a2225bc2238971082a121c60f870909d2150c33c84a5040a26fc5488bab135608840968a2c8913077420f84cd0ada15442a98489096a25bc20a894a899b0fdc1fa83f31a05122665984bb17fa33cc2ce844921fa0804279870e883f078c0ee856d04ba15542a984c7083e25ba0f1c1dd0ada15542a981e3083e077412e86ed12dd107e20a8c1883c707740f184b51b15078e0ee856d03c607d4244930f083d078e22481dd04ba13340f186fd0dfe18f42488415090e00542c384030d0d121e1fa825d0b3a168c34341e383ba078c20a8491096a4a1a0f1c55104ba07740f184cd08920fd4243859d0b4637e2243c0150b0e100c6fc41e38c7e147c0f981f70bca58020eec56d04ba15542ab8553186a259c4b281dd03c630f433086b70ce632cc98184490b3a2a3c2a985570ada259c4b2825d03c630f433986610aaa30d40ee86b719664c0c224859d0aa207d410084870a3e374c3e989bb899210ca0f1c56d03c6154c2ab85f718751fa62a985570c32129460a89bb082e30c20f1c1dd0ada154c2ab896512ce155461a825d0c221fa40f18a9f297206544218c1d039e097430887e903ba37e48bf85d12231307630885530aae07b4547ca8f0921210e679859d089214820f1c1dd0ada154c2ab81e310862c0668585391b2d2a3e20b8c1493734d9c01d8119237d210e2a9855704ba15b42aa8c3503ba1bbe9a986ed899237e20eec56d0aa6155c2aa8c350a82150c61e8a9f03ba078e1da8b6c83bb09742b685530aae155461a85410a862a7c61e85250c9e1bbc0f181dd0dda1b44421876308e206e22b6c56d151e14ec54b89b8951f2c0407c856d0a4a445490d81eb03da494c29d8a97151d2c062b6825d0aaa131c29d896f249e10544d449bf84ba11a42658cde937b067c3618386837b0d440de49b18b6634a24b4c68322f91fa62cf862c89e71bf42728970883f08040fd85510e1e13cc1f9841f090e10542a9894b089633ca279c4f30a2a122a343c55108da1a1c387851119691a1e2348c4a899b186420f849088df580431f863b03fa13ba225c25d0b46194a223c7050d0e25ba12ec25d088e112c237844704ba1bd4266465388be11a46d244cd8a764c7c0f5856e897f1bdc37a95ee8977162c2c7841f17f911be223825d0ab2155c237853b0ada15bc3938225185212944d8446f88de111c12e86530a762a5ca80856d0ade4c1439381e903da089422491770922155c25d84a5182e25a493c44bb8aae26fc2fb89bc88df111c12e86f7089714ec2b64447888e112c26944478896307412e86530aae154c1fb8447096a259425d8cb30916142c26b444787ee112c60e84cd04ba111c32985570aa6105420b8965097632cc2ce844921fa07b40fd80eb097e35b42178b01245a31b422d8c6688973074266825d0ca6155c2a983f108de1fa420a841912ca12f425d83ff005632cc22580ef21f91fa61f885570aa612d44b284bd09760ffc2628cb31b2612442258c8a88df3074266844708de15642ab8c2f190610ac63a8c791c2e1fa46ea4c758aae154c60e84cd088e11bc6178c830856156464887d71a9e31d46e88051081e1f0c3f284f902ca33b2648c5570aa61f8c27b4c2f8ab2155c21684312652377470f8d4f0fae1f0420691370b4e49dc69344bf8aae154c42c89bb082a12fc5fe4c1d985e30742ac855312ba256c2ab8c27099a09742238653096a0ffc227842b1907) (ReplayFast.packedGroup 6 0x4c63189376816b02d482c400d88e204c426284b3001a416408d905b099b18c42d484db09621f5c3ea9101105a4ffa006d05920b6003482f8dbf1d3912ce09884cb06db11c4830413188e211e482e402d88e211e401680b5898a4172006c16502360fbc01b805109b60db42bb83d50f8e1d643a0800d026202d4039436d82ca046c01b805109b612c458987dc805b00b4238847920ba4164265811b099900b601685810bbe11c423c905d0996131474e905b20b241846df93a3085a0fbc08d863120be412c26d85a90af900b6238846708f22424238847920ba046c2388467099600b41b68e9d20a2416c8308dbf085a115c22a905f209613fc23d85a909b61b84259436d8996046c23884cc805b132c08d836d08e2100c01684cda0b634240b28d2286db11c42d1906108e2119c23c890907e210042c384cd0056012408d83ef006e0c441b691bb27b21dba266c3fd0b42168c2bf803708ce11e458a84cd20a6090e1219056899b006c08b845708aa13fc266847b029e109c343906520ce41a482785a909b63282370c6e10fad1a1e188836d0ede1dd43b887d5101a44042599063209a16a43434b15898a12f422b90548ddf11c482d905f02ca1bba589c7590e8204c405d8072921341748288ddf20b11bbe01b82a10fb609b43bb8e5d0eae1cfc05d8077001204c2370c7c108191a1e9fa86588bff0bfc18683111ef117862f082fd061641122f0cfa105f23dfa1f6c68524f90e8625091ce848f0e4c9284201830e0e840dc412b8256389c2368e00825704ac65c82471b22072c1f6412b87ba1bbc69f809700720a8437082010eee1d0c06080f907b204ac1238d910bc21dcc40e82c90c422c742ff420196fa07f410081ef03ee1a1c9128e3304be38b434d8d7a8ddf0f641ee93c908ce37aa370c2471b2204ac1ec94008d0f2c4c8ac45e187b20f742f185e11a7e4f246f543ed82560f6412383c51b21091e58a822f03de07dc1c68cf1048e1a1c1f681af0996389a343c4cb03a10fb61f6812b07b229b4537839128190fb61858cf0873706ac13f430f835e09fe9c792d9073629d2123ccf102560f641ed83dd1c660c3c01d827f0d0e501c3b787750ef22034365913d172a24245c88b7f1c2a4ea46ae81190c660d94123427f99e238cc187838d162a08bc38186fb0d8e1b8413f83ed0ddd09fe381838d0df61b843638cf11c662c541178cb9035609fc377c4c51c291a1e678838d02560f640f781f7272232e2124c5ab25f9091e1238d3e825733c40958d5d275238541248e270d0e36440d7811b05ea2df40fe820103de07dc01d81370eaa1d5c3ba8833198238cc9fb8d7b04be0a7c9b34687825635749d48249062e1342124c12b1aba1bec38482490d0e364418986a28d0f0924719812b1aba4ea470a82f50d0e1b2c67883ed8c620fb2343ccb9049238cc0958d5d275238546a18cf087db00ec32b8d0f280d092658a84cb045d04ae1ec83dd025634fc9e4939b1bd6119c65c412b8256364414f8b7d07b20f6c1ee8365162e1a1c59a412b970e32e4678803b05ea2df41ec83dd22b21dbc0958d3f27920a2c1448deb0bbe02541f68bef04920c64719412b85ea2e1c65c91590ede1e3c1508cf1023200ec5be80971082178c5f783191c660924377812a970f33c408c803b05ea0f645c38bef063238cc319941310752fbe1678be98ce20c725c3d39b052e34fa58ec6c7078d09263c7863302322014394824902552c562348e0096270c446784b0180a658023f7c64505e51f3e05f92da83b71104358818d234e141c3f781db0f9e120254fc4d71bbe134a54cc63102364e62547c2b504b128d61b982f2820b08740e840ff81fe076c08240e181c2290424b8a3481c312540704a858e2a062429892da937f036c9b449718a4e1104283c41325ba141a4b7c6bd2981259612b82550b124a9a4aec289014e54124a5c6850d4d23162c4859105e2534a0b7c16f1183084497842d7823a0b5a45ec11d28320b5a45cc47708e2430a3f4d19708e211a47a047d3857e0b12376ca852192119c7a9467984525742339d12521d919866eb943f28d10b4e1ee87270c261c3a122c3db029a51ac11fc685067508f696681cc845f0f6c33c8673047a0a449ef803919ba08fc6a69397062208bc590423f96fa0f6c17e823f16420b4c168823b048a22f49db423f87b60f7458982d1162908f614882f522b21bb46a6823d0232337211ec76f00724f7c1ed823f11820f7458a8b7d0e5208f4556423f8dda353433c8b7d07ba0b4c1928d6b0cc2360c18c8cdd0522371401d93df10761dbc11f88b90ddf08ec44b423f96fa0f743948245047e2aa2330c67906ca198469846ed99ba0bd411783db07b24e9c6d7811b18e607f438483dd05860b146da92ef09de2cf43768b3a845f0f6c1ec93a71b5e046c6398b7d03fa1c241ee822f04760b0c1628db525de13bc58f8b1d0ddb13d4691422f87b60f649d38daf07de2df4639803927be046c1ee822f0ede1ca41228aa88cf32df41ec83db07ba19e466e829100764f7c1508b17118a08ec12286ed05ea08bc3b787290232046c6a693a71b5d1bb614882a119ba0f6459182fd27e11a1e11d8aae8cf30f641ed8b350ce70a84148466187b2474c9cd8da308ce3292329c5ab0b9118fe2508b668c7b157c2b0842b03c511162228e09287a)) (q (ReplayFast.packedGroup 6 0x734487c1f302f923ee47d8343121d22b648e89572a9a021c42b88ad093a0d24a3c49338ce2480a497c3f107ea409248ec3f307ea2474a918856923b37a4698896a91ef021caa648e38e2a0f82439c5970b0a164c2c6887312c625b435695ba919302e496d48a783f21c3a451c2a11e51221e342833890a3064c1c14813994a32822cdc59b2172119c7a0459b88c2166a244c5ad0911166e23b8f4c803f2144aa68887121e166c45188c90b0a55342c685dd1146229c014801f004a164c00b881306be21c403788530582570c473828d04760a5c7e348c99192229c466c2611ffd232613688a69147553445388c91c8d221eaa688a7110e228c464826b1dc523261fa8ed507e63b44aa685850b1a1774698955d1db5228e428835b1d59221e428835b1027553444388a707e60fd483f907d0a0248642498813128d221e13488a6899f134c36d84ce90a3553447d88a7045a23323f6c30727a51f3617f92228f971bf437986a28e8f1c74aa945478b5a54f229ec6fd0dbd110629392c687ef0fdc22083f307ea548a220c8f71286110449b8541114511062a394fb126624ec47b89430a7a238c293844123fa4b1c3e687cb123a1fb43fb8747110e475413992bc8e8f20f437489688a8f23dc4a192e707ef14f41648d4d0a8e24ec428893f042e14f447183f507ee232405e92ab19821d1c13a87cb123a47f467845478a8e214447b8943114624dc6988d43126624ec24c892e9abb085c080493f894e127449f8d4d9a6224ca6a1c3f51a624d144994d3f8bb610ca69cd0f7082534c61f983f519b917fe01283f1002e0fd406790248a7b14f446482c10bf624fa2f0c5ff0bc1349e199825a9a470bf474b4d1589ea20e2685c1a30a9d340e136915699fb3b9c367894499f311848654ced87e25712451c3f507ee503a29ec8a3127621442498933093214f449789429997009400b80ca8a7b332c451893b10a2124c49984990a7a009400b92a5110e032405d85391ea9332e451893b0a8f151c4a188f78bfa2322451c8a3126e332c47b87130a82250a47bc851092624cc24c8ccb0a4a085c47b8ced082523de42880bd1191228e2498933088221440128593002e0fd446480cb114602f4116829f052e17f447b8f331e223a044a14ccb892624cc4288499004a005c1fa9345126e332c44380c9291933b63fe874b25ad076e29381da925f2144012801707ea48e469c8887019224dc05d953e90571a0ca5a453d8a7a553449745718e4215c229ec93f10a2124c499849f01b601ac8f98ced128614f449b882b127648e444382090882040c91792689057085c081874b0ffa46c429286692a0114f61fa83f724d61adc443851b0a4a14f449d80bb105533b649f849319da24ca249c61d092533b60358ced2ade24ea678cd85126d33b606d849f042e040c3a587fd23621d9c88f8525126e332c443449387e60fd407a849299bf07cc0f581d099bb18442454ccb832a4c32660d2d72532475a65dc21b03a108fe16d823e9973176c40d4cb586ba47b20ebc1d70641329e10d932c994b0eb413f4ca184fe4b649ca4c9fa1120c0c8534c9186b65242566c49b15e116ee2938acc8a2b16ec3418d2889ab145426a4c8b8c22567a56ac351068e2b52641c3f308364f8c4dd4c7d8d1e53e263ccfb505fe3df263ac307060642b2636c68526a1319e38e86a698a3123c3284c4b8942129424b89b4987b26649be8b7697ff288c5ff8c0295fb2bf424e8b0c9877114c8124c358dc230be093912498570c149e94c29829e26ea613c6832a35307638286f70d4d1136077844c9833196c333859c97fb00fc9e640ed87ba03b4056820497ef053c2774bef91723d5c45c84691e892e76342833e9733142c2a74b918a9e142c2694b87aa4e153a5bfc3f30836529c2ce4afb89322bea59ac0eb01ca1152226c44d21f92c7605b956f01112c5e3089528962b1a0c3534b1381d633124ddc68309dd25a6106852b082514162da8806890709a475d41e585822e8405b8b9f09420b045d0808713fe26ec05b8b9f09061c5c109856b0ffa208c0f28ac512d214142e1932924662e62282c2c11742021c4ff89bb016e2e7c24181e50a0a2b124b4c42f0a0b09ac868448384261c5c34284f5173605542778dd725f625a42558405085e2e745cc95930936181c5d193470a521ab43fb84830fd6078428241e585822e8405b8b9f1376094c04389ff00d62c4c4e084a104261c5c2b588390fee079409f87cb173625a45cc8dd70c0e4b0a589c2c1174202dc5cf84a1210526ee04389ff158a01ac1608ba1171647a4876922b06c20d3409e85bd0c3602dc5cf8717137620e424d8c31173126ee05b8b9f010e27fc27a86a5173626ec2754909883e57d2403c14928c11bbe559899300de27b2370c68f291d1a1e20a8c308ce705a49eb4265809e0992328c673242d17ce13181a484cb09949d5400d88ee11c400690468afb17ac2888456899b1754afc44b3815e17bc1464243ac4a1f0a098c01908a502d628895b8805b136c2d483eb0c62133400483d50f861efc3e0880d1022201c2f98650801b11c47bd8471005a004400680b50262100c2d0905e8263417c215904a816b02d42e18471001a412c21686ef1d3902d623c846708e200b400880b5006e02cc20185a3048602bc8308d091e0e04c2121c0370485) (q (ReplayFast.packedGroup 6 0x149490986d18da20c04327831f11750a9e06983d70456089c11d82a7117e1b841f688d110c2155c989496381a6256615282c48a63236c11582290706064c43e8531075a231a298c0d312b214c411d889492b323a445f4531844e08ac7e682291f7e0e0c0c983850d5620ac1b188c7112a234c43e83490a622a14439803905fe4c6c67b48e98456089c114838507061bf4a3d48af852e3efa44cc227045209847df48558692482c48b484f8ce2206a3d6c35b0ecf08ac11388868e9f19a435241db8e2e181c3a792d681a7213c06981db0ece1eb442a849d10951eb643282c11152126c459476781a6213c3b3884b058222542fd88b28ecf1d9c06988a08ecf1d9c42780d30f5a076a42dc0f905991eb642a80db0e3608a444a839112d24a223b3c0d3109e1d9c1c688e9113d1d9e42780d303b61eb442a80db0e3608ac1138229264e4a243d780b30ffe216c309889f057e20ac0fa88af2bfe1d9c45a485b84523c1c46c485590ca22a23d6c86504561eb49248855123e20ac4ac852b0a52222c8c0896090ab11e44df47ad871a23a414f88c283b7034c42d88b081a7216c427822b044e08a40ed8613057e034c0fa81fb10aa25ac44c88d5127208544d1874b0f5a258c4bb95ff124e0e441ef834106920cdc48b49a3845204044b4c0b31e0d22664b58855044e08a442781db0c260afc069821712d21c6c44c8c7f082656043fe806b2489226616082290046005444c80c71e0e14d443e48998a4a089c1148613057e1c6c069889903da07d42cc85870b2a163c4d194b316924a24059925896930e3465d49a384523c1c059928912f30e340e84969909e076c160822910aa25a44634975852e40aa4b6d5a51e0125ae42a884f03b60b04426822912d3582478348598a66492242ac84f03b60b0442d896910b20b04432849510a925a642788650946216c24c895a92cf57fc1e249638e2a57f24a8c71f0c59239639195e683b7216c427896303b623944b985fb11a923961c6859510ca008c22a8227059a03a433c895112ce043cab292df03961a6c62688e492cf08a478388c72492118c23c8f4a92c7216c427886512c6257c24a897292c7216c42788651cd9076e00b884f11d21654432802308aa216c2cc8587044e163c1148015059a03a433c87050c02258c96f810f204a3c1c201842d119e236446388d51186021cace87191e7a076c99988d292c71654427886500461154166895101d219e437f86f70d361b7c4724951844e560c4a8810f12af36fc812495192a2089c7ec82271fbd254611385c304d63f6249ac93910de13d449a48f1845608a470c48ef9e7a5652476c21106aa165a441c88310fa0e4c461488387220ea444148eb8452391245bc22b044e08a40f981f5084507a6115822903d207b445b838a91d308ac1148383070a07d445bc6ff0cf1216e4278227045222dc42d48e19a06395a46ecefd04c2392242dc8dd10ca2a5c470885b12be24f446c897901b6126495048e591c223642fe897891c317ec2fb88da91bb03a45a48678916f184c15f81ed0ae922661aa95e490cb03d430e8678909f0b14432884f12a12196427889911ba2384ab2960903964d844779249113255940e5960926c223bc01185950a66149c47888ed0e8a1154935484f913222dc42795652c12072c95288ef092a23a43a285fd11e1213e42788ef25de0b0a427c8b70452128c24a884f11ca23a4877925b082a219447584f52509254645b894384523c1a46fd5652b4d226645b8297045222dcad382c311ba08a41138fbf021e3a14130889891bb22dc470839107560e8c46f88f1128623724a6c5db22fd252625089478a6a4922415c19f1055250e1158229077e483a49fc22524bd24ce30b82be925f005cabe91bc924719a42a6960c85cb0b941c5491d802e043cab54913802e19a437e93cb188d240e1c383830bda50da47dc2190936181c2cb48f7802e1c8c2ed91e091cf0abc16248d7941217e450548ad8b56098c2e5488d8d021702444c03d023644ac8a5487980860232439c7151cbe0f82438c0170d7a1b04b054863879e0e0a42bcf3525aa428a429c20d041608244d1482b845608a4361838a8b3703d407582c28b2f1c6476b4593852e402a2c6c723275d0fc638d83f08b0b1c74aaa44e18e460b22249c68506790fde0c4852f07521f3a1fac2112ab50fce24a844087e31384a9b40c9905a284a012c53723f5007e1de92d0802f005c01283f107ea007c8a0859a80530d14a70401799da20ac01480c9002e161427a8870802f005c064894d07e6005c064892f07ee24cc2c68d312a610fce064892f016614942c289511266124c42983f70b1a0fcc1fa849b2a46251a2c6c525249231fc444891d11f5124e64e91b111ce1ff4249874b25ae251a2c2c017129a03260648857105600a42c284f510f217ec4314585802e215c4ba85970b0a164c2c685fb11ad215e1f883f31a7d032647b8ccb125d005e2a4892f004a005c05b80c88bff0eb4542402987ee00a42ff88570a4a24cc2a192031206193c43948578a9a17fa014d56f12ce24cc481892f0a4a165c014885712760bbc48988ad071e0e944919181111924ee1ae8c6c90af259c48180b30a4a25b41d388ad122624744468857129124760e38cb4915b22b44a44857875a2474aa68957010e4c9442b49378436) (ReplayFast.packedGroup 6 0x31c2445c1dd1c15220e0ee8e0690ef077469e486f83ba32ba436c1dd1bc921760ee8dfc90ab0774708485183ba3732425c1dd1c0503c600b82a501a603c21f1c58b07c520f61fc9182901f55dc61841bd842206f23cfc5e922a51e762c594b6836f0ecc0db479b84da5312034c0f300d11e2e2fe89528dd7553c0bd4595892a14cc4b04571a2be1ba41f9821d07a60a9c0698977127216543d587a70efe1e24375895b0ae2475a375c5c301a60074113801521de3f5c217806b011e0fb448b823b069209c2374c3f307a60a9c0e593610bfa25da2cac2a7071a1c543cd4571845a09d448283bd124d11061f984410046089c1149141052e15ae7e282611d1911064a183f387e6457c46a43f3854e0e341f98441264e231a220c0d30456089c37088bf047616642c385950b1e1e9c3c48d7d119e184434394e487e70fcc153838d01a6234445f823b028619f4463932706924d543d543f3918e158c1e98441054e0e348fd853311b50f4e153838d01a60f4c298854b0e8a0fcc13a88c711aa233c10c93270e36182c07187af055a1ffc11d88bf088212542b54441802e08ac11386e10b32161c2ca858f07da3cf21f9c5310e8a152c1159181054e0e3406982271236249c48f82190c16038c156823b12161b8449083f32aa213d41f6886c87e708ac8c087450a96203a1e9c0d3054a0b0c1159181054e0f0c1c680d30a961d141e983f30882231c15588ce88830a9c2a58745078608b41e943f3854e0e3406989271272256c1a791d70f161e243ce87a70f360f7c374927487a70a9c1c680d3120a23d415588fc854f034c15284410ae20fcc13a82a710ee0b0a153c2a707a648e445886eb01a615c41f982750452110480984951096258c15383d30e8a22a2375c0d30ae20fcc13a82290882128c80943f387a60a9c4b183f30e8a14c21f9c3d3054e1654011845524d615c406988cf11a60fcc91c88d48ae314c4115822907a6483c2b889290bf6230a2b8c22b04520f4c9078441054e008c2ca854b0e8a249c22a880f123649ac492852724911106153822b04520f4c9078531088248e43cf857107221bac3a2880e8ae314c415383d3088248e42b889390e8a1254498480f924e125448f479f854e0f4c220923911aa14c4250849511b21d144674441888208ac11483d3241e230c29880f90046089c3cf83651fa2003478e9141225e3a723cfc2a707a61e7c2208229044e3f1401191411d1a098444a44418bf60a7c15383d3247214c41158229241e034c01185951186236446a874508aa233c935844111a51e7e2a681d28f1b03ac87e46eb925212844934571927a128449c436b8456089c09e813f113a1b8445542a7854e214443e42a7854e0f4c1b5923b12c50dae1b58023002a2174426436b81f208ac11483d3241e008c00a80c706d6569c461436b907a203c1b582a710de06242aa80d3041203641e983d70ae21cd40f388550f4e1e343cf88bf2b9a0f7c8b286eb064a211a2b8c22b044e220c45f86e111a204fc2b84883827a15c62b88860907b21bc15383d3107a234a437c0f910dd215606980d907ae08ac11387350f4e0f7c1a08886907b1c84958480f81f2008c00a80c710aa231a1b5c36b07260e74463436b845608a41e9920f1106246a156d327231e0ab2153c851054e08ac11483d3241e220c46342a790a2235443e820d045608a41e9920f1186061c40782270a620a9c7e6836b10fa0f4c0698227118e4c9c3d787a70f4a1e246be88cf12c62c4c21f883d11a614d42a08fe6907b14ac41e42a7918e225499382a70f5d221617f863326ed203e442822b04520f4c90780d3054a089c46388d5112a0b0c16288830e363efc3cd889904761e9c74288bf0f121b848eb880f21de233a442c22b04520f4c90788851236220c437822904560f4c9078877113d2216442839d0452559405f8f0a90ef08a443b488590de22440698959045608a41e9920f01a6161c113858f110a220c993924b1a5a3efc3d3888f0f121adc43d91d704be098c44c888b200a406474290ef085e321a437c01500462176063885490a308a446f43d387a617f442848558452569a428c3d3045608a44a0885507220ea449588511125215642a885d07a6034c11488b510de08ec48c88e9125609d443bc8991d0a043cad3486f87a6089c11488ae90ab034c15294108da307746c646afaabe24e4109886e8a63034c15282c287a70f4c35780d3054a21f416180d3054a53d416243d38a62034c15285990b0e1654113858f118e236c44a88c311aa1c541ca8219264e1eac3d3875d0f12258c16183d31afa233c8778fe30da21054a7246d1803a089c2c78427101e251421586d0901f005c00e858f084e16642c38595044e10bc04388ee87a703e43c480d304560074113858f045208ec45f86e107a622648eb82631d0a233c80c8d7f21dd0f4e00b822b044e034c11d88bf0dc223542a985990b0e16542c782a907a619ec19f8339027605241a088611e7a44bc0b847a9894634e23cdc22b044e43ac1f0932704220d04458885510ed1abe29881a31cb6236c4b486ae8da311a47f046af8456231c46188d50e2a449c35781870a6e1ebc3d387a90ec61e6c4078a390da246724b4c8db0a62068c72d80d3054a08ac46388c30e2a449c35787af0f4e1ea43b1879b101e46744b182c326c2)))) (q (q (ReplayFast.packedGroup 6 0x27241c384b303aa361264ec0b926452166251885899371a0c3514c87a5721f6a638c13f2859243e10d890f24b110260ca840898331c9487e81ed2229304e370842897d3005444a4bdf817617fa5cec7ad02f52d260328d40960317642e9859c8e9b02ec3a64a858cd21c744614a398a6613a251ac0b9251126fe49381ce93671bcc37f88710c5903ce079802a93470ea49244977894251da4b5c0c5263125a610d81f3039a258e06180c50f5925862a181951975256e25a931f0a82445a4acd43f091e581a4aac49f28c5254e2d080450856100a4a6c30704d6195468782309287465405280451c1a032c8c98543020900060008009026925062ea88711256068249ec7050dee1a8249cc53b0ae607ac98f4935806250222dbc5b72ba524c61a79476802f005c60c44cd802e1332484c0171211107e00b841e88df005c237492d802e26ca421c017108524ae00b8cf28b63005c2d8419d802e067211ec017047924a600b92ce924f005c9664925802e4f2a490c0172af9247e00b95f89233005c94a4917802e584248ac0172b61244600b960a921b005c79e490b802e550a47ec017298523d600b8cb291e7005ca6a48f1802e304a46dc01726bd234e00b934a8323005c0c848cf802e4d3216ec01705b9231e00b91d0917f005c9064891802e4522440c017235121ce00b919081a3005c068484d802e43ca3d6c01721e11abe00b90f48057005c015459d802e16722cac13f0e363452286c6470a1a130a2b7c017223617b420f43d3899213aa0d6c03b1109005606982a5058600540af81ad0692231a19bc6830ce21a8a0d6c15f0ade06b419b8015054e0e3406982a5058a231c1e9859510fa05cc10583df0f561e9c3ca8789268235f446888cf0d0e232a19bc2a7077a0efc415887d11b6234c4638275a24e17fc3d787a508ce49820d6c0150ade057c153838d01a60a9445d8345058a0b0c46383d310fa082c1ef87ab0f4e1e543c480291afa234446790ef082a232a00ac56f02be08ac00e8227002a22fc35788bb035a0cdc905886106a6258c13a884d011201bc73a456f8ade034c11d86af82be1eb445f45998e4625322cac2a707a60f2a2b7c0d30476057c1158227117e06b4443427587a60f1415341ad86ba16620afc27502be0d7c0d642758a6209d4087887284eb034c13a823b0add09d60d6822b044e482c0af82a701a6165413a8295121622441de882b110116562988227045216547de82690d5e043c2b745958a6208a4130825f1d06043c1508f088adf089c11482970add057e11681ad0456089c0af920b11e6165447a415f845208ac15380d3054a0b0c16283d3078a0f3caff81f90d720f640af82a701a60a9416182c507a60f3c435c71f0c5a1c14ac941ad835a16643b380d3044e08a4435822d229a08ec47948eb8a56326a448c2a712160efc48c4881921a22042ff8914866f034c152822b044e163c1148336835b034c15282c301a60a940118015035a0b141e980ce90e7089c11482970d5e0984134914c8d5f089c1148e8304be39ca0d6c0d3054a1abc0d692ef05891abe00e82270452005435788eb011e21cc14b82a11e12097c77c487381a60a94153831919720b12357c22704523c0a0d6c0d3054a0b140d682a7071a034c00e858f04521abc94287ad126a21cc11d834907be1eac3d385db0f2a1e2421393411afa43bc4aa41ad852e06b22ccc0d3054a1664161486b912221ac1a988f291230d341a2886690e721ac48884f5122d06b600e8015123e022408781ad11fa166606982a50b320f4c16241ad802a007448f8089035a1494087887301a60a9411482c525de224411d826320621eb447889349123089c114856f85423be20d6c91f0226043c06982a5044e08a42b78921058a0f4c4928fc71f8a3be47ae8565035a2242492c0d3045208ec1318f731e321eb40d688809243089c114903304c63f2248fc2270452246eabc8bde8b33005c06982a5054e0b142cc822b0b0e089c1b083c5079e1a14a6a833f03fe102a47cc2112af521ce11582270dc223e41b08015003a089c43948f9844e007400a88f910e739fc439808891f3034c15282a70632206c1624337866e534c0f986fd071523c6153838d122e244443584f523f516560698227045208ec1a4914c8883021c9d143f38ce2135a1e9c3d307e61654220801d002a023c47885db0e460a9c31686ff29160c6445548f1802a007404785db10e7043c47e46ab951a0f1a2b8c5db0d06110a220c595021e16541f9822d0ae2110447e4571810e0d7c47c4441843a05f42b88595010e08741e98441054e08ac2c781f30296073c69490ef0d562fa41e346ab8a4a0a9c1c683bd11e223e435587cb0c9e24b4a4f834f10e523f6113822911fa09ac12f8f05052a3f2a47ec2270452229c14a8fbd04c64032453cefd04c63cb20fbc1f7114d1e2eaa791848dd308ac1138b9c8b2b0f4c22083f30f16176c391917f054e089c114957303961ba42ca8ee691df11b4773478b87e60f4c3c543e38b060f8a471c3ab11c523a65be8b0091bf00ec65648c38d6e5502243c219090d1e7e159879e8f3b19fc3ce48ab9c760a9a172c19705c908fe1ad823e9153048c51a44c1828e5862169c55b05a506660cc84c0913f19fcaf0489981460de2226c615089907760ee8ce8912707746d5488f83ba) (ReplayFast.packedGroup 6 0x1e04734803d09fa156c2b081650002280c5038a09147e01ca3c0c03d0f021ede0b28a988f0300f42af8ce319d6014426d840f09ee126c5dd453f8df21c1c34f8c4102ca14fa01ac03d03fe1be40f88707006a1a7c338817b0adb1edc50040358ed6080c0f88035016615b408a803d0ab61e045d589ab06be28b40378af48f0300f427e855f18fe2e5c3bec35f0cc72fb427a8a188adb02cc01e82030ab6157c0f880fb022a26ac4d3899b09ea0d7c4be40358ed60f543be82030ab607c42b080350f0211f4331856c8f0332c46c48dac8cc715742b08d89232a369a1eac03d0ab6157c2b08ba5181a0d7c6044035806a452c3de8741007a1e843be80510ab6157c2b083d50f02198c0b2860b18123032305c60b19d611f467247b7807a156c2af8ba709ea2eaa331c5610cc6289a3c0c15910b601ca1eac03522961ef43a0876b0efa01440ff81f107aa05ec2ad855f0ac2198c65643d5806a452c3da87bf007a4f4c13080510ab6059403783d509ea2eac4d5835b0582476466743d58d3600f42af8ba7134e0f541ad82c10aee47649118d2a8cc713f42ad8a2d00e61274331477d9ada080c0ff855b0abe07c46e7877d1ada1e046d0855d0ac2465422d8dca8f0335b42d091191b9e080c0ff855b0abe07c43beccab022a03ec4d589a709ea05ec4be476b83e207fc66b8c5f040607e43b58c711af51dae019803d0ed635bc3be873d0eaa1e049f28d788f0313f426284448efb00cc27e8445040607fc0f881f919aa3444028807301f235ec6ba8ee9098a136c6bc476b807a13f422292271af2131c9218d811b22351a2d6c03304c233ea29fc03d146e014c3c0944a89f705a469e440d8c624eca19ec03d18d2488c64642778abe157462d8cd918ed00f601e833d0f6e34bc13b863d09a509de3db8ce30622378a01ec7b71a62360c6858277007a1edc51b853f191a0c4462a41319aa2202468b403d84ee342c6b5833d1b06136c3db803d1a5a16b4098847d081e012402884fa826300f42ae8561081a0c446678ce502622022206c7b70aba158420681311bf516b66518cea89f7202462b440d8f6e00f450e8d67191a34ac29f8809146d09de3e187e51a1635dc6c187b71a5a09dc6828c8d02ca13ea13bc40d007a0bd4188863118aa09dc6b08cce84ef014401987c70ef21df43e283eb0b5a09843b5824d0466177c1528277292633426bbcd831aed342e6858cf498c700cc631914a9b070cf43db8d2f1ad336fc2694d2f8f6e5092651c7b71945342e3db83111c6d328e1888e1298c7466c66a47818f0233523dbc7b71ae2328c6548d0b146e014c13185790b9620643bc92248f6f342c0298a3718c600ec8a587b7220222b2651c40d09fa11140e586db05ea0f3a631c03d0d363102206cd691b0610346b48053146e098c6318d711b0e2ff41508297194634bc279c04109e535c627e84cb0889318e6b88c63061631526b8cd691ae236546c1c30b188135c66b48a37081a014c133856909fa11142658c41126a1d043de83fb0616361a6b4c40d1a171a6c01e4cdb89fa11142658db8881b10346ce830b1a091036186840c99ab00cc027826100ed10361888cda867b13f422284ab098e34c201ec03d067a10346c0488980420a3a206c31119ad00f601e86f90e0e1a9a01ec33d0aba157c50e8d4719b235e466b81f9040607fc0f88d7b023613f422287070ac2132c9a88d6f007a22249c38d7109b6452c3da87b90f7e1f543f284b109ee15dc20684951ae9222627e84450ab615746388d0b1111287617e82cf067a335c620869b1a590cf66c184fd088a364c2638a1d067a097c182855f0ac2365c90b8cef09b6338a50ec33d069e0d4c1a081ff0abe07c40be8a1c93b30a0c1c4433d9b260c142af856106821c1c0ff89d9067a485c27e8445098e33542658cf519de338c67084db160a17f45fe4cd589fa111436d8d6893b3335402984fd088a131c1a081ff0abe07c42b0817d1b2e485c915830519ea33bc6718c5509b605a44ec4d97860a333a66ac34105ea13f422281ff0e0e08e419e8d93098e0c1417b8c4119ea33bc66a864105de132c00d8ce11b1a00fc67193db1ad5364e18283071a093646180921e9ad335a466b830319b535a6182830b1ad136362af85610b6610a26c5cd8b06a60d3c50c4d8b93ae0d445724d3d840607fc0f881f91a79360e1828cf49aff16d42ee4d7783fe07c40bd4d6d8abe15840f14c5798f6315c63b8d6b89b644da6a6cd4d1659267e2ad8561133d35365978529166534c62ae855f1a5a33646988cee9a8718f46714d4185fe3a4a69fcda725a634ca69ecd7b18f6058c67a4c7182ca059c62f46f1847250ea305d2d3052e3342284c03b248113761088c70855b038c30582ac88ff136c23e84dd08fe1bc42844d3980320232698c3111c4934b66968d0505fe3352696c31105fa359a68ac73f1269343e0ff855b03e215840b2817b01c115a602780510ad1340e0078d7699e718c43198cf19b66490c6a844fd99e211b427e4cf18aba15848ca846d08f232c2288c53318fd135628884d499db149c2744ce98e0a1bdc30c8615199719bc3514cc180220064055808902ee566a65dc04125ed30e60438c388cdf19bc32f859c996731f4657d43f1bad32b665685db1813302427a8a26995b176c6064ca5838a024a650c19f0d86)) (q (ReplayFast.packedGroup 6 0x3a40f8497d8ce20c824aec2712b5a45a2497cc312b81220657b898715ea30c456648358b6252aa3f7c35923c91f9e1b891608f8f231c3dfc0f1057d1ece15784b28f03018c02f81f08efb07d48c990e50c2a1242137c05104de058c01880768ed70df40f8463f892e18fa3accd9b05fe35223aac3430f651d46385873d96c217dc5b1470f86221e82385c5fb0bfa308a383c45508a617ac28f430985fa00ec9c28309106a1de464b47018d1e0554a2f8c350056233c0cd81f0806b00d45a446f9806a32ea2dbc0350b6d1bc601a8cc08adf00d42b74673806a24ba32ac0352c0903b601a80ec8c8b00d46534643806a257231ec0350fdd097601a825c848b00d412245c5806a330a2c6c0352a1515e601a86428adb00d4b004569806a57522b0c03521b5157e01a92348abb00d4b07455b806a33322a8c0351a6914fe01a8dd289fb00d48de440b806a102a27dc0350c8911fe01a910a888b00d49964121806a0482212c0352595104601a90f8857b00d415e4407806a479a1eac035227109de01a91a484cb00d44404205806a446a0ffc03522c507e601a870e83e300d41024181806a190c9d84161923e1a8a098c04126ad01ce01a8b490849014e01a85e90add00f623e840e806f0c641e74035806a11a401a80371bce50f423b8cb0806f118401ac03d006a36fc37c8037243900f66dc8037006a1be42af87070aba15840298c531b4201cc351869f0122396401e835b2456345c0c081311452283c4eb84db047636cc0b089fa83031be401b87070abe156c02980730d3e00d4351803d06b648ac68b8e59012215846298da10aba30545e68af509b608ec6d98b8302c3130c16081358b16160c2ee413186b60d041ea84fd0abe1df427a8af3179608ec5c082c1190a31fa01ec03d0ad901ce0ff81f102fa00dc029807302b215842af803518a636846e48cf3189200f42ae834109a633842558cf1026a2ea45d38ba502622e5a09ac1ff03e24dba098c6550e36046401e84fd0aa220b4419878f0eae0b64099818d07261ac423f947880e700f437c855b0e0e30dc5d5405380a600dc6e48cf3006a00f437c855b0e0e15840398bb50d461a7c1ad9387245604c46d040739b5a00dc6e48cf3006a00f40398da100ba363451b8655105e4404311816080e7014c23e8da725a634cc01e80371b9233cc2f183eb0caa20b441988050fce101c27b4053806e1be438386a30b1a36b402984950ac200d437c80370e0e1a7c9c38da10d463724679803d00e60d6c91581319a2e10443e18099901a1952039c03d0abe158450184f51761014e01a803d0ab615841af8087092a267cb09899c806f35c401b8ce10d36026201bccdb0ce235c401b8ca9287a369c27e8445098e36cc01a803d0df2157c38385610d4e4e1c6d084db176211f46d6403789fa11142638d711b6600d401e855f0ac2336c6708037013219c49c3869b1b4235bc26d8167140900de27e8445098e35c46d98ce1023600dc03983ef007a07fc0f8815902fa04d43a887550faa1dd43948131146e014c13182348263012466d84fd088a131c6b88db3006a15849c38da101ba01540984099946e15e4029803d0a1101ce04c80971a7d00d627e844500e600d40c08c68806b01cc63d803504ee323201ac03f00e600d463d803d09fa11142638c7722961ef43ac8ddb18a90606265807318f614fc6464073806a0d0413281ff03e20604134803d0ab6157c2b084fb02d24f4c2b48dc903f228ec0398a328ad300d4134803d27a64d642d680090ad201449c48a371a86171227dc265006a09a40198341007a38dc11a87770eae13ec67a800126b1182e318943884cb13f422284cb006a09a401e93d31b7213f422284c7006a09a4019803d09964f4c01e8db304ca338439e87551bb5099613286730b890cf659293c7165d00d601a8e0508e232f4a1e845f1bdd080e3b8910127cd00d63b58035040609de327853f18d200fc26984ab04ee18cc19e453f807a13f422284c518aa31dc01d8631023614fc25884db18d6510c31e8a370af21bc49df453f807a13f4222855b0aba1f743ea8759105a44a450981a32545080e27e8445191a132c6348c8d007a4f4c34d8a370de2014a0fcc03d09fa111426284cb1c4a341408d84db0066059409a8cff0ea61cec66a4073892a384a01ac76b006a00f438086f903f21c1c101835b0a7e193c039869f0c5e18cc31885d30c1605942d6870b1ab63484115831319a63494580801b13b20bca385c55f0aba490c26194491a19182e2af855d286914fe29f82030c161a6c2ed8d0f1c25182e37c8707277114fe620869b1a0901ce37c87070c9e1a7c2c6853f0c7a00f401993770caa20b441987bf0e7e0b3427e844501f213140398ce31a1e373a039c03300a201cc0b2860b19de136c207453f807a46e4019870a840700f429f869b0bb600cc3c087c7040633cc385c655106a1de411a826124ae1712101c69b0bb61f1c019803d22964f4c3d092230f7218bc3198631101a196400a8b010d8e0b14101829f1b1e490c6a542038e161c0410181ff03e207e41e38283057e0e2c0bd8d608f8f00f46e493d30f420984695829711ce35123c0c5c30c7a1e047098d0f1a091e0627e84450f0218c42628dff1a1e33ba3c0c033007a13f422281ff03e2195441688330f7e1d5c39f87e702f6) (q (ReplayFast.packedGroup 6 0x20f46c482c109662b0405285d50b9e32b4314815f1882081413b84691b9532b616084b30bb6362414b8cac95830a5c4518fc520360984560483d852e0a7c2ea85db0e4602a41608629022234dc41e822723b249c4342855d001e1e0451d8941271a06fc2018dd1202534de9cd8d3708be34ea6e5c2971f82401c81083070ce920f641e80a905820dbc87785db01f24bbc6e58dd30556362422f8fea9ba7362422f8ec69b9703e46e582ab1b123fb26e5cd891d9120f61fc82c106de43bc2ed80f925de11a441e82ab1b953746a148469201d373e02280ce9b973fb42308ff485570a5c33a8261055536d61e783cb06261b0a698d4ff084d32b62348e8695832bc456084612579228e14b8e8c8cc70a5c743447d852e3a221b7c10f01510a2e5e48f228153176c0af8db52a9e0a2c2ea85cf0c5618a4160836f11460dbc6e885db02be36d48c6828b0baa173c31480a886df176c2ea8dd11b9e0a2c5a48db51c8a3c1c0af81a9231a553c2e7862b0c520b0407c92ef250a576c6e9869504ee34c43398dcb125608742a8931902f649c41e38cad0cc60bd423e956306de059433a8f649ba737446e78db52a9e576c145928525de39142ed8d9f23b609a46d74dd18bb6057c6da918d05162f448cf8dcb0d0a1a545e48d9e9b9f176c0af8db503524634aa7828b0b9e509c21085510d06372a054c69504ee372c620821d01520452451cd9f23b6228a6e6c5eb0d8922761a5889c9b97175431586291ae2569a6dacdbf0516366678384691e19057e0af88a49b2f1eb40be48a3979215742f5868885170b04314862b096608a42ea85cf11461a54698828b0bda07e44ab918c91470b04314862b09662c4c54485d50b9e176c6da954f25de476caed8d9723b22f244518dbd1b5d365e114855d0bda1a22544c2290b9e176c6cb84210d0628ea53fcd9914fe29d41cf8a8899671a3c65981ff28bd37266cf82691c891a261ed859d0d1213eca694dc784421baa6e2c2611e0137061508f529b7b36f413082a11df936f61508e489b730a7c6dbc2a11e4136d625989569b4b36947984db3958e0aae5728af515e22b041d182aa9b6302ac0154daf95ea275c27a8af29b5b2c3caac8aee9b570f641b8820504ee0c726d3c0ab11a5369623390969993135c5c883bf1991368e0a28da18c7a0c726cfc2a1052e3c226cec29f128909fe6cc827e8a1b14342694d9b84a200aa53fc391075629fa6ccc3a9076a0e745ee4d9785160a242c494f29b2b1c7c36f4d938ada13ec18f4d8f87460ebc1d88a889b1b4fa403c4d2b83f607b40be4d259a5634926c3ca3b078d360e055941c9b030dc41768591189d15868e190e70ac1355e1e78d57079535ee29f85dc95d3275427a8ae89af31b0435e8b009aef173c2ea9565147609941e64d758b6a1e046664d718b9e28ec13283ca9adf0e2c35e8d2c8ac316d42b04d6d85b60f2a51fca3f03f135ae38286f70d4530be61791309acf16cc2784d3187b207e40ff8d309ac31af41c54cff99fe190a6adc91f0d3d355e189838a9253030c4944d51823e2efa361c6c328b5352e2c680ce9a93183420f94dc9a0b00646824d47806a109a6a2c21d039d349e36a8d269a870f2c0b983c499eb0a9406981bf018a33d269fd48b183a19bc1b04d3d8e3a157269ac359251534ce203825a980b0ccc0fc4c0198023012698c6bd0b39300651284f5180134be27381f085d30ba41c58d2d8d821672695cef51c82059c72a4d278db207e2692cef51c91024e0e58092948b17f4522468d86ee06fc1e546898d1a1a242ce4d21854a034c1ee828106ee1eb40f84d17808a032a686c4a11a19186e15280d30c36185c688c41f2915343e2f581f89a1b128c4db4d0b8d261a640fc4d058042055a67fc37703e1198e3318bf099f719243624cf587ba1eb44ce4bdb854e03446684a87950e0e745ed4cf384360732678c0b9150133be888902499d73344673c6fd0b09339605080c699c70a9c38f89150dbd33860c994cc99b716f46934cd79d42555c8374cd5814252c2668c66b199f1c7436f4ccd84b6249c42681f09987249c0824cc18e3606f265ec6fd0de61a82642ccbd190a2a0265ec3ab07522a5265dc1c7038207c2658d2bf07520eac5294cab860a4e22654c15703e1329e10d9104994741cc1888f8097972f2c8534c97923e0992646c56d0b3932161da8bf498f705dc0ba858c98f305dc0ba81f098ef0cac9da4c71809e16ac9f54c6b8b1a032a634c92703e1317e088810903e1316e02b948498af034436e4c558ce2514a624c053083d3106495845885f71eb417d4c15982a264a28fc19d0a3d30de0b98264986b047c0ab4c1596b212745af4c0d9f1613147c74c09ac5613da5f6c7090df61a8a5e6c41f02c12f2e1888f98977f13ec1774bb386e20bca5d8ce0f1aae06b46734ba98d922d8a5c1c1cf0795250600d801d0032173c4a04b8197822efc24d8bb296930a5c1508f0e959b18a4a6d44598bd6116254cd37b0abd25761a4823b12b928fe495818094770f6443881f8946f0f1c81a437b86f607c2519cc7906220bf48334a2994520c1417b8f7a94533e2417e9036944f0bf41829038943b3c0412f8f2694332eb45d2849b1755284e0cd8a0f832e00aa501d07502ce3e8a4fdc14d025127661ed814903e1269e70e8384933f0874222499d8442) (ReplayFast.packedGroup 6 0x2fa441280b3021206fc06180c503960a440f8884d06c20c6426b482586de46345e88d110c5217542e78277104a4092688c72301522fa4316860d0c1e34426e6c723079e0f2c18c8c8b282d0dbe1b78dbf1c16198c9d185a30e461a7a1b7c36f0796382ca2880a917d2322c391810f1c1d322e39186290d2a28ea26acc8b0c590dbe9778e0b28a2042c0878113068202a45f487231c1e18a42ea869b0d2a28ec2e783c706260dbc877949709aa576c6aa8a3f8a4a3bea26ad497176228fc269436f8e4602a49c389b116260dbc4dd84d5045f08bc148846b176113560fc857909aa3732707c62d22fe4be2657ccaf0dc1382e0548be91c0d3826056802a9c0f1c8c2ed8e058c5a380e3078d489c030b8c17383609bff57d426489ba9883096400c8c409bfb089408a4dfb9faa098c838429d853a0a4c78b4df983e602c44264a739b1e29bc1d58a729beb02b46544a4f8a4e14d45274df3873a29ba6ccc5331b3137c61c0812305e529b61c883a914d937be80b82951e7137b61ed884d005607c4091833e9bd753ac14e82931e2937a6977854e9bcf0a9c03d80810479379613690929bc704f447c4ddf810e10f26eec2ef1c552ba65748aea960b2c144f084f5161d374e26b84d30386143c2a74ca9882232a269ac3cf07960b6c69a4db3960e14bc5284d998a7229426bbc0431c692d26058892703360f2a156c23b055923ce48f8a3a85570f640f8415fa13642cc82193111f3d02a60af80a905821c8c31694c90c1e183408782ab287e188407c88f3169237446c68d9904ce05646bb4d99854e2d246e88d8d04ce173440890fb197e0c8c69f4c83854e005c36f48f381521c8c316860f22fe34c40af8663055623cc6418c5f037e315434f48f382be02a416087230c5a5324307860d22fe34c433182ab1b6602a4391862d0c1e45fc698815f0222043c33182ab1b3206fc6ee80a90e4618b40af82ab021e0444698917f0c1e36640df88f29b67374c6d981bf1bbd36ce6d98dd9078d377e05482ab0582198c0af8d310e4645fc316860d0c1e53246e98ddd879e376634f83191839374e37f8dd3039637563348df69ba701146a194291b671bfc0888c5f006a0e2c214822b02aa34fa6ccc43d00e523ce05487230c5a05cc0af82c12992198c155943f1a86315439186a10b4a0d84a6888f29b1b0a7c14b90189aef16ac6c64071806601c26a9c10f02fd15a68bf85689a631bec386862c995b05ec641c065029610a25a4c297053e3efa51ec60f0c1a1c8c160943f02260174645952901062c5465c8a3d0b0e0a9c63e831906c128f6386866f0e0234fa331c6f52829190e09084d286df139c269415f81520b04155943f0c4203e432187050dee1bfc386860d0c1e18441b7954f0cc655cc72295a72b52057c2e688170e7e01e40ac8c1d0d3e0c641b086e91a91057e15580a90ad2057c484466386de553c32186110c1a1bdc38282ab01520b0411495090032354ca94843d0d3e168c641436f8c861844307870d0dee1c1405482c1055650fc0898c8b00ba021c041842d2a520dbcad38c1d0d3e0c641b08cb30b0e1c02321c0a9103d15462c4842888fb35dc85242ab81521c8c31682c10aa25324088870d055611f4ab6800f0f020a5c14f9429202111f605487230c5a0b042a894c9055628f4087847d0c4203e414b803318e23f0a155c62101520b0487787230c5a18342a8810f299203e4321918b0556228c14b8dd28c8753246e5918b052e117c81345518c8602a4391862d0582188407c85511692542400c956d0cc60a8477f8d311c9d198e1508f488aa3188405482c10e4618b432181a92a9e1c3437f80f90cc616e4ab680190aa2542472295a72b52350c1c5832b1b3e436413491dc8cc7188405482c10c8603e433184b31c8a56a4ab990d923b9198e1508663195a117c1558e50995b0aac7294663995a3d5a321c0a905821c8c316810b0226183c38687051b32198c0218b490452542432186a68cc7366416086629b334bbc05482c10e4618b4aba870521de18846cc86a71bb23c1cad482a11b66569c18c8dd49bb3010c160810b0226183c38682292a12190e3218d4928a136666cc82c106dd375614b8ef91dda3c6c13193ed256e237a6d9c29705423c6477c85a90b8e098c4088db321f6021c2a3832306c1374e22f8e8a9ba30a5c14f8e849b970a5c81642ab80660aaa6bbc469213534ee75d8d3788d23ad2698c03318e3099c6384cad88be3d3a560c0512245190e114807b02ea07c432180ab141d2a2614f8f36928301ec0c8883d94260f2a3cec29f1e691c0e2c084548cc72d241b7c4b320490aae13691dc81530b04054836f0556254c3818d3712a60a5c259810f0c5250fc14f85cf0bb61c8c07c84691f82403c33182610cea0bd4977901d15ea159480f81cb1aee1a0c698470385820aac25980a906de254ca1f829f052e176c80d8fc5021e228c13092ef15ca2bd4239924885570dbc16085cf0bb61c8c0548b13084253643148a8905561c0c2f8879d12210aae3918629151204442ed85cf08421a0ca139387287e0a7c14b80f9006a13f44a081c1037e4d8474282ab1f7d0dbe16085d50b9e02a4877883d06de0294113823923b231045be868509f90dbe05485db107a36241b790ef058212cc5608cad1a6f11a41174cad81f202a42ed90ef06de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ac40bc8be90582273c3918515088a18a493d85d50bb6173ca28906f06962ab4342855d0d1224642f580430515111605482ad1562273c2108be90e46145422c8351088a2aaa22cc06b1bc6252c556442181520ab426a845901520ab421084d5810e2aca210c2ad01522acc15680a915620d044e7821107be1e9c3c489410f561d74089806b17d20b0405b807d0106158426a835b0841158655d89cf156e4e9493744d5939e0d045588361155a378c42793a4855b0ab40bc82c109aa1d643808221050e25742b0892c8e0313542ed80a90e022572496c269125925763ac84d50b9e17543148723055a05e40548be9058241b475082611faa4764a1f855d21de310422f906a925b097c73b475981520b0403584d50b86176c3ac92ef24f60fb44ae475989aa36fc26a85db021e0ab40548b4d13da0d547914701969a0d544f644d5855a05e426a86478c8e09ac1348ec28c8f41c41368ea089ab0ab439181790582135493b86810d4d13566fd826b04be3fa2210c3db0e010ab659c92ef06ba05e40548be90582135469f86290bb60ab42e785db0442191c9ad84208c8f1a6c2ed80f9233e02cc6c48647125a31cc3ac46479626176c2e785d50c8d34fe0bc82c1015235c44a2943f0559135659c92ef06ba02a4160806b010e13542e1895c89ab0b0404392ef01521354156d0ef05591356043872309a931860cb88d296731c8c1a080a917d20b0469f86290baa176c34a85cf25de2ce41b08cb307b61574339892b16be2d8c5ae89570a5228fa59ccd3f25de176c16080a906b63184156cb4d16362ce45af82ad16b1318669f80a917d243bc58985cf0baa05e417a84590bb618a407c892d0c8f191c13b495793da2d7c27a8b5a925b2df433a8c608c8f24ac2f5892d08ae45e432380192a9e26ec213445981522fa42e785db0baa18a439182c1021e514470a8361196615744d8892b21de11644ab4e15858202a42ed806b25de170c1ad895c9b432c94599947f14ad06de4f68b6316be06dc52f4d878e4631726b8c43b287e251269fc72301522fa469f86850d3e18b4306860f083d34fe39180a917d2317631689678c1a183c69f41ef986a0c7a0bcc0a902f207bc4628e128a2b02a44628514928302a41608da1155123162ed8ab28a2b02a497784430d064e920cfc967079d05e60f7819f02f20a1e5be825f18b905e670a86290e4605e40548be9050e1a143398d86850f067c70a817903de0b048ec95830b9e176c2ea862901522fa41438921192e099410285910d064bbca4b90ef0a2a109c007801b080638c2143c5cf0bb618a439180a917d20f3c1e3821d032628ec34192ef1a8e35c20cfce1503de05e40cf82870e120f649a883c6850f36fc04081130b9e1754314872301522fa41438921192e099410285910d06365c01088c31c610a1e160927b07da020408581130baa18a439180a917d225041e381f110e223cc6cb8d51050e38aa0cfc5cf0bb61754314872301522fa41608e59033e1a143448a3b1189067e2ed80a9033e0f645be83c7078a152c3a2949704be35ca0cfc5db1cb2042c08985cf0baa18a40548be91c2e248464b82650d0632a40cf83c5040a070c9034e178e460f3c1e3819314761a0c6544e1583de384e3918dcd983a18b26d0c239287e35f48778ab49aa7043c7914c5d96fa098462e4183ab0611a40c18ea29993423c1368eac907b249c41e4b2d9e5e11e484a417983de0b043918b2d0c52173c0bc855d0d0a534c18b87ca8517043c812417985162cb40f7866b01522fa41df85db0c521c8c3a38bed0d0633246a98179044202046cb80211b41332697782c123b233226d1d39f046d0a2e977828a9ae343bca4b4cc98152332267fcab1139e0d2c5564cc995662c6c5af8b3916b627b45e4823b09ea3f6a4aecb4d15662c6c5af895d167123de134825f1cf50a2e33881ef165a0a2c6a980a90e4608843148be917da1a8c3e584cd11ee0f2c9b7831d2a9e0dc46df8cc90be123de1de8da302f90a2e39181ef066e19c41608b2d23b2173c2ed85d50c521c8c0f780a917d22fb435187cb099a0a2c1e5819f19fe100c007842721de525cac193a511ed33fe26b80a90a4a37a428a949717923bea28ac4491625067e160811302161454a288e5921de53bc6548cff033e114c2f8428b97da0ef41458bb188060c74009863c8517135c0e5828a965b07bc0548be90e461116222862c91ef2aec5588abf139e2ab46cc834b278d1116306860f0cde24f21b7d50f06dd101e5be8406867b2cbc5968a570a560cf21b7d283117d07be0f780a917d20dbc6e6871f06be0f14645889f0c5a506c33388be845f227ca0d866711ed07be6e6836f25de1c7c0548be9088a0d840b98319062657a44a885d50d2a35c45d8949703de02a458990ef045e3f5c0598e0d052108be6bb822e9c232cbc1f88b249c1715346fb4dcd86de0f0c0548be9088a0d8410e80a917d2258c08781910a9a073a222c3db0d0a19cc623889f0da6199c45f8d3c86df0dbc222835f079d34460df8c5e888b0dbc0548be906be0f1c2228963a30a258caa744458442042c0ba8444947f2d347758b5e904b2d8c5a68a5f0bfe2d721b7c36f01522fa46e6436f843a20941b78e0b068202a46888d8925de06a45e881cf292e28fa412c0a917d220946e64e0f8a86114a412c21d0152) (ReplayFast.packedGroup 6 0x28cc1d947358eaa1cd2481c31d274e134a378c0a70de1233626984d70a86130a427c0111a71206e1a98b9e9027204c1a8834f13b9204e5038355159d202e1aa8a008a43148c26285208eab11b43aa47ef9b162b1a3adc54f0a1e134a3acd4cb12311d5683a8473210913be2bc84ee8e8b325c00b8bec8e6b41e423490848e03048c0f846898b9e1c8c2668cca8cfb1c8c35046739c020e122dcc37f063d16de4908d948a1b143426b4569874e2afa2a5d27b28d226c226ac92104ed11665998569164911165a59404884311144f5417182e252ec5ab40e393d627d422280e287673684597439594be2d8c5af947f16990e3e7f182611d750d9e30985b885830c741df82f2851702b422942598f020962139c6cb1dc108be06180c5005507361e7899f078d05be6eb895682970d541a489e681c7116426a9478815302a40a5838d01c62ac414581cd07662afc1b383db071a2fa40b7822f1556064ca6f41cd8152038c558814b071a273c0e68abf06ce038c05481cd157e2ac41608aa90296152c3a28abb156a09cc555838f06a22abc8b491d50cfa1e9a139c0a901c62ac40e68abf0a962aec38d821105160f6c0a5838d17d209cc1f3834119d61a14339427381c602a40e68abf1562084414587af0f4e1e244a08273027e2adc1ad9468839b0a2c05480e315620b040a5838d074e0eb41ca8aab148e2abc10e819305b6240c0e6428b81c602a40a58ab105160ecc55f838d06ce02a40a5842105150ece110838d17d20e9c1d683951556291c55783d9032625a42db4367948e0e4c55786b9074a1a24555427381520b040718aa902961d1455a91d7240a09cc1b394e2851702a40718ab30e4602a45f485db18b9038e97780e2845f052462f8cf282df052448e87ee81c702a414580e302960e342b08b25169a02a40a58be90bb605bc52e83b3045e2d5a344c6771b2919f613995688b6f317c9984421871a108228ac393280505be0b780e28517052c1c680a917d20a2c28a89210cd2365228ac0e3029602a428a81710b6e0e342b0451581c6052c1c680a908432fa4210428b82960e3414586692b261bf46ca428b81c6052c0548be9051614540d345b7966615a61d68a568ac30d7c4be4515871a1086210896923091086110810f1bcd0a2e071814b071a0b040548087087652bca1f8e7f05164b7c1af816f0842204c2b28ca11bd23b9a0b7c08701522fa44b140e3a5de02a407185151699038e071862b02960e340548be90a2a05bc2b48561071a173c4908d9519061a440ff8a768ad30d541a785d50b9e2f6c4f2456182de1d14071814b071a145431480a917d224846ca869b040a525c6b9416f8a2a052c05481a701c6052c1c680a917d205bc1aa834f069211144f289e710e233820b7c51501c602a45af862b0c52052c0548be902de3bac2998b6282df255c3418b63147605ba28ac5db01c5135624a89ee88b314cc4fc40e381c6384a222c9f9072a27a2210d49916f10f4e10e810b00fa020c63442ad83520732145ce47036f09b4466417980b622320b7c3951685038e0b780e301524bbc5af416f8152038c5a6816f06823bac29281790d06158c071872302960e340548be90582206c334866d0ce219741b0945f117e32bc2ae92fb0702353408281b6834f2d8c1d68a5e82f3158c0b780e30682052c1c682c1015205e48778b59147e2d3458d89ed16b614948b48219027e1ebc9028185034e041452f417981c605bc09587232b6615a20b8c3a7074a29aa0b7c0a901c64bbc4ab872317d234c40b78dd718b905be05492ef12ae1c8c5f495b30c5a16dc306890881c71c8c0548be9058202dc0718b1f08b205bc65c842102f105be054844517d20b040b740e38e4602a45f482c101c605c465c817988760f4c21e417181c60a2c0548be9058204ac0b7c43b087a50fc39195b30cc645fc316941b0b6e10a430689670b4616740328641067d038e0548be901c60ab46bb8dd71b0d038e085811300d6154c145834102960e3416080a9025605c4877816f13d62c645a88b4f04260f5c09f80e326721d6c3c487351afa475c0c28367047609cc0f88b41166e0cb41c1417180fa1c8c58b862c82df020c03e810f022601ac0a5838d01522fa438d916904323bac3d585250eba074caf9817902e205bc09f81af14c50f4e20d85a31b0e0d6c659428b851602a405b82c1088a10eca1f814b071a0f4caf98cfd16f111661ed8b7d04762cf2222c08300fa043c08980a9016e2d4c0a5838d17d257cc5bc83ad047a299a145c2c1051610eca1f92df0aca3b9c1e9c43d0996506a145c72301520a2c4f584f516a257d4156868307a50a2e14584218d06206c15683d39aee0f4a156c7230866105451e862c8517020c03e810f0226052c1c680a917d257cc0bc84f516e20eb411e8a6282f30e344fc83ad047a270a0a5c2ad01522314709814b01520ab4462414b85160d041af835d01520ab455982ad01524bbc55d87231bbe05e455b814b1bfd05e605482ad15622aac55687550f561e543d3871b0aa61c8c1608aa907ae05e4a83867d155e57cc6508abf15721ab440586010c590a2e05482ad15660ab40548ab10682273c10883df0f4e1e244a0828b02f203e42108ebf225e3f92210c0a9055a02dc391828b17d24e9421d841b1a9218b2145c0a9055a135421080a9055a)) (q (ReplayFast.packedGroup 6 0xc3c2ca81b90d632ffc2fd8b5283730f7c3d787630f4a1ac42fd8aa5017e06e2358cb7316ce4a5c5a3459597f631fc5ff87170a4213d450f8a1114361ac449645218bf62d42187cbfb17f203841ef87af0ffe1d8c0f2830f16ee0e6e55294a317cd0c3e24b85fb16cd07962748b18804702dc08580ed071a020c08780a9004607cc05881e50d5e005445088b11166252443d41e5804607cc1ad80ed021601f40898ca90242134405b80a903321b640b986d5058a312c15f4199804e153c5c381990de61afc32183fd0fea1672011c15f2bb6044c08581f106b603b4041807d0046089c8f4883d0e3a1fd2011c0a9021e042c03e8083016e044c01186ed03ca0054a5e41e580560794321402382be02a408580ed0226008c0f2cdbf29161f4a011c02306b602dc2198dfb0bb2174c34a8c3681db020c03e811302160a9c07681e506c21a146c7839b03e2213405781e506c2020c1538113021601f407686851b1e0e6c087823d061d0e6e0f9833f055e44d493b430f80fa03b4085811301060a9c0f283611b1e17840af848d0d0a02dc08780a9068201ac0f88155066240946df8c47131a1bb41c385211776153c1d985951afa56441cd830f1ea90ece250849717690cf634f8579160107be150879c83cb044c08580ed010601f40af80a9054e37c401580ab03e20d6c0f78447058a0a049d3831e81db020c03e8113021e08f4153889106c21a14076871d0dbe249462340ed912202dc085811306c202a408782c5054e020c03e815f0682375c0f2802b067a0d04076832d0bc236c219ec2a71bf2435c2a795a709a233642f083b283cb02dc153808300fa00843808121029a34fc2f089fb171207940cb899d2b4e28d419e4db1ab4e0ece51a83b29123057c087810b022601f404180a9058a0d6c5a182a71be200ac99488910d06576c99981f320012d0e2c491e912652246087810b022601f4041835b01520b145a190251b7e522c4c682bf23d2162c448831e9afb3d9c1318fb09827098c857488d911a09925a1c2a706b637c46fa802a8dd335f4166415f8dd2057c34c842f168649cc1664b438a621a6470282ca8dd335dc02e810f0216044c0418b4306c2304c0aa91250dd207c4090802b015a40920b5cbf901c2084491b816a8d8b1b146854c138216057c02e8d4d1826377c33c86990d2616fc90b848f18d2107a609c05d1a9a377c08586791686044c1b08083021e35dc6094d4d81520b125a1c67102bf10bca0d82cd085e2634a458db106c234f402e810f0216044c04188ab02be0f4c198884d1bce08f20afc42f131a522c6d883611a7a22aca0d82c50106044c085810f168635dc02e8341079e304c198832b11ce07c41c285e12b4e06746a681e516622cbc4ce8c7f0c46057a609cc13057e105c6774de9865a0dcc0f84db1885e506c166835b21da10bc6bb941b0216044c162842f291619e402e8083057e190c6d88de89bf700846a84df18e020c7a609cd3f057e02bc6c7848f1825224638088909bd307c432184d3150e32a26f3c0a9058a0f1c0e6828102aa368415f4de3850221326efc61d2a5137669ce848e9b77474c8124da1a31254a26cacd2709ad363e19687011b6207c26c5cdc12b3a561a6c3c0a91afb49cc16145038312140a6b9c1c9038607c26b8c48d18621854637450f89ae143c2694d6da9da437c58c8be09aa3135c2698dd30a9e352625a8ca89a7f1a146f642e9832e0ba269cc22b124d34c60e281bf03e13146628943e8e03047c3804a8789ce10ca53eca7d150e55c237dc7090df61a9a687c9d30686275267fc19519e933f65ad841e99eb150c6a24ad586a62b52675c4f516dd2eee5e18a0909ea2eea446c2531119338695c8232974f2eac50084f5174d332e59289e506aa2aaa65cc4d309ae2a7c285933c9967549432082ab8246047c15582ec8a1f143c2614caf98d2115a650c353069e27aa506c353069e0d145064c738bce17ac13b46a18e3a1a82634c5e71a1d24f620f893c976f51144e7459595962b3c4e8859515892e5e6dd88ac93832b3c564849b15a1202e5e18495176d1fbe3f78d8b10162e5a15ecc531a5218643c6425d84ba270415e4c5d9a7a0d82625c55d1a6531061da83a91745309e333826496f3511c1b04b5b8bda17a46854b43a9161c94352898d0aba0d8259cc7050dee376258dc0e1189626dca9d8b19892a53a254ac53515292c5e0b7814a834f069c5a64b13a1463d540d58fae95fb4ca46774ab7a87e10ca2bed50d0afa07e216ec68505b9052e0a58cfe94ef27dc1aa8abc94db16242c085dc94b703845fc83552b1d052e0a58b37069a27aa51fc3211ada0c722dcc5ed06f216e41474a3d8dfe05cc6ab498d8dfa1bcc34f49558a1a09da0bcc531011205e42ce463b931a2bf44c689550c7528ee47a8490946b2cbc59584f513c928ce3918a3a93630ea451a41db8936076a11ec2a70479267e2fd940a8a9710bc2a5499d933a296a0b8cd8f02e126761d18a6c92e307f46a84969818633d24b3c2a712d10f8e2c883e292c708348b746378c8218da4aec3dd1339252e3248df0928310bc4d8414f829e309a0ccc6bb0331101e11c8406925b12544b8491d842250b2464c3a911910e8629a83a08dcf099c37342dda9960b72284c5ab0a11192e89882530c952466185830d1f251d5600891ae8767) (q (ReplayFast.packedGroup 6 0x2a43e58df70a461cf22a2ceb30d923aba291c22d156602a43e58df70a432be4287c5f915ed0d1e1a38353068a279a1a3c9cf068e2ab2284c29f1d411176091838888ab0d3459044338e460b321f9c17119450f86837830d21210f7e66494c687a71c041784395999632845db436b86d61a946c487ef0e690dae372836b0fde074c4f68cd702e22c9a1b5c36b01521b94ad388e70fde074c6db8cb114e602fc46e43858bf64c5a1b5c15f059a184c1ee82a70f961a9439184fd099a15741c286ef02960daa1c2d5a703de0ac42f790fd13490dae7508eb3061a2c9a19ec8f509150af615e83848587239416642bd870e0a045074023804606861ee815f9a9a0b0a078c6990ada1b1202cd1d3091d008e011809101520b1472c945100b21a1407886690e3a311c53681351186057c6eb8d77270e2a7c247415f898635a2078c05906b6008c04880a9058a042c08794512b4203c41e781cd03e60cc44268cf5008630ec247861d273a0afa078c05906b61a14011809101520b14089810b021e568407883d302be05544dd81f103420f7c15f869b0d3216fc4ac8c691211068647386e106fa45820afc02301e20f4c6bb809101520b1402c868502163964a288d290fe60af42c482bf23a632e434c915d08ad03c6011809101520b1402c835b0d0a02dc089810b021e3964a2895a101e236fc021861b0056370c2089447057e0df4a1140f187c205bc3f4405980460244089810b1cb251441b0867100b21c74491817301e20efc46181a1082232a4047868300863652078c0231cb20244085811301520b1402c836102e60cf4632405986c219c40118091016e044c0858e5900b2057c6bb84d31ba603c20afc3610ce2008c04880b70226042c72c94512b420e5434194ab00860dac0af43958046024405482c500b2044c0858e5919520e546df80430c36370c15f8d830b024e8a1cac0230122042c02c81131cb20d8433880b706d6354202cc3610ce2008c04880a9058a044c0858e5900b235dc87683d3057e0c7c26993a706fa03c66978ca880b3008c04880b701520b14089810f1cb25144ad08341265203c4021802b00b21044aed839502f235b40f743958122043c4ab839523261bb2078c02306c2024433880b70226042c72c94512b4203c434195db295607cc4b5815e81e303c465443e195fa569a1efc361057e466419881cd2b4e178459343d3a312567a1cdc6b91a790dae1ad8023012202a416281130216043c998839b21da573ca289309266e0daa1cdc023012202a4162810f26522bf41b5c0910216043ca288b4308aa409219ec71d0d6618f41ea81f9057e1a0c1be8ca8861f0bf482f415f89a60fcc2a7875b1a9104b62508533184503c618f83e30a1d008e0af8023025a02a407882c285cb4bb429d8c3a82f30a84544412d858a008c0af869b0866168c34c8693054a034c0968b5b0566239c2e08c8c825b008c34d82cd021604b430d82be825b008c34d86930d32057c21985a3059a0a940699329016e01f4085810f068208e4a8c88e902f20d846eb83310656094c44683d30b3a0734634910f2b4e132c07186ed146a05c4142845d0c7e04b45344285a07e0bf47cc41798ce2008a078c69b0d2610cc02185a3011203c432f864116f103c6044805b198e03c434d8531118e342c15f85ed02f109c61869538830b4434234818483cb1294a9d41b9850653dc499418588da11c47a140ed8c5a45fca864023804614c470380ec82d703c4499413b8a123f8a076c2cd0047057c1a080a90216044c03e808301da0e34011818506c202dc09d81b9058a4ca40b581f106620cb415f893303ca1bfcad583c7078a15146fb41e58d86066422886ff186106e605788e71a7d06661c582e51c1106160768023010601f4089810b021e02a40af835b058a0a9499480d3030a1a0c22395db295607cc0578b43033a06644df850b08a1067634181730e3a244c0fc41998796355c6bc898c830b02a4162932906b6020c03e811302160a94069911102d62d0c0f88d0508a905ae0ce828a804703b41c680830216043c054834100460d8405b813b058a05ac342810f188e10c4812416b839a0f1c6f18df8827701ac113822b002a228442f86e106d652f447c40238216057c041807d0226043c0548023058a0a9406983d3124e26fc09d8683088e21cc058828505660cf434e84c5150d04ee041802301da01f4087811301520b1415280d3137e14941e9813b07860ef41ad80b705ea042c0af848d071a0d0468294ef022e05ac47382b30b7209dc0c28d8b267631fc5ff85f718010616292806b17f2038447c821107be1ebc3ff81e5267505ae15280d3137e14940d1848d204a36fca45898d0dda0afc11c8ccd1896169c388816b1e0e038c99d8c7f09ea2d420b5c06b17f20384ac7816b07c208443d587af0efe1e543ff827103ca00ec09b875322021f8c2e384f7092e4d045e7402381da020c054815f004608a416282b3030a1a0c22394ab05020a141e5871d0679061601180a901da02dc1ad810b02be1234041807d0226043c1a0818503e232a468281210b72148c37684d117f60e342928199077e0c3c29086b107be06e43d787630b2a17ec1cd459594ce061c5a3452198fe16545ff852109ea547c4e3418584522fec1c68341030a0ddc6c1819d107a1ad46fb85250dda) (ReplayFast.packedGroup 6 0x2cc459288fb059a1a1c59440299ad6050c09f8395050e05b42e985db0bb2170c014886113ea27dc4f589e70432556c47d87ab0f4e27bc3ca8789029e1d14132867b0d06459c4f889e32a0e4d0407a89e904720a0c15f414f8bb627dc1ca89eb0a1227d2014c7cb028604fc1ca816d0ba6176c2ec814f0e3a1a8c33f8683121a192c01484f509422d444988e0b14c500a65a98b3d16da0844aad87ab0f2a541c014934126162d1c58f8239059e06e20a7c143027e05b42ed814f0c96198427a85c0829f176c2e987cb11560b346b585d90d061acc0a7815f01d20afc323859d096e52a4326842b07c519862ed91a08c8f164414182ef146d17061098b3b16e22d441a98836828704fc1ca828702da174c2ed85d90b861a143b385c10286193c34b83270cba19a45e68c690c8e27d44fb89eb13f2399c47d89f313de197e49588f50409191e3b382cd0c96177c323464b99d62dda323d33b09ea2d4447d8b648bbf23d43c645c1946a2cbc5988b252b2e23ec59441438ece0a1c0b685d90ba61a146b58265027e0e542ed814313ea27dc4f5850993f20864aad83538f5e1ffc51c41438ece0a1c0b685d90ba61a146b58265027e0e542ed82cd02862ddc27a8b6f06a619820a1c16d0bb604fc3b382cd028613d41ca815f050e17642e986851ad609941a983f38bee2dc21a9c0e90f9617640aa91311bae44940e68b7f22c20a0c99583f282871d9c143816d0bb2174c3428d6b04ca176c99d413f82da0d4c09f8509183a472c73f82cd02be239c15a822d028627fc1a489fd1a7a282c1d586470b7b38ac19a81cc8a1304fc0b682870b7a08b42848355069a2e7c5c584f5064e2e6a2dec13f0f9635ac116814313fe0d244fe8d3d11ad050e1aa834d17422e2c69e85f9174504fe0b68353028608b409f8509941217e43348a0a827f050c3348143027e472c73f82cd02be239c15a91cd0526191c0e68e2b023e0cd4a92413f827e13d40a18287045a05b42ec85d30cbe0c9c359801502be1b0c102865d118d0c9e2ec876728d219848988c2f224a192c95d86171af2081209fc143045a05b45038b9f0cd22f1447187ab0f2a16f45e185712bd6176c5dc867b0d0a39fc09f9291171d0906463815e82a7132421e414382da1a942e985db0bb235ac3e5822d02a61b1c38e8d3d0d4619ec3418bbb064e281c434886713fe27f4502874522d2050c12043278e3a1a8c341867b0f9635ac69e86c70a1213d447f890117362e345e6832722d1142638e86a30cf61f2c6b58d3d0d8e24144838b9f171e1d14108955b064f04f4120c5df0f561e54194832704c2090475986590c66468a0a9c16d0d4a176c11688d702da1a942ed82cd02be03a43e588ab02da1a942ed822d0b8213d432f814f0d62142415083cf039a39240a9822e8d63174c13081650d623d7c359d0ed28c2576a358c15f01d2176ca34815511ce07347c082931ed5197e5dd85f9177917065e185bd8bf22f121a9d5eb0bb61a149748e7e85a303a40af416d85a22acc1688b2705a205b42de80a90dde3ab41a989ec8b7b05b41688395000633246bf850082db0b444ab814f0d0605b44f683530b7a02a439186ef0d46197426391251cc20bbc69145bd86a62d7c2928b612ac22d322cac443059913b61d191fa85a31fbc168816d0a4a13b457a8eeb15c9143e8a3909089db000c7568501199208b42da8a010bba01bc1efc0a913350b461688daf0d064d4457c83df0d461c8c28743df85a236bc341935115f222940b684c7088e26ec0fd81fd02a613b41ef850e89db19b434b85b3159a509c5e68c6921f90b46168822d174e1a0c35187230e3a1702168c16d05a239fc1168ba7098e077a168c2870d221ac4054822d1402266c03786b309f9077e89290ed09d613b42de946082db077c32787ef02da2acc5af8b2705a2472c66489570cd22d8c5a695c91cce191c2ca8b5c85a3077c0b68ab3050e2d7c46587ef0b3e0b4405485cf0dde3abc32e8669117e2d8c102852912562d72168c1df0d22167c0b68ab316be1fbc2ee85b50b6614044ab93330cd22d745b1852903ff3abc1308fdc82db1fbc0ef81ff05a21884054872307be3ab4664908f13ae521c0b686e70a8b0a940af43df88861a0c6d7822d174d0b460ff87ef05a20f7a0b6cfdb158e1bec8e58c1d0d4e15743418ad715e653f49a08c4b0f2e006c3af9525144e05b2168c1ff05a236bc57b868318ce197a168c1ff2396077c73f822d174e1a0c633865d029e0b340af88e72b8e0ad432381cd02aa37720ffc7ef03be1a5c34885450d6202a42e785310d8a36bc5638af5083e053c0ff92bb15ba44c456b82d12076159481b46c5815208b45008bab133601bc75785651d511ac634b859f0bba16d435882870a7e1b0e35982a1052e0a7c13088dd1f7a22647ea46b38a12552c15088991c911ac657b86690cbf17e457c45458b3e04ac5668523840a0dae1508297053e3ca4805889920dd077e3f7852321223ab484686a5000635ac3e5836b1bee1b242a280a90e4614c437786a30aba0a5c150891f20163ca42f78d8103be577ca8b4545800617742da850115f1148e3f787cb1bee148c359865f0d62266c5008baf00de1512359c6ef1d662ea475746b1845a197e6d786830b8f10cc35145238f9637dc0548523164e17065d785f9175916566af83ce8a47)))) (q (q (ReplayFast.packedGroup 6 0xa8414b8d25189e47320c6c025151a0dac0c68a430bf229021b5c0250e8e063452086fd0cd637dc6688525071a0f0c1df89cb142a28840c387190f9d0b3e1e193d1058106e600982c0831b00940c681b9183e17e461041b98ce21f2c3a38c6d0d0217742d08cd1077e240a0c6d33b0bf6174c2ec80250ce21f2c0298c6d17a60d346fb8bdb0a4a15341c683bf154a2f9c6018bfb2bf6528a029c02500a606e42fd89df09ea2c0c341874716222b64576930719224bec89883e515c22f9458482cf0f4e06348b54053837200941d384f500a62c0c3418747262d014e2508052864f33a46184287892a2652120c9f500de265a0b6d08704da3aa208ec30d20d9014e75481651f1100a61348ee2804b009401486a5183a472c0b68053072a000c8478ead0fb612ec3b8907d220217342e588ad0c42169c7ed90ed1a7a0474558416d80521a94012816d0cd209045698aab159e274427a8acb0ae217e4568424182da009401486a50cd2014c55f8abb139e4e942b8868308722ac420a8c8f29290866141815e80a7014c0b68029183a2392029c0290d4a19a40128384805300940b685c30bb2176c2e9802900a604ac10c8241159e226c4e88ad104260a1c348832704ca180448b89c11d290c9e2ed8326850f2b443e58d6b15862b1469e8ad307561284aac42418432014c095802902da174c2ed85d9004a0d1c34294cb06d60904143436b804a08641a38053005205b42ed87cb1ad634f4143434795aa343a143c28713ba27544f0853309d90a1e1a8834715d90866029802902da176c0128ead00660a1c10c9091046a1dd440683270d8e1962193c3b515a10a1e287821982560dac10282a1052e3ca480581fd814605a6159950880a700a40b685db004a014c0fe8acf13a22b0c27a81691596565c6eb89c108564f4c76441fd8bb607f410c89df0cd20a1a10ccad506a20f6c1938ae883fb176c3e58d6b03fa27744ef89d506860e8c10c932713a61ebc69e87ff147227820fec5db15aa05a41a88ae915da2bacacb8dd715ce10ac24d8ec90fda3b82029c02902da176c012805303fa2b4433483b58bf22b4a0fec0530cd200a40b685db004a07f44ef82878bf227820fec3b500a61a5c348864f02da174c2ed85d9004a13d414388b315da2c44581841f1cce2c24495931f03e607f4634928e850f0ed401485c3004a05b41f085f915de23ec57f88b50bb223f414343e18bf22c121dac053005205b42ed8025161a17e43348b0e80a700a40b685db004a014c1d3c5fb13bd014e6b5816d0bb6170c0128053159e2b4456284f511f62b2caf88ac880a700a40b685db004a014c38e86a30d0606e427a85fb160506e62fd8b0c80a735ac014816d0bb6009402984f5074e2bb45888b030372563ca4a41b98bb606e21d3cd6b050e0d1e2fc8aee850f176c2e188fb0bf22c1457f81b98d0e0b32029cb0d0bf22c3a014c395004a2aec4e7816d0bb62af40148ead00a619a42ed8153957a17dc55f411d8c9e2aec5558895157e0e9c733906f278e4ad455c865d0a4a323ca2c884280a72aac8488ab106220c3438b8487123a01348964029804a273c0b68aab274a2ac43419351157e2aec10985db157a0d4c997402582da00a40128cc91cfe0e5400a813f0d4a472c60e86851a7a057caf58251055e0ad416685bd1bd60444122843b087a08bc2648e0d18a10096014816d00a60474012813e829f09a476d413f941a04fc4ff834913f904fe1aa834d17150096342802900a605b408e88f7044e174c2ed85d9025604fc16688e72412009413282051af20f1c1348dd0804b35ac3e58d3d11ee089c0af88e704a20ad42de8c751bd60444122822f029e27fc50589c5075600920a7c355174629bc13483b51d7d04fe409881b144104762ed8501023a47641578592823b0474904812b0a4504763e58d6b1a7a057c16688e7056a402c2de829320dd014e0a9805302a605b42e985db0bb200a40958ead0a02089c11c90ed2c064764a3086b300660adc15782b520fa012400d82a520160fac09f86910d2e0814a92856d1256107c81c84c318d2422c83f811d27e504fe848812b059a04fc0a7871d177e577c4f28b31164a2c845958213283e556a0a7c1cd029d04fe5a98b770e3204fa0a9c16d00520e542ed850102a61a14a6585d30bb204ac904820504ca35e41e3844520dd054e3e58d6b1a7a057c16688e7056a16f41f08b2f029f42441f0906f164a2ccc3668eea827f2cbc4fa8b5316da0c3418884dc805305b40148e7f027e4ba20a1c4f507e6192a09fc0290d4a04fc60e91cb02da1a1469e814302a644920a1d5eb146a46840a789f713d6050c4fc414f89ea192c5a88b71028712849234053868e11544f24029850e05b42e985db0bb2170c09f839500521a4434b814300a62cbc45d8b31164a197420f88fb18d22ca42ef82cc82870a1c32d8be90371014e0a780290c9e04fc1ca828702da174c2ed85d90b86014c43089f713d627e473388fb13e627bc49591890409014e0a78029028604fc1ca816d0ba6176c2ec82870cba12dc3598be9059a057c20f80530a1303a449944b789ea193c2e1864b16e22d444688e6711f62dac32f8b64829f00a4348813f050e05b42e985d911aa053c120c65b03730904132414f827e19840b64029827e0e540b685db0b8635ac0148a35165e) (ReplayFast.packedGroup 6 0xa45f4814f02de04ac012862b0c5206e42d086890b222acc28081ff14764ca402f927083ff019c62585eb12b106e605486ef1db606362348eca82df0634014816f015206e4a8a41bf84d22aca0dcc02909bd063601489ec82df1bbc60a8eda829f176c0148be900a6009417a818d085605bc07c8327029e323c76d8ac1218d053e02981b9029e420a0dcc02502de0634215802917d20c9c2ed863f00522da20b7c18d085600940b785090bb6014c2e1802905ea0b1c152932903722aec55e89850b1a2ad4814884103b506e60c6842b0bb60b1c9948053005206e40df814f0052176c0c6842b058e4ca431f8c3c837f3ab4841824100de522461e41b993ea27dc4bd89ef0e2e129c7108269210506360b785db00522fa4029802503721fa2036c2c7130a16341528edb218e3fe47f9806d091105be01480530a022aec2ed8abd004a0bd416680f909423b6c33a8ff882a34ca40af40538052009402985a102a2255c56686830ce21d1c351872314da17742da85b309e213b422381f303d610e4262832103ae2e0a0a8c05300522fa401282f50856176c0a893a502de560c284815f054a0634689826920122104793418d804a00a45f4805302a219c43e58d6b274a10ac2ed816f2b06060c0af83270a120ffc2e985a103420bd408881ff0be2243431782cf029606fc0c642cf9d524224019937683ff068422a89428307176c166416f97d205bc193863f0c9603820b7c2c726522c6a0a8c42b088e375c2e983e10bb619c4a548b01063a4e9c0af828303fd014e012802902a2255c3418053059a1d1c536816f06362c5c0a589592c0e055497d9179030a2f44aa2416f805205444ab805314da060c2da86b302de4bec4ac91791e45060e012867102be0b340748d6b057e10e4791415180a60b3c21a818300a600a45f480250ce235ac18d814b0ba6221c249815105be07ec2148b0121fa17bc276431ba8d2052a0c1c0530052009417a84350636060c9d28415191e1e8483a431b80a60b3e1678025086a43b43428747287e0ad40338671059a045410e84b6859f0094029802917d206e621a90ed0d0a1d1ca1f82b500ce068433882cd0222190c11784b6831b063418d40538052009431585db066e255a014c025151a06e4029812b004a00a4284856d0b264a12014c0290b4206e402980250a020b3c3388d6b0b7a17742d982cd01f222046e045bd804a014c01482cf250a08a428081b9085637042c683272b1d163616393290c750b3e1678d6b00a614042c681b909da00a4022802501463ac40dc83848b1b25f4012450191ee1402014c053004a1634352866b037200a421e85208b1b16342848053250a014c012858d0a1206e4095856d0b2719c40dfc227037d16360128053037216342c988f70b8216f476545c18b823fbc027928d1f49170647b85bd871a17ec23995848b2716349dd88f70709163617a907722763f6c756829f20de19d423980f927de4232291c0bf017a25fa1f2c61d0a450ed64c384a315e906e60128a8d03721c8c054853100a604ac01285db0baa1a2431483b5250a05e41f285ed0aba36ac5d843b58372014c3f441b9876a00942ed8671037100a6664826b005115c614b90288adb0a7c14b90148a4703d415f40b9935602e4548450f89a6135c27295448a130abc0af44dd891e057a21cc1d7189d014e012867100a506e619080a927de362426b405380a61a942ed87231ad61f2c2ae8bc9004a19c40dc42dd84ae0b7414195d88373014c35285db0e461a8c3418daf004a06e419087230d461a0c33f8d6b0f96157401280a90a621a9434485cf0bb62fb418e80a90872580c213815f2b064ca44d24439801e006c21c83bd05e510e61e582dd02be05ae141816a85bb02a46998257275a0a0c6cf41b98e461a8c33f8d6b0f96157435285d50bb602a49dd83c3019a3c8c0dc8402858b0eac1c88a1680a70094338805285830abc4b2405380a61a920e2c783055e4a9a029c0250ce200940298320831b094419a858d05b9014e26e81c5031a014c0128671002a06843e58d6b037e0684162815f1b560ac462784390b22072c16083ca837f0c746b587cb0b6a06fa276c15f059a03a415f44dd80a607146e488e7090f097c13482a11c8510e6ac0856504d2097c73e41c5838a0b3e3388024838b0714190802483ff057c28482cc838b0714167818d00a6009421c81ff087a28bc2fc8677146107fe73f88e7099607fcaa54439838a1a920ffcde50aca05b20e2c18d00a6009421c81c5014605a40d088e7113236ac1028c4f271a164415882c10796072c0ff41c5887200940e286711ad60b160af82cd02120afa0e2c0250ce216d4029801508720684012831d0f9635ac0dfc48709ba0b140e281bf059a0ad43808781045d1376a7f84b7947e580a243c7471a7a0b3433f94611152317a22ac5a10b6a177421580451c1a02943be82c5038a0ad46ba44399b3e239c6de805287e72c041f2c5e90bda08121f0cdd70d650ed65468024874f317c16642cf80a60e9c0128053059e06321b5c70105e50b0618e8d3d05820b340888700859f0a846928297239a028c14f8cd70ce20dac0eb859114da4e3415782cf076a347c26b43b587fe1cbc0ff42cf8ce231b416740cf8146033a0ffd5830aca07fa1d3ce7f052e239c8e6436b86d60a5c0eb91cc86d7)) (q (ReplayFast.packedGroup 6 0x56415e827f0fa63e74820829d253a0b043a942bd854e0af40af44bd844212f486b88d28fa742c47ce81ad20811e762748dbf131a37dc1e744e98b4613a4220817e8dd71e74523451d83363182274c4e90b46088488c93a30dd513a626582230cd213a4054933a89d30884043817b028e05148e384cb0cd213a492c822f002a225438885f9116913a63348087238e49fc1ff84cb0992088427493530a3a30e41e482a7173a029408a44e98cd2158c04383ff0682132c32780a9042a30e434d86990fd213a45848ad115da399c58844e9ab1a13a440187b10fa62924529936b14951f4e3e98ac5108a2b4a3e9c9770fa51fa693f8221238e27640bd81450c6e051c9b980151dce2e74403855b04aa46dc14088628fa717dc57747cf8dfe13b23e3cb0d0f4f17dc587479d957e14dc55d4795958a4924567477f995a10d23bec5db28351dae1c883ab15c50a6648d82991289071e06681c718d51d9e7fe83111ecd1d6e6208a728e8f3d641888ef2818f14c40158747018d1c1e383851c8a5f36643ad8a52842b14bc5518aa70a5a2a8207ec215249a03f23adc535161d1d4e6098fe682db05b4134826b1dbd1a9e48f86a70ba62f3220bc417147501de39f800900ed1d1e49381288c0b1754302446fa75a11ba297c5350a5d0ba601382e887630ec45a5441b8d16106a266c54309990aee2f482ba8e8b14c405489728e7b14c4054895e8e6b14c4054894e8e4b14c405488d88e2314c405488b28df7099c64346ed80322d2235ec227199919ce35e86728c0b1c8c47946038e3a320a20cc6030c0a2012171c41901dd0b8617182e0875f394c1368f56872f0ebc4ce839714e91b160b481f887630e8c1cb83b117b91176177845d05d90be617c8b12843f087c11e44378d8a10da370c56f03f11b7e6ec83e4894b129425184a113311b364ce8b931be62c9215dc2bb294112964cb84a516ed0a7614e8dee86070c0c48c8ca2823b04741838c9e823b047464f4303860a0c0c1838fa085d71c04175452f8a7214ba20dc41b09d516b67cc90a11d7605941388ebb0b5a3f8a246d0fd091a186421346c5a1da4b7a361c05b10f11ace0108129097a115a358c03b00723bca17cc2f910ad1a2600a88a48d0f004ca334125824a00aa077c0ef092119de64a823088df14c464c846e8a5f14bc621464985d619241c446619af20e1a17cc1af03623bca142c28506160be47bd465fa1c2129425089aa892f2f84250957e875b0cac9e740f39a1a03ca1c0d3fd197d0cbe196832f070207dc0f841e597e6308c1d68a9281e707944da8497136d03be07780f28caf3b841308ffc8c9b293c6d9464b921605ea2d8c5b12a55191e74d82611f9d18ee7f682611d91187e4068d408c1b325411b438183e20e041e945ef909a0cfa2f5c7a1213117961368eba8bbf39941308f6285c30b843e345cd9d9a09847f845c185de05140bd448587ae12122dec4d303aa17822d8c30d2a590aae15582ee8b274ca487683e484e309c45e5458d8bd6462a2b7c5ed06fe222431e4493809e16ac2494501842e327205cc501249202e22b6c5fd0cad034606886de80e700d40f8807301de00aa2b4c2971edd1526316860d0c1e24f20d3cc85034d143e3918d8684ff09fc22244b7896e2aac2b48ab08a0333c44d044f195760fc455844ef8e4602a42988a330b89139e07d8984896f12dc57783a315a5137e61a876a899b12f46ac44b787620eac56242c5858a28941cf8a108927477c2e4448989a6139c287444785e64e9c5fb4347910e04fa16ecd670b3a16c427742cf8ce204fe09f83471585078eadf81e280db117c23690ce80a7262457d898a8007014c03682dd0005014e1678447059a057c0298003044a4abc19392e5016614ec2a48824888f01b421e42cf80060b3c036c44700a6000c5f4872500da1684201817f001e122453682cd123e48f4265934e8913000c0af85a1159a1c940298be9034202a42e792ed0dde4d0c5e684cb098a07b42c8934f0f962a743428c4b084e052c499932923f23ab47548ea71d4a1794755406d80061c9403680030e4a014c5f481a10152529492e80cd0912052c1ca8685204a31a43444489819a3c8a22ac0a90e4e486c06642dd8d4a132caeb405380061c94029806da49e0b32029c0030e4a3734001956f00da068422a80030e4a02dc9a1925d02be0b340f581ed1b120b742e785a1159a569c6dc82af031a014c249834706422b0a036c003016e4d0c0f681eb24ba01b422a872505bb2a5c16685cf02be0a9406981a1079e0f2c3448871047e0a0c4998bc905b901b6001815f054a034c0d080b724ba0b3406686292b4e01b4243c5ef204911560018725088e02dc37444478bb6000c21cc0b7059910a669083c684b3101c12c41ff81524fbc0ff433782be0c9e0748dfc86371c0417742dfa2be0b32167c15f04831c9c93941ffa5da0b320dfcd21078906e66d084ec831b08a42b7416f84a2057a0a7c98715e2127457a400382fe000a036c7230b9e13342b786a280a7121c6dc40298b66351a012c53f0c3d000e0128a8d029e00a45f48053004a05bc0dc80030b4217742da85b30a020c9c03689ce8007014c014814f0006420c0df8eda8007053c0dc805300522fa40b78025031a0c9c2d985dd000627b45598355169906360a7805300521bbc0c641b980a6) (q (ReplayFast.packedGroup 6 0x57a057ca4d030e2b72056c0ad015e07da0b5cd9f04d656a202cc0590b2505261138067005504d6a8e8196820f0a5c81740af8a32115a055cb4f14c20e4c5a24087869e0d1459b4081856e301203dc0ab06fa50841e94073833e043c0cf80870d1201cc0838cff121e1534110817d033e042c03d8081047a559c04380a90f5a05240a2815f015e0b4409a83c71a4205ac1d04107833e05d40398221021606840f8815f020e06420cfc07308a2371a0cbd4e71bd90606a908aa482e3179485240f195261284548407381e2043c039413986161e82094c30b271101ce0398002814305c40c0407381e2042411080730142068421e84350b661a6c321935b0efe057c8c4848f2c5232e2050c07304424d6c0bd80a1028a02a42118750814303c4087800301e20424078810f01e204a405180a1004202cc039822126b60a4409c831909ae14341bb84d2827303c409480a100e608840518397033d04a61af8221238e01cc07880b326b60a441cb83cf033e315438e84cf02d204e2078c0f1025207ec08591da825303c411091ed01e20884ab381290ac203c411084c1032e020409482a71b2e0af4043815f015e55bc17480212a4a02a4a4b90dd0cd2502c59842e9815207bc05b8496857b03c4110956701e204a41908197010e03c4260815f0442020409482a70342365c05780730c8602a40be85bd09a614340f981d50c9602dc50c81ef0bd506063ad84588273230c0c04129832e021c040807b027203c403982210152042c0d089d903e2051409481358ce235ac35281352c060c745d984ec815f12340578592825327641e7812903aa133a13fc0a909d1065e0788002827303c40f98138820f0a9406940f1816e06846e380f1020e0a9c0ba80730152021c34d84d3097a1a541ae81350442042c13f86430b5e4624a1584c281e30d740d082bd1b8e041c0cb82a702ea0884085815f03e223c430d851d01e22d6c5a142bd9b8e041c153817526f2522c13fc07309a612f411080a902160af432181f1228a09fc4694197854e05d403995930cd21c1438486830882134a083cdc7010e05d403982210152041c1af83c5079e0d7434d869507b2133c26b8d2703aa1e7ca6d819f0b0e1472083cdc7010205d4110810706b20f6c085815f03e222dc0cb41079b8e05d403982e90632135c26983d50a9e0f2c1ec810687ab01cc18c84d702e61b6436a83d5034205d403982210152042c0af84ed0c8607c433c8da685d3371c0ba807304420f141e783d9099e564c38e8c55113e522c08381d50d061a042d284c303020ba40758cee8517144c145439996820e6452e45899226333a2adc7f3057e0f94a8944e99fae125a211c6690a1a333a1cbc17b02920f8c2e043898d3625521bbcd57147a1b642a08180832f0f141bb819703360dcc6cd8422837f0e5c3664073837e36fc03984e90d490a7662993090d1647220dfc073000504a60af81bf033d01ce1c4810f0712020403d817500e604a469c829c82530e24040822100e601ec04381752746161c0c889bf098a04a4467851b834207c225cc54501a50e26039838908a308840bd896712d2057a1d9c1a11a610e86228890a87131e2c039431b878e34844c689a685a31eb440388e70b12114437642998766202a0dcc1a11a95051e9a991d3051e1afc28d40d185a20452039c4b9054e0884039817b028a49fc8e389d909d2156c0228e0d173a028c0a391131b120d7c18d85e1070610aca9185c3044202a40688b3114ae2ca430383a1133e4abc59740d18b420a9c27480a91ba2174c34e86cd01a222bc1308752828f12e4274822100e6471c93f89d902f6156c1538045173a028c1c4814726b606e414c431b8c92170214cc221054e01145ce80a302f649fc8e389d926e6100c2bf8583100e0c6c2f08b2705322b1a1c4c221054e01145ce80a302f649fc8e3935b063e051c11089d9071206e488c4389828a02a42bf8583100e0bcc3e783888c9717841c386cc8c07569c1608d9c8ab701cc6e344b986be12e20dcc0a9087643b40dc44b989d201cc30183ff071a08840bd814724fe471c4ec935b26e60d040ac80a9016e057c1e783c5054a348438e86b92bfe034c2ad85c103aa25c425c83e529ae13446d095ab0b86149432580b30e721e543e987670bf629c45d0879d17811f4e05980a917f208b45c083b314e21e765ec8bc28f2b18fc3b38b29165e2cc447d8b248ecf1d9c13087d28c7f18fc5b44739815203e4ac787950ece1e743e980790e7243ec0d2829720451f4e77083111cd51e765588a4728ee2aea301c22100e605ec0a3927f238e27649b984e901520f3c1e2871d0d7234cc25c85a11af512e60af82a501a6522c62384ed1a420a0c200891e80e712e40438dbf09d201cc9d1857f0b022634301407389d236fc9bc807309720a9c0ba810b11e202dc2a744b986be36fc1ae84b88ea72b4c2fb8ad0897301cc040807b09d208840549379291626341e786d91a660f14085815f1a4213b2220c4bd057b020403d82210216057c09081f111a6130c055858b04b61efa039c35f00e50a764ae815e820f20ac25e407389d21344043808100f605d411080a906ba088c3ce82a7088215fc2c185a104b61b949bc948b131a12f410a81070972576c469807304ff02ac2764107844209fc2618107024109fe0ea808100f6) (ReplayFast.packedGroup 6 0x347e9904f00aa41849468e9f040736fc1a941a5a09e080c82483a5209e36fc74f800d1fa601547bf803b02be0a9416681a501f24cfa1d2c00d1fa609846df8e9e84073dfc0068fd30406098474f82dd804a0b32101c03b22961ed487d85450349031e81e96231efd00f602d91aa801b0034834815f056a3594101803d1d3e016c0129627018e4184824846b1e3d00f60af82af200600348348297007a02a42ed86ef20c247dcab78593182900f66b2800d20d2080c01e8c7320ae117c830403d82be0034834820322260adc1b68f1f05ba1a7434a803d0b42412405683a485bb35941d3403d8406003483490671aca057c15b82770d3a1a5411385b5055e400c2f1829722260a942ce892b05ba15e4832803d0f0a20fc13d9057012a32ba01ec36d1e3e057c15b82b50f8a0ea482b90fd242e413c02884db007a41821d4cd65014a32ba101c15f055e400c1018e9f207a09a414b8f7f063a346a1a9c4692091080e1b68f1f001a41a402d8041011a10c41a99048801b057c1579003052e003474f826d02be0abc80182a50fb61dbc88385e304f6001c1d48f7f024b0594833400d82be0ad46b28203001a031e02d822700823094087817502ee0e8c063812503e1080e2e186a483b3080c0ec408f8d0a1a82046c08d00e6023a1ebc46b20c10e962309056874731ec3aa435388c245040529056801b003478f434d8082510442788270abd0ce637a853c865f0a9c2464329854e249466842cf8b4235fa15dc379057607e2146ce990d963a7a145c3a5074600ba11dc32f055508e62c1857f2899076e05485310c56168421585b30af2167463484e5278a109a0ebc0a90a621a5426a8a33078d06de1f7840c83171b941bc8df6828308e45be8227184d04ae03982cc805f04ac4e18073005e0b32095c02f14d20504533812b14d61c4c1098a4714ba0d4c0c5402f94be00bc472412b94be076c523814114ce00bc43e871d122615740958a5903f204f41a6867b0d06298c11d8797065208e40db85db04ee29a4001871700d6075c41c41b7805e1c740ed8a470aba29641a6813d0cd205045338df70a4a0a2c3fd875d036e4ce2145c1db0282299c90a8a5c847704f43ef875f09c64ce4202806b00061a5421d41db948e0504533802f10fa13d45318a5f0e3a244c341855d03f229641ee8b7d047629520ebc14103ae299a0c5c35507cd05060af8a5f016e47fc53485db0481036e1a08402805f297c43e8e0314d205040178a690dee01cc4c082cf14c2127c8f880da828329a4382828a805f270c0178141051a29820a0c9c3148e00bc05b898100de170c9088a5c81b700bc4e180731302036c5338a690e2e18040a0818b0b86189c0ed88290fa21194240418b80e6186c1634141805e270c5238a670e2e01cc4c082170c02585c76786090b86186c52a402f94ce0ce4534818b1302129c534821303162604017814114c50ce643e8e0314bd0b3e308861d051a299c39b898100e6062c4e1402f89ea00ba146c6f7051a493c4c0428d8c22187439b418b83ae02a4534871704261804382818b14c613d4a3a87fd1046189c2e1828bab2617dc535418b815229a40a0c7170c021c142fb8a6b2b26256c2e18a650c4e48c4676402f84261c5c300887f094e20843fb87fd10061e243a588230c4e0a2c0178a550c3a298494d846725ad00be25382130aa60f5c06c8847236a3574081804f0b56178c01780970b96204487d872903164c740a0876485171ff43a5806f0c1245cc52a861d14c1077e035800283af12842518a69015226020e6c29f1e7502d614681f8804b01cc01180b5004a10bc9c38941015254bc2cf85b31b7e042c0878c9b0e3a057c876807307ca01640eb813f039a577426941cd839a0c0c6dc8b26816b01cc012842f270e25040548a6d28a2044c1ed854b02aa123c65b84570a2e26ea012c02500e636fc08780231e4500961a08dbf0226042c0878185204a12f42cf81df24f61a44a2a8025092235c42d78615016a532c19c86410b3902d6089810b0e1a167c05494db0c2a1a5c1a080731952009c35340258d2e1a4403980a9016a0b3c1ed855d18d200920efd025030a0d0403983dd26522bf4263828b03be07c405a82a501a60f742cf86910d2e08142be82b7118e34143208338897b043c0398dbf204a06141a081130216057c1ee932915fa0a2c0f893431ad612f415f8f0724560cd418e8394897b01cc0548a5a89370de4362448d924a333a0efc1df255213aa22cc2971dd911460398022888342dc23190c0885311cc67c4423897e57c430c88fd0c2a10762ec89088807024400143d58a7612d449c85730dfa520a1d4c03327790e8618092f2873b004c00d808c87334e9427842578666095a148c5fd05210e163c08cda82a70e140a9404787fe011a1bdc33106f60202055ca7d015629ea146c5ed05190e5e22f90ce86ef1684201434f80e602a451784a114590d161d48bf8865b2d842508b5e837f10740df42ad843a0ab2174cbf31526306c2ff8c2285a3011466a8c5e857b0a847aa42918bf6301a127cb2f164a1444599407b865a01ec0f8422180e602a452241f7a97e2d520a1c143267502ae24d80ab03ee29e41c88a8283ef0e741d48bd6837f1abca8e40e781ce03ac2a88b34833f26740df83990d99065e6838b56832316ac12741878852))))) (q (q (q (ReplayFast.packedGroup 6 0xb162388fb285270b147d0831f0bc20a4c59142c584b639c40198d011a620f1417a85e3052e08dc8d682788587444c680836302be0adc15a82bb001a0d947d08d3108da11a40668fb705a23e9a15dc32b1012006c34e863c852b0a547dc8d0105420a7c77b8fa101460de40b48276852b066425d8245852e14247ba41f184ee000a0bac25b0d4a004416682bb102243ec1228fa7085a3ea412d8fb902be0a940ba85f31ed105d601194a502ea05dc03f82451f4e10b40af93291f66010c00885311a020ad415781f11eea249c6728ef7052a08f215dc25b1f7209147d38fb3008600442988d01057609ac1318f931ed2016c044817702ea057c15a81f1124e33942388ef68577096c7dc82451f4e10b47d4801123fe4f9a15cc733102d0916008847708c20912155c01105990a1e7d384691f65096e6df8fa71f660094235845b048b3bdc7d58219808237820ccc0331f663da42e1862318e21b9c07c82a528360b1a0c3c1870a7214cc5484187952a3082030c7f307ca01842ad417b858a10820a2c2cd02be184c15f40f782fe051449b40a78762029c5d18b3307222e52053c6c7088a0e7c1d58b92813f086c03983d90326027c053817b0c8a05f42088695025614c42ed8a330c22184c42780f6814f027c0398531014e05fc645812a814f061c04f81fb014e086c65a819300e605d491587cb1ad606641c582bf09c225c20ccc0a702ea35ac04f80730a620b3410c8604830f029c1de835f0641029e04f819307b2086c03985310d3605fc053933100824d24aec8d790abd029e04f821b0d3605f465a81fb1966027c0c980730a62029c2e782cc814f167c1ec8c491add027e10d8cb500e614c404f817d0d4a472c0fd80a70256110c3408219083d051603980412691029e0c995d90331027e0c9814502ea1914122809f131a061c1c5409f848a05140ba864503260f643498699013e33cc053838b0dfe207c09540a7814e0aea04fc6990d2605141228073043605d4322819307b2010404f855f04b60aec1c586ff0585096e0c98187070509160398531048a16442c186411ab61c8c0954245828a01cc10d8cb506be0bbc1ce81750c8a057c15c881f139908f611e8287132d08f624c84a316cd061e158815e828b49fc1af821b07b201cc0a2948b030e10cc0164145843632d48c281450c6e061a11dc5270a5a2c3a0c3d181230a0514225927f06be064c10d80730a6204ac391823b131a1a7c1c583870d0219fc466815f030e0a0c200859c847701cc298872307b219b432e8693117e26cc0fc419999660e2a085c2b32b3102c6001801188a2004203ec2f9005d00b627d823a802301cc0588d7700fa00440878025005a0a840cc8f26805b00b408541d984c63462016c47108f2421c841907b210a132c844802d098a4202085cf271e4a3cb4311810a833702a455e419988e211b479584cb0d49042e45381d91ddd02c60088d528107096c2c5836a80fb057c0cd80b1010601f4089951926da042c01282af151a472c0cc419b8162020c03e81132a324db4113810b004a162c2c8858324ee096c64b82af107a10946b786aa8163009454680a9004a01f4089810f0022020c058815f11ce1d3c152823d01423c8442090048163043c03e81132a3200440858083004a02a40af82af016106661138c4b0e3a0662058c2f5044e1a943a7865d239602c40ccc83d1c56109415540b1a3961a9432e8b1d26da089c0cc825b083e0914015844d05ea367c2f88c8107a602c20ccd1cb0d4a197433682f5044e094c20b845d1b3e02c631f90dc80230d040398113021601f401280a90342004438e836d162a04fc2c281730cfe0ea41a984ed0e02137c179401180e60c6c0af81a10682044c085807d01060094058819905662a34352865d027e0d1c69f801107a506660588341004a02a460e84ec816301cc1a0802505be02a44738341004a02c45468073021e0e9a058c08300e60c6c03e811302160d04122802b02be094c05488e7021e5464012819b084a02c40cc8d6f0cda32f21d4c3410e3a0db46258ce7027d0e9e1ca83c72b4d0e963b5937086db1a1463343538cd60c7218dc341044e08ac00a885f1142221c44e42df951a04fa164c07305bd095e37e86f5080e095a101d1cb183a312a008c02100220a043df41a581f216ac0d240c7835600ba049d11318be0cac8ec894b056e09da02ac033060e09a411a400d801a3f4c830805520d2024c74f804f018e3c7c07d82a10f35031e0068fd301263a7c02a90690b561bec10183530dce0a9416487230c5a0a5ca6490028127024c01d8f7e81170174216808a8127080c0068fd300aa41a42d5826320c20db478f80410c46172440c8779046608d414b829f05ea031c8019045194a024c44c815f00460b3439682b106350d4e83080550c4641a2101c20300aa41a48308353209e00347e98263021e346478f4353874a0d4c82443a58406043c1eb8f1e86a701cc6bb820381f200347e9805520d216ac1318e9f0066013c0d2c0750e8220642e541258b6610ac2ee405580aa41840068fd304063a7c130804f024a41242d0842b22323c7c07d82a1225904960068fd31efe04946314055801a3f4c82780551efe06941a9903d04063a7c13083a50eee1cfc49a9066874b18a47bf803b1aca08d417a81d70bc1080e101906086a7) (ReplayFast.packedGroup 6 0x2172277c0df03b913ae2ab855318124e82274c5590aae58721b5c31f06420d6c1b544e7a676556414844e5933e2cc42fe8bc689c756cc39644e18706029a26fc04103822a62255c4ab2a8d135610e896b063e123401544cf85fa26e2105c20b0dc91166150845884170f1435c86dc841300bc10582091321071e7ec825f04d63fea0d0c1a1038d130e0d08c7886d706841b540838342020a260c1a129010e8e0d083a283b706840ed40938342024a101c1a10405075e0d081d68937068424d407b834201ea016c1a1005912fe0d08de8897b068467e408183420202175c1a105d50e260d083888977068437044a7834213ba24fc1a11975098e0d0826284b3068412c43d383420f4a014c1a1005106360d0818c893b068465744978342190a246c1a10e0106760d0819c852b068414a4481834231ca23fc1a1186d11ae0d08c6888cb06846c9445d8342344222dc1a11a4d115e0d08d0a889b0684653444b83421af2222c1a118bd00d60d080348887068437c443383421bc2214c1a10ca9109e0d0863c884b06842e24421834213f2208c1a109f510360d0847e8243068409044058342104213bc1a104ed09960d0826483f306840fc4403856e55d21f9c18911d50fb60d0871f0d6e14fa1aed31f096a4882173c05d235508160d0822907e5027e55894791575008649d81a1013e10141f691f706ba1a140398531040a029c20186412576004c01084210b6a167c34b859d05f605fc6348c991b7e3692102c20506ba1a1403982e70cfa0b32173c3ed0d0a01cc2989209081908168fb82e7013e0fb41ae80730a6219b421085b5040a167446385e9256649ec8e1442186ba1a140398594840b06842da8d2d0409103651982cc813f0d74342840d013e4d4469a440d880a24ec1e34407813e0f1a202c4050ac1065e53f8196880b47dc18b84038d0a0d7403985c6832f00bc28a819688033a3c57c853315e907c60d081f087cf125c05489a487bf06841d193208777081ca39439f8c3a185c580849687231a0c98f434d83420d32168c0430721099e185803b0775095e7cc825708e23bc212bcf9908be3e5c1cf8f9500c606de0228de0816b06843c182af0032095c05a41258b420492031cf9908e2117c234846d1de23e5c7ca8f9d021e250c70684c50996398c7cd800d00c63d841688f9f0c4616ac37382670b920a9440884b3036e3db2168c9530a86203a031c1a11f3211a47ca845f1f2e11b47ce84c51f3611c477884cb001a0a9c052804505a22134357810f1cc601cc05487b300c63db461a829700660c7c2f0823716621dd42fb8a2a870f06841c341e38c22078c66e43dd918221d203bc31100ed0f6e05480030bb60242097c119025d0f66391927287af02a403989de8763142c9ce41ab9e7e06ac84c4089802202221d4c4510599071e66a8c5f038d0e9e9ce89bd23a50e7e2348f9887230174216808c87171eec1fd4387821e0e8c8a04385901a44fa11ec63f015208f21bdc31725750db6051872e80ef00ec46f938900ee1dda064c4db0622046c318831b096220ec3ea85fd01910d4e08c863323c50bbe614912505dd00060008664869f0c4431891210fba1f543bc882d0ada20ea18dc775101a0c449f042f982ca0b8e110807301524cd2085c5e902150b86234842885bf1c241c24293803a0a4a131c6f304c508e639082388117010c045405f80be2a3a162c02501210b0e1ec84de857708ac1704295843a24a2149c00f05c50a1e153866083c716cc0f142638dfe15ba12dc9cf00e6261211cc6b72a69066625184a1133602a45d6418197562e9450c849d07bd02ee291802f017626120bac1810942125454d410d80e60d8207dc0110152125a03ac033007639aa006c28702ea0034086825b1ce201d42158fa900a208e407d885b225905d6086825b00050036086825b0006043412d800c81f70a5c14a8f7480eb043412d8e7101f608e403a804f059e3da207dc10d04b639c42d0823904c235fc7b44075821a096c7388d891dee03ec86c80750e761dc4912410d82ea066473880431f723ecc311810d011a3eac7d9823900ba316ca188fa8821b3ee41628ef702ea06647388043223216042c3918b1f6a45e40528623047234042368fb70a8631bc29d846f183e04341a782458d5e51720bac19902ea39c207dc0fb1f6506667dc81990c463eca0ccc2631f7209140cc42639f7208e41368abc84730a1c13182391ce202a41498ef70542139c7d9429381520a4c7ba82b9808a4d22149cfb304c602a414b898508be11c42518fab1dee2aec8af87e084c708e4738826304d23e4a131c2631f7208e4006ce71001a09847b44263847209b4738423982ea02a41498fa704c63ea411c95bc85270b7c0548d03015221e2131cfa704b63ee4310826305724f9a131c25b1f72098c7b4805b1f4e1df4046823980823bdc2358fb2801b089c0af82af001a3dd47d984711dee0b0c6458292801b08e41b191131a020a9415782b7056a3dd415d800d06ca3e8416682f905ea210477b82c31f650be668083c51a2235cc77b84791f6d08e60af825b1ce2340415282af056e0ad41498f750bc60b1477b8033052e09e4883876f046e0bd417c82390bc20b34039811106c21a741bd42f98b6a089c2ee8d7904ed0a4e1578f75056a0adc88982a51a020aec14982df9dee)) (q (ReplayFast.packedGroup 6 0xa74045851f0a2a1aa2077cdbf0442095a06fc0df085a054206fc0df022603bc88c85a10dee1c1402186a5011a043c1d183df18b6127404840ef81be010c9d1858105a20a9c2458c3101de45e423789610d0d044e9b180dfa74616042d182550512131412b829102263cd485380df213d044e021865f02260cb2148d3a30b46010c2d086a5004601cc8f886f72b810a26131846d08e23ce2131d0a308f23cd212ac043012702a4049423b8b523382110d0a5213a41b40ef8305007651ba109d56f0045020e03f817704aa0ad426180850105077e852826b20d904ee09d90a48227043cad3811300e602346e19451080a0a3c1be831f00460d1c6dc41d9a7f6237a0dcc16719550156183937500a9060e1c083fa81130224046408580fe0214509417b82f602a4282911303d607cc00182b108863c8a0bdd11305ba000a0b9c2c5000505a629d835c82af02a4092412197d612644d04107820e26a44d7898308e217fa083c4991516302c5ef8c1081c7030c42683b281bb12fc1e940cf8476140458540938c225702016c2f5005a0c0a036ccb12559018e0b28ef2803b3624067925d004e030c084811100e602a400e8431085601142d0806d054e0c7c19095b50126123411780dd2a22038c0af82bb020e16b4031958e820f05ec052829f047a041a031c0730152018c2d68fbb047a03840b28dd081c705a413181f080db3624067925d004e030c0848111003a10c42158045071a0ecc1e181cb077a13440908157063a0d040af911300da0acc28c406d854a034c0618073015201142d085c30f7e24cc3009503106a01b4071823d0732041e0a1958880db01cc054817300da088499d82910aca084c27a8597020e1b2461f406d80da139a0b9c97501c205cc0c18165072d060e14b8f7082e70a5c7484157845621349d340cf9b12373c0228027022206e40678073015210c421585a10006444c0af84ed08c652a4a568d0481bb1a54a5540278306362200ecd8908564ca400e81b719ba0b2a00ecd89085630c42d09523101e1c1499986f702e61c1407580730d460d6c06e801d004e0a9c415815703b9037647a94b91c1902961d28adb26e1014636490a280134e243bb80091a2900367c4800d08da3e3a006c0a508f6076477781df08d23e0c22f8f8712a63e146c484311cc201447c680450a4a132c606800d09b618c420787c32206037425684b11eee13fc08b822b22f2179c07740a583b23bbc2348f8308be3e1c05284530512150c706428988d23e0c0ec8eef08be3e1c052845322223dac14b823d25ca113c3f041df9f2211a47c1846d1f1e132c144800c83b314f47c881df1cc211a47c1804305a23e140ec8f5f00b614b4046453d83be39842348dbf1f0514b60018f89002214b42388eee8a5b086422f8f868513170c296414d86e2313c0518d810b220a24178945707a6004c0a68445194914b632786a48a4718cc01f87cc88971a4c46d834281cf16fc033844a8197011405280670b7e089c70680cb052a0444073844a8a3b1b2c86a451986f207c206dc0a90bb6036a19cc51906721a8228cc0a90a6216da09fc341059a56dc09f8025000504fe1e186690682023c09f451783820314061884d0889117622e814d045d05be007801902de1d6228ac21d258a0a9c11781d28a271c7433489130db910762bf85810839143647e95f0813300ec18888df277e1dd42bb80988a172aac2fd8ad0893b258424e45018a662c1a213c427063d13f614f8e4a89f707e4495849c88831b2477042e185c2110217bc2f7117a08c227bc0a3264113be333865b118e34f2275c6db0da63752158cdbf00050a26158828889d3006c213429582120a52257c0a90a6222fa242c10f0005118e15280d3118d118615994f0813b02742424395813a1da20f3c09d03cd0d0e36b86d303f1021e1ca84610042021c5588343155911865558b25072a0d240108b2087ab128439a434f932e01cc4fa40b990a602e44d18bf51342447c28087f903c24baa121cc2113562a445f88b5f0e2a26c40f088c883bb0ecc1e5402d805a178204ec84b0486223c0ee809d02ca0d3a121c24300ba118c020809d069e05649ab42438486214204ec24310a2224c0ee809d07aa10b423043d5813a4d8c231434f8aae154c77291548487090c42e834f013a224c263847311050d3e04e834f0487212c1ea8893095e1f5c3e081dd0486223c6df93a1111512beb1081dc87ab15642aa855709d212bc00283d489d315642ab87d722061f043dc8c89081d0f5600493db081d0d761ea86f506b9118e4378477112621bc04e84cb09f50d76379835c88c3223c71f834f89922172121c5570aa6059412184e8813b118c277886f10aa0d3c449804508c221746a787d90faa1f2441681dd227a1b441b681cb10ee0274706886c88c3118c1a784c511250d3e2318855069e2174230886d076221dc14b870f03b90d3e2aa834f03b9118e441846308e6224a231c88310aa13bc43781dd0d92155427e857f0b0216841fe888b08c60d3c436885d22f212d442584eb09ee2144694888e89fb446427e888b0a1610b442584eb10a1142e447888b0d9213dc42544fd8ab2155c2a98dbf0856212c447885102ca453a27bc5570aa609b427b87e50fc6205441790fe89df13bc27dc479110513be42a84ef08ee224a277c4ef098a) (q (ReplayFast.packedGroup 6 0x1a6c2ed85d31a5601cc2988147036a107a14ec45f21750a2e76481631f450a16223831e84eb1c4c29987a8848f0c641a183c88487123c121833d0b7e31dc6b74243a1c63582106d0c31fda499c764420384da43320fcc63521a101f60e9807c833f067c35c80a083670ed405495a2834f0b34298854d0601061e1a88cc10aca06ca05cc1a7030e090c77d80b918fe2a020fbccdf230900260b28009046907d608b911c836b24cc165419b8e4615220c4c285057505be166816f15d905d610e81f5039d05be0b7800300222bda0b7caf702de2c0c1a080b7161a1c440068c7f0846563a0b7c34107ae02dc58684f5001a3baa0b4c62910e207c2081c1030e960e520aac0a90a621a54519413fa456080a067c23d068a05d2042ce4d08d245d203dc439010a068c5bb853500f502165aa812b14ee00bc042813f16f50216017812b13ee02145b7872524722ddc27a80cf07e214942898016827f04fc92e8b76827f14cc067407b96aa02145b7812b13ee13d48fd807b019d035e29c874c810b035c5b0813f16ee02140808abd0ba617643928b5506aa033c29282cd0022000c34d853318ae2dea080c6f30dee0aac0f840858d0604fc5bb80852b2604045bd8b15068214445aa41018d06564c5bd813f16ee04043798d5f16aa2dd429480cf06820d445468b30827f4974080c02f02022dec5aa813f167e0d2c0aa8b7704ea05a20aac537019d04fe0808b7b005e2d5489387af0f4a05541c8813e82d305a45ba413fa24a12ac5ba4101805e04045aa8b310cd61c7409f8b7704aa326c5ba83410a56033a09fd2e70599040654b8b77005e2d541a88535019f3bac0678b6f09ea035e09589f6819f2d842b1872518fe02142ec850d0479021625280110876105411e407b96aa0a2c5988a7d03ee2d8403d947d167e0d2455e407b86821c940f9807b010a27da03dc34b047e2cfa00cc2830be1003629280d7019e2a1408080190786062403d83c10786057c074821d001a0bac05492390162568c514400d8d0a057c15280d302de087422e9315078201cc09f8d55001a0cec1bd8311165901ee1e183c102be087403980a9054a034c29283610d0a1c7433481b503f2066c03d845d262906d60398023043a030c068419b80e619a438e86850046057c10e80a9054a034c29281f900f608bc068407b82be094462684ec8033035c067815f020203a410e807301520a940698525258214548f5800f0032066c0da825109da17bcad7807a836b248c1b0419b8202121429281d301ad062606b80cf247216ec5674101819e149416680fb82be0a940698300819f03ec06785330bfa2aea07dc101059a457c06b40cf81ae497408080d7019e47fc5888af90e4616642ed80fa8203035c29280a900e624fc0678195031222d45878b1109422be40808b05096a357c20d86f3053a24aa080c1011b59062649f8533029702a43e34101843a25e206bc0d70a5e1494aeb40d7952e2a14326406d957601b406ac4a30942066c4c2406d81aa2aec2928ab12492150403640d5805e2aec10685251572153c06a8985015201cc55e84a119da200c3d88ab118fe091c1a0808702962abc342878681ab03e40178abb0176033406a871b1561035655d84a31572062410688970a4a06d420987f70ffa1fac3a5810101fe4b5c06b80d901aa00cc55a8aa90dbe123c3d9843f1e26140c94085e30dc609e2181c6850ce20d6c9a743018cd21cb449084e285bf004419b42a3878a0a8c1e7405180a2429a0a7c14f030208b460a42d1886a007421d42bb835a2aaa151d2070815031e15180c684b30b7c12c429d8b0e1072149c26b185502b623580ac844315fc1104291808a0db209dc5db027504fe054813e821718a4085425d80360a4a018c0310f6d06fe00781be84b3097412c42218b16105a096c10f069903c611484bc802f158c00b80a9025a14d4078412d802e14942b183e70522088461880eb01520f54a5c8a3b2a1e04b2110c2910ac60f9c2928017032a130410e8035053a1adc73784cd2bba163c110429d802e02a40964221845e351200bc2910ac60f9c292865f053a1adc30893030e5a1124298801707da088214ec4a30a6626ba148c4a30942149c4d480a91835021604291c283f30acc14786b503f10a260758011082a4954929843504c73834aa742558d06256a111ce011ac108861b7895084274bd4ac74205854213f20d6c29f25c5063608780cc82c33fb42a390b482a317a42f68276828f1974102413b8b9e1754012853102761a54048839d159a213c6df872309f6051ca158388828f166c662413b804a024469580212456051401285d5159a1c8c6df85cf0a6206342438160822700fc01c8f3e81f718b430795b32972357c25783fd18b103ce00c800f104e043ca20840481df0c0498840df96aa02a44c840838106132c07d826301de020c265811301be03ec22881d3099236fc07995b3047a4b84ad38433028e08541508f388227088c01140fb870e03ba041c0ef08a203bc06f8dbf01061b0c07d821307cd03ee12b82710275020e077825701be36fc02182a7070e084c07d90a704e207bc0d6813b207e016c1958083011103eea0d80f281df037c6df86a50996575c07780fb1c2603ca077c0df1b7e1a9426595d704ae19a426491cb00860a9c850906d2146059c077842d00ba) (ReplayFast.packedGroup 6 0x1561888e8d1a260a5c4ed81b71da5002e0b6807f001500f6816826d1d1900e673582611ecd00ce158816c8037120c836400b9dc209a4844400988764462003c0072036002c0048509226500260049025007a002479f92250ede43ec01c8007203612cc8e9801b06e2411c01983a920e900f60048f3f00720a8403d8007203642647d181ab08ce42dc8e983630bee099a019c0091e7e48943b790fb0016430c003901b09661ecc1528fed0b5650ba00dc00b000e006c80d4009800e406c00482f5006642640a6904705fa3e8a019c30b1f45002601e8ec900663e8c00490be807b001c279901a8073002c287401b854a0abc106400b8036411c005907500fe43141848fa28037001c80d807f0016006c473803905423cfc14f909903fa00f483a8fed04be43141838371274e42f40ec8fa2807b22642ae8d3d02021c2a01cc00b20ea001c80d801b11ce3fb412f807f218a0c1c01c803d0c5e18cc3189047217a049c1188775101a196436586c9213243041b8814d03960bcc181806c807b01fc862800b20ea0c1c01e860d0cee00cc12f80c11d923fb40108c24807b001c80d80a3001641d403f90c50d961b2484c90c1039648fc02a403980fe43140059075060e3cfc08980390d9642649bb807f218a001c80d8633208e0dc48e98467216d00e603f90c5001641d41838f3f22b21dd440686588037002c003901b0027000c2ed80a9058a04ec09680f709ed002e003901b045205440058c8b189e36ea005c00720360544005807f218a07147f683a91d9218ec019804f046a1dbc3ba90fb101a057c15291ef0499002e03f90c506223e8a003cfa30036430c0058ec904da0a5c3ed87770e7e004c2f1876f220e09f40038935217d006e00985e3052e01fc862883b0ede441c2a2827880173e8c01d80130bc60a5c00d83410072426418582370ede1ddc3ba8773220e1d5c3d1881d04fa09e400582a5007a170c03f927b218a3fb43659615289e04dc15483b9040e165a01ec01300760a5c01c9099061608dc3b7910719ee3cfc02085e304f20a9413e800b007a025c02e808902b204a204bc03b037d00f68998ab7007900e601d8013052e008c0bb83871e7e33dc883876f107608cc8ac90c503860bf403f904722660dd41b9869904b1006e7d1803b0026178c14b9075060a08dc3b78777220e1d5c67b827d04f2471479f80070016025404d90b7021e006c03f90c304d6025c84c923f0072068c4c7911d041e057404e4097821e025c0d1846e812f09ac7d1803b060a08dc3ba87a30ede43ec88e83b7012e0d2c0c88fec807341d47d1830500760c5c91f904703460a34097401b821e14c40208fa3007641d418282370ede1e3c87d90c502060e8485e9047024e00ac02e805b1fda097c0b0832303aa03cc1904013852e0d8c0098f3f003600e40529075020642f48b093a70642045c134825f04d63b247f690c3066a16d402f83b30319045e19190c51f4620ec3ba879920ea0c1c1468356820743149fc8fa2818309a412f826b1d923fb491590c2814b3e8c01c90c500360d8c14b93f9217a45841ad93a68073006c0098f3f06c60a5c03f864121863e8c01d803920ea0c5464982f105da3fb4899811f02460c8c2d58233088a1dbc3b890fb2202092c15282aa8073006c7d1803b00fe430c18296230eee1d5c01c80a5035e430426390bd1bb642fa052cfa300fe430cb1187770eae0c141a0828d0265025e0ac8c25051500e61b18fa300fe430c135830521320dec18b84eb024e0f3485e81a32935006e1b18297208e0d9484c8fa305fa046400d807f218600e483a826b051a133a01cc03b052e08dc3bb875706321dec1e2401ba08e3e8c01d829705fa08dc3ba880d00263cfc1b2909906c64314319915b2182072c1e586c70c19004e00d82970bc6025c11d90c500fe430c009907504d648943b7910704f61ddc3a1875700720d8c7d18305014a030406c8103208e0dec08b8d1c82070c146d48369025e056c10781630205029600d823b218a0a5c04b807f2186004c83a826b244a1ddc7d1828f0db6178c3b7910704f60a9439f803906c6068c1e48317208e0294192821f1fda16fc0df40a5a08e01fc861907504d60a5c052421f86460c947f693b524ee42d41378ec8814b0bdc165401b8476431403f801306c619a484c90c320ea09ac0524013847643140598363052e0d040e1909906ca411c18a92bb1f46004c00d830b018e087c334824e8387431403f90c300720a5c16382a50536441c3b787db04663b2489980230806016c15a8cdb09860a3c0e18246858f431418c807f218600e414b8fa3058e0eb4a1f9047216a0bf41f585a9046e1dbc9d98639051e0b2e26390bc858f0c6403f90c3012e00e414b8fed226648943bb87710e86440414786db0792068c06080f905570b1c3108652851f02cc0c2423b84763e8a02ac0551d910a3650190be84770c442a2884082b705640ae815b20ea008c76441bfa16a08ec86141b58e4605548bf417fa2124e14146865882e705441474147856612ea032c22f037e019401a849f081104fe150829728ca394a058c0f3026101fe34d80b100fe0f6a058c69b027e02c4166413f80fe1a6c0b9407f80e614c434d807f027e05fc020808d109e0bec9d6413f8d36000c09d82dc80ff1a6c0bf807f0d2e051c010813e828f)))) (q (q (ReplayFast.packedGroup 6 0x1adc48a80df0a4e2d72078c0f10a1e01fc3be8b62822f032c000808b07f202a4170821921d103c6078850f00fe032c000853321aa1c3c7d740b18162022a078c50f00fe18ac05480f10efa037a078c50f004201fc02884410116016e2ed812c80a3016c02840df8dde47d45af40cb918a143a037c86b02be01fc02a806f0bb6045c19c406f80aa01fc38f80210ac602a429883411df617442eb8ce327de315a010c0a900421c7c0af86e900aa01bc91c80cc80df176c5af402182be01541ec80f100de032c55d8355069227d40108b3c819702a408d80cc80df03c41ec862b00aa02cc05485310c422ac406f8b5316ae046c9d6802f041201bc07f87490ec208045a094a50195046e16480da80df01bc8f889ea81e30f6407881138bb63bea078c45500a9032e09881688177170c28740a7835a0abc7f1408b80aa057a033c07f0ef9015602a80638bb60f6202ac05500ce018c045800d08ea0002045c08b1566015400083f9117209ac77d408b85420152031c0670152015403183f91b7e000400680bb0116153400183410801022e15e807d15624a7c55d406780aa019c05483f90002457c05d40678482018e03f80a90a6204ec0af861302d207c449080030152018c010835b014e0f1c0f786ef1d75018e391861300b2018c1af806719de3c1a033c0a90dde45d2031c429078e07bc2d88b2680ab01540f78f350116019a02ac0551eb204640318e5301e2032c7ab95b312da09ac20184571e4d032e02a80ca81e3049402a8f59023201fc7ab8f070a123c042d5896d0c42019c1fc83e90ca6461c0c285f51022474c1d8880506e23d4431c8f1c80c701547ac81190c42019c1fc811300c6049c08d80f100fe3c042498f56823701547ac8127024903c603383f91e0e1ecc81240558c9e1d1c02a8e5300ce03c41c5877681e3019c1fc8113046a03c411b40558232188403383f90226015479a830d01ed0156327806702363c9c779874702463c7418980550d8e182c3878f510fce3c1a02ac11b00ce3bcc02a870e8247019c77980631b21046e779806702320a4c09d8f5681ef1cac07b87750af60e1208cc15f00ce0fe4089806302363d1c8aa87bd0e8204640918e53024e4f5a091c12307523c9a091c1191de6019c615826b024504660338ef322aa1ef43bc8f590e1e237c08c83a9143a0abc78341198232394a093c06b04d20ebc34d8f268237046c001811b1e4e019c16e8f5705263bca092cbfd00cd046e031806707f2046c34d83a9075e10f409589d682373d6408d83a91ca5046e033806318c6148c78091991e3904667ac80671de61d1c38793d301e33c1c13085091e01018e0318f52811704e4779406380c63c9c0b38ef280c7056403180231ca5019e77980671eb2000446f87470eea203418d8f511e7e196436484c51ea9019e03f8ef301163d5c77982fd06163c7479a864104563cfc2d18ef30d623d4c000831709920bbca2b8119023633845cb81b90b4e16a47808f27083e03c47a380671926485c34c869308d6090a08cc4eb02323c1a045c08b02363cfa045cf3f0d6200049c48159024a394c7a981671e4e1a6c0458f5728de3d1a092c001271205947a9412380fe3d5a045c4510115046e08d84c91ea1015678381ef1e4e1424780812305ea0c4c77986b11e3a04941308055004605642fe8352824b237c3ba85fd0c3d048e1e383cf24c60d8c0d18f1d1de60e843c987910eae1dd4400800111bd047e1fc800082330dc418b83c6822f04b40014103861e3ec2080c21b089a00a207bc29f0d96368a04ac0a92b160252065c07f1eb1005e00b91fa81830e340cf8cce81730f1436a809b097e0204a6740a5871a067c2778cce813b02840c980a681370a0424d409581522fca044c3bf18b9017612b817902ca081202dc6cf0a3901561508e52807b0434aa7833e806714240d640318a124b7a004c2731d7500060af8007000200246df802307b204aa004c0431b7e0a9406981c700b60224046819b13990006003803300ea057c152800700024b7c157803d0bc600c414b805500e601741368095046e21043b783af220e20fc13d80090405025617a82fd06c20cac82f405d80ba0bd417e836106563a7202ec2af054a08dc689876f220e20fc13d8ed30013025406593290e06002202ac3d9059900c6735826d1f610006003815f000200e403f80750d3a1a54ac48055056609dc02e803104c23b8441d831b110a3b6404d8e9c806339e47fe831100623fdc4428fd1013712ec093837f06b6109202ac2a507ca15ac14b805504c23ff404d831113b603a44208ff51266462c780405587ca0a94770831100aa276c68980e91da624cc8c5409b9ffa0c444ed88411fea06dc780405d853e0e3c15083791132371409f4001868205ec2da82b5056e0abc2d082a501a601746bf81250d2a099413b83e1265235e40008f0703ba06b2000c0d30b4216d413b869504ca000204bc32b09d2334a000c07f059a02dc04b80011f5a050c171400181f2000417c90d280030d04188800120523844420801d1ea5000641d87770eae0c440b28000812f39ac7708e8d0622276c689858d1da501761a0817b0b6a0ad415b82af0b4201fc15280d30152017434a85db04ca025c3778e6b00aa3b8204bc0a906824614ab780b880bb02a403f8f07035a00741d993ef0545) (q (ReplayFast.packedGroup 6 0x4054804921da0094195943f09520e0cad3832700f601ac03f8bd480d701342508a7a809b188c037404b81aa2aea024c01102be0c9c284815f2652000401dd5a7047900ce0088001004f11c447040098002004421d83e6800f10342684001806217ec01982f501f200ec0008009224601240af82a501a6009c012834100e62ac405b84f115764e9463f819d052a1baa000c03b002200cc003802500020fe41ad8436807700ec0af803305ea00941a0803100e602a407c867500d62b9455989d722460f4410883f5053e1484025804d0f5e029c1e181e7077e02ba035c03b02be00440198007004a00c403992df04da0abc6e58b4d13da23b41ad86070b262d6201dc15f002200cc17a8007001200ec96f82af11461e82027c011087500ce013804f00d600cc0278027000e009400880a9021a0ccc1958331088a057c47382b704a606240a0809d02e100ce012810d004a013c1958027002201ac00380a911ce00cc08f818880d70424113802500e6057c1b08083056e0f3c1cd83c4809f009c012807302120444027806d04e234241b0822b00d501b6008800725be021a027c00700224b7c0368ffb0022001c76f804f004e3ec401280f90212044403a807102ca434203acfb10616040c03e806e80db001c00892df0012009c003801125be0094088810900ea03e40368f67012a08d43bb873f00f205947fc409586160bf47f18fd100fb190406e8cb280db013c00880750349009e05481190542009c0588001002200941c680a902320d0423c815f064e027a013c0a9023211dc0f78001002201f4156833700d9001e01280a9000e009c047811907f200040ab85c3068200c40af932905422aec55888fb1569023e0088336804f001c1fc8001004a1a6c0ab80f9008a007401381a1222600ec7f9912304e2072c04a4027804a1a6c003801d07f200040af82a501a6026404786e5004d001e01885fb17d2001c05a808f0f4102d600380b1815202c204cc025021201cc1b08083012b009408881090d3601cc0af8361079e1a14048c71d0172082a047c0250222042434d807305ea09c4684836100d712fc04183c4804b000c008c451011e043c05b8011004a01ac0548f2317de09acad18008811f0044047866d2745023e01286a480770004004c091000639ac0af82a501a602a40048ebb00763b842258152807700c418888df0eea203401d85f90cb100ee46f876f0622002475d8341006203e444b8ab104b62aac10883131d3a18cc20c80990b2d0026047838d053e2ac401d8009157e1b942a692e700d900ee14f803b06162aac18a8e9d09923b6416a83932935024600880310bf62aca047c00717fa17ec01840878152142a019c3230152021c0488033023a023c272403382e20cac2d880331555021e0548095016a0cac04388e7013a138205ac09502da047405488e70575025696f84b7010f0a9c04386e5043a145c0684091800e01bc75d81831fc500c6054807b00e605bc00083f9012200c40d6838d004615a4451809500fe1a7426b924f0ae214940b28a232492290204ac0a900f6024401880730046228c2b4816f00020fe40fc80730152059421e8a2e806302a40b780b5021e00c405a80a3015207f4048834102de000400a869d04ee05cc9278d7908e6025205ac0a902de0004058c47702310246054816f00f612147838509038e0094ac1408b8d6a1b041e5408781820282041c0c501c501de79b8471214101be12b808708fa429423690af099642cc26290a901063b0c8e0806f00ed021e23e90ab01063b0c0b2825680df25142848d8c80b702a402d40398072017e2ed8e1280b7069c2034055a366014201cc01b00a2184401c804105ce24ba01cc13b007101461f3800a8073006c3918021801645fc1f3401b803636fc709401b8e4e486c009801b294a02a43aa932105c9006e393917f085e15d40f691b2802702a4a528090801702ec00580130042022a009c08b001602a400d81ad0146345c009402780a22b4a009c0130016006c013807f04e206b43158629016a001c14f838f27a5009e04583870025006e0458013070e004c045815f0152006c88982b50195006e00d808b0152009c003401b8016004c00d86290ad201fc01c831303ad00e6914808b1a1201d405487bd0ef208d401c865708e601549f78edc80ab09840778fd08037004c04588990c5209da009c08b0016015400d80130359006e00d805e80ab002c05d80219b9607f440f401b8016006c04581590042002c05d80a900aa372c8438fb1060a000c0518531008203cc27b802b034607d202ac05b00050086010805500bf02c400140558016008402a80870b6a017c0378f070152201c065c3b30199021e0378021000602c40548d2b028901be01080a90a62000c04580410162028c3d68ca502f9015605d8dcb0a12071a010c00b00420a7c0ef402180fe047401080010c4200fc06d908901ee41b2010c00b003707bc0d680a3015214c4001804105f613da005c0a90a1e01fc02a808b0166002c00d811d0642263a005c0df0a4a01bc010821722f61ff43a58055019603fc035800b00370d0406f85250a1e00842b181128017006c365800a80df015428780df0a4a01bc010807f16ae31fc1a08321010d015606f80a902be4fbc02a40df8a1e18ac03f80a90a62045c078806f0e5a) (ReplayFast.packedGroup 6 0xa0c12e866f05860c7a002c02506b600148768319004e00441688016800b009c002802b02be383424780b70012009c0158045004a0c6400680150212044401880a30522062c3468006806300140548b3909d900ae0238005804a0c641ad8027003a006487680048033004421a8016800b009400680270632007400880050b9a11a400040058b66009400680270632007434a831305ea00540af8011000a191c01f801724461764317847f1602118c1e5808b09020062002c5b3002e009400680270632007417a938510661eec416878f0c661a5400a80110bb211fc1e5836305b20e84002914b0bbd00360068031005602a40b78027016602dc000807309422bac4ee8a51161e1c640de8731159e0efc56f4031800202dc025802729fe02a4ac780eb036605bc059807309422bac4ee8a510e320fdc0de87310222057c5838acf15be212403c402b816e02a40b7800109421b1c3d34027800202a4013816f094201d401380b70295009e00b80150062009c0af802b02ae01d405b800126520f3c01d80250d2a1a7400882af02a20acc036803c804f009401586950d3a01d4013803702be026c1e540378056004400a8025004e005c03a81a9079635e46ab4031804a00ac34d84d709a601d405b8001173220c2015c075004a00ac01b801100ea009c050803104ae0be403b404d802201f2023c011087a005a015c017004a0134008802700ea0f2c0af81a9131a355c140828301a207a405b8011004a009c2848b39062606a4aa78047010601a43c686b30055013603f806f00d6005c00080a9009e12a4ad3804d00f501be03a80a080d701d4050807f000201bc3118011015201aa03fc075079d01f6018826d00dd01d63348075002e0a9c2c4407580ea00946a1815f01d219e41e2831900fa474c284848f00fe1b5405b82770107000405480332b1d01fe05b800107ce244c6fb407d804a057c07480751a860afc1e283190cf20d6c8768017002210ec01280a90d2a09dc22d8925059e135a03ac011035202dc012800100e602a435c866902be03440f48ccf01121c141598223073e311a00bc0a900ea005a03cc9c9137a0b6c1614075816e000405485fb065901c600080a9015501b62088b0080bb0424062851701c6330a024c72301d900c669d8ebb006211c4725403180623aec6c4842b1d6e3afc2368ec1098a132c12b8ebd01923b12018c0310092392a018c05d1a760ae40378ebb0c4602a403d80a900de188c018806b928a05ba02ecebb1a6e374474285e300de3aec2368ec1098a132c75e8ec507de18c44a68ea100ba25141248e7680bb3b1402e832306563a6417f817f05ad017675d84691d6a3aec87682c11ba20124725805d00de188c03d80a906ce18b439381b7091608f202ec2c11ba23a1476291d9054a164c12b894313b63ae2024c4711d7500c62848dd0805f03ec05493d4802f0b34017804917e6005c5498c1f0e36017460d4017800200440248c1f005e306c10e83e704fe203c06280c316c2005c0c7819302922f8c36f924b1709005e0248031020a0e3400b4031809201ac611806d00e600440008a2f17e600c410e827f0382005c1d58b6080db00bc60d806b18461ab40248c1f0e2614944d682170cbe01c44968507181e10fc2478b8501b201b2038c049183e085c0f0806d84ea02f403d406b8a9a2a4c0248c1f005e306c5b080bf07e62fca024c04900d501761fb807a805f00bc02e806b952e308a02ec02f009349740958a2f00622fca017cbf3005e012461183ab00f50126017838d0a821adc3f8402f805e307c25180f90092308c0d38947152501260178859183d00be4d68bf3005e308c9738048805f26b40398a2f000200bc10e81950a8607441c6844f002f08740398a2f0002004439a8c1f07ce09fc00b84c1018a030c12240498a821adc024838d0fe101265f980490002005c60f404980e628bc60f84f504aa305a018ca93005e084438a86c703ca43ac3d7803101ae26b2017c2110e2a1b1c0f290eb0f5e1d8c3ff87ab0eba2a4c01782e90092307c4b1853724da061c27a81bb040207845d68c1702ce05945f18671072212d426980fd1b0a26b40088262809300bc36382e90a76575a017ca93017e01ea013c02500da009cad38071021601ac02e8049002206a498c800101520a9c16f815f0d2a1a74194815103e2051c58086bb005e08542a7821280e301b403580270022017400080a90c060b7cac7406d80d6009cad3805d002206a415380eb0442057c02c848f12de0a0c8fc8b0128d901ae00880272b4e017400080a900d6057c8c48059050201b40f8807f0b7101b630181cd02dd01ae000808f07cd009e02e80010022009c035807100da0cdca4b407182be1a5434e81470b2501b600082df047901ae013807f063d00be1948287032d009e024801103524c64000806b011e00bc01380a9000201cc64793a505122aca017c02f015201ec1a080010c461894037806d06823d6c09e802f040e031c0d883bb07ba1d742b38b5280db004403980f904b60d3c47081b11dd627aa035c01100ba012400080271559017600880d1044a01ccaa781a9047e4c6400080a900d6569c23091d30f1a0384067805c80d7004406882252a9e012411f800100d611848e9878d047901ae00880d1044a057c00083e50479012600881a92632))) (q (ReplayFast.packedGroup 5 0xcc34a800b0b2212041f38285004100ce001850f0e4e44540f58d8924365294314801d00660d6c001850f0d364f4421340338c521a5434d8361067e55242534031806600c2015c611036900862cc81e2803f18a40ed40018002176c0034001800e000439182c90436007c015813b0041007e16480510e46166c308917f0922471c0804001803e074c01782c90001007e02d83c3006a074c10d81cf03260d7c1e340018002086c00f8359006e057a000c21b00020f1c0c98035039d00060e981f70082002c0498000807b11c40424035800e057c01a861307b2018c0eb815500a20d6c02c403b82be184c1ec835f03ad00de02c8050806b07fc00340018002053a019c001020d00c600081208057000426f40278002014a012c001109d007625c8c8a803300043774017897224aa00ac4b91221004600095bc801b12e4132400980020332003c001059900164c98001800e001492e8001047a17ec0088109001a4654002925d000208f40548017092a30b429380090a9a17f4619400980120004234829c801b001400880c3018a0034004821d0029005e002800d002e00642a68512803302a4002925d188a001492e80010bfa08f200ac1950a861c1c206801880230024002821d002204540c2902501ca383a004c005043a004406880090452089c00683e502bd002600b8009002e001410e8025002201cc21d8015098a132c00e80c30396070415380350212017426a8360803b005c008843b000a497400080a917a2563c3288032802b001410e8011002a05d408a4015802e004421d83ff000e001492e821d0212030c00080110152563c07388ee801b001492e80011cda1cf424a8744800f005c0af8865000d002608480050186031410e802500221a6c004815701ce125c0324009800a0094008815f0d36042406180c5043a0b44086868500ba21341288134800f001410e80111fae030c01280c501d601cc0af9189091e4ca412e80e7045e01741f2848d06c201641de83a6800b0034013802500e60444084815f002a00141b08685000e0f3c2258090800f00940af800d002a001403983610012001c0264009814a0282003c025004e00140af800d002a02dc34d8017003a0cbc0038e0d091e00040548299045a08f2003c0b7000202a426b84d322c2178414c8b91091d00160068015004e00140048007002e00760af8025002201cc2ec8d7903e207f43398462800f00140068015004e02dc00080a9009a005c00380ce80130014012835b02be003402c8009009a009c0848111004a1a6c00e831f07c60daa004c0b700e1001e012835b02be04240888073044201642c991891092) (q (ReplayFast.packedGroup 4 0x4008400380be000a000c0150b320004b0f8013000a002a000c0150b32002c0098005294a005400d800b0b32002400980010032057c994803d002a16641bb801f001e2a749bf401b801600542cc8013000b00142518b5e802b004c0058015000a12645ac40158bb6004c00595b30cc608f4169815e8007002400140138a1e000400a869b0036569c31480130bb6014400e95b904ed00766b182391b69004e000801b002a569c314815f07ca164c198845901ea18ac2cc932900c21a3c056851b09b202040098e450d364a14892801f0eda3c348a587b90fca135c0b286d5039213e42b1848880370054888802b23a500560018013800204ec00080090b324444ad380130076008a009c0090b32002c000801b02d6009a008c4dd00a10026000800900864094000813b004a0122004c08d00ae004400980548003002401c800080130e1c000c50f0bb6000c01a80010016057c22a86130012000c28785b50c56007404b40098006143c34d831f0006143c34d85e103322eaa000c003006a0054001850f0002002200ac0030a1e0074001850f0d2a173c2ea87230066002c0178629084200541b08021090245c4ae580508043005c34d8cfb18fa0cfc0f981eb03f600a4248802d0301005628786290e46008423280148043143c001869b06b6) (ReplayFast.packedGroup 1 0x3850f00ce00140058629000600042e785d50d2a09dc006925d1832005c01840058bb6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35608 : (runProg 6 (evenMask 217) (s35608,get4 s35608 0) p35608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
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
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h54 h74 h82 h84 h86 h88 h96 h104 h106 h108 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u50 := (R u54 (R u49 (R u18 Z2548 18) 49) 54)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35608 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,Z7392,(R u1 Z3 1)⟩,⟨(R u79 Z754 79),(R Z4969 u36 36),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u106 Z1758 106),(R Z5742 u96 96),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2806,(R (R Z6634 u104 104) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z178,Z4138,(R Z7667 u104 104),Z178⟩,⟨Z1063,(R (R Z5138 u36 36) u96 96),Z1063,Z1063⟩,⟨Z2001,Z6018,Z2001,Z2001⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6778,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4399,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1298,(R Z5299 u84 84),Z1298,Z1298⟩,⟨Z2300,(R Z6166 u74 74),Z2300,Z2300⟩,⟨(R u127 Z3255 127),(R Z6925 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4752 u86 86),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1492,(R Z5467 u36 36),Z1492,Z1492⟩,⟨(R u113 Z2526 113),Z6492,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3517,(R Z7107 u74 74),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3817,Z7452,(R u65 Z28 65)⟩,⟨(R u79 Z789 79),(R Z5008 u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1812,(R Z5785 u36 36),Z1812,Z1812⟩,⟨Z2859,Z6664,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4210 u84 84) u96 96),(R (R Z7713 u104 104) u108 108),(R u65 Z225 65)⟩,⟨(R u54 (R u18 Z1095 18) 54),Z5183,(R u54 (R u18 Z1095 18) 54),(R u54 (R u18 Z1095 18) 54)⟩,⟨(R u38 Z2044 38),Z6058,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u124 Z3119 124),Z6818,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4490,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1340 u74 74) u82 82),(R Z5327 u86 86),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨Z2345,Z6272,Z2345,Z2345⟩,⟨(R u127 Z3293 127),Z6971,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z669,(R (R Z4849 u36 36) u96 96),Z669,Z669⟩,⟨Z1510,(R Z5539 u96 96),Z1510,Z1510⟩,⟨(R u113 Z2570 113),Z6536,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3601,(R Z7127 u74 74),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,Z7584,(R u65 Z62 65)⟩,⟨Z926,Z5051,Z926,Z926⟩,⟨(R u38 Z1873 38),Z5863,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2947 113),(R Z6713 u74 74),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z268,(R Z4263 u86 86),(R Z7750 u104 104),Z268⟩,⟨(R u88 Z1218 88),(R (R Z5212 u36 36) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2128,Z6087,Z2128,Z2128⟩,⟨(R u127 Z3165 127),Z6835,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4550 u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1394,(R (R Z5352 u86 86) u96 96),Z1394,Z1394⟩,⟨(R u106 Z2380 106),(R Z6332 u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3359,(R Z6996 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z706,Z4898,Z706,Z706⟩,⟨Z1536,Z5578,Z1536,Z1536⟩,⟨Z2645,Z6559,Z2645,Z2645⟩,⟨Z3644,Z7297,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4058 u86 86),(R Z7617 u104 104),(R u65 Z127 65)⟩,⟨(R u18 Z973 18),(R Z5080 u86 86),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u54 (R u38 Z1930 38) 54),Z5986,(R u54 (R u38 Z1930 38) 54),(R u54 (R u38 Z1930 38) 54)⟩,⟨(R u106 Z2997 106),(R Z6736 u74 74),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4326 u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1267,(R Z5255 u84 84),Z1267,Z1267⟩,⟨Z2204,(R Z6132 u74 74),Z2204,Z2204⟩,⟨Z3226,(R Z6868 u104 104),Z3226,Z3226⟩⟩,⟨⟨Z578,Z4646,Z578,Z578⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R Z5379 u36 36) u86 86),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6434,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3452,(R Z7057 u74 74),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z732 15),(R Z4936 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1628 u24 24),(R Z5668 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u54 (R u49 Z2706 49) 54),Z6599,(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩,⟨Z3725,Z7343,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3769,(R Z7427 u104 104),(R u1 Z9 1)⟩,⟨(R u15 Z760 15),Z4976,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1783,(R Z5762 u36 36),Z1783,Z1783⟩,⟨(R u63 Z2815 63),(R Z6640 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4152 u36 36),(R Z7672 u104 104),(R Z188 u84 84)⟩,⟨(R Z1070 u86 86),(R Z5147 u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2019,Z6026,Z2019,Z2019⟩,⟨(R u127 Z3057 127),Z6784,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4419,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1304,(R Z5304 u84 84),Z1304,Z1304⟩,⟨Z2321,Z6236,Z2321,Z2321⟩,⟨(R u127 Z3259 127),Z6934,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4776 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1497,Z5509,Z1497,Z1497⟩,⟨(R u113 Z2530 113),Z6500,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3536,(R (R Z7111 u74 74) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3831,(R (R Z7469 u104 104) u108 108),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5015 u36 36),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,Z5825,Z1817,Z1817⟩,⟨(R u88 Z2892 88),(R Z6675 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4222 u84 84),Z7720,(R u65 Z233 65)⟩,⟨Z1142,(R (R Z5193 u84 84) u86 86),Z1142,Z1142⟩,⟨(R Z2055 u36 36),Z6064,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u124 (R Z3123 u108 108) 124),(R Z6822 u104 104),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨(R Z455 u74 74),Z4502,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1366,(R Z5332 u86 86),Z1366,Z1366⟩,⟨Z2351,Z6290,Z2351,Z2351⟩,⟨Z3317,(R Z6977 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z682,(R Z4863 u36 36),Z682,Z682⟩,⟨Z1514,(R Z5546 u36 36),Z1514,Z1514⟩,⟨(R u49 Z2597 49),(R Z6541 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3615,(R Z7144 u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3882,Z7596,Z88⟩,⟨Z937,(R Z5059 u84 84),Z937,Z937⟩,⟨Z1911,Z5914,Z1911,Z1911⟩,⟨(R u113 Z2956 113),Z6719,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4272 u86 86) u96 96),(R (R Z7798 u104 104) u108 108),(R Z295 u102 102)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5227 u84 84),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 Z2170 106),Z6098,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u54 Z3194 54),(R Z6841 u104 104),(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4568 u36 36),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1399,(R Z5360 u86 86),Z1399,Z1399⟩,⟨(R u106 Z2387 106),Z6406,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3393,Z7006,Z3393,Z3393⟩⟩,⟨⟨Z713,Z4916,Z713,Z713⟩,⟨(R Z1549 u96 96),(R (R Z5598 u36 36) u96 96),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R (R Z2670 u36 36) u50 50),Z6568,(R (R Z2670 u36 36) u50 50),(R (R Z2670 u36 36) u50 50)⟩,⟨Z3665,Z7303,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z139,Z4067,Z7631,Z139⟩,⟨(R u18 Z984 18),(R Z5085 u86 86),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u54 (R u38 Z1936 38) 54),Z5992,(R u54 (R u38 Z1936 38) 54),(R u54 (R u38 Z1936 38) 54)⟩,⟨(R u124 (R u106 Z3003 106) 124),(R Z6740 u74 74),(R u124 (R u106 Z3003 106) 124),(R u124 (R u106 Z3003 106) 124)⟩⟩,⟨⟨(R u79 Z334 79),Z4338,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1280,(R (R Z5262 u84 84) u96 96),Z1280,Z1280⟩,⟨Z2235,(R (R Z6143 u74 74) u104 104),Z2235,Z2235⟩,⟨(R u63 Z3232 63),Z6880,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z585,Z4682,Z585,Z585⟩,⟨Z1464,(R Z5394 u86 86),Z1464,Z1464⟩,⟨Z2478,Z6452,Z2478,Z2478⟩,⟨Z3464,(R Z7067 u74 74),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z742 79),(R Z4940 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5704,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2739 113),Z6608,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3732,Z7350,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,Z7435,(R u65 Z20 65)⟩,⟨(R u15 Z764 15),(R Z4991 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1788 u36 36),(R Z5767 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2840 127),(R Z6651 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z192 u84 84),Z4174,(R Z7681 u108 108),(R Z192 u84 84)⟩,⟨Z1075,(R Z5153 u36 36),Z1075,Z1075⟩,⟨(R Z2028 u104 104),(R Z6031 u74 74),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u124 Z3099 124),Z6789,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u88 Z393 88),Z4446,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u18 Z1308 18),(R Z5311 u84 84),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2329,Z6248,Z2329,Z2329⟩,⟨Z3264,Z6938,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4788 u86 86) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1502,Z5520,Z1502,Z1502⟩,⟨(R u113 Z2534 113),(R Z6514 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3559,(R Z7115 u74 74),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3847,(R Z7480 u108 108),(R u1 Z37 1)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u50 50),(R Z5020 u36 36),(R (R u18 (R Z886 u17 17) 18) u50 50),(R (R u18 (R Z886 u17 17) 18) u50 50)⟩,⟨Z1860,Z5832,Z1860,Z1860⟩,⟨(R u49 Z2920 49),(R Z6680 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z244,(R Z4238 u84 84),Z7729,Z244⟩,⟨(R u88 Z1158 88),(R (R (R Z5197 u84 84) u86 86) u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2107 u42 42),(R Z6076 u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3140 63),Z6826,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4522 u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1375,(R Z5337 u86 86),Z1375,Z1375⟩,⟨Z2358,Z6310,Z2358,Z2358⟩,⟨Z3325,Z6982,Z3325,Z3325⟩⟩,⟨⟨Z691,Z4877,Z691,Z691⟩,⟨Z1518,Z5560,Z1518,Z1518⟩,⟨(R u113 Z2622 113),Z6547,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3619,(R (R Z7155 u74 74) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4008 u96 96),(R Z7605 u104 104),(R u1 Z92 1)⟩,⟨Z960,(R Z5069 u84 84),Z960,Z960⟩,⟨(R Z1918 u102 102),Z5955,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R (R Z2986 u42 42) u50 50) u60 60),Z6723,(R (R (R Z2986 u42 42) u50 50) u60 60),(R (R (R Z2986 u42 42) u50 50) u60 60)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4290 u86 86),(R (R Z7824 u104 104) u108 108),(R (R Z299 u86 86) u102 102)⟩,⟨Z1236,(R Z5232 u84 84),Z1236,Z1236⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R Z6112 u74 74),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨Z3200,(R Z6851 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z555 79),(R Z4580 u36 36),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1406,(R (R Z5367 u86 86) u96 96),Z1406,Z1406⟩,⟨Z2401,Z6412,Z2401,Z2401⟩,⟨Z3412,(R Z7016 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R Z720 u74 74),(R Z4923 u84 84),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5643,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2679,Z6579,Z2679,Z2679⟩,⟨Z3686,(R Z7325 u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z162,(R Z4084 u36 36),Z7640,Z162⟩,⟨(R Z995 u24 24),Z5112,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u54 (R u38 Z1940 38) 54),(R Z6003 u104 104),(R u54 (R u38 Z1940 38) 54),(R u54 (R u38 Z1940 38) 54)⟩,⟨(R u124 (R u106 Z3007 106) 124),(R Z6747 u74 74),(R u124 (R u106 Z3007 106) 124),(R u124 (R u106 Z3007 106) 124)⟩⟩,⟨⟨(R u79 Z343 79),Z4366,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1286,(R (R Z5269 u36 36) u84 84),Z1286,Z1286⟩,⟨(R Z2240 u108 108),(R (R Z6150 u74 74) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3247 63),(R Z6890 u74 74),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z590,Z4696,Z590,Z590⟩,⟨Z1478,(R Z5407 u86 86),Z1478,Z1478⟩,⟨(R Z2503 u108 108),Z6460,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3489,(R Z7078 u74 74),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z746 79),(R Z4946 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5713 u36 36) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2750 u118 118),Z6615,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3739,Z7361,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,Z7441,(R u65 Z24 65)⟩,⟨(R u15 Z768 15),(R (R Z5002 u36 36) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1798,(R Z5779 u36 36),Z1798,Z1798⟩,⟨(R u127 Z2849 127),(R Z6656 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4194 u84 84),(R Z7690 u104 104),(R u1 Z201 1)⟩,⟨(R u54 Z1085 54),Z5168,(R u54 Z1085 54),(R u54 Z1085 54)⟩,⟨(R u38 Z2034 38),Z6042,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u124 Z3110 124),Z6807,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4466,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1327,(R (R Z5316 u86 86) u96 96),Z1327,Z1327⟩,⟨Z2341,Z6260,Z2341,Z2341⟩,⟨(R u63 Z3273 63),Z6943,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4796 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1506,(R Z5534 u96 96),Z1506,Z1506⟩,⟨(R u113 Z2538 113),Z6523,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3585,(R (R Z7121 u74 74) u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3861,(R Z7573 u108 108),(R u18 (R u1 Z41 1) 18)⟩,⟨Z917,Z5042,Z917,Z917⟩,⟨(R Z1868 u108 108),Z5856,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2932 49),Z6691,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z261,(R Z4255 u86 86),(R Z7743 u108 108),Z261⟩,⟨(R u88 Z1165 88),(R (R Z5203 u84 84) u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2113 106),(R Z6082 u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3154 127),Z6831,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4538 u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1389,(R (R Z5342 u36 36) u86 86),Z1389,Z1389⟩,⟨(R u38 Z2368 38),Z6319,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3351,Z6988,Z3351,Z3351⟩⟩,⟨⟨Z695,Z4889,Z695,Z695⟩,⟨Z1522,Z5573,Z1522,Z1522⟩,⟨(R u113 Z2633 113),(R Z6552 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3637,(R Z7171 u74 74),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4034,(R Z7612 u104 104),(R u65 Z116 65)⟩,⟨(R Z966 u84 84),(R Z5075 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1923,Z5970,Z1923,Z1923⟩,⟨(R (R (R Z2991 u42 42) u50 50) u60 60),Z6730,(R (R (R Z2991 u42 42) u50 50) u60 60),(R (R (R Z2991 u42 42) u50 50) u60 60)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4302 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1260 u17 17),(R Z5244 u84 84),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2189,(R Z6126 u74 74),Z2189,Z2189⟩,⟨Z3219,(R Z6863 u104 104),Z3219,Z3219⟩⟩,⟨⟨Z565,Z4630,Z565,Z565⟩,⟨Z1423,(R (R Z5374 u36 36) u86 86),Z1423,Z1423⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6424 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3420,(R Z7021 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z727 15),(R Z4931 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5659 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u124 Z2687 124),Z6587,(R u124 Z2687 124),(R u124 Z2687 124)⟩,⟨Z3701,(R Z7336 u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4112,Z7648,(R Z167 u36 36)⟩,⟨(R Z1045 u17 17),Z5130,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R u54 (R u38 Z1944 38) 54),(R Z6011 u108 108),(R u54 (R u38 Z1944 38) 54),(R u54 (R u38 Z1944 38) 54)⟩,⟨(R u106 Z3011 106),(R Z6772 u104 104),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z353,(R Z4382 u36 36),Z353,Z353⟩,⟨(R u18 Z1293 18),(R (R Z5276 u36 36) u84 84),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6155 u74 74),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3251 127),Z6917,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z612 u74 74),Z4726,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1482,(R Z5414 u86 86),Z1482,Z1482⟩,⟨(R u49 Z2516 49),Z6472,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3496,(R Z7096 u74 74),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z750 79),(R Z4951 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1712,(R Z5728 u96 96),Z1712,Z1712⟩,⟨(R u54 Z2768 54),Z6627,(R u54 Z2768 54),(R u54 Z2768 54)⟩,⟨Z3759,(R (R Z7378 u104 104) u108 108),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,Z7422,(R u1 Z4 1)⟩,⟨(R u79 Z755 79),Z4971,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1761 u102 102),(R Z5747 u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u63 Z2808 63),(R (R Z6635 u104 104) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z180,Z4142,(R (R Z7668 u104 104) u108 108),Z180⟩,⟨Z1064,(R Z5140 u96 96),Z1064,Z1064⟩,⟨Z2002,Z6019,Z2002,Z2002⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6781,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4400,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u18 Z1299 18),(R Z5300 u84 84),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2317,(R Z6167 u74 74),Z2317,Z2317⟩,⟨(R u127 Z3256 127),(R Z6927 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4758 u36 36),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1494,(R Z5469 u36 36),Z1494,Z1494⟩,⟨(R u113 Z2527 113),Z6494,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3521,(R Z7108 u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R Z7454 u104 104),(R u65 Z29 65)⟩,⟨(R u79 Z791 79),(R Z5009 u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1813,(R Z5787 u36 36),Z1813,Z1813⟩,⟨(R u54 Z2871 54),Z6671,(R u54 Z2871 54),(R u54 Z2871 54)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4212 u84 84) u96 96),(R Z7714 u104 104),(R u65 Z226 65)⟩,⟨(R u54 Z1096 54),Z5186,(R u54 Z1096 54),(R u54 Z1096 54)⟩,⟨(R u38 Z2045 38),Z6060,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u124 (R Z3120 u108 108) 124),Z6819,(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u65 Z449 65),Z4492,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,(R Z5328 u86 86),Z1341,Z1341⟩,⟨Z2347,(R Z6276 u108 108),Z2347,Z2347⟩,⟨(R u127 (R u124 Z3295 124) 127),Z6972,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z671,(R Z4855 u96 96),Z671,Z671⟩,⟨Z1511,(R Z5541 u96 96),Z1511,Z1511⟩,⟨(R u113 Z2575 113),Z6538,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3602,(R (R Z7130 u74 74) u104 104),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,Z7585,(R u65 Z65 65)⟩,⟨Z927,Z5053,Z927,Z927⟩,⟨(R u38 Z1879 38),Z5865,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2952 113),Z6715,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z275,(R Z4266 u86 86),(R Z7751 u104 104),Z275⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5222 u84 84),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2135,Z6088,Z2135,Z2135⟩,⟨(R u127 Z3166 127),Z6836,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4552 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1395,(R (R Z5353 u36 36) u86 86),Z1395,Z1395⟩,⟨(R u106 Z2381 106),Z6346,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3378,Z6997,Z3378,Z3378⟩⟩,⟨⟨Z707,(R Z4905 u86 86),Z707,Z707⟩,⟨Z1545,Z5581,Z1545,Z1545⟩,⟨Z2647,Z6560,Z2647,Z2647⟩,⟨Z3647,Z7298,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4060 u86 86),Z7620,(R u65 Z128 65)⟩,⟨(R u18 Z974 18),(R Z5082 u86 86),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u54 (R u38 Z1932 38) 54),Z5988,(R u54 (R u38 Z1932 38) 54),(R u54 (R u38 Z1932 38) 54)⟩,⟨Z2998,(R Z6737 u74 74),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z320 15),(R Z4328 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1268,(R Z5257 u84 84),Z1268,Z1268⟩,⟨Z2214,(R Z6136 u74 74),Z2214,Z2214⟩,⟨(R Z3227 u118 118),(R Z6875 u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z579,Z4676,Z579,Z579⟩,⟨Z1447,(R (R Z5381 u36 36) u86 86),Z1447,Z1447⟩,⟨Z2454,Z6436,Z2454,Z2454⟩,⟨Z3456,(R Z7058 u74 74),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z734 15),(R Z4937 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1629,(R Z5669 u36 36),Z1629,Z1629⟩,⟨(R u54 (R u49 Z2707 49) 54),Z6600,(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩,⟨Z3726,(R Z7346 u104 104),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3771,(R Z7429 u108 108),(R u1 Z12 1)⟩,⟨(R u15 Z761 15),Z4978,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1785,(R Z5763 u36 36),Z1785,Z1785⟩,⟨(R u63 Z2826 63),(R Z6643 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z189,Z4158,(R Z7673 u108 108),Z189⟩,⟨(R Z1071 u86 86),(R Z5149 u36 36),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2024 u104 104),Z6027,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3061 127),Z6785,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4422,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u18 Z1305 18),(R Z5306 u84 84),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2326,Z6242,Z2326,Z2326⟩,⟨(R u127 Z3260 127),Z6935,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4780 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1499,(R Z5510 u96 96),Z1499,Z1499⟩,⟨(R u113 Z2531 113),Z6503,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3538,(R Z7112 u74 74),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3832,(R Z7470 u104 104),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5016 u36 36),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1847,Z5828,Z1847,Z1847⟩,⟨(R u88 Z2903 88),(R Z6676 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4230 u84 84),(R Z7724 u108 108),(R u65 Z237 65)⟩,⟨(R Z1153 u24 24),(R (R Z5194 u84 84) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,⟨Z3124,Z6823,Z3124,Z3124⟩⟩,⟨⟨Z465,Z4510,Z465,Z465⟩,⟨Z1369,(R Z5334 u86 86),Z1369,Z1369⟩,⟨Z2352,Z6292,Z2352,Z2352⟩,⟨Z3318,Z6978,Z3318,Z3318⟩⟩,⟨⟨Z688,(R Z4864 u36 36),Z688,Z688⟩,⟨Z1515,(R Z5547 u36 36),Z1515,Z1515⟩,⟨(R u49 Z2598 49),(R Z6543 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3616,(R Z7151 u74 74),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3982 u84 84),(R Z7598 u104 104),(R u1 Z89 1)⟩,⟨(R Z939 u17 17),(R (R Z5062 u84 84) u96 96),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1912,Z5915,Z1912,Z1912⟩,⟨(R u113 Z2958 113),Z6720,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4274 u36 36) u86 86),(R Z7799 u104 104),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5229 u84 84),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u106 Z2179 106),Z6099,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u54 Z3195 54),(R Z6843 u108 108),(R u54 Z3195 54),(R u54 Z3195 54)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4574 u36 36),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1400,(R Z5362 u86 86),Z1400,Z1400⟩,⟨Z2390,Z6408,Z2390,Z2390⟩,⟨Z3395,(R Z7009 u104 104),Z3395,Z3395⟩⟩,⟨⟨Z717,Z4917,Z717,Z717⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5611 u36 36),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R (R (R Z2671 u36 36) u50 50) u60 60),Z6572,(R (R (R Z2671 u36 36) u50 50) u60 60),(R (R (R Z2671 u36 36) u50 50) u60 60)⟩,⟨Z3680,Z7304,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z141,Z4070,Z7635,Z141⟩,⟨(R u18 Z985 18),(R Z5087 u86 86),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u38 Z1937 38),Z5996,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u124 Z3004 124),(R (R Z6741 u74 74) u104 104),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u79 Z335 79),Z4346,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1282,(R (R Z5264 u84 84) u96 96),Z1282,Z1282⟩,⟨(R Z2236 u108 108),(R (R Z6144 u74 74) u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3234 63),Z6882,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z586,Z4684,Z586,Z586⟩,⟨Z1465,(R Z5403 u86 86),Z1465,Z1465⟩,⟨Z2479,Z6454,Z2479,Z2479⟩,⟨Z3465,(R Z7070 u74 74),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4941 u86 86) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5709 u36 36) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),(R Z6610 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3733,Z7354,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R Z7437 u104 104),(R u65 Z21 65)⟩,⟨(R u15 Z765 15),(R Z4992 u36 36),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1789 u36 36),(R Z5774 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2841 127),(R Z6652 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z193 u84 84),Z4186,Z7682,(R Z193 u84 84)⟩,⟨(R u18 Z1081 18),(R Z5154 u36 36),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2029,(R Z6032 u74 74),Z2029,Z2029⟩,⟨(R u124 Z3101 124),Z6790,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u88 Z396 88),Z4448,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1315,(R Z5313 u86 86),Z1315,Z1315⟩,⟨Z2330,Z6252,Z2330,Z2330⟩,⟨(R u63 Z3267 63),(R Z6939 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4789 u36 36) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1503,(R Z5521 u96 96),Z1503,Z1503⟩,⟨(R u113 Z2535 113),(R Z6515 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3560,(R Z7117 u74 74),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3848,Z7483,(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u50 50),Z5030,(R (R u18 (R Z887 u17 17) 18) u50 50),(R (R u18 (R Z887 u17 17) 18) u50 50)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5836,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u49 Z2921 49),(R Z6686 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z247,(R Z4242 u84 84),Z7731,Z247⟩,⟨(R u88 Z1159 88),(R (R (R Z5198 u36 36) u84 84) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2108 u42 42),Z6078,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3151 127),Z6828,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4524 u96 96),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1376,(R Z5339 u86 86),Z1376,Z1376⟩,⟨(R u38 Z2362 38),Z6312,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3326,Z6984,Z3326,Z3326⟩⟩,⟨⟨Z692,Z4878,Z692,Z692⟩,⟨Z1519,Z5561,Z1519,Z1519⟩,⟨(R u113 Z2623 113),Z6548,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3620,(R (R Z7157 u74 74) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4012 u36 36),Z7606,(R u1 Z101 1)⟩,⟨Z961,(R Z5072 u84 84),Z961,Z961⟩,⟨(R Z1919 u102 102),(R Z5958 u74 74),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2987 u50 50) u60 60),(R Z6724 u104 104),(R (R Z2987 u50 50) u60 60),(R (R Z2987 u50 50) u60 60)⟩⟩,⟨⟨Z300,(R Z4294 u86 86),(R (R Z7826 u104 104) u108 108),Z300⟩,⟨Z1247,(R Z5234 u84 84),Z1247,Z1247⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R Z6118 u74 74),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨Z3210,(R Z6856 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z556 79),(R Z4586 u36 36),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1408,(R (R Z5369 u86 86) u96 96),Z1408,Z1408⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6416,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3413,(R (R Z7017 u104 104) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R Z722 u74 74),(R Z4924 u84 84),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5647,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u124 Z2681 124),Z6580,(R u124 Z2681 124),(R u124 Z2681 124)⟩,⟨Z3690,Z7331,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4098,Z7642,(R Z163 u36 36)⟩,⟨Z1023,Z5114,Z1023,Z1023⟩,⟨(R u54 (R u38 Z1941 38) 54),Z6006,(R u54 (R u38 Z1941 38) 54),(R u54 (R u38 Z1941 38) 54)⟩,⟨(R u106 Z3008 106),Z6764,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z344 79),Z4370,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1287,(R (R Z5271 u36 36) u84 84),Z1287,Z1287⟩,⟨Z2241,(R (R Z6151 u74 74) u108 108),Z2241,Z2241⟩,⟨(R u127 Z3248 127),(R (R Z6894 u74 74) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z591,Z4710,Z591,Z591⟩,⟨Z1479,(R Z5408 u86 86),Z1479,Z1479⟩,⟨(R Z2504 u104 104),(R Z6466 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3491,(R Z7079 u74 74),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z747 79),(R Z4947 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5714 u36 36) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u54 Z2755 54),Z6616,(R u54 Z2755 54),(R u54 Z2755 54)⟩,⟨Z3741,(R Z7363 u104 104),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R Z7446 u104 104),(R u65 Z25 65)⟩,⟨(R u79 Z785 79),(R Z5004 u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1799,(R Z5780 u36 36),Z1799,Z1799⟩,⟨(R u127 Z2850 127),Z6659,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4198 u84 84),Z7694,(R u1 Z211 1)⟩,⟨(R u54 Z1086 54),Z5169,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2038,Z6050,Z2038,Z2038⟩,⟨(R u124 Z3112 124),Z6808,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4470 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1336 u82 82),(R (R Z5317 u36 36) u86 86),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2342,Z6264,Z2342,Z2342⟩,⟨(R u63 Z3274 63),Z6945,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4816 u36 36),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1507,(R Z5536 u96 96),Z1507,Z1507⟩,⟨(R u113 Z2539 113),Z6530,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3589,(R Z7122 u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3866,Z7574,(R u18 (R u1 Z43 1) 18)⟩,⟨Z922,Z5043,Z922,Z922⟩,⟨(R (R Z1869 u104 104) u108 108),Z5857,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2940 113),Z6692,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4258 u86 86),Z7744,(R u38 Z262 38)⟩,⟨Z1171,(R (R Z5204 u84 84) u86 86),Z1171,Z1171⟩,⟨(R u106 Z2115 106),(R Z6083 u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3162 127),(R Z6832 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z512,(R Z4540 u96 96),Z512,Z512⟩,⟨Z1390,(R Z5346 u86 86),Z1390,Z1390⟩,⟨(R u106 Z2375 106),(R Z6322 u104 104),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3352,Z6989,Z3352,Z3352⟩⟩,⟨⟨Z696,Z4890,Z696,Z696⟩,⟨Z1525,Z5574,Z1525,Z1525⟩,⟨(R u113 Z2634 113),Z6554,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3639,Z7294,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4038,(R (R Z7613 u104 104) u108 108),(R u65 Z117 65)⟩,⟨(R Z967 u84 84),(R Z5076 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1925 38),Z5980,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u124 Z2992 124),(R Z6732 u74 74),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4310 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1262,(R (R Z5247 u84 84) u96 96),Z1262,Z1262⟩,⟨Z2191,(R Z6128 u74 74),Z2191,Z2191⟩,⟨Z3222,(R (R Z6864 u104 104) u108 108),Z3222,Z3222⟩⟩,⟨⟨Z567,Z4634,Z567,Z567⟩,⟨(R u124 Z1424 124),(R (R Z5376 u36 36) u86 86),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6428,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3432,(R Z7028 u108 108),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z728 15),(R Z4932 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5660 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u124 Z2690 124),Z6588,(R u124 Z2690 124),(R u124 Z2690 124)⟩,⟨Z3703,(R Z7338 u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z172,(R Z4122 u84 84),(R Z7653 u104 104),Z172⟩,⟨(R Z1046 u17 17),Z5134,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1977,(R Z6012 u108 108),Z1977,Z1977⟩,⟨Z3018,(R Z6774 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z366,(R Z4384 u36 36),Z366,Z366⟩,⟨Z1295,(R Z5288 u84 84),Z1295,Z1295⟩,⟨(R (R (R Z2266 u36 36) u42 42) u60 60),(R Z6156 u74 74),(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R (R Z2266 u36 36) u42 42) u60 60)⟩,⟨(R u127 Z3252 127),Z6919,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4735 u86 86),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1483,(R Z5416 u86 86),Z1483,Z1483⟩,⟨(R u49 Z2518 49),(R Z6474 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3498,(R (R Z7100 u74 74) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z751 79),(R Z4956 u36 36),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1736 u36 36) u42 42) u50 50),(R Z5729 u96 96),(R (R (R Z1736 u36 36) u42 42) u50 50),(R (R (R Z1736 u36 36) u42 42) u50 50)⟩,⟨(R u54 (R u38 Z2769 38) 54),Z6628,(R u54 (R u38 Z2769 38) 54),(R u54 (R u38 Z2769 38) 54)⟩,⟨Z3760,(R Z7380 u104 104),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,Z7423,(R u1 Z5 1)⟩,⟨(R u79 Z757 79),Z4973,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,(R Z5749 u96 96),Z1765,Z1765⟩,⟨(R u63 Z2811 63),(R (R Z6636 u104 104) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z182,(R Z4146 u96 96),(R Z7669 u104 104),Z182⟩,⟨Z1065,(R Z5144 u96 96),Z1065,Z1065⟩,⟨Z2015,Z6020,Z2015,Z2015⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6782,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R Z379 u24 24),Z4406,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u18 Z1302 18),(R Z5302 u84 84),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2318,(R Z6168 u74 74),Z2318,Z2318⟩,⟨(R u127 Z3257 127),Z6929,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,(R (R Z4768 u84 84) u86 86),Z618,Z618⟩,⟨Z1495,(R Z5470 u36 36),Z1495,Z1495⟩,⟨(R u113 Z2528 113),Z6495,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3524,(R Z7109 u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,Z7458,(R u65 Z30 65)⟩,⟨(R u79 Z793 79),(R Z5011 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1814,Z5823,Z1814,Z1814⟩,⟨(R u54 Z2873 54),Z6672,(R u54 Z2873 54),(R u54 Z2873 54)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4214 u36 36) u84 84),(R Z7715 u104 104),(R u65 Z227 65)⟩,⟨Z1129,Z5187,Z1129,Z1129⟩,⟨(R u38 Z2046 38),Z6062,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u124 (R Z3121 u108 108) 124),Z6820,(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨(R u65 Z450 65),Z4494,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1343,(R (R Z5329 u86 86) u96 96),Z1343,Z1343⟩,⟨Z2348,Z6280,Z2348,Z2348⟩,⟨(R u127 (R u124 Z3296 124) 127),Z6973,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨Z676,(R Z4860 u36 36),Z676,Z676⟩,⟨Z1512,(R Z5543 u36 36),Z1512,Z1512⟩,⟨(R (R Z2593 u82 82) u118 118),Z6539,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3613,(R (R Z7132 u74 74) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,Z7587,(R u65 Z68 65)⟩,⟨Z934,Z5055,Z934,Z934⟩,⟨Z1886,Z5870,Z1886,Z1886⟩,⟨(R u113 Z2953 113),Z6716,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z284,(R Z4267 u86 86),(R Z7753 u104 104),Z284⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5224 u84 84) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2167 106),Z6091,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3175,Z6838,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z539 79),(R Z4558 u36 36),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1396,(R Z5355 u86 86),Z1396,Z1396⟩,⟨Z2384,Z6348,Z2384,Z2384⟩,⟨Z3380,Z6998,Z3380,Z3380⟩⟩,⟨⟨Z711,Z4907,Z711,Z711⟩,⟨(R (R Z1547 u86 86) u96 96),Z5583,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z2654,Z6566,Z2654,Z2654⟩,⟨Z3649,(R Z7300 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4062,Z7622,(R u65 Z129 65)⟩,⟨Z978,(R Z5083 u86 86),Z978,Z978⟩,⟨(R u38 Z1933 38),Z5990,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u106 Z3001 106),(R Z6738 u74 74),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4330 u36 36),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1273,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1273,Z1273⟩,⟨Z2229,(R Z6140 u74 74),Z2229,Z2229⟩,⟨(R Z3228 u118 118),(R Z6877 u108 108),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z580,Z4678,Z580,Z580⟩,⟨Z1452,(R Z5391 u86 86),Z1452,Z1452⟩,⟨Z2465,Z6446,Z2465,Z2465⟩,⟨Z3460,(R Z7060 u74 74),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z735 15),(R Z4938 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1630 u24 24),Z5699,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2719 49),(R Z6603 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3729,(R Z7348 u108 108),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3773,Z7431,(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z762 15),(R Z4980 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1786 u36 36),(R Z5764 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2834 127),(R Z6644 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z190 u84 84),Z4168,(R Z7678 u108 108),(R Z190 u84 84)⟩,⟨(R Z1072 u86 86),(R Z5151 u36 36),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2025 u104 104),Z6028,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3062 127),(R Z6786 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z390,(R Z4426 u96 96),Z390,Z390⟩,⟨(R u18 Z1306 18),(R Z5307 u84 84),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2327,Z6244,Z2327,Z2327⟩,⟨(R u127 Z3261 127),Z6936,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4781 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1500,Z5515,Z1500,Z1500⟩,⟨(R u113 Z2532 113),(R Z6507 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3542,(R (R Z7113 u74 74) u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z35,Z3842,(R Z7471 u104 104),Z35⟩,⟨(R u18 Z875 18),(R Z5017 u36 36),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1848,Z5829,Z1848,Z1848⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6678 u108 108),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4232 u84 84),(R Z7726 u108 108),(R u65 Z238 65)⟩,⟨(R Z1154 u24 24),(R (R Z5195 u84 84) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2104 u42 42),Z6070,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3127 63),(R Z6824 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z471,(R (R Z4514 u36 36) u96 96),Z471,Z471⟩,⟨Z1370,(R Z5335 u86 86),Z1370,Z1370⟩,⟨(R u38 Z2356 38),Z6306,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3320,Z6979,Z3320,Z3320⟩⟩,⟨⟨Z689,(R Z4865 u36 36),Z689,Z689⟩,⟨Z1516,(R Z5548 u36 36),Z1516,Z1516⟩,⟨(R u49 Z2610 49),(R Z6544 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3617,(R (R (R Z7153 u74 74) u104 104) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3986 u86 86),Z7599,(R u1 Z90 1)⟩,⟨(R Z940 u17 17),(R (R Z5063 u36 36) u84 84),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1913,Z5930,Z1913,Z1913⟩,⟨Z2961,Z6721,Z2961,Z2961⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4276 u36 36) u86 86),(R Z7800 u104 104),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5230 u84 84),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6106 u74 74),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3196,Z6847,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z550 79),(R Z4576 u36 36),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1402,(R (R (R Z5363 u36 36) u86 86) u96 96),Z1402,Z1402⟩,⟨(R u106 Z2393 106),Z6410,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3397,(R Z7011 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R Z718 u74 74),Z4920,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1551 u86 86),(R Z5613 u36 36),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R (R (R Z2673 u36 36) u50 50) u60 60),(R Z6575 u104 104),(R (R (R Z2673 u36 36) u50 50) u60 60),(R (R (R Z2673 u36 36) u50 50) u60 60)⟩,⟨Z3682,Z7321,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z152,Z4074,(R Z7636 u104 104),Z152⟩,⟨(R u18 Z986 18),Z5103,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u54 (R u38 Z1938 38) 54),Z5999,(R u54 (R u38 Z1938 38) 54),(R u54 (R u38 Z1938 38) 54)⟩,⟨(R u124 (R u106 Z3005 106) 124),(R (R Z6743 u74 74) u108 108),(R u124 (R u106 Z3005 106) 124),(R u124 (R u106 Z3005 106) 124)⟩⟩,⟨⟨(R u79 Z340 79),Z4350,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1283,(R (R Z5265 u84 84) u96 96),Z1283,Z1283⟩,⟨(R Z2237 u108 108),(R Z6147 u74 74),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3235 63),(R Z6886 u74 74),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z588,Z4692,Z588,Z588⟩,⟨Z1470,(R Z5404 u86 86),Z1470,Z1470⟩,⟨(R (R Z2501 u104 104) u108 108),Z6455,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3467,(R Z7071 u74 74),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4942 u36 36) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5711 u36 36) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6611 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3735,(R Z7355 u104 104),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3797,(R Z7439 u108 108),(R u65 Z22 65)⟩,⟨(R u15 Z766 15),Z4998,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1796,(R Z5775 u36 36),Z1796,Z1796⟩,⟨(R u127 Z2846 127),(R Z6654 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z194,(R (R Z4190 u84 84) u86 86),Z7684,Z194⟩,⟨(R u18 Z1082 18),(R Z5156 u36 36),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u38 Z2032 38),Z6038,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u124 Z3106 124),Z6792,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R Z401 u104 104),Z4450,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1318,(R Z5314 u86 86),Z1318,Z1318⟩,⟨Z2338,Z6255,Z2338,Z2338⟩,⟨(R u63 Z3268 63),(R Z6941 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4791 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1504,Z5531,Z1504,Z1504⟩,⟨(R u113 Z2536 113),(R Z6516 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3575,(R Z7118 u74 74),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3849,Z7567,(R u1 Z39 1)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u50 50),Z5032,(R (R u18 (R Z888 u17 17) 18) u50 50),(R (R u18 (R Z888 u17 17) 18) u50 50)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5853,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u49 Z2926 49),(R Z6687 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z249,(R Z4250 u84 84),(R Z7734 u104 104),Z249⟩,⟨(R u88 Z1161 88),(R (R Z5200 u84 84) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2110 106),Z6079,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3152 127),Z6829,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4530 u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1381,(R Z5340 u86 86),Z1381,Z1381⟩,⟨(R u38 Z2363 38),Z6316,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3327,(R Z6985 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z693,Z4879,Z693,Z693⟩,⟨Z1520,Z5562,Z1520,Z1520⟩,⟨(R u113 Z2624 113),(R Z6550 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3632,(R (R Z7166 u74 74) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4018,Z7608,(R u1 Z104 1)⟩,⟨(R Z964 u84 84),(R Z5073 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1920 u102 102),(R Z5960 u74 74),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R (R Z2989 u42 42) u50 50) u60 60),(R Z6726 u108 108),(R (R (R Z2989 u42 42) u50 50) u60 60),(R (R (R Z2989 u42 42) u50 50) u60 60)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4298 u86 86),(R Z7829 u104 104),(R u15 Z302 15)⟩,⟨(R Z1256 u17 17),(R (R Z5236 u84 84) u96 96),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z6120 u74 74),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨Z3213,(R Z6858 u108 108),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z557 79),Z4626,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1411,(R (R Z5370 u86 86) u96 96),Z1411,Z1411⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6420,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3417,(R Z7018 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4926 u84 84) u96 96),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5653 u36 36) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u124 Z2684 124),(R Z6583 u108 108),(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3697,Z7332,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4100,(R Z7645 u104 104),(R Z164 u36 36)⟩,⟨Z1025,(R Z5127 u96 96),Z1025,Z1025⟩,⟨(R u38 Z1942 38),Z6007,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z3009,Z6767,Z3009,Z3009⟩⟩,⟨⟨(R u79 Z346 79),(R Z4378 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1288,(R (R Z5273 u36 36) u84 84),Z1288,Z1288⟩,⟨Z2249,(R (R Z6152 u74 74) u108 108),Z2249,Z2249⟩,⟨(R u127 Z3249 127),(R (R Z6896 u74 74) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z599,Z4712,Z599,Z599⟩,⟨Z1480,(R Z5409 u86 86),Z1480,Z1480⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6468 u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3493,(R Z7081 u74 74),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z748 79),(R Z4948 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5716 u36 36) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u54 (R u38 Z2763 38) 54),Z6619,(R u54 (R u38 Z2763 38) 54),(R u54 (R u38 Z2763 38) 54)⟩,⟨Z3756,(R Z7370 u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R Z7448 u108 108),(R u65 Z26 65)⟩,⟨(R u79 Z786 79),(R Z5006 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1800,(R Z5782 u36 36),Z1800,Z1800⟩,⟨(R u127 Z2852 127),Z6660,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4202 u84 84),(R Z7698 u104 104),(R u1 Z213 1)⟩,⟨(R u18 Z1093 18),Z5178,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2039,Z6052,Z2039,Z2039⟩,⟨(R u124 Z3115 124),(R Z6811 u104 104),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4472 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1338 u74 74) u82 82),(R Z5321 u86 86),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2343,(R Z6268 u104 104),Z2343,Z2343⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z6964 u104 104),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4818,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1508,(R Z5537 u96 96),Z1508,Z1508⟩,⟨(R u113 Z2540 113),Z6532,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3591,(R Z7124 u74 74),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,Z7577,(R u1 Z44 1)⟩,⟨Z923,Z5047,Z923,Z923⟩,⟨(R (R Z1870 u104 104) u108 108),Z5859,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u113 Z2943 113),Z6699,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4259 u86 86),(R Z7748 u104 104),(R u38 Z263 38)⟩,⟨Z1174,(R (R Z5205 u84 84) u86 86),Z1174,Z1174⟩,⟨(R u106 Z2116 106),(R Z6084 u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3163 127),Z6833,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4542 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1392,(R Z5348 u86 86),Z1392,Z1392⟩,⟨Z2377,(R Z6323 u104 104),Z2377,Z2377⟩,⟨Z3355,Z6993,Z3355,Z3355⟩⟩,⟨⟨Z697,Z4891,Z697,Z697⟩,⟨Z1532,Z5576,Z1532,Z1532⟩,⟨(R u113 Z2635 113),Z6555,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3641,Z7295,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4046,(R Z7614 u104 104),(R u65 Z118 65)⟩,⟨Z969,(R (R Z5077 u86 86) u96 96),Z969,Z969⟩,⟨(R u38 Z1926 38),Z5982,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u124 (R u106 Z2994 106) 124),(R Z6733 u74 74),(R u124 (R u106 Z2994 106) 124),(R u124 (R u106 Z2994 106) 124)⟩⟩,⟨⟨(R u15 Z315 15),Z4314,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1264,(R (R Z5248 u36 36) u84 84),Z1264,Z1264⟩,⟨Z2197,(R Z6130 u74 74),Z2197,Z2197⟩,⟨(R Z3224 u118 118),(R Z6865 u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z568,Z4636,Z568,Z568⟩,⟨(R u124 Z1430 124),(R (R Z5377 u36 36) u86 86),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6430 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3434,(R Z7053 u74 74),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z730 15),(R Z4933 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5662 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2696 u84 84),Z6591,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3706,Z7339,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z174,(R Z4126 u86 86),(R Z7655 u108 108),Z174⟩,⟨(R Z1048 u17 17),Z5135,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1978,Z6015,Z1978,Z1978⟩,⟨(R u63 Z3037 63),Z6775,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4390,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u18 Z1296 18),(R Z5289 u84 84),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R (R (R Z2268 u36 36) u42 42) u60 60),(R Z6159 u74 74),(R (R (R Z2268 u36 36) u42 42) u60 60),(R (R (R Z2268 u36 36) u42 42) u60 60)⟩,⟨(R u127 Z3253 127),Z6920,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4741 u36 36),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1490,Z5418,Z1490,Z1490⟩,⟨(R (R u49 (R Z2524 u17 17) 49) u50 50),(R Z6476 u108 108),(R (R u49 (R Z2524 u17 17) 49) u50 50),(R (R u49 (R Z2524 u17 17) 49) u50 50)⟩,⟨Z3506,(R (R Z7102 u74 74) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z752 79),Z4966,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u106 Z1752 106),(R Z5738 u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u54 (R u38 Z2773 38) 54),(R Z6631 u104 104),(R u54 (R u38 Z2773 38) 54),(R u54 (R u38 Z2773 38) 54)⟩,⟨Z3761,(R Z7382 u104 104),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3767,Z7424,(R u1 Z8 1)⟩,⟨(R u15 Z759 15),Z4975,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1782,(R Z5751 u96 96),Z1782,Z1782⟩,⟨(R u63 Z2814 63),(R Z6639 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z185,(R Z4148 u96 96),(R Z7670 u104 104),Z185⟩,⟨Z1069,(R Z5145 u96 96),Z1069,Z1069⟩,⟨Z2016,Z6025,Z2016,Z2016⟩,⟨(R u127 Z3056 127),Z6783,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z380,Z4407,Z380,Z380⟩,⟨(R u18 Z1303 18),(R Z5303 u84 84),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2319,Z6234,Z2319,Z2319⟩,⟨(R u127 Z3258 127),Z6931,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4774 u36 36) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1496,Z5499,Z1496,Z1496⟩,⟨(R u113 Z2529 113),Z6496,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3525,(R Z7110 u74 74),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,Z7465,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5013 u36 36),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1815,Z5824,Z1815,Z1815⟩,⟨(R Z2884 u24 24),(R Z6674 u108 108),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4216 u36 36) u84 84),(R Z7717 u104 104),(R u65 Z232 65)⟩,⟨Z1141,Z5189,Z1141,Z1141⟩,⟨Z2050,Z6063,Z2050,Z2050⟩,⟨(R u124 (R Z3122 u108 108) 124),Z6821,(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4498,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1364,(R (R Z5330 u36 36) u86 86),Z1364,Z1364⟩,⟨(R u38 Z2350 38),Z6283,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3298 127),(R Z6975 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z681,(R Z4862 u36 36),Z681,Z681⟩,⟨Z1513,(R Z5545 u36 36),Z1513,Z1513⟩,⟨Z2594,Z6540,Z2594,Z2594⟩,⟨Z3614,(R Z7136 u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3881,(R Z7590 u104 104),(R (R Z87 u74 74) u82 82)⟩,⟨Z935,(R (R Z5057 u84 84) u86 86),Z935,Z935⟩,⟨Z1897,Z5874,Z1897,Z1897⟩,⟨(R u113 Z2955 113),Z6718,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4270 u86 86) u96 96),(R (R Z7777 u104 104) u108 108),(R Z294 u86 86)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5225 u36 36) u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2168 106),Z6092,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3177,Z6840,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z543 79),(R Z4560 u36 36),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1397,(R Z5359 u86 86),Z1397,Z1397⟩,⟨(R u106 Z2386 106),Z6404,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3392,(R Z7002 u104 104),Z3392,Z3392⟩⟩,⟨⟨Z712,(R Z4910 u96 96),Z712,Z712⟩,⟨(R (R Z1548 u86 86) u96 96),Z5585,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R (R (R Z2668 u36 36) u50 50) u60 60),Z6567,(R (R (R Z2668 u36 36) u50 50) u60 60),(R (R (R Z2668 u36 36) u50 50) u60 60)⟩,⟨Z3651,(R Z7302 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4066,(R Z7626 u108 108),(R u65 Z130 65)⟩,⟨Z980,(R Z5084 u86 86),Z980,Z980⟩,⟨(R u54 (R u38 Z1934 38) 54),Z5991,(R u54 (R u38 Z1934 38) 54),(R u54 (R u38 Z1934 38) 54)⟩,⟨(R u124 Z3002 124),(R Z6739 u74 74),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4332 u36 36),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1274,(R (R Z5260 u84 84) u96 96),Z1274,Z1274⟩,⟨Z2230,(R (R Z6142 u74 74) u104 104),Z2230,Z2230⟩,⟨(R Z3229 u118 118),Z6878,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z581,Z4680,Z581,Z581⟩,⟨Z1455,(R Z5393 u86 86),Z1455,Z1455⟩,⟨Z2477,Z6448,Z2477,Z2477⟩,⟨Z3462,(R (R Z7061 u74 74) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z741 15),(R Z4939 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1631 u24 24),Z5702,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2738 113),(R Z6604 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3730,Z7349,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,Z7434,(R u65 Z19 65)⟩,⟨(R u15 Z763 15),(R Z4981 u36 36),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1787 u36 36),(R Z5765 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2837 127),(R Z6650 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z191 u84 84),Z4170,(R Z7679 u108 108),(R Z191 u84 84)⟩,⟨(R Z1074 u86 86),(R Z5152 u36 36),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2027 u104 104),(R Z6030 u74 74),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3063 127),(R Z6788 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4432 u36 36),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1307,(R Z5309 u84 84),Z1307,Z1307⟩,⟨Z2328,Z6246,Z2328,Z2328⟩,⟨(R u127 Z3263 127),Z6937,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4785 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1501,Z5517,Z1501,Z1501⟩,⟨(R u113 Z2533 113),Z6512,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3553,(R Z7114 u74 74),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3843,(R Z7473 u104 104),(R u1 Z36 1)⟩,⟨(R u18 (R Z885 u17 17) 18),(R Z5018 u36 36),(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨Z1854,Z5831,Z1854,Z1854⟩,⟨Z2912,(R Z6679 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z239 65),(R Z4234 u84 84),Z7727,(R u65 Z239 65)⟩,⟨(R u88 Z1156 88),(R (R Z5196 u84 84) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2105 u42 42),(R Z6075 u104 104),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3128 63),Z6825,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z480,(R (R Z4516 u36 36) u96 96),Z480,Z480⟩,⟨Z1371,(R Z5336 u86 86),Z1371,Z1371⟩,⟨(R u38 Z2357 38),Z6308,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3324,Z6981,Z3324,Z3324⟩⟩,⟨⟨Z690,(R Z4867 u36 36),Z690,Z690⟩,⟨Z1517,(R Z5550 u36 36),Z1517,Z1517⟩,⟨(R u113 Z2621 113),Z6546,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3618,(R (R Z7154 u74 74) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3990,Z7604,(R u1 Z91 1)⟩,⟨(R Z941 u17 17),(R Z5068 u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1917,(R Z5934 u108 108),Z1917,Z1917⟩,⟨Z2965,Z6722,Z2965,Z2965⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4282 u86 86),(R Z7808 u108 108),(R (R Z298 u86 86) u102 102)⟩,⟨Z1235,(R Z5231 u84 84),Z1235,Z1235⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R Z6108 u74 74),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u54 Z3197 54),Z6848,(R u54 Z3197 54),(R u54 Z3197 54)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4578 u36 36),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1405,(R (R Z5365 u86 86) u96 96),Z1405,Z1405⟩,⟨(R Z2398 u102 102),Z6411,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3399,Z7013,Z3399,Z3399⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4921 u84 84) u86 86),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5628,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u124 Z2678 124),(R Z6576 u104 104),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3684,Z7322,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z158,(R Z4078 u96 96),(R Z7638 u108 108),Z158⟩,⟨Z990,(R Z5104 u96 96),Z990,Z990⟩,⟨(R u38 Z1939 38),Z6000,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u124 Z3006 124),(R Z6745 u74 74),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u79 Z341 79),Z4354,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1285,(R (R Z5267 u84 84) u96 96),Z1285,Z1285⟩,⟨(R Z2238 u108 108),(R Z6148 u74 74),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3239 63),(R Z6889 u74 74),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z589,Z4694,Z589,Z589⟩,⟨Z1471,(R Z5405 u86 86),Z1471,Z1471⟩,⟨(R (R Z2502 u104 104) u108 108),Z6456,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3488,(R (R Z7075 u74 74) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z745 79),(R Z4944 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5712 u36 36) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),(R Z6612 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3738,(R Z7357 u108 108),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,Z7440,(R u65 Z23 65)⟩,⟨(R u15 Z767 15),Z5001,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1797,(R Z5776 u36 36),Z1797,Z1797⟩,⟨(R u127 Z2847 127),(R Z6655 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4191 u84 84) u86 86),Z7689,(R u1 Z200 1)⟩,⟨(R u54 (R u18 Z1083 18) 54),Z5167,(R u54 (R u18 Z1083 18) 54),(R u54 (R u18 Z1083 18) 54)⟩,⟨(R u38 Z2033 38),Z6040,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u124 Z3108 124),Z6806,(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨Z406,Z4454,Z406,Z406⟩,⟨Z1321,(R Z5315 u86 86),Z1321,Z1321⟩,⟨Z2339,Z6256,Z2339,Z2339⟩,⟨(R u63 Z3272 63),Z6942,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4795 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1505,(R (R Z5532 u36 36) u96 96),Z1505,Z1505⟩,⟨(R u113 Z2537 113),Z6519,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3578,(R Z7120 u74 74),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R Z7571 u104 104),(R u1 Z40 1)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u50 50),Z5033,(R (R u18 (R Z889 u17 17) 18) u50 50),(R (R u18 (R Z889 u17 17) 18) u50 50)⟩,⟨(R Z1867 u104 104),Z5854,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2929 49),(R Z6688 u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4254 u86 86),(R Z7741 u104 104),(R u38 Z256 38)⟩,⟨(R u88 Z1162 88),(R (R Z5202 u84 84) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2112 106),Z6080,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3153 127),Z6830,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4536 u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1388,(R (R Z5341 u86 86) u96 96),Z1388,Z1388⟩,⟨Z2364,Z6318,Z2364,Z2364⟩,⟨Z3328,(R Z6987 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z694,Z4880,Z694,Z694⟩,⟨Z1521,Z5563,Z1521,Z1521⟩,⟨(R u113 Z2632 113),(R Z6551 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3633,(R Z7169 u74 74),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4028,Z7611,(R u65 Z115 65)⟩,⟨(R Z965 u84 84),(R Z5074 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1922 u102 102),Z5968,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2990 u42 42) u50 50),Z6728,(R (R Z2990 u42 42) u50 50),(R (R Z2990 u42 42) u50 50)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4300 u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1259 u17 17),(R (R Z5237 u36 36) u84 84),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),(R Z6124 u74 74),(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨Z3216,Z6862,Z3216,Z3216⟩⟩,⟨⟨Z562,Z4628,Z562,Z562⟩,⟨(R Z1418 u60 60),(R (R Z5372 u86 86) u96 96),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6422 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3418,(R Z7019 u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4927 u36 36) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5655 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2685,(R Z6584 u108 108),Z2685,Z2685⟩,⟨Z3699,Z7333,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4106,(R Z7647 u108 108),(R Z165 u36 36)⟩,⟨Z1027,(R Z5128 u36 36),Z1027,Z1027⟩,⟨(R u54 (R u38 Z1943 38) 54),Z6008,(R u54 (R u38 Z1943 38) 54),(R u54 (R u38 Z1943 38) 54)⟩,⟨(R u106 Z3010 106),Z6768,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z349,(R Z4380 u96 96),Z349,Z349⟩,⟨(R u18 Z1290 18),(R (R Z5274 u36 36) u84 84),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R (R Z2263 u36 36) u42 42) u60 60),(R Z6154 u74 74),(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R (R Z2263 u36 36) u42 42) u60 60)⟩,⟨(R u127 Z3250 127),(R Z6900 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z608,Z4718,Z608,Z608⟩,⟨Z1481,(R Z5412 u86 86),Z1481,Z1481⟩,⟨(R u49 Z2515 49),Z6470,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3495,(R Z7095 u74 74),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z749 79),(R Z4949 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5727 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u54 (R u38 Z2767 38) 54),Z6620,(R u54 (R u38 Z2767 38) 54),(R u54 (R u38 Z2767 38) 54)⟩,⟨Z3758,(R Z7377 u104 104),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3814,Z7449,(R u65 Z27 65)⟩,⟨(R u79 Z788 79),(R Z5007 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1808,(R Z5783 u36 36),Z1808,Z1808⟩,⟨Z2855,Z6663,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z221 65),(R Z4206 u84 84),(R Z7712 u104 104),(R u65 Z221 65)⟩,⟨(R u54 (R u18 Z1094 18) 54),Z5179,(R u54 (R u18 Z1094 18) 54),(R u54 (R u18 Z1094 18) 54)⟩,⟨Z2040,Z6054,Z2040,Z2040⟩,⟨(R u124 (R Z3118 u108 108) 124),Z6817,(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4482,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1339 u74 74) u82 82),(R Z5323 u86 86),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨Z2344,Z6270,Z2344,Z2344⟩,⟨(R u127 Z3292 127),Z6970,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4823,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1509,(R Z5538 u96 96),Z1509,Z1509⟩,⟨(R u113 Z2569 113),Z6535,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3595,(R Z7125 u74 74),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3874,(R Z7581 u104 104),(R u18 (R u1 Z45 1) 18)⟩,⟨Z925,Z5050,Z925,Z925⟩,⟨Z1871,Z5861,Z1871,Z1871⟩,⟨(R u113 Z2946 113),Z6707,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4262 u86 86),(R (R Z7749 u104 104) u108 108),(R u38 Z267 38)⟩,⟨Z1181,(R (R Z5207 u84 84) u86 86),Z1181,Z1181⟩,⟨Z2121,Z6086,Z2121,Z2121⟩,⟨(R u127 Z3164 127),(R Z6834 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4544 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1393,(R Z5349 u86 86),Z1393,Z1393⟩,⟨Z2378,(R Z6330 u108 108),Z2378,Z2378⟩,⟨Z3357,(R Z6994 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z705,Z4893,Z705,Z705⟩,⟨Z1533,Z5577,Z1533,Z1533⟩,⟨(R u113 Z2636 113),Z6556,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3642,Z7296,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4054 u84 84),(R Z7615 u104 104),(R u65 Z126 65)⟩,⟨(R u18 Z972 18),(R (R Z5078 u36 36) u86 86),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u54 (R u38 Z1927 38) 54),Z5984,(R u54 (R u38 Z1927 38) 54),(R u54 (R u38 Z1927 38) 54)⟩,⟨(R u124 Z2995 124),(R Z6735 u74 74),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u15 Z317 15),Z4322,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1265,(R Z5254 u84 84),Z1265,Z1265⟩,⟨Z2198,(R Z6131 u74 74),Z2198,Z2198⟩,⟨(R Z3225 u118 118),(R Z6866 u104 104),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z569,Z4638,Z569,Z569⟩,⟨(R u124 Z1436 124),(R (R Z5378 u36 36) u86 86),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6432 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3437,(R Z7056 u74 74),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z731 15),(R Z4934 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1627 u24 24),(R Z5667 u36 36),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2700,Z6592,Z2700,Z2700⟩,⟨Z3722,Z7340,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z176,(R Z4127 u86 86),(R Z7662 u108 108),Z176⟩,⟨(R Z1049 u17 17),Z5137,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z1983,Z6016,Z1983,Z1983⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6776,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R Z376 u24 24),Z4398,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u18 Z1297 18),(R Z5291 u84 84),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2295,(R Z6160 u74 74),Z2295,Z2295⟩,⟨(R u127 Z3254 127),Z6923,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4751 u84 84),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1491,Z5430,Z1491,Z1491⟩,⟨(R u113 Z2525 113),Z6490,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3510,(R Z7106 u74 74),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z753 79),(R Z4968 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u106 Z1753 106),(R Z5740 u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u54 (R Z2775 u50 50) 54),(R Z6632 u104 104),(R u54 (R Z2775 u50 50) 54),(R u54 (R Z2775 u50 50) 54)⟩,⟨Z3762,(R Z7389 u108 108),Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35608 ok35608)
