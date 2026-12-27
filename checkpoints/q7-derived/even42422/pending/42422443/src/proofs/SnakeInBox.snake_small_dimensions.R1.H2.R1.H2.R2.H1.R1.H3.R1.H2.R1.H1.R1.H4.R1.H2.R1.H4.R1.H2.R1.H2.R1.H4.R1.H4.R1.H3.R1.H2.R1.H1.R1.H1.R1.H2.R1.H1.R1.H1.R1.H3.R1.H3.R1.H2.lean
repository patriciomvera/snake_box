import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s31216 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 6567806583544469602324) (lf 57349)) (node (lf 4362346513) (lf 1117015863829921888) (lf 4362346513) (lf 4362346513)) (node (lf 138551351550108) (lf 1135009369000722484) (lf 138551351550108) (lf 138551351550108)) (node (lf 1876131) (lf 860285396771553322) (lf 1876131) (lf 1876131))) (node (node (lf 92368641532036) (lf 3391869) (lf 828760191729549348) (lf 92368641532036)) (node (lf 57728185999369) (lf 9150449830861283524624) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053962173398212802) (lf 117661569302606) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2072805) (lf 1004417079266902084) (lf 2072805) (lf 2072805))) (node (node (lf 936836693155233932) (lf 138551552344088) (lf 990885384295252010) (lf 936836693155233932)) (node (lf 133603213631667) (lf 14630469656) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852433491) (lf 1004406080123928584) (lf 7852433491) (lf 7852433491)) (node (lf 16712007864) (lf 882780298319003656) (lf 16712007864) (lf 16712007864))) (node (node (lf 12550627467) (lf 963872585778118714) (lf 1044949470544724048) (lf 12550627467)) (node (lf 66524816023593) (lf 7084369471799921393704) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029675210) (lf 1004417076045676564) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326217) (lf 6936723446222775697420) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3244369) (lf 6789203541226405904404) (lf 1335443)) (node (lf 1466531) (lf 963849490866044944) (lf 1466531) (lf 1466531)) (node (lf 106115557171361) (lf 119852807847988) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852564549) (lf 105015977410608) (lf 7852564549) (lf 7852564549))) (node (node (lf 42333143932939) (lf 878297594512916496) (lf 891816085010481188) (lf 42333143932939)) (node (lf 90068884532267569981440010) (lf 9150512881256066826256) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249052440094493409292) (lf 138553095848026) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 15973810384) (lf 108864469893190) (lf 15973810384) (lf 15973810384))) (node (node (lf 14161436819) (lf 1116999920441557020) (lf 909830483788398640) (lf 14161436819)) (node (lf 33538930286629) (lf 1008926169741606936) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510330785989) (lf 122604942032908) (lf 121510330785989) (lf 121510330785989)) (node (lf 2072701) (lf 7231889363602151653384) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230805) (lf 1116999922857476160) (lf 121506572230805) (lf 121506572230805)) (node (lf 94902964506261946789871642) (lf 136350717116456) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332555702301) (lf 14965669924) (lf 53332555702301) (lf 53332555702301)) (node (lf 3408159) (lf 891789696731316236) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3473755) (lf 8117477200926966628372) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 756683905725431824) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953940565911115702338) (lf 7822284280641524072506) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16040911047) (lf 1004406082942500914) (lf 16040911047) (lf 16040911047))) (node (node (lf 3154255887) (lf 963859940119330832) (lf 765703199339659302) (lf 3154255887)) (node (lf 4094042125) (lf 1008892084880637976) (lf 4094042125) (lf 4094042125)) (node (lf 53331750395921) (lf 1117015860944044108) (lf 53331750395921) (lf 53331750395921)) (node (lf 66528306044981) (lf 115461539659858) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 116558702747794) (lf 1008913530592428078) (lf 111058459639856) (lf 116558702747794)) (node (lf 101717107957927) (lf 1134992876326256668) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164759) (lf 1004417075508805644) (lf 135804116164759) (lf 135804116164759)) (node (lf 1007711) (lf 828737106011947016) (lf 1007711) (lf 1007711))) (node (node (lf 8117414157133615939732) (lf 16913031292) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9224227824150619963546) (lf 1135002771930906670) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9298167940976811344028) (lf 122609505796132) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3408175) (lf 7453331359479384997900) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 882798990016725028) (lf 13356032135)) (node (lf 57727112241189) (lf 9664102416) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023109831) (lf 138551351017536) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016101) (lf 1044940129259290680) (lf 16712016101) (lf 16712016101))) (node (node (lf 26939175837705) (lf 105564055535640) (lf 936842186350526506) (lf 26939175837705)) (node (lf 4362477615) (lf 117653515960344) (lf 4362477615) (lf 4362477615)) (node (lf 102158438020455122562727954) (lf 122606687084582) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880247) (lf 6936606350433440595976) (lf 16577880247) (lf 16577880247))) (node (node (lf 3825410069) (lf 837769597188259894) (lf 945853786067976242) (lf 3825410069)) (node (lf 31339772813353) (lf 963856087936237596) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120967193) (lf 860280997248581652) (lf 8120967193) (lf 8120967193)) (node (lf 8658034785) (lf 6936642381429482881036) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564827) (lf 1117005970372755534) (lf 1564827) (lf 1564827)) (node (lf 4362575901) (lf 123156980039726) (lf 4362575901) (lf 4362575901)) (node (lf 123709890896033) (lf 1004400584578973734) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473723) (lf 1044912087149379596) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 8117333085738890510356) (lf 1106053)) (node (lf 12953329821) (lf 1135043458626453624) (lf 12953329821) (lf 12953329821)) (node (lf 516143) (lf 1116998268757737524) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 1004410480452206634) (lf 1892515) (lf 1892515))) (node (node (lf 5033517067) (lf 3539325) (lf 909824986230177828) (lf 5033517067)) (node (lf 128105521160329) (lf 117657408552976) (lf 128105521160329) (lf 128105521160329)) (node (lf 8634058124478159274122) (lf 138552290541646) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1958123) (lf 990899676537126980) (lf 1958123) (lf 1958123))) (node (node (lf 3422724115) (lf 107212853116956) (lf 909824986230177840) (lf 3422724115)) (node (lf 1089971177395601554) (lf 116553870311448) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135158341) (lf 1004413776705437704) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615675) (lf 990866690986508296) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537050976269) (lf 1116994973108994106) (lf 33537050976269) (lf 33537050976269)) (node (lf 136902151184567) (lf 9150422822457658785832) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956382669815962) (lf 990873288258060308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3457297) (lf 6567806579146423091212) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3162451) (lf 7674647256766074994708) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 1134986279256260624) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115624304800) (lf 1135023662652096564) (lf 106115624304800) (lf 106115624304800)) (node (lf 15638241477) (lf 122608700391472) (lf 15638241477) (lf 15638241477))) (node (node (lf 1946263557) (lf 878301992559493136) (lf 990895278289027108) (lf 1946263557)) (node (lf 1053944579064422562) (lf 9150548910053085855760) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 100949364644900102929432590) (lf 954876376337989708) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255332435) (lf 1004423676739420234) (lf 8255332435) (lf 8255332435))) (node (node (lf 29139004465171) (lf 837761900606865448) (lf 1044938474622779440) (lf 29139004465171)) (node (lf 64325255864341) (lf 1135030259721961496) (lf 64325255864341) (lf 64325255864341)) (node (lf 120960574963908) (lf 122604942131212) (lf 120960574963908) (lf 120960574963908)) (node (lf 14020102025499227422780) (lf 801715503818473480) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 88521223348365) (lf 13825761358) (lf 88521223348365) (lf 88521223348365)) (node (lf 103916399648939) (lf 9150512894450206359592) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890978005) (lf 122607894986788) (lf 123709890978005) (lf 123709890978005)) (node (lf 3195173) (lf 1044912086343614476) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3375457) (lf 1044916485195890708) (lf 1105927)) (node (lf 100616656707719) (lf 7600815242275805528080) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115943859833552900) (lf 123157785346106) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 1004411580500721714) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301985295) (lf 1008895936393117712) (lf 846767993437683750) (lf 5301985295)) (node (lf 1433647) (lf 864783491727163416) (lf 1433647) (lf 1433647)) (node (lf 1513262256791076880) (lf 9298140911126400680014) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 112434528969722038816768052) (lf 1044957723861254236) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1237015) (lf 105564055535668) (lf 114356994572336) (lf 1237015)) (node (lf 135802102669479) (lf 9297996768450533867548) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951382) (lf 1004423672578670604) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056415) (lf 846751504521461768) (lf 2056415) (lf 2056415))) (node (node (lf 270363) (lf 116561319460940) (lf 270363) (lf 270363)) (node (lf 4362575931) (lf 102266258800686) (lf 4362575931) (lf 4362575931)) (node (lf 1826911) (lf 120959097602084) (lf 1826911) (lf 1826911)) (node (lf 3326257) (lf 8560136003903971360780) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9739988966106397196292) (lf 3342697) (lf 1044928579017981988) (lf 9739988966106397196292)) (node (lf 31338833174537) (lf 1008885487811067920) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035945575395639430) (lf 8043708263219759530048) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 882810542942093372) (lf 1925227) (lf 1925227))) (node (node (lf 82209907429036952849072140) (lf 10939367448) (lf 8117369126630537445418) (lf 82209907429036952849072140)) (node (lf 35737416622097) (lf 12214255640) (lf 35737416622097) (lf 35737416622097)) (node (lf 133605361361107) (lf 860268901815189512) (lf 133605361361107) (lf 133605361361107)) (node (lf 9150697582724241866934) (lf 6272559592575707807752) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1946378259) (lf 13087719478) (lf 7305793462074738245692) (lf 1946378259)) (node (lf 35737953558553) (lf 1134992876326453276) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549304248285167640) (lf 860285395295158292) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 3187075) (lf 765688905285795852) (lf 3187075) (lf 3187075))) (node (node (lf 1826967) (lf 1008922877850550356) (lf 1826967) (lf 1826967)) (node (lf 8389107765) (lf 1116988373153185838) (lf 8389107765) (lf 8389107765)) (node (lf 123709957996704) (lf 882810541465698342) (lf 123709957996704) (lf 123709957996704)) (node (lf 3408193) (lf 801722100888141844) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 846758097833033748) (lf 1597573)) (node (lf 15101075617) (lf 79168327057424) (lf 15101075617) (lf 15101075617)) (node (lf 1564847) (lf 14227767348) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 1004418177033715754) (lf 1990851) (lf 1990851))) (node (node (lf 13624254603) (lf 3473791) (lf 1044932977064558628) (lf 13624254603)) (node (lf 1044936279962468488) (lf 138548129792016) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51132458688581) (lf 136353669906516) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943823) (lf 1044957722250641476) (lf 16040943823) (lf 16040943823))) (node (node (lf 10134659219) (lf 10940022812) (lf 846777889042399280) (lf 10134659219)) (node (lf 31339638579221) (lf 136347495530520) (lf 31339638579221) (lf 31339638579221)) (node (lf 7852499029) (lf 105012488208392) (lf 7852499029) (lf 7852499029)) (node (lf 16980599003) (lf 747672308155727880) (lf 16980599003) (lf 16980599003))) (node (node (lf 85835946946058649289785356) (lf 105564055633984) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1116998273120780456) (lf 8265006128515753967656) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 53332555816989) (lf 105013293514772) (lf 53332555816989) (lf 53332555816989)) (node (lf 3293461) (lf 7305676342096147333132) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409392645) (lf 3293523) (lf 7231970434992514236436) (lf 1409392645)) (node (lf 30239321546759) (lf 85771570872336) (lf 30239321546759) (lf 30239321546759)) (node (lf 581699) (lf 864791189114060854) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 114362027737136) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321394720901) (lf 13087408144) (lf 1044942872669356068) (lf 86321394720901)) (node (lf 3288686629) (lf 9298140877041540218896) (lf 3288686629) (lf 3288686629)) (node (lf 8781650092566125297862) (lf 981901273039798348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315731) (lf 111058459811914) (lf 16846315731) (lf 16846315731))) (node (node (lf 46732801187861) (lf 963877533915988008) (lf 990899676335603760) (lf 46732801187861)) (node (lf 64324987297813) (lf 783712100559470620) (lf 64324987297813) (lf 64324987297813)) (node (lf 990909030104334484) (lf 882810539720867852) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980598973) (lf 909801896485978120) (lf 16980598973) (lf 16980598973))) (node (node (lf 121506840682637) (lf 14362894422) (lf 121506840682637) (lf 121506840682637)) (node (lf 138001394393259) (lf 9150593959243499175976) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733455517) (lf 107758515421220) (lf 121510733455517) (lf 121510733455517)) (node (lf 3162407) (lf 801717707270930444) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 828753594659684388) (lf 9597689991)) (node (lf 8486322024707362447522) (lf 7084333429808762830864) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1026937276495052932) (lf 8043735281518988918842) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1621361843598311524) (lf 1044940128856637490) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 13892722831) (lf 1134996725959720976) (lf 1044926379994775590) (lf 13892722831)) (node (lf 96218744414351) (lf 1116985074618007576) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101206673) (lf 9150566961834990714964) (lf 15101206673) (lf 15101206673)) (node (lf 8121147479) (lf 127556167565416) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159239) (lf 1597492) (lf 127551134302256) (lf 12282159239)) (node (lf 135801968418967) (lf 9298023790048298139676) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120885333) (lf 105012756643852) (lf 8120885333) (lf 8120885333)) (node (lf 2023615) (lf 936823497069035528) (lf 2023615) (lf 2023615))) (node (node (lf 86441664369572614215221262) (lf 123156241842252) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 33539064504349) (lf 8043645202929371578414) (lf 33539064504349) (lf 33539064504349)) (node (lf 778319) (lf 127550328922148) (lf 778319) (lf 778319)) (node (lf 3424565) (lf 882782500563746828) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740061028098951421956) (lf 3277173) (lf 103358119936036) (lf 9740061028098951421956)) (node (lf 26940786647049) (lf 8264961079325340647440) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829174317131) (lf 13825065036) (lf 58829174317131) (lf 58829174317131)) (node (lf 1925323) (lf 1004418178241675324) (lf 1925323) (lf 1925323))) (node (node (lf 114908697059469) (lf 116561319460888) (lf 7453313361573549899818) (lf 114908697059469)) (node (lf 11215908654132681310224) (lf 102259682131992) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8929206034056162730178) (lf 122604673597448) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528306077753) (lf 6936642379230459625480) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107127827) (lf 1116992774085738550) (lf 7453376421863937851452) (lf 6107127827)) (node (lf 66524279136281) (lf 95668786282536) (lf 66524279136281) (lf 66524279136281)) (node (lf 67626206978123) (lf 860290892853379092) (lf 67626206978123) (lf 67626206978123)) (node (lf 3285391) (lf 846753699786424332) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 1008923977362178134) (lf 1318945) (lf 1318945)) (node (lf 139101174472891) (lf 9150593962542034059310) (lf 139101174472891) (lf 139101174472891)) (node (lf 843843) (lf 945860936248999974) (lf 843843) (lf 843843)) (node (lf 3547567) (lf 891794094777729044) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 936830091722620948) (lf 1597575)) (node (lf 352291) (lf 9663873040) (lf 352291) (lf 352291)) (node (lf 96716463925156082222497824) (lf 16643981364) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876069) (lf 122606955954218) (lf 1876069) (lf 1876069))) (node (node (lf 13624500363) (lf 107212047581200) (lf 936849882931986468) (lf 13624500363)) (node (lf 7181033515) (lf 1134986279256686608) (lf 7181033515) (lf 7181033515)) (node (lf 44535388872717) (lf 136353804124246) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040714415) (lf 1004413780866187334) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013723795) (lf 963877533110681628) (lf 1044936275599491120) (lf 12013723795)) (node (lf 64325524299827) (lf 1117005965339246616) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045637) (lf 666609717040283660) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846250203) (lf 765686706665242632) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663780156267462668) (lf 963875884313002048) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 136352328261800) (lf 116559507521576) (lf 136352328261800) (lf 136352328261800)) (node (lf 68725718605853) (lf 122606686879780) (lf 68725718605853) (lf 68725718605853)) (node (lf 3473693) (lf 801717702841729036) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3277145) (lf 8117450179329202356244) (lf 4630683653)) (node (lf 56628540203047) (lf 8264843985735028801552) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630403) (lf 136351656640566) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 12818743344) (lf 16040927463) (lf 16040927463))) (node (node (lf 85771571798154) (lf 927831143100301328) (lf 1044949469739221028) (lf 85771571798154)) (node (lf 2885984269) (lf 756690501989793816) (lf 2885984269) (lf 2885984269)) (node (lf 1712209) (lf 1135024762163740748) (lf 1712209) (lf 1712209)) (node (lf 68727597867123) (lf 1004423677276291154) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 117108525670547) (lf 107214061273134) (lf 108859436351536) (lf 117108525670547)) (node (lf 65424633258007) (lf 837755296490618908) (lf 65424633258007) (lf 65424633258007)) (node (lf 7986667591) (lf 1004411577950584844) (lf 7986667591) (lf 7986667591)) (node (lf 1056891) (lf 74774575710216) (lf 1056891) (lf 1056891))) (node (node (lf 121508719730837) (lf 15033983072) (lf 121508719730837) (lf 121508719730837)) (node (lf 138001260044443) (lf 864786790262145070) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103322218653) (lf 122608834625572) (lf 139103322218653) (lf 139103322218653)) (node (lf 3391789) (lf 8560117989505461846028) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 93461709930532) (lf 11208351879)) (node (lf 1384489) (lf 8264925050528321617936) (lf 1384489) (lf 1384489)) (node (lf 12027736550504854511682) (lf 117660629778496) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621361843598311464) (lf 122607492825138) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 13892706439) (lf 13086654488) (lf 846770192460939306) (lf 13892706439)) (node (lf 1071961176664260774) (lf 100059182432280) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 50033618214931) (lf 9150593984532266614870) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130791) (lf 630578717038575624) (lf 16712130791) (lf 16712130791))) (node (node (lf 31337759301653) (lf 119857706909748) (lf 882803391284674610) (lf 31337759301653)) (node (lf 9076653869361651826838) (lf 119857237147676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120885273) (lf 81370236092436) (lf 8120885273) (lf 8120885273)) (node (lf 1126035162746568894) (lf 6272559594774731063308) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 1564833) (lf 954876381639639118) (lf 1564833) (lf 1564833)) (node (lf 68723570860061) (lf 113261375242286) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827023) (lf 14966226980) (lf 1827023) (lf 1827023)) (node (lf 3506487) (lf 8560199054298754662412) (lf 3506487) (lf 3506487)))) (node (node (node (lf 79174032212100) (lf 3449251) (lf 114354578391076) (lf 79174032212100)) (node (lf 57727112224777) (lf 105562780467216) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291179273090748661770) (lf 15033172044) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250187) (lf 122608163913788) (lf 16846250187) (lf 16846250187))) (node (node (lf 114909770817677) (lf 123156241842200) (lf 7453331375972059414570) (lf 114909770817677)) (node (lf 63225878470707) (lf 622616) (lf 63225878470707) (lf 63225878470707)) (node (lf 8929206034056095482002) (lf 105012487651336) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712122600) (lf 74770012209160) (lf 16712122600) (lf 16712122600))) (node (node (lf 12550643867) (lf 13087752250) (lf 945863681672626244) (lf 12550643867)) (node (lf 31339638497305) (lf 864783491727261736) (lf 31339638497305) (lf 31339638497305)) (node (lf 121510733439179) (lf 891817739512496148) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178761) (lf 936825693676011532) (lf 3178761) (lf 3178761))) (node (node (lf 6509830173) (lf 1008926176385433690) (lf 6509830173) (lf 6509830173)) (node (lf 138551351550138) (lf 954863182198259764) (lf 138551351550138) (lf 138551351550138)) (node (lf 1892581) (lf 105014501474342) (lf 1892581) (lf 1892581)) (node (lf 3260741) (lf 747678905225494548) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 6789167512429386874900) (lf 155653)) (node (lf 6509830161) (lf 1117015865977405536) (lf 6509830161) (lf 6509830161)) (node (lf 532543) (lf 12885426228) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 860288695306485802) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3416479) (lf 846774590507466788) (lf 1138699)) (node (lf 101716168335497) (lf 9664299024) (lf 101716168335497) (lf 101716168335497)) (node (lf 981897982089117834) (lf 119860592590926) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16913350884) (lf 945863686705791044) (lf 16913350884) (lf 16913350884))) (node (node (lf 936836693155233928) (lf 756694358065217564) (lf 828760191729549360) (lf 936836693155233928)) (node (lf 133603213598867) (lf 15033171992) (lf 133603213598867) (lf 133603213598867)) (node (lf 5704933397) (lf 882810539452432392) (lf 5704933397) (lf 5704933397)) (node (lf 2056315) (lf 891787497707962376) (lf 2056315) (lf 2056315))) (node (node (lf 14698373275) (lf 981886984287633466) (lf 14698373275) (lf 14698373275)) (node (lf 66524816023577) (lf 100066832859176) (lf 66524816023577) (lf 66524816023577)) (node (lf 8191345281055680184474) (lf 945860935041040404) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326221) (lf 8560036924712169029644) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3260753) (lf 6936777493816350752788) (lf 1597587)) (node (lf 3557105701) (lf 981863889643962384) (lf 3557105701) (lf 3557105701)) (node (lf 869299194305118368) (lf 138546787221556) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852564517) (lf 122608163455024) (lf 7852564517) (lf 7852564517))) (node (node (lf 1946296333) (lf 89619861766160) (lf 909830483788398628) (lf 1946296333)) (node (lf 102816082649227) (lf 9298086833846011674640) (lf 102816082649227) (lf 102816082649227)) (node (lf 1695823) (lf 136354475212896) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 108859436556358) (lf 1990771) (lf 1990771))) (node (node (lf 7748434236364146507923) (lf 1134996726765027356) (lf 936852081955274800) (lf 7748434236364146507923)) (node (lf 64325524332597) (lf 1117012562409111576) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510330785941) (lf 1004393985764278284) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727329235005) (lf 7305676339897124077576) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914386186381) (lf 1135012670153392192) (lf 103914386186381) (lf 103914386186381)) (node (lf 94905178124558541550665770) (lf 138549740404776) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057693) (lf 105015306240036) (lf 68725987057693) (lf 68725987057693)) (node (lf 3490079) (lf 909804095509233676) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 936830094138802196) (lf 10000375941)) (node (lf 100617059377319) (lf 7084306408210998558736) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953868503918561476612) (lf 9150449853951027707962) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040911015) (lf 882810542271004722) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301739535) (lf 963877532305375248) (lf 6936741474914936373286) (lf 5301739535)) (node (lf 4093943821) (lf 1134992876326060056) (lf 4093943821) (lf 4093943821)) (node (lf 1513262256791076940) (lf 8265105228598277226574) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 66528305913909) (lf 115456506323026) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 116558232961156) (lf 1116999921649516590) (lf 945870276460675120) (lf 116558232961156)) (node (lf 101717107957911) (lf 7084387479601361141788) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 945860934504169484) (lf 135804116066455) (lf 135804116066455)) (node (lf 115457138689183988937637950) (lf 7231970428395444469768) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615939724) (lf 113260637044812) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224227823600260169882) (lf 100067235512366) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232520860) (lf 115461539381284) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3457327) (lf 7674692288364302270476) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1122313) (lf 3211625) (lf 891806189405683748) (lf 1122313)) (node (lf 31339370061863) (lf 79169937899536) (lf 31339370061863) (lf 31339370061863)) (node (lf 1035945575865442498) (lf 963875879145537600) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638241449) (lf 105015709433912) (lf 15638241449) (lf 15638241449))) (node (node (lf 44531361882121) (lf 107215269134360) (lf 990885382684278826) (lf 44531361882121)) (node (lf 3288719377) (lf 123151745187864) (lf 3288719377) (lf 3288719377)) (node (lf 120410953392339) (lf 122607492390962) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577781975) (lf 7231754255613330292744) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214797321) (lf 864791194952532022) (lf 1044932977870307378) (lf 2214797321)) (node (lf 31339772813337) (lf 981870486714155036) (lf 31339772813337) (lf 31339772813337)) (node (lf 1549304248956272724) (lf 1004396185324437524) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8658034753) (lf 7674512144379207122956) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826971) (lf 1135020366734786638) (lf 1826971) (lf 1826971)) (node (lf 8389140541) (lf 136351119769646) (lf 8389140541) (lf 8389140541)) (node (lf 123709958095056) (lf 860288695038050342) (lf 123709958095056) (lf 123709958095056)) (node (lf 3506491) (lf 747678904554389524) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 765693308298412052) (lf 1138821)) (node (lf 15100813469) (lf 702640708586242064) (lf 15100813469) (lf 15100813469)) (node (lf 1581247) (lf 1135012667535654964) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 891817740988891178) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 3359103) (lf 936846584397053988) (lf 9597722763)) (node (lf 101166412513416) (lf 119856431841296) (lf 101166412513416) (lf 101166412513416)) (node (lf 44535388921925) (lf 117661971955796) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958119) (lf 1004423676336767044) (lf 1958119) (lf 1958119))) (node (node (lf 5570207763) (lf 878301993364799516) (lf 936846584397054000) (lf 5570207763)) (node (lf 1089973376418857106) (lf 117653516156952) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 46734814781461) (lf 1004418174752014344) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255135803) (lf 1044909887320260616) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129237020685) (lf 1135009371618508858) (lf 51129237020685) (lf 51129237020685)) (node (lf 136901614297257) (lf 105564391079976) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810525) (lf 1004423673115541524) (lf 1810525) (lf 1810525)) (node (lf 3490065) (lf 6789167508031340363788) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409359877) (lf 3195219) (lf 8560090972305744085012) (lf 1409359877)) (node (lf 1368103) (lf 6198808649475800924176) (lf 1368103) (lf 1368103)) (node (lf 106115624272032) (lf 1008923970718318644) (lf 106115624272032) (lf 106115624272032)) (node (lf 1876165) (lf 122608834625584) (lf 1876165) (lf 1876165))) (node (node (lf 5167620109) (lf 837759150552727568) (lf 1044938474622779428) (lf 5167620109)) (node (lf 1053937981793255562) (lf 9298122862643030704144) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 114912858300615) (lf 981897974504865868) (lf 114912858300615) (lf 114912858300615)) (node (lf 7718199347) (lf 1044946171204460618) (lf 7718199347) (lf 7718199347))) (node (node (lf 29139004497941) (lf 864783498371137576) (lf 103361878130736) (lf 29139004497941)) (node (lf 33538661720085) (lf 92369446043676) (lf 33538661720085) (lf 33538661720085)) (node (lf 990909030104334484) (lf 860285394758287372) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 14020088513050675216444) (lf 828737101985349640) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 103914654638229) (lf 13826023502) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399648923) (lf 7896161319033439420456) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218715) (lf 105015977410596) (lf 139103322218715) (lf 139103322218715)) (node (lf 3260709) (lf 76973598965772) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 765703198936973348) (lf 2617319431)) (node (lf 127005875314855) (lf 783705503489703952) (lf 127005875314855) (lf 127005875314855)) (node (lf 125358554259650) (lf 136351925076026) (lf 125358554259650) (lf 125358554259650)) (node (lf 9076870068535266164902) (lf 1004417078058942514) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731956875) (lf 1008913528579162128) (lf 891803990382477350) (lf 9731956875)) (node (lf 26941189349415) (lf 11274616856) (lf 26941189349415) (lf 26941189349415)) (node (lf 1513262256791060496) (lf 9150593980134220103758) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 112434676543674628493180980) (lf 120959097798748) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3691192343) (lf 426019) (lf 115456506216496) (lf 3691192343)) (node (lf 135802102669463) (lf 105563585773596) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553853078) (lf 1044940126306500620) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056383) (lf 8560199052099731406856) (lf 2056383) (lf 2056383))) (node (node (lf 778273) (lf 117660831105100) (lf 778273) (lf 778273)) (node (lf 35738222026781) (lf 7822257252446690033710) (lf 35738222026781) (lf 35738222026781)) (node (lf 794719) (lf 120952655151140) (lf 794719) (lf 794719)) (node (lf 3162419) (lf 846753703544717324) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740061023700435124228) (lf 3285391) (lf 93466273333284) (lf 9740061023700435124228)) (node (lf 57728185999399) (lf 7084369458605781860368) (lf 57728185999399) (lf 57728185999399)) (node (lf 8486466157489704943750) (lf 9150512907644345892928) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 882808887433527356) (lf 7181262891) (lf 7181262891))) (node (node (lf 82209907429036952849072136) (lf 13086851096) (lf 801734199945347114) (lf 82209907429036952849072136)) (node (lf 4362477609) (lf 100060658843672) (lf 4362477609) (lf 4362477609)) (node (lf 120410819158163) (lf 1004384089891045384) (lf 120410819158163) (lf 120410819158163)) (node (lf 2039929) (lf 666607514862911496) (lf 2039929) (lf 2039929))) (node (node (lf 3959660571) (lf 927841589735833654) (lf 7748515319844572790844) (lf 3959660571)) (node (lf 66524816023607) (lf 8043708243428550230044) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549304248956272664) (lf 1004400583371014164) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 3219847) (lf 76969035464716) (lf 3219847) (lf 3219847))) (node (node (lf 1564815) (lf 1117009268907638868) (lf 1564815) (lf 1564815)) (node (lf 68723570810909) (lf 8265069182209072152622) (lf 68723570810909) (lf 68723570810909)) (node (lf 843877) (lf 1004410480183771174) (lf 843877) (lf 843877)) (node (lf 3473729) (lf 828743699055018004) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 882786895388868628) (lf 1138823)) (node (lf 1335331) (lf 819734300642705424) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 14362001460) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 1004423674591936554) (lf 1990819) (lf 1990819))) (node (node (lf 11476787339) (lf 3506559) (lf 97864319909924) (lf 11476787339)) (node (lf 127555698237576) (lf 927820693310636048) (lf 127555698237576) (lf 127555698237576)) (node (lf 42336231399437) (lf 138552693194836) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 107764958265412) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403094675) (lf 13087506460) (lf 882806686598234160) (lf 10403094675)) (node (lf 64325255864371) (lf 963883575726948376) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852433477) (lf 74774576095240) (lf 7852433477) (lf 7852433477)) (node (lf 16980598971) (lf 6567788562548890320904) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127537679366701088780) (lf 107215269232704) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 136352328261814) (lf 9150449844055423057960) (lf 136352328261814) (lf 136352328261814)) (node (lf 51133398294605) (lf 81371645861908) (lf 51133398294605) (lf 51133398294605)) (node (lf 3326229) (lf 7674611223571009454092) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483134469) (lf 3342675) (lf 7748479269057321205780) (lf 2483134469)) (node (lf 56628540153895) (lf 7600761199080276983824) (lf 56628540153895) (lf 56628540153895)) (node (lf 614467) (lf 9150449851752004452406) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 122609640030256) (lf 7449927751) (lf 7449927751))) (node (node (lf 702640716170477700) (lf 89619861962768) (lf 107759924707364) (lf 702640716170477700)) (node (lf 4094042155) (lf 9150593946049359642640) (lf 4094042155) (lf 4094042155)) (node (lf 8781650092566125297806) (lf 981902372551442508) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315699) (lf 122609103437898) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980732527781374738436) (lf 1008898686447255592) (lf 1044942872669356080) (lf 83418980732527781374738436)) (node (lf 93089501971846011145191444) (lf 95667980976156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 120960574849172) (lf 882782499154460684) (lf 120960574849172) (lf 120960574849172)) (node (lf 139105067049149) (lf 936823494652854280) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719763613) (lf 14631067738) (lf 121508719763613) (lf 121508719763613)) (node (lf 138001394393243) (lf 9298167911833444024360) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053766813) (lf 122608700391460) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326247) (lf 6936804511016068513804) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 846767993437601828) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 95667175669776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 12885524544) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196222757368004648) (lf 1044957721042681906) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 11745222795) (lf 1135014318145765392) (lf 91267250126886) (lf 11745222795)) (node (lf 131403384971431) (lf 1134999473395925016) (lf 131403384971431) (lf 131403384971431)) (node (lf 123159329751184) (lf 9150593983432754987092) (lf 123159329751184) (lf 123159329751184)) (node (lf 8121147447) (lf 127551134302303) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642887) (lf 10939367476) (lf 7674674294856513683506) (lf 14429642887)) (node (lf 135801968320663) (lf 10469605404) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839167513) (lf 76973599350796) (lf 5839167513) (lf 5839167513)) (node (lf 1958111) (lf 990866692597579784) (lf 1958111) (lf 1958111))) (node (node (lf 1319067) (lf 123158389325900) (lf 1319067) (lf 1319067)) (node (lf 68723570860085) (lf 8265006131814288850990) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843423) (lf 127558314950692) (lf 1843423) (lf 1843423)) (node (lf 3359031) (lf 7453376395475658784780) (lf 3359031) (lf 3359031)))) (node (node (node (lf 92918464454791) (lf 3309941) (lf 107756703318052) (lf 92918464454791)) (node (lf 57727649128485) (lf 9150404794865009737744) (lf 57727649128485) (lf 57727649128485)) (node (lf 58829979623499) (lf 14227767372) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925291) (lf 1004423675799896124) (lf 1925291) (lf 1925291))) (node (node (lf 114908697059465) (lf 117658683621400) (lf 8117396148228301717546) (lf 114908697059465)) (node (lf 1466419) (lf 12885426200) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 860278797419986952) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131065) (lf 666607519426314248) (lf 8121131065) (lf 8121131065))) (node (node (lf 6107389979) (lf 1116999922186387510) (lf 7748542341442337062972) (lf 6107389979)) (node (lf 35737953542185) (lf 8264925063722461151272) (lf 35737953542185) (lf 35737953542185)) (node (lf 51133398212635) (lf 1004406080929234964) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293443) (lf 882782497342259212) (lf 3293443) (lf 3293443))) (node (node (lf 2214830105) (lf 1117010368419266646) (lf 2214830105) (lf 2214830105)) (node (lf 139100906021021) (lf 9298167915131978907694) (lf 139100906021021) (lf 139100906021021)) (node (lf 843811) (lf 1004418176765280294) (lf 843811) (lf 843811)) (node (lf 3178821) (lf 936830091722522644) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204363) (lf 3490127) (lf 990873288056373268) (lf 1204363)) (node (lf 417827) (lf 79169937670160) (lf 417827) (lf 417827)) (node (lf 96718788228421268288241696) (lf 16912449588) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852597349) (lf 105015306240048) (lf 7852597349) (lf 7852597349))) (node (node (lf 7453250302387237781643) (lf 734172510832263184) (lf 1044936275599491108) (lf 7453250302387237781643)) (node (lf 3959775243) (lf 7896134284241535614992) (lf 3959775243) (lf 3959775243)) (node (lf 51132727140365) (lf 138552827412566) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958121) (lf 1004418178912763974) (lf 1958121) (lf 1958121))) (node (node (lf 14161207443) (lf 981874339434151964) (lf 101162854842416) (lf 14161207443)) (node (lf 29140480991253) (lf 981902372551442456) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995510293) (lf 1004384090159480844) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250171) (lf 6567806576947399835656) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736230924) (lf 981890282822516800) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1531963) (lf 117659019165736) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 105014769303588) (lf 68725987057749) (lf 68725987057749)) (node (lf 3490077) (lf 828739301008605196) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 882786898610257940) (lf 4630814725)) (node (lf 56628003266567) (lf 9150287701274697891856) (lf 56628003266567) (lf 56628003266567)) (node (lf 1663171) (lf 963870381587398710) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 7785406512) (lf 16577798375) (lf 16577798375))) (node (node (lf 85771370446980) (lf 927848735286345744) (lf 114356994572324) (lf 85771370446980)) (node (lf 4093992973) (lf 10469212184) (lf 4093992973) (lf 4093992973)) (node (lf 53331750412365) (lf 1008926169741606988) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727329415221) (lf 1044950575089516626) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 117108525670533) (lf 927848737299611694) (lf 936859778536783920) (lf 117108525670533)) (node (lf 65424633159703) (lf 864776894657495068) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839052823) (lf 909832137485139980) (lf 5839052823) (lf 5839052823)) (node (lf 1056879) (lf 801715508247674888) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730829) (lf 16644333688) (lf 121508719730829) (lf 121508719730829)) (node (lf 7010609527555859234970) (lf 11677368366) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053717661) (lf 111063492804644) (lf 139103053717661) (lf 139103053717661)) (node (lf 3440941) (lf 828739305035202572) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13355835527) (lf 3260771) (lf 801734195516096548) (lf 13355835527)) (node (lf 26940786663461) (lf 9150368766067990708240) (lf 26940786663461) (lf 26940786663461)) (node (lf 12027664488512300269574) (lf 119859653066816) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621361843598295080) (lf 1004406083345154104) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 13892968591) (lf 100066497314840) (lf 882798990016774186) (lf 13892968591)) (node (lf 1071961176664260750) (lf 105557411659800) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438020456222141603906) (lf 9298167937122211463254) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130775) (lf 6272523563778688778248) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677910025) (lf 123156241842228) (lf 891810590539431986) (lf 1677910025)) (node (lf 9076653868811560468630) (lf 123155772080156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967253) (lf 122605478903828) (lf 8120967253) (lf 8120967253)) (node (lf 8658067577) (lf 666609713886167052) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826977) (lf 963883583041880142) (lf 1826977) (lf 1826977)) (node (lf 4362575925) (lf 116559910174766) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 1004396186532397094) (lf 1843297) (lf 1843297)) (node (lf 3522871) (lf 936825696092291084) (lf 3522871) (lf 3522871)))) (node (node (node (lf 756683911430455428) (lf 3187075) (lf 120952453464100) (lf 756683911430455428)) (node (lf 31339370061833) (lf 864770298393133072) (lf 31339370061833) (lf 31339370061833)) (node (lf 99740291233316286277107722) (lf 16643981388) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250155) (lf 1004411581708681284) (lf 16846250155) (lf 16846250155))) (node (node (lf 114909770817673) (lf 123158389325848) (lf 7674692304856976687146) (lf 114909770817673)) (node (lf 92487031301390908245950482) (lf 13825064984) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1744981) (lf 122604673695752) (lf 1744981) (lf 1744981)) (node (lf 136905708339384) (lf 801715503818375176) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14698127515) (lf 102265520750650) (lf 1044942873474957380) (lf 14698127515)) (node (lf 66524279119913) (lf 11274715176) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003542139091) (lf 1004411578487455764) (lf 138003542139091) (lf 138003542139091)) (node (lf 3211529) (lf 990868890009763852) (lf 3211529) (lf 3211529))) (node (node (lf 2214797329) (lf 1117012567442522202) (lf 2214797329) (lf 2214797329)) (node (lf 1135012671898730652) (lf 1116992771199516724) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925349) (lf 91267250511910) (lf 1925349) (lf 1925349)) (node (lf 3293509) (lf 6567788569145960087572) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155655) (lf 3260743) (lf 7231889370199221420052) (lf 155655)) (node (lf 6510092321) (lf 1135030262339436640) (lf 6510092321) (lf 6510092321)) (node (lf 516155) (lf 105558217064500) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 860290894329774122) (lf 1990887) (lf 1990887))) (node (node (lf 2885787659) (lf 3441021) (lf 882803388063301668) (lf 2885787659)) (node (lf 128105521160359) (lf 113259361976336) (lf 128105521160359) (lf 128105521160359)) (node (lf 1053955576127045770) (lf 123159127523406) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 945863680263340100) (lf 1957999) (lf 1957999))) (node (node (lf 936836693155217544) (lf 878294296783290396) (lf 846774590507466800) (lf 936836693155217544)) (node (lf 837769598262853778) (lf 16643981336) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995625029) (lf 1004410478170505224) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615723) (lf 909801896485879816) (lf 8389615723) (lf 8389615723))) (node (node (lf 8043618171440365453450) (lf 1008908582051905594) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 66524279021593) (lf 9150404808059149271080) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029675162) (lf 945837291984273428) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375377) (lf 747674511742386188) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7158066364012550996100) (lf 3293521) (lf 7231925398996240449556) (lf 7158066364012550996100)) (node (lf 2751766533) (lf 1008885487810838544) (lf 2751766533) (lf 2751766533)) (node (lf 106115624304824) (lf 981897974504865844) (lf 106115624304824) (lf 106115624304824)) (node (lf 6778560549) (lf 107764957872176) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143965709) (lf 107212047810576) (lf 936852081955274788) (lf 42333143965709)) (node (lf 129205167055019) (lf 9150539902853831098384) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535523139655) (lf 138553498501216) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679251) (lf 122608835002438) (lf 7852679251) (lf 7852679251))) (node (node (lf 1220629) (lf 783718705078321192) (lf 945859281344233520) (lf 1220629)) (node (lf 31339638464533) (lf 1135026961187029016) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 860280996711710732) (lf 117112149942421) (lf 117112149942421)) (node (lf 14020102025499227619388) (lf 8560054936911655288840) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 121506572230797) (lf 1335372) (lf 121506572230797) (lf 121506572230797)) (node (lf 94905178124558541550665754) (lf 1008898681950797864) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51132995575837) (lf 122607492284452) (lf 51132995575837) (lf 51132995575837)) (node (lf 3522847) (lf 936825693676109836) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3539291) (lf 8117513229723985657876) (lf 13221601413)) (node (lf 96218610196615) (lf 92368640737296) (lf 96218610196615) (lf 96218610196615)) (node (lf 11953940561512599404548) (lf 9298023806540972556346) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781959) (lf 1004410480989077554) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301723147) (lf 981874338628845584) (lf 801731996492890150) (lf 5301723147)) (node (lf 1351112876781551628) (lf 92362466721816) (lf 1351112876781551628) (lf 1351112876781551628)) (node (lf 12396644407632502292496) (lf 9150548944137946316878) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 68727329169461) (lf 122609640308818) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954848892909928580) (lf 1135014320159031342) (lf 990906273405468720) (lf 954848892909928580)) (node (lf 135802102669491) (lf 102265050841116) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553951430) (lf 945832893937762316) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056439) (lf 7674692286165279014920) (lf 2056439) (lf 2056439))) (node (node (lf 8117414155484147122316) (lf 113262784528460) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548349) (lf 7822239238048180518958) (lf 1548349) (lf 1548349)) (node (lf 1135028616763703452) (lf 115455096930340) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3506479) (lf 7748479264659274694668) (lf 3506479) (lf 3506479)))) (node (node (node (lf 22541666230281) (lf 3260777) (lf 909820588183601188) (lf 22541666230281)) (node (lf 26940786663433) (lf 927820693310439440) (lf 26940786663433) (lf 26940786663433)) (node (lf 963883583311200390) (lf 1116998268757835840) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16712016041) (lf 101162855161912) (lf 16712016041) (lf 16712016041))) (node (node (lf 44533509398541) (lf 1335320) (lf 1044928579018031146) (lf 44533509398541)) (node (lf 35737416622121) (lf 136347495333912) (lf 35737416622121) (lf 35737416622121)) (node (lf 133605092925651) (lf 12818743391) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577781943) (lf 630578722407284744) (lf 16577781943) (lf 16577781943))) (node (node (lf 3825410057) (lf 878307492667850806) (lf 8560226100085774745656) (lf 3825410057)) (node (lf 66524279136309) (lf 1008892084881031196) (lf 66524279136309) (lf 66524279136309)) (node (lf 1549291054145634328) (lf 105013292957716) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8657838145) (lf 666609718449569804) (lf 8657838145) (lf 8657838145))) (node (node (lf 1237135) (lf 1135020368882270286) (lf 1237135) (lf 1237135)) (node (lf 68723839311901) (lf 138550143057966) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709958095008) (lf 1004403883113906214) (lf 123709958095008) (lf 123709958095008)) (node (lf 3350935) (lf 765693303332306964) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 801722100888240148) (lf 1204357)) (node (lf 12953329809) (lf 756683904919994384) (lf 12953329809) (lf 12953329809)) (node (lf 1564859) (lf 622644) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 1004411579963850794) (lf 1925315) (lf 1925315))) (node (node (lf 10403029131) (lf 3383707) (lf 945853783786012708) (lf 10403029131)) (node (lf 127555698237606) (lf 123154966773776) (lf 127555698237606) (lf 127555698237606)) (node (lf 51132727140427) (lf 119860995244116) (lf 51132727140427) (lf 51132727140427)) (node (lf 1958095) (lf 1044942878508122180) (lf 1958095) (lf 1958095))) (node (node (lf 5570256915) (lf 837759151358033948) (lf 990889780730806320) (lf 5570256915)) (node (lf 8929061901273685835922) (lf 119852807847960) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135158293) (lf 1004423672310235144) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599027) (lf 74774575611912) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569877) (lf 12886237248) (lf 51131384569877) (lf 51131384569877)) (node (lf 136902151184553) (lf 864783492532666408) (lf 136902151184553) (lf 136902151184553)) (node (lf 53332555817037) (lf 1044940126843371540) (lf 53332555817037) (lf 53332555817037)) (node (lf 3178773) (lf 6936741460621285212172) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3227987) (lf 801722105317441556) (lf 2483101701)) (node (lf 30239724216359) (lf 6420169578360718196752) (lf 30239724216359) (lf 30239724216359)) (node (lf 1597507) (lf 7822257256844736544822) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 111063492804656) (lf 1892455) (lf 1892455))) (node (node (lf 81000833945388945089052676) (lf 864780748316999696) (lf 103361878130724) (lf 81000833945388945089052676)) (node (lf 1053944578863022218) (lf 8265123208911926280208) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405532717255) (lf 1117005965339246668) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 1044957722653294666) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190542357) (lf 11275624488) (lf 909834881834975280) (lf 46731190542357)) (node (lf 64325524299813) (lf 7895963154052764991516) (lf 64325524299813) (lf 64325524299813)) (node (lf 120960574963860) (lf 860290892316508172) (lf 120960574963860) (lf 120960574963860)) (node (lf 14020102025498824769596) (lf 846751500763267080) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 121506840682645) (lf 14228676692) (lf 121506840682645) (lf 121506840682645)) (node (lf 138001394393267) (lf 8265096200508301541416) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709890977949) (lf 122608163455012) (lf 123709890977949) (lf 123709890977949)) (node (lf 3309861) (lf 6936777489418304241676) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 91262686642212) (lf 4764803079)) (node (lf 100617059360903) (lf 6715398548333900709904) (lf 100617059360903) (lf 100617059360903)) (node (lf 116561454579844) (lf 138550948364346) (lf 116561454579844) (lf 116561454579844)) (node (lf 1908841) (lf 1004418177570586674) (lf 1908841) (lf 1908841))) (node (node (lf 9731956871) (lf 1116982327450206224) (lf 909818389160394790) (lf 9731956871)) (node (lf 91277957943850287122169870) (lf 92364077334552) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101206735) (lf 8043744303011894837332) (lf 15101206735) (lf 15101206735)) (node (lf 112434676557187076642734132) (lf 120954064461916) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12282159251) (lf 1335348) (lf 1044956066809086000) (lf 12282159251)) (node (lf 100617327796375) (lf 864776895462899740) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 1044912086343999500) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023663) (lf 909801899304763400) (lf 2023663) (lf 2023663))) (node (node (lf 221207) (lf 119857706909772) (lf 221207) (lf 221207)) (node (lf 68723839311931) (lf 8264979110216524578862) (lf 68723839311931) (lf 68723839311931)) (node (lf 778331) (lf 122610311200804) (lf 778331) (lf 778331)) (node (lf 3309875) (lf 7453367388276404027404) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9740061028098481635332) (lf 3482023) (lf 97859890708516) (lf 9740061028098481635332)) (node (lf 57727112241161) (lf 100065222246416) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 9150566950839874437184) (lf 1663051) (lf 1663051)) (node (lf 1958123) (lf 1004410481660166204) (lf 1958123) (lf 1958123))) (node (node (lf 82209907429036952849055752) (lf 113260637044760) (lf 6936804527508742930474) (lf 82209907429036952849055752)) (node (lf 3288670225) (lf 1116992771199516696) (lf 3288670225) (lf 3288670225)) (node (lf 133605361377491) (lf 105012487553032) (lf 133605361377491) (lf 133605361377491)) (node (lf 8658034805) (lf 6567707497755597504520) (lf 8658034805) (lf 8658034805))) (node (node (lf 6107144219) (lf 963877534855512118) (lf 8560172059089269456956) (lf 6107144219)) (node (lf 31339772715033) (lf 9298140883638609985564) (lf 31339772715033) (lf 31339772715033)) (node (lf 1794139) (lf 860288693830090772) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 801717702841630732) (lf 3227907) (lf 3227907))) (node (node (lf 1826959) (lf 981902379597906006) (lf 1826959) (lf 1826959)) (node (lf 8389107741) (lf 8043735274921919152174) (lf 8389107741) (lf 8389107741)) (node (lf 876647) (lf 1004411579695415334) (lf 876647) (lf 876647)) (node (lf 3506497) (lf 846758097832935444) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 891794094777827348) (lf 1204359)) (node (lf 303139) (lf 837748699420622864) (lf 303139) (lf 303139)) (node (lf 35738222010417) (lf 14630469684) (lf 35738222010417) (lf 35738222010417)) (node (lf 1597603) (lf 105014769909802) (lf 1597603) (lf 1597603))) (node (node (lf 11476885643) (lf 3539327) (lf 846777889042399268) (lf 11476885643)) (node (lf 1400875) (lf 1008885487811264528) (lf 1400875) (lf 1400875)) (node (lf 51132458688525) (lf 119861129461846) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911055) (lf 107759924928580) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 89620667269148) (lf 891813885987192880) (lf 12013707411)) (node (lf 33538661834789) (lf 981897974504865816) (lf 33538661834789) (lf 33538661834789)) (node (lf 5704818709) (lf 122604674252808) (lf 5704818709) (lf 5704818709)) (node (lf 16846315739) (lf 7674593206973476683784) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280084) (lf 927847087293972544) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136351858475176) (lf 11274911784) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718605901) (lf 122605479559188) (lf 68725718605901) (lf 68725718605901)) (node (lf 3375389) (lf 8560054939110678544396) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3178841) (lf 846758101591228436) (lf 4630618117)) (node (lf 56627600613383) (lf 7895909104260166680592) (lf 56627600613383) (lf 56627600613383)) (node (lf 680003) (lf 12214435894) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 120959097602096) (lf 7986798663) (lf 7986798663))) (node (node (lf 702640716170477700) (lf 79169938022416) (lf 108859436351524) (lf 702640716170477700)) (node (lf 3288686605) (lf 9298167898639304491024) (lf 3288686605) (lf 3288686605)) (node (lf 8781650092566125265038) (lf 1008923970718318668) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16309182643) (lf 1044957723055947856) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840614172431630340) (lf 11678277678) (lf 107759924707376) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337380) (lf 783712102170083356) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 1004410478438940684) (lf 1761367) (lf 1761367)) (node (lf 16980353213) (lf 990866690986606600) (lf 16980353213) (lf 16980353213))) (node (node (lf 103914386137229) (lf 14631329882) (lf 103914386137229) (lf 103914386137229)) (node (lf 102816351084699) (lf 819750793317351470) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218709) (lf 108864469516324) (lf 139103322218709) (lf 139103322218709)) (node (lf 3326251) (lf 7231952416195958210572) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 936839987327189028) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 783705505100316688) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 47834057990151) (lf 113262583201856) (lf 47834057990151) (lf 47834057990151)) (node (lf 1621353597059760168) (lf 105015306780722) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 13892706443) (lf 107212852920344) (lf 8560118003799113007142) (lf 13892706443)) (node (lf 131403384938639) (lf 864786790262095896) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 8265123247394833252438) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 127558315049064) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 113260637044788) (lf 7453331380370105925682) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 116558702215196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967255) (lf 122604942688268) (lf 8120967255) (lf 8120967255)) (node (lf 1958079) (lf 1044909888126124040) (lf 1958079) (lf 1958079))) (node (node (lf 1319063) (lf 136352529055820) (lf 1319063) (lf 1319063)) (node (lf 4094124061) (lf 9150449847353957941294) (lf 4094124061) (lf 4094124061)) (node (lf 1827035) (lf 12818743332) (lf 1827035) (lf 1827035)) (node (lf 3408183) (lf 891789699818504204) (lf 3408183) (lf 3408183)))) (node (node (node (lf 92918464454789) (lf 3342709) (lf 108856349163556) (lf 92918464454789)) (node (lf 31338833158153) (lf 837748700628860944) (lf 31338833158153) (lf 31338833158153)) (node (lf 58829979639883) (lf 14362001484) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 105015977869372) (lf 16040943819) (lf 16040943819))) (node (node (lf 88520417976457) (lf 117660831105048) (lf 7231970447087142141994) (lf 88520417976457)) (node (lf 32439284441139) (lf 105558217064472) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929188018558074372242) (lf 1004393985495842824) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121032761) (lf 747672307484622856) (lf 8121032761) (lf 8121032761))) (node (node (lf 10537361555) (lf 864793393975787578) (lf 7453376426261984362564) (lf 10537361555)) (node (lf 35737953542169) (lf 9150368779262130241576) (lf 35737953542169) (lf 35737953542169)) (node (lf 104575551798932480008470554) (lf 882810540257738772) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3326211) (lf 891789696731217932) (lf 3326211) (lf 3326211))) (node (node (lf 2214830097) (lf 1135024766928781398) (lf 2214830097) (lf 2214830097)) (node (lf 139101174472861) (lf 864791188308672564) (lf 139101174472861) (lf 139101174472861)) (node (lf 942187) (lf 1004423674323501094) (lf 942187) (lf 942187)) (node (lf 3195205) (lf 1044916484390027284) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335435) (lf 3539279) (lf 1044916484390125588) (lf 1335435)) (node (lf 1368227) (lf 927820693310210064) (lf 1368227) (lf 1368227)) (node (lf 96718788228421268288176160) (lf 116553870311476) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7047258181) (lf 122607492284464) (lf 7047258181) (lf 7047258181))) (node (node (lf 1155085) (lf 878287698908119056) (lf 101162854842404) (lf 1155085)) (node (lf 7181131819) (lf 8043708236831480463376) (lf 7181131819) (lf 7181131819)) (node (lf 51132458639373) (lf 123159932829786) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958097) (lf 1004423676470984774) (lf 1958097) (lf 1958097))) (node (node (lf 12013756563) (lf 1008895937198424092) (lf 882808885621522480) (lf 12013756563)) (node (lf 64324987412517) (lf 1008923970718318616) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327672045589) (lf 105012755988492) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846119099) (lf 6789167505832317108232) (lf 16846119099) (lf 16846119099))) (node (node (lf 86322065875085) (lf 1008911880586788928) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064487979) (lf 119858042454056) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555767837) (lf 122606955348004) (lf 53332555767837) (lf 53332555767837)) (node (lf 3522845) (lf 846753699786522636) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 891794097865015316) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 9297861653864642740240) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728707) (lf 1116992771199696950) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 14966226992) (lf 15638257863) (lf 15638257863))) (node (node (lf 85771571798148) (lf 954852740864573456) (lf 115456506216484) (lf 85771571798148)) (node (lf 4094042149) (lf 963856087935844376) (lf 4094042149) (lf 4094042149)) (node (lf 44535523155985) (lf 1117012562409111628) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727597867093) (lf 1044950569250971730) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85771907383428) (lf 963877534318641198) (lf 990902974870536240) (lf 85771907383428)) (node (lf 93696104730989123407855638) (lf 10469408796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 909804096918732812) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056863) (lf 8117396129536604045320) (lf 1056863) (lf 1056863))) (node (node (lf 6936696433977169445004) (lf 16644595832) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9224227824150620029098) (lf 954858784151732270) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135030266232520916) (lf 111057050353700) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3457325) (lf 7231970430594467725324) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 828755793682972708) (lf 11208417415)) (node (lf 31338833174565) (lf 9297942718657935556624) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736546106338197510) (lf 123158187999296) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016103) (lf 1004411580903374904) (lf 16712016103) (lf 16712016103))) (node (node (lf 7600842263877932630150) (lf 107214597963800) (lf 891806189405732906) (lf 7600842263877932630150)) (node (lf 1071961176664227982) (lf 426008) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102157552558725185994768402) (lf 9150593986731289870426) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130743) (lf 630578717843881992) (lf 16712130743) (lf 16712130743))) (node (node (lf 31337759285257) (lf 123158389325876) (lf 909824989048946738) (lf 31337759285257)) (node (lf 1515577) (lf 136349911810076) (lf 1515577) (lf 1515577)) (node (lf 6510256153) (lf 860278798225293332) (lf 6510256153) (lf 6510256153)) (node (lf 8658067553) (lf 6567707499954620760076) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269911) (lf 1008919577168183374) (lf 1269911) (lf 1269911)) (node (lf 35738221977629) (lf 117659421818926) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510321745) (lf 105014500917286) (lf 6510321745) (lf 6510321745)) (node (lf 3359035) (lf 945832895347048460) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92368171745412) (lf 3219847) (lf 127550328537124) (lf 92368171745412)) (node (lf 57728186064937) (lf 7600923328666862616592) (lf 57728186064937) (lf 57728186064937)) (node (lf 99740291233317385788735498) (lf 16912449612) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 909834889686761540) (lf 15772246187) (lf 15772246187))) (node (node (lf 720655664502898824) (lf 136350381572120) (lf 8560136020396645777450) (lf 720655664502898824)) (node (lf 92487031319405306755432466) (lf 14227767320) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6241820755) (lf 860285394489851912) (lf 6241820755) (lf 6241820755)) (node (lf 16712122552) (lf 828737101985251336) (lf 16712122552) (lf 16712122552))) (node (node (lf 12550627475) (lf 927843788759089210) (lf 8117504252211544850506) (lf 12550627475)) (node (lf 66524279119897) (lf 963862685005807656) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003542139083) (lf 909808494965243924) (lf 138003542139083) (lf 138003542139083)) (node (lf 3260681) (lf 1044912086343516172) (lf 3260681) (lf 3260681))) (node (node (lf 4362346521) (lf 1135026963804553306) (lf 4362346521) (lf 4362346521)) (node (lf 1135012671898730652) (lf 864793387331960884) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990885) (lf 122606687518758) (lf 1990885) (lf 1990885)) (node (lf 3342661) (lf 747678909788897300) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 7453250299084138692628) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 1135030264486920288) (lf 10805813393) (lf 10805813393)) (node (lf 516151) (lf 954868679756480564) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 882810541734133802) (lf 1892547) (lf 1892547))) (node (node (lf 5033271307) (lf 3506557) (lf 891810587452260388) (lf 5033271307)) (node (lf 128104447402121) (lf 116557896908816) (lf 128104447402121) (lf 128104447402121)) (node (lf 1053962173196812426) (lf 136353267253326) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449731119) (lf 1004418178778546244) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 89620667072540) (lf 882803388063301680) (lf 1204243)) (node (lf 1089973376620322978) (lf 16912449560) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672045651) (lf 1004411577682149384) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615707) (lf 936823494652755976) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286173) (lf 1008913531397734458) (lf 1286173) (lf 1286173)) (node (lf 106115288719529) (lf 102265856147496) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956933029609626) (lf 1004418175557320724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408145) (lf 765688905688498188) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1089541) (lf 3342673) (lf 7305712375291212873748) (lf 1089541)) (node (lf 6778331173) (lf 1116971880478343184) (lf 6778331173) (lf 6778331173)) (node (lf 869299194305118368) (lf 1008922871206674484) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1908965) (lf 107758515421232) (lf 1908965) (lf 1908965))) (node (node (lf 5167521805) (lf 819744752043212816) (lf 945859281344233508) (lf 5167521805)) (node (lf 837765199679471754) (lf 8265105194513416765456) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100949364644900102929465358) (lf 138555109113976) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679219) (lf 1004417079669555274) (lf 7852679219) (lf 7852679219))) (node (node (lf 29138736029715) (lf 92369915904040) (lf 990895278289027120) (lf 29138736029715)) (node (lf 64325255864357) (lf 1117015860944044056) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 105012756086796) (lf 121510330671253) (lf 121510330671253)) (node (lf 114852675792889672658288700) (lf 765686711228645384) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121508719730843) (lf 1597516) (lf 121508719730843) (lf 121508719730843)) (node (lf 94905178124558541550600218) (lf 1116985074618302504) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718491165) (lf 105015708942372) (lf 68725718491165) (lf 68725718491165)) (node (lf 3178789) (lf 990868890009862156) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 945837293393559572) (lf 13221666949)) (node (lf 127005338443943) (lf 756683907336044560) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953940565910645915652) (lf 12482871354) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 891817741525762098) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301723143) (lf 981891930814890000) (lf 828753594659766310) (lf 5301723143)) (node (lf 1351112876378849292) (lf 819747494782369816) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 1513254010252525584) (lf 9150566958536455831630) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 112434676557187077582389332) (lf 1044956066809110620) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 116558702747780) (lf 102265520603188) (lf 1044949469739221040) (lf 116558702747780)) (node (lf 101717107859607) (lf 9150422815860589019164) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917328870719638) (lf 1004418175020449804) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056431) (lf 8560136001704948105224) (lf 2056431) (lf 2056431))) (node (node (lf 8117414157133615890572) (lf 116559171977292) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738222026805) (lf 8264961095818015064110) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135030266232471708) (lf 122609640030244) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3522863) (lf 8117414146134136815628) (lf 3522863) (lf 3522863)))) (node (node (node (lf 79790579942186610048679940) (lf 3309929) (lf 936842186350477348) (lf 79790579942186610048679940)) (node (lf 57727649128487) (lf 954842291477315600) (lf 57727649128487) (lf 57727649128487)) (node (lf 1035941177349128326) (lf 1135012667535753280) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117020816129425576) (lf 122607895478328) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 44533509398537) (lf 1597464) (lf 93466273382442) (lf 44533509398537)) (node (lf 26941189333009) (lf 864791188308672536) (lf 26941189333009) (lf 26941189333009)) (node (lf 118211795902611) (lf 860264503768612872) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577650871) (lf 666607514057605128) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 12215148598) (lf 936849885348102200) (lf 1269787)) (node (lf 35737953558569) (lf 1116978477548535836) (lf 35737953558569) (lf 35737953558569)) (node (lf 12691900407449786155032) (lf 122605479002132) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 3162371) (lf 747674506507878412) (lf 3162371) (lf 3162371))) (node (node (lf 1564823) (lf 963886881576763476) (lf 1564823) (lf 1564823)) (node (lf 4094074909) (lf 1008901980485681198) (lf 4094074909) (lf 4094074909)) (node (lf 1013431976714698912) (lf 1004406082137194534) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375425) (lf 81367081975828) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 828743699055116308) (lf 1335429)) (node (lf 15100813457) (lf 783705503086870544) (lf 15100813457) (lf 15100813457)) (node (lf 1564855) (lf 13825065012) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 945860936517435434) (lf 1925283) (lf 1925283))) (node (node (lf 11476770955) (lf 3408255) (lf 990889780730806308) (lf 11476770955)) (node (lf 127554691580040) (lf 136349106503696) (lf 127554691580040) (lf 127554691580040)) (node (lf 44535388921869) (lf 123159530176596) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958063) (lf 1044942872669577284) (lf 1958063) (lf 1958063))) (node (node (lf 5570453523) (lf 864780749122306076) (lf 97864319909936) (lf 5570453523)) (node (lf 31339638579237) (lf 123151745384472) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241820741) (lf 1044957718224109576) (lf 6241820741) (lf 6241820741)) (node (lf 16980599019) (lf 6272640657369000624136) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569869) (lf 13087801408) (lf 51131384569869) (lf 51131384569869)) (node (lf 105565532897448) (lf 7600923341861002149928) (lf 105565532897448) (lf 105565532897448)) (node (lf 68725987057755) (lf 1044957719029415956) (lf 68725987057755) (lf 68725987057755)) (node (lf 3277077) (lf 7231889365801174908940) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3277139) (lf 7674674278363839266836) (lf 4630585349)) (node (lf 25841275035655) (lf 702640710196887568) (lf 25841275035655) (lf 25841275035655)) (node (lf 565315) (lf 105565330604086) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 122609103093808) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321394720907) (lf 10939924496) (lf 909834881834975268) (lf 86321394720907)) (node (lf 8633913991695749628042) (lf 9150566924451595370512) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 113813078204559) (lf 963886874261880908) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880243) (lf 111063493148746) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801155093) (lf 927833893154439208) (lf 936856480001851440) (lf 46732801155093)) (node (lf 64325524299797) (lf 9150341751067296202780) (lf 64325524299797) (lf 64325524299797)) (node (lf 117112082825364) (lf 1004406080392364044) (lf 117112082825364) (lf 117112082825364)) (node (lf 16980599005) (lf 882780298319101960) (lf 16980599005) (lf 16980599005))) (node (node (lf 103914654638221) (lf 14362632278) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399583387) (lf 9298122875837170237480) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766869) (lf 107764957872164) (lf 139103053766869) (lf 139103053766869)) (node (lf 3326245) (lf 8117369110137863028748) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 801731996492808228) (lf 4765048839)) (node (lf 6715398561535624495238) (lf 6862972500923845558288) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125357547602052) (lf 963872580610654266) (lf 125357547602052) (lf 125357547602052)) (node (lf 66527500754985) (lf 1004423675128807474) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11745239183) (lf 1116999919636250640) (lf 936839987327270950) (lf 11745239183)) (node (lf 91277957943850287122137102) (lf 954855485616750616) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448465) (lf 8265123246295321624660) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 122610311397468) (lf 2023543) (lf 2023543))) (node (node (lf 14429642899) (lf 548916) (lf 120954064437296) (lf 14429642899)) (node (lf 135801968418983) (lf 9150449837458353291292) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510272597) (lf 1044957718492545036) (lf 6510272597) (lf 6510272597)) (node (lf 2023647) (lf 8560226073697495678984) (lf 2023647) (lf 2023647))) (node (node (lf 778267) (lf 119859854393420) (lf 778267) (lf 778267)) (node (lf 4094124085) (lf 105564793733166) (lf 4094124085) (lf 4094124085)) (node (lf 778327) (lf 127556167467044) (lf 778327) (lf 778327)) (node (lf 3391797) (lf 7748515293456293724172) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740061028098951421958) (lf 3178869) (lf 101158828245028) (lf 9740061028098951421958)) (node (lf 31339370061861) (lf 819734302119346192) (lf 31339370061861) (lf 31339370061861)) (node (lf 50033081294923) (lf 9150593972437638709312) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056427) (lf 1004411581171810364) (lf 2056427) (lf 2056427))) (node (node (lf 79724190736521) (lf 113262784528408) (lf 7231952432688632627242) (lf 79724190736521)) (node (lf 4362477585) (lf 12482723864) (lf 4362477585) (lf 4362477585)) (node (lf 120410953375891) (lf 74773166325768) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121131113) (lf 6789068426640514777096) (lf 8121131113) (lf 8121131113))) (node (node (lf 3959644179) (lf 1008906383028650038) (lf 882808888842813500) (lf 3959644179)) (node (lf 66524279136297) (lf 7084333443002902364200) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398278219) (lf 1004403881905946644) (lf 51133398278219) (lf 51133398278219)) (node (lf 3260675) (lf 828739301008506892) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627507527822) (lf 1008923975214694486) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 106115557187741) (lf 8265105211006091182126) (lf 106115557187741) (lf 106115557187741)) (node (lf 942183) (lf 1004413778718703654) (lf 942183) (lf 942183)) (node (lf 3522881) (lf 882786895388770324) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335431) (lf 3408207) (lf 909808493555744788) (lf 1335431)) (node (lf 319523) (lf 864770297587499024) (lf 319523) (lf 319523)) (node (lf 35737953509409) (lf 15033172020) (lf 35737953509409) (lf 35737953509409)) (node (lf 8929278100447367282850) (lf 93466273767466) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624369291) (lf 89619861536784) (lf 882806686598234148) (lf 13624369291)) (node (lf 3959808043) (lf 1116971880478769168) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140421) (lf 123159664394326) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040911023) (lf 122608700784708) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 927831143905607708) (lf 936849882931986480) (lf 14161191059)) (node (lf 33538661834773) (lf 1008919572671741976) (lf 33538661834773) (lf 33538661834773)) (node (lf 7852433429) (lf 860268902083624972) (lf 7852433429) (lf 7852433429)) (node (lf 16846315707) (lf 8560036922513145774088) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280076) (lf 954868685058244672) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1116998273120780456) (lf 113260972589096) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 51133398229021) (lf 105014500835364) (lf 51133398229021) (lf 51133398229021)) (node (lf 3391773) (lf 765688910251900940) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3211609) (lf 7748515297854340235284) (lf 2483200005)) (node (lf 30239724199943) (lf 8043483056850111528976) (lf 30239724199943) (lf 30239724199943)) (node (lf 1614019) (lf 123157516910646) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 122610311200816) (lf 6912794663) (lf 6912794663))) (node (node (lf 79174300680324) (lf 107212048007184) (lf 111058459639844) (lf 79174300680324)) (node (lf 4093992997) (lf 9298275985030361579536) (lf 4093992997) (lf 4093992997)) (node (lf 8781650092016033906830) (lf 1117010363385823308) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1126035163082014898) (lf 122609506091088) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 83418980840616371454885892) (lf 13087653934) (lf 936857579513495600) (lf 83418980840616371454885892)) (node (lf 1499191) (lf 8264925057125391384604) (lf 1499191) (lf 1499191)) (node (lf 5839151175) (lf 891817738975625228) (lf 5839151175) (lf 5839151175)) (node (lf 139104999932092) (lf 1044909887320358920) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 121506572181645) (lf 15033720928) (lf 121506572181645) (lf 121506572181645)) (node (lf 138001260109995) (lf 837765192095268910) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890928797) (lf 108858027065380) (lf 123709890928797) (lf 123709890928797)) (node (lf 3375405) (lf 7674674273965792755724) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 1044926379994693668) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 7600842263873569800208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687883271) (lf 116561118134336) (lf 56630687883271) (lf 56630687883271)) (node (lf 13282196222757368004648) (lf 97864320278578) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 11745222791) (lf 107214061027352) (lf 828755793683021866) (lf 11745222791)) (node (lf 855780147877691534) (lf 11677319192) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 50033618231379) (lf 9150566962934502342742) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130803) (lf 5460866824533992112136) (lf 16712130803) (lf 16712130803))) (node (node (lf 963870385950048390) (lf 117660831105076) (lf 846774594265645106) (lf 963870385950048390)) (node (lf 9076653869361651925142) (lf 117658213859356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272537) (lf 105013292859412) (lf 6510272537) (lf 6510272537)) (node (lf 1827007) (lf 666609713080860684) (lf 1827007) (lf 1827007))) (node (node (lf 1319055) (lf 138549404860492) (lf 1319055) (lf 1319055)) (node (lf 8389107771) (lf 11677564974) (lf 8389107771) (lf 8389107771)) (node (lf 1827031) (lf 7785406500) (lf 1827031) (lf 1827031)) (node (lf 3424567) (lf 7748542315054057996300) (lf 3424567) (lf 3424567)))) (node (node (node (lf 756683911430455428) (lf 3252619) (lf 111055640854564) (lf 756683911430455428)) (node (lf 57728185999397) (lf 8264979093723850162192) (lf 57728185999397) (lf 57728185999397)) (node (lf 50033081278475) (lf 14630469708) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943787) (lf 103361878417468) (lf 16040943787) (lf 16040943787))) (node (node (lf 114908697043081) (lf 119859854393368) (lf 7305757423382114566186) (lf 114908697043081)) (node (lf 63225878454323) (lf 1116998268757737496) (lf 63225878454323) (lf 63225878454323)) (node (lf 8929206032956583854226) (lf 860280996443275272) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775456441) (lf 765686706262540296) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537361547) (lf 12483584058) (lf 7748542345840383574084) (lf 10537361547)) (node (lf 66524816023605) (lf 819747494782468136) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825608357357895706) (lf 1004410478975811604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3350935) (lf 909804095509135372) (lf 3350935) (lf 3350935))) (node (node (lf 4362346525) (lf 1008926174237950042) (lf 4362346525) (lf 4362346525)) (node (lf 105565801365660) (lf 12214255668) (lf 105565801365660) (lf 105565801365660)) (node (lf 106994141370981130044981282) (lf 1044940128051331110) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227973) (lf 81371645378580) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597579) (lf 3211601) (lf 81371645476884) (lf 1597579)) (node (lf 1400995) (lf 954842291477086224) (lf 1400995) (lf 1400995)) (node (lf 96718788228421268019740704) (lf 117653516156980) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7047258149) (lf 105015708942384) (lf 7047258149) (lf 7047258149))) (node (node (lf 1946263563) (lf 756694357259911184) (lf 882808885621522468) (lf 1946263563)) (node (lf 32438747488267) (lf 8265069165716397735952) (lf 32438747488267) (lf 32438747488267)) (node (lf 12249052440094493458444) (lf 136354072559706) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1908945) (lf 1044943978019749958) (lf 1908945) (lf 1908945))) (node (node (lf 14161240211) (lf 1008913529384468508) (lf 891816085010481200) (lf 14161240211)) (node (lf 64324987412501) (lf 1117010363385823256) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 76972189581324) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298289549712696230074) (lf 6936741458422261956616) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914386186389) (lf 1116998271643877440) (lf 103914386186389) (lf 103914386186389)) (node (lf 32439015923739) (lf 123156577386536) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057741) (lf 12818186276) (lf 68725987057741) (lf 68725987057741)) (node (lf 3359007) (lf 882782497342357516) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3440987) (lf 7748542319452104507412) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 6420223621556246741008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 105565599039546) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 860290894866645042) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 954870333050617872) (lf 127551134302244) (lf 1171471)) (node (lf 3288637453) (lf 981870486713761816) (lf 3288637453) (lf 3288637453)) (node (lf 53331750412305) (lf 1135026961187029068) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867061) (lf 1044957723190165586) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 954848892909928580) (lf 981891932828155950) (lf 1044946171204288560) (lf 954848892909928580)) (node (lf 93696104730989123407757334) (lf 85767007666204) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211661586583) (lf 1004413776973873164) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007727) (lf 8560117987306438590472) (lf 1007727) (lf 1007727))) (node (node (lf 8117288054694580748428) (lf 16912769148) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9224227824150620029082) (lf 1008901980485484590) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008927827197329564) (lf 122609103093796) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3359023) (lf 7305757406889440149516) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3342691) (lf 846770192460890148) (lf 13355901063)) (node (lf 22542605918217) (lf 819734300642934800) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736550504384708614) (lf 136352327729216) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257833) (lf 945860937456959544) (lf 15638257833) (lf 15638257833))) (node (node (lf 1187857) (lf 102265520603160) (lf 909820588183650346) (lf 1187857)) (node (lf 3288719401) (lf 5100699672) (lf 3288719401) (lf 3288719401)) (node (lf 102158438002440724053245970) (lf 12818571300) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 6789032397843495747592) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677893641) (lf 138549404860468) (lf 936846586813218866) (lf 1677893641)) (node (lf 35737953558581) (lf 138548935098396) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120868889) (lf 1004393986301149204) (lf 8120868889) (lf 8120868889)) (node (lf 8658067521) (lf 6789068428839538032652) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269903) (lf 1008919579315667022) (lf 1269903) (lf 1269903)) (node (lf 68723839311925) (lf 119858445107246) (lf 68723839311925) (lf 68723839311925)) (node (lf 106390194929471084095471648) (lf 860285396503117862) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3391803) (lf 990868891620835340) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92368641532038) (lf 3375485) (lf 7785021476) (lf 92368641532038)) (node (lf 57727649128457) (lf 8265006115321614434320) (lf 57727649128457) (lf 57727649128457)) (node (lf 129207314800843) (lf 116562057658446) (lf 129207314800843) (lf 129207314800843)) (node (lf 2072811) (lf 1004413780731969604) (lf 2072811) (lf 2072811))) (node (node (lf 936828446616682632) (lf 136352529055768) (lf 846770196219133994) (lf 936828446616682632)) (node (lf 102816619585683) (lf 14362001432) (lf 102816619585683) (lf 102816619585683)) (node (lf 5704933445) (lf 1004400582565707784) (lf 5704933445) (lf 5704933445)) (node (lf 136905708339384) (lf 846751500763168776) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14698111123) (lf 954865386523361338) (lf 990906275016179792) (lf 14698111123)) (node (lf 35737953443865) (lf 1008898681950601256) (lf 35737953443865) (lf 35737953443865)) (node (lf 121510733373595) (lf 1004413777510744084) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293449) (lf 76973598867468) (lf 3293449) (lf 3293449))) (node (node (lf 6509830169) (lf 1135026965952036954) (lf 6509830169) (lf 6509830169)) (node (lf 138551150198940) (lf 954865381221548084) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876163) (lf 105014769352746) (lf 1876163) (lf 1876163)) (node (lf 3162439) (lf 765693303735009300) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p31216 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc2e110830a855f087c157446b887211aa233c43908cd118e21c846288cb10e4232448588761212243c43b090d13de21e84f68a8b175c2a245478bae151a212c40b0849108e20584228bcb174c2f245898baa16222c2c5d50b09160e2ea85828b0f17542c35195887646522f1c5d30bc5179e2e985e6a4c710e493f524b887a498a5c2c21f2495185630a8b84a45b082491651d38bae474a8fcc22123f1476e20791daa36b01148da51c5843a471294cc68f0d414a5e081805904a54a567f3815f1df11e863d081d0a52700e42235291a472111a947c04702791f5e43c87d6a51b1b24945c4470ff621ca944c10915d94a1e1048428a50b1e4443952838c8e18fc37d52818cfe1a0430b42d58eb20b540f7527f80c21924235527d81ae034c0124447885e111a93dc5b50bc949e680d912703123e9a93ac5010a2e144c81b525ba4ea496c56583691705496e1bf925aa4ef1c442d98736a4eb2bcc617836d171513d621e84f4a4e7104406791c8a4e3189c333517983f221540ca879d8fe21e725c0c71307792b9e31f86669593157c2ad855116392b1e34586890c2d0dbe1b78ae715920dac5634ae787060dc45c0436f870a0dbc1c08ae69887015401f8076969f40ec281917895db10bc01c81352472111a27ac6b509e92b465768ad0968f310c5a783c9168d452e89a901f0a16452a27ac12109e949be5d0926d960a01945474c33887619f430b4b858c0e006412a43bf881a0efa3dac7e50f692bb6576837f06d22e12576cb9306da30ca568caed15a20d9c57b526b822e13da934c011003201da933d26124cb015412a52638baa175c27852618c8e190c3ac42fb84360bea621c3d507c2310a92fc713077d497621e84f4a4b72ba41b38af2a4b318bc02692578cae01b492ac8670eff211c3bf5253a27245042529148a4a3087431f8250a49f030416743c1881a0f02926c40d0e260f02925c67d01320ab2393c75b0d7e1c9a16ec41105b9492620582090845491e30e8656a48b0b6434bc6970d26185a2b4c5370ad1490e541924181462d4a91fd23f248231d40538a88a48315645ae80ab18f548fe57c80a7143148f62ac855719453d7e0b2815f1ebd400e30e84469813302479580e31f35302607280e71dbd2fee807815f1e552b9678e815f20052b661af8ad915ca2fd41c18bfa95cb0da41b88c0895b30d7c5728ad906d62b6a91dc7450dfd1fee42387fa8f23211c3c852398ffa1e4e3f28792a46f180c302871ea46b17ec2fe871ea34b19248d252338c4e18fc3874427881608442135231842210a2917c0cf020148b61fa8428883b1d74201820507c61072915c75f083548a61068428a44f1c3c3ac5225887217642eb846aa427083c90947cb8dee1d62082c87b0f9503fe08281d701fd17a62e982110bd1488e09084f8867b101c19e477b8ef61fd2584c54f0aae2c22910c02f0889487e0488482a43b175c0a8802502ea07ba90dc7e70f7f22343df52198b96177c0c9921790961e5e44187968e1f1c3c3868616a42b0834909c0cf020502f683c90cf04be3cca05cc0b9001602f2129c21d04a548460488484a34b08748d2442b88160e24215520f881610aa906c16d0aed12ce2ec80db0965482e0488486a4131c542748584883f172c102841f0bbe481e3f6885190a6214220fc205083d481602181130049480e385817307494806206871b0d121d628ffc5d30b6e17928fec5d5081a1c743ac444f808e113a8fdc211085547e635a81210611071e067820d01f907160e281d3038d47de18f851f021204da8fac61f045147ce31b804f08bd47c603591ef8f521dee43e877aa3db010c09e51eb822a010c8f4c1b50279479e26a8528a3cb1c4c3ac51e381be02da8f0c5ff0bf2119a8efc1af23bb03d405951db8dce05541ab480b901621ec3f951d98026002c03c51d78d361d628eac50d021604da8e9c6e702aa15228e8c137239f1eac3c7c86b0f1d4736022844ea397075c0ea82dd0e9a0d628e4c68f05b9051e38885848283051c00681408103023c059407f8102002403f51c78ba617a28dcc43b2371471631f8285068e017412a51c3822604f28dcc67d01321212089c113022207ba3d8d1b90f61470621b862b089d12ce34c84b285b7104416d51bf8bb21a6425b47b38bb212ca3bbc7770f65201e42388068fff21ec40547698ed21ffa8dec6ef0cad46ee3ff91b990f62182417c80110191dc63b8882e90c718bc22e476b8ed6218a400c76b100146de3778faaa36b10dc314844e85af104416b51b3886e113a8d8c7bd10da1e628d7c87b0f6146b6318865681db03b4427878990da1e220a8c14f02a600920a6c151029a0092214c40b085146ae388817b0b0946a606082e901d5469e31386a0a34b018412a51a387de082421451a1880610728cfc11506110d8e039807500490d7e1af836306fa0d94573436386be30cc1b18af686bf0ddc1af837515d9467610e82d1054d466e2ae855b0a9e2c7a620c3cf188146660ea81dd0385465e5888cc10aae32da8cac17702f6121a8c9c1d703be070a8c8c3410725463e10e86050602095a8c6cfad1ee20c747e5518ba0e20c74882518980b201740f7518780860512822c4ff0a1e4112221c42f0a2a110a8c2d185230e00a40168f56a30f461477380331dad46160158031006e3b628c1c2050835) (ReplayFast.packedGroup 6 0x5e492f47e382d61c2c2c883a70fc6065a9a9c4e30a914d269a4817f06094cee34c933aa69347e49a48306a6a319ec156534f825607cc0ca534d8e0e1ca29a5c31d1e714d263598584a68f00fc03c53459032213a901c2f524054d0e08a8304a68305542a5533f89f214c2919c75d24654cf621e843b0b054cee06d82dca67312cc5c28168a66f21242ef5335802a04f240ec79f10394cce1c3920ea5374b340cb47e38f361f8a0b4c0db253504a60948168a6631dac3fa532f8416179a983c40d260d4cb601f91f500494a7e01f929ea657077c081532987c24c82993c64508d14aa610292a8a64b20f442553238fca15da990d1a1032e4c7e3cd87eca63b030c074531ba5c6111a98cc68d0d4109360eb842882ef093417f802482eb05d40bb8362a62f02c490e531582ea05dc012531382fa07ba40bc83d102d49360bc924ca6231d7c1f192f09f4f3e9c7cf84911f454c3e40a84a6a61b1b7c3ac530b88de4c2634384a6a60f1c5c1df86af8d5e1d62982c68705994c0e3b587a8a603052c19f52ffa5fe127424a912ca5ff44c4249913ca5fb02e47ce52fb8b461d742ef52f98e8e0f0297bc67305514bbe34780cf0d424bbc08152f5857e3e4a979d1a10e5221c43f452f184020bbc05392b2a5df0a1c8e452ed852e0e9a975c04508994ba6115828e8d270b5c16e869305594b9e10885e4a5cb08a4971c7af0ff94b863df8784a5bf1c2c23785768953032425452dd82da1e8296dc71d0b1105a60b48194a5b316242c384e30b8d4b5e7bc8f9305623e9296ac2e901824aca969c04301694ace8d092b301d10c0e38b817d06060f0a968c83b0f291e863cb87a0a59f1ca4966c79d11114b2e0b9870b074d4b2624d82c4a58f015412952c58eba167c919d2330bbd4b0e394888710fe21443ee85df03920e9a960c63f04a54afe315844aa57b082c2dc85e6a577082c8e352b982f6161a95bc64908d14ad63838576a5671e2c3f652b1819e0b6a957c5b925414ab63b291a0a557033c94e52a98eca4684903d2070bbd4a9e89884991f4d4a9604880baa547083c8e352a18416179294fd1f500f54a7634782daa5371a6416d527b8d0e0b3a8a5d2752295499e314844a8f331e243cc524f8ee21fe2922c87110bd48ce394922b90e2212a910c26d20f9486620591faa41b1fec3d151f78412483a076c2030982029c07685dea3eb014402981eea3bf1dcc3d151cb8d1a12d28d4c6212519460e383887881d7030c0755003a0e6188483f4b4f8d1e0b62568c1210d6a0c2a16ac41105a92256208924491270874933489183f2486220fd275169d100e201841e911f174c93d488d805e400a441c409249d0dbe1b78ad091030874919487d880648aa43dc42f244121e62e6920c90ef07648e548638862218a436c21523e9214e01e91de908f00e48fb42cd88120b32150c219054111f6219847c908708048d445df8b96177a22cc43108b1117e218845e867f101c19f4241842e090211fc217047d08f610b823c859f10241674479886611e21d1c405074508a610a822885fb086c17e47f18806460a20dc403083510662018418888b10bc22244438072110a220c42f08811126217844889bf10d426f445b8862116a22ec43108b9136e21a84da89bb10d426e45758b9a15d22bbc5cd0aed129e2e884a68f3f1fc43cf47ef8fe21fba3edc7f10fb51f1e3f887c683a3214c0e8479b90a61e6a40dc85310351f9642988428f17214c3c540078fca001a3e4c7e50f911ebe3f287ae8f071f943c147818fca1e023b9c8470ee5209642388249063211c418481990da20623e1c86d0f851ef643687bc8fa321e43e848719106220241ec8831079204e44188128fbf220c3ef47cf91061f3a3dcc8830f71216e446885a8eeb22343ba483b911a20ea40ac88d10291f7644687dc8fa722343e9486b90d621c241cc86b1071208643b8820901f21dc407483790fa20da40fc87d103d215e43d88568ecf21ec3b3482990f620a23a1c8910e85222e44a874290bf223c3a1485d91261d0a42dc88b0e8517de42d85f690b321642fb485790ae17da3d2c85f0bed1e8e42e85f683a31e8c0e8479f8f4a07423bac79f03a1001e3ba80068ee71dcc003476f8ede001a3b6c76d000d1d9e3b38006a4ff011c2938450874310141d043a5880a0e921d3c405074d12a62e884a888f710cc23d44e1886a1382822c51520892e062068b80828f17540a35265843a4992619c21f1865497e206925ea4d710f4935522f841a48ba90fc43b243d488e35a9222a41710ec90551ff841647fa8f0c05723c1480e2029202a42310ec90851f3886247ca227c437089d473621b91cca413175490451c9882247228d5c5b323550b6620882d8896f176425b42a7843e0a9a155c21f05550aa610f82a88b0317542c0444d886e1132228c43708a1112e21b844a891310ec24444838876120a240c43b0901467e110919e8963176425844b58bb212d21aac40f06a90d66207835886b7103c1ad44f1887a13c21e1c40d07850ef620683bc877710341dd4255843a0952128c21d04a1095e10e8256855b087c156519d81264672182c22106090c26110830889f310f427c44f3887a13ca127c21d049d11a621c84688a9b175c2a6454b8bae152a2a4c5d70a910d5e2078356a34710348d1430d84420c32183c221060d)) (q (ReplayFast.packedGroup 6 0x391c0af88629973076429b8af90aae057c63c8d830a421792631c7670f4e08a2587c535232e15542ac8b0e989f0da41b88c64987712945494b6185ca103c2088b610c7e095c60fc00923652d863b9875105ca4fa40f3854b161610342078411183e058c0b28b6108a2002400682570c0a0c3260fc40f0ee61d4417293e903ce152c61d840d189e2c2c0b1815f02ca2d842288047183d2d863a882e527d2079c2a58b0b16c21be465b4c1f983e0bd46b44b61881e1d4417293e903ce152c61d840b18c607643b193850ac21f4c65a87e7111e47fc20d8cb907ca2d823b9c2e508961dcc8d953f18ac2335269dc61b063e34ea9f7c45f09be1dc44024cdd8c36195c432886b0d8e167c2ca8cdca7db2c8c9f5c55719b947be311831d04512ace8f7806c954f15642b08aa695532aa451385571565473e67682bf19f1398629b8b1e9ca3174406481d09c17284c1b58a169a970e3c7304cf782be01b2431c1090636473a3b9d3e9081a103c208800900160034013804700820114127825704b2180c302863f055e0c343b988631c160ae46da4863881a104415788631aae0ae46b04863881a1044157886319da0ae467b4d3b8d4e4f3a431c431081a103c186804d09f61d4437c8d4b10c6373c69d8dd49a971d4437c8e511caa34ee0af8d378dde2c12431c21506360424050886d0452188c76840a18f4e1eb43b38791014204da3b9c40d08220abc6a58d171a6e34ac6738d1d0ee60c6c026848510da128c3d3876910c51dce6a58d171a6e34ac69d8ce71a3a3494218821b06360424026808910da1dcc3d65357a6ae321425e8a8ca7d3103c20893e78c92018412b53e5a7ca1bd43798ed0a7cb39843778e62a7c7180c0098256a7c319c490553df8c52113a9eec62924fd4f6e25591b888b318bc22c53d98af2482a9ebc05708d14f56044866b08f54f4639a81bb07f94f3e37785170d91499e206840f02421ad41864df98c524f026fbc7c71115378e26781029bbf2a041718bd49bbb103420893ce9b2f103420892f699e706d41fb4c01881a102c1fc42e585ca365a5a0c3cb18012cee0db814086cf006c0a142e586ce377c172831d1bf10b966f182e516820a24679802d06ce377c12c8b3b1bee1bac6fc86230d4e37741144df79bc637a6207840b07252cee59d8de9168213ec9334b3b9bc60b945a0828919e600b412c8625167608a25a0c2e504b237dc30f93d11bd200ec4368b3b8f5a1fec22385131bf12ce659d8b39079a2d029e9c6f90dde30629e8c2e5279a0a3a9e7c08f054d4f3602091c0a39f04d48e7886ca7971bac1c953c98c5e013422f53c7806e04d48e78228a78b18bc9234df18d56043c26f4de39be2378a9dcc11702854ede28a81349be3103c2058d5d97ee2b741b48c0286cf0b9412c840d081e102c8fc93431be235746fc850d066200dc31182290f5621ac9dc86eb07262b646f142e586ce377c9db82e49bbb1b245fac86b0f550d9e6cb840f08163774172c40f06ce102c5fa8b7708220b929e1c721030e0fea5dad3bb07210b961728bb4a78301048d94367881e102c1c78366a77f1a9c36453b9881a103c18386a30d9237e21b3d3b90816378c9df836706da2b6a9dfcac506d22de29dec40f08160e3a9ddc7510df14ee66cb93b71bbe103c2058ddd861e0e3c6f142e585ca37729dbc40d081e4d0c6ae8df90662365a9dac40f0822015412753b3899a471a8e5c4cf23954ec61ef887c880b1014384885aa75f1f4c3f353ad843e087416c46af8d661aba9d5c7090e5140be8179167066242629d4c0a503ea065a9d3c20f09a2179a9d2c20f09a2471a9d1d1c703ae1eca9d0c1dd0b114c260649308a73f21443f285df039215da9cec06d23de08a29cdc1830e3a16129ccc0cb019a00929cbc2110bcd4e56372835aa7271d742c785dea2fb163423784bb22f94c7610184bf26394e46106938f871a483a9c6c7df10bd4e2e13a907ca7131894223522ba4561cb279fcf3f2712426c1389118a71309fc13c906e9e7f3cac79f82731df94e1e0a8854aa40b023c10f92048fc707e43f1538586e24e0e0a586d3067d4e06581923da47a325a9b8d37116094dfe0aa854c9587163c561537d8e0e48ca9bdd3791932158457f53798aaa155c58253778ac2465a08dc11f023607ba5b6c59f0b4216345b6537589c615129b9c55d19214dc62ad8afca6df002400980baa6d707f49b5536d841616dc2f3536b87be1d7c1ba841aa3f7103c1c391faa6d34da455984bb15414da626084bd19954d9e3af87070b2a4bca9b2c40d02f207ba9b1c17907814d8638b871b234e185a9afc69901b612d29aec2b91b3d4d668388f9d05724362977c3c925970a5c96552c98356044a956c29707921c2c0b992ad074e1f7c3f450e3811e312e33982aa97d312e49ac820717d2176434680d10d42040408184b50f6619fc32f80af00e610e4234920b235613bc4dd836297d34d64916820709724bbc95e867f26ba49346258be9195a31bc5f88ccb07920b8414b80c921b24c1439a87c121c61ee49644cad8976321a5f4ccc1195a2fa463282050d0e032414b83c905c24ab4166d21b05994d761558093011e0402926c3f324994d6e10292aca6b312e495e93588f6f0a5c1e482c50f6e1ef43df87eb059a1cec8d05359994631ec2608a8ea6af12ec2608a84a6ab) (ReplayFast.packedGroup 6 0x4a4409b4757881a102c28793d11b910f2e3b98d1d24ce1034207841108160c149a183070036182c1578d9b07960fe46e18daf1aae142c20687570822102c1fb81bb2356372429893e11b7615bc628829717d90f2e206860b08220abc6cd8dd51b8636bc6ab850b00ce36ac19783cb16630b2c6cf43cb881a10442058bbd176e2ee429883cd07962f042dd8b308ee71dcc31286231d251dce3b98ce91aa23a0c707877319d2345c9338d4300762eac0338d8384b6349a6b6c013016d344600d80b49a07111c92784de99d310342078305159f003400d80b68ee73a0c01d8e0f24ce019c567835d04ba340c6c18d910ee6142435282290f5621ac6744d03959e3a0c28a80670076097419293fa99d31b243759288975b1cd43414acf9d0600ec7078d0324ce3abc5678d431a2e2eac6a84acf807633a45678bad0a3e0cc49fd4bad81be499c0338ec11a22142c9f94acf99d200ec93380f7159e397c5d58e62959f00ec9338acf1d762eac7684acf83ce07643a882890a9214bc8e38ace97570cc49f28228959f14545d58bad0aae2b3a674d2671b1a360c6b68d910a124fe467482890a5e2e629fcd2671b06364428480df00ce4fce02594009d5f019c12d8259081e102c1c78e1e9d07383c93380671d0635d401b8eaf1d264f9411493e984b638929f2c6a50a1a042c3d387ad0f5620a43c8886b09be04d42ac86c89d5f0cc47494e7d8d9238562ac84de9c1f103420793429a07103420793431a0610342078411060a0c1c00d860b055e35846b2c2b11ac9340e73e803b00ce098470a886d0f5a1fec6818d510076019c130886d0f5a1fec7578e0f081a103c208808f055e182c1834e0fa4ce383c28584469d5f00ec033826110da499c76080670c621034207810b0a160c1c3518eae9c2b1034207841106620c14183801b0c160abc70a4eaf885e019c10b87a71052215c270866b0ada4f847574e7d881a103c73e93431d260cc46ba4e7da4ce3a0c21a8d3100ce18c41308217081a103c208830526860c1c7498107003635d4351860b006e1434157886d1c0e1e9c414885709c219ac2b693e11cf94ede1658e24a55b15bc23d4d79809a35e26d3c06b24aa19526bcc4a508b92ed60b08134905f0b84956478f8c5e19523bec82f08f11dce19383311ad90b969f9822880cf0b9420784110ee62ed492882871b4e019c3be878f1af200ec0178cec9af3375420784110c7e095c00a80091af20c8418793f91c7e386c09e81b5057e34aa6bcc625081e104492882591af208a2701c1b5017535e63d687fb081e104431f8257002a0024750814299fb30bc1b88c5e8efb019c6d3877d0f1f36bc71282b11b9e381a3bec40f08224944143863f04ae012412c93e90efa189401d878f19d235e467e82290f5a1dfc6dac16526ed33f618793f91ad11e3e01d8625064a08a43d687910efe14540b081350212042c3c7806d19f91e3e9338ec08efb103c2089251050e09649f48db519da355c017815d26ee1df43c78e03276e0c449fc8da29c0704240858da324ce370a033cda7081e104431f825700260124004925104b20a1c9f48e0300ce18849f28db519da355c017815d0a3e4ddc3bd8446a7cb4f940b2816119d14f96310803b064e08a43d687fb0efe01b46748d038a3e111a033cdaf1a0638946ba8623064e00b40ae82290f5a1dfc03380df01c202dc6984e039b4e103c208863f04ae494412c82871c064f946d75403836e02d29f2c6231a0600b419382290f5a1dfc009804900124f940b291e300cd4f963118d03005a0c9c11487ad0efe38940248d3101c205940334e03881e104431f8257002a004c024800924a209641438e030c424f94017844728021ff406f87af016e500ca02c3270451500e6cf80e11a394f9631093e519d9500601784470ef601aa9ffc62127cb0c9c9f1c03b27f5380e27d81429b4f103c2089251050a369c70f82b11b9e380a944c40f08162b62746c6030d05373e206840f08220aa49f182a6976b1dcc5da8dcf0c3e18746d74dcf9d1a18946e74bb58ee62ed41724de98ce248425dacbb51bd13b2e28f92889bd31d4476586f91bd14f2e01d93ff04514dde026806c9d971d4437d93e51831352e37d86f118312ed69fc8bb528023a4a5dad3f9081e102c5da8da31d96369c6a58ced005e375435383191b56300439087351b92146422387f910d64f2c3634ecb862637525dad403280a0c5418d830f17693a8627d84469ceb002400a81429a970a0c9da4bb59a9600ec9f4840d08163a847688e751b22398c3178bb5050634440269377088e1114a0383fb0e6a143c7655407837206d4765849d1aa1352e12c93b504b2103c2058d4b04e609e467c5405a7f23952a01d3f9063a386c1588d971c012ed6207840b176950066d7831d1c854ffe3d4876b27894ff63fd8446a7f74c6c11453f9881a103c20893f7860e0c14302801504ad4fd600480b6a7e71eb43fd8444a6ef103c20587fd0fea1e043d7876b00da21b432b837d0dd60e4c73151cf805a0c7443647738c561dca70ace1519cf0ac471c47738ee647348d98041239e339a74fcb0f196a4ddc5854cb98ac232d25b0c66b08f11dce3b982e519722d82723cb11189f313c61e4cb9a7d210342078411089e46cc2258009001a009c27d824f04ae0964302863f061a32e474f8d791b6a))) (q (q (ReplayFast.packedGroup 6 0x488a43acd2104e634a22e0c73503721702439c331045120c669c92631a4520b601d8d208f6b17542ec87a58ce212023c8c5d30baa1cd42de478d80ae11922fbc61d0bae17649e28d3924c646b4691457d8eba1cb22b6c71d03060f022b3c75f0e0e4bca270d2ff1f4d0a867ad90170926404a11ac21d0519062603092b6826f2afc5618ac0826b4cc432a40a1846a011c09b92bf014213542968041008e3b9c09a832f0ace3bfa09ac041008e3b9c0858ced19e21a9427d862b008a009c007800b086e0a8443981891e0a1214243856d09c220cc3c991d5026a062c78485a90afa05843468efd1df217dc785869f23ae1f2c31d8f0701fe185c07286df08f72a9c5544189854221cc02080471dce042c35284fb004e11ec78485671dfe06243c6882909be350c29b8f030c7a3c2c2fbc61b279d159e3158bac854301040238ee702161a9427d802700121e44418818923aa138426f8eff030e062c2b685351e121cd42e18d430a6e1a2c78184650c7a13343504235804e08d409b92bf09f60a8419880a10d4a18ac023856709aa17dc29645678c46159a2fbc6a509f61e4441891d5026a137c055855718f216d4341456790e61b2c390868288fb0e6c15644578f2220c470a813488a7013c11f42a18082011c15f8eea846b028402080470016043c08582351dd908ee31f82f8846b0b0c15c8ef118c63ba2050c041008e028408582348143010402380a1046b3b9c15c86731dd1028695f81370ce2180c33486a50082002405082351e0a021c6a1882d1052203c4378d3b1e161a7c783848f19ce11e211ac2b9057e01043398f188143010411d82c3014208d415c86731e3d028611d86230662010469586710c0619a435284fb0c56009c0048435106621d43d284df0d9214d43758469054218bc22b8453014208a415c82590cce19cc79240a18f4e02843b38c71010e1a44258869f1e950a8600486030a6a11a4020867305723c8a11ac0270476188c27d8331008234ac33486a5086a1e4c3d791d5026a08a40c582b9013e001c11a85f710d61dc473e423584b2180c3158041001208d40b082a10ce63c6c17c8f0e85433cf46288f1c8477010469586710c0619a435284fb004e003400484351e0a3bec33980871dee350c419882b105a20c43c987b5000e20dc40781891dfe35447848bc508fa1e8c11d8efd06522ed211dc60b0cd20c2c184839b06820a8411d8ef488fb1cd43378ced19e2182c27d861b1e1611f42b6856702c23bf4184834523ad159e09a81330d82061c2b385db0b8511f6301866908fa339c34f8f069aa3021c24a92ac9a8713ec0208009178a137a695c215043219cc77b4bc58a6a14dc5e24d1d9a3a0c7418f8ee69a3b3bb41988efa978b11a478142af8aae305a09bc0411a863d3478692bf09f6002c33884870ada04dc41482af1e760b0c68e4137a57e002c0208f0d008e3bcc085862b004e34ac3c684fb026e062c5e24d438082011c7798f0d257e13ec31580271a8611ec5e2cbc51ea511ee043810b031612542b781370f1a1ffc414847b0bea13826a1c0411e1a011c779800b1a570c6c1958f3b1a3b3d2415c8f271a2f19cc6314ce98c7a119a673c4a3094a119c7814c6387520ab2628c73517d90626197818923a930b6388858097f315bc6584bed8ce61a0a5e2c2b9178a19cc7934bcb8ce212125e2c2c30d061cd47a44bc18cfa121a5dec27f20fd2ee62de85c7176f05ec2c44bab8f5621ac9e74b318c5e013422e47578c5e35e217cc34104a90a7e1a0830885371b9c9bf4239806600b47714237803602ea119c03b2711020e1ce83cb010608cc11b829b05f208e418a831b1ae108e6312803b09f60a7c98d8238853f189401d84fb053d0be6312803b09f635a471f832b053f4c6c3ab429b975634b211bc39d010613ec1e5829b1a56345c6a886a7063604240338d83046d0a6e0418533081a102c9e84233810613ec1ce83cb1c8634c46ba823302120c6c0338e930d4e4fa411b4233966239a2041c39d010634c41e58e431aea0c6c2088233177a377470393b700cd08de01b8623053e08a2119cd750a2e3a4a041c39d07960a6c68b8515079634ac11b8d2502120c6c312803b085e019c206840f08222fe45ff8bbd05f208b411487a70f5e020a118c217046208cc8ef423782120c6c28a8067081a103c2088bf917fe08dc5de429b853614542898d90853b07dc990429b9bba0a6c6b08ddd1c020c6c14e429f881a102c3d687ab0f2221ac09b93c30d950a76208840b180e2ef41708dfe85370a6c6b48e550662386c033841105962ef214dcd651772339c0848625007610bc0338217081a1044353931b04522edc1188233045a2f2c14d829d23bd08de14f823697730c7418d8d90846f189401d842f042e08b411b8c62976f10342078411185a0a5c5e242af821e1aac270423980ce08a412d8e208107019c10b840d082208e411b87a50ece19a404182ae97570adc6cb8d2496630adc6ee8e068ee719c4341475780ce08a412d82b71bba37fa1cec3cb0eae368c1ce8dab063237521cec40d0eae36ac1e58da31a3a37746cd839d00ce10445988bb68eaf0f2c6d18daf1a3a1034205875719e6355a3abcd1d0eae04245d588731baa1a9c18f877297571e446ea840d0816211c0c383f68ee7188401c840d08161b2c39083fd030e) (ReplayFast.packedGroup 6 0x17069989246842f070c09e40038f6a000c10b8cb7197a0afc2e082c31c4517062e985d50b8132f66ab84f309f60afc019861f1c5e38a471e8d43197a1bbc3fa8cfb0ed609e432d4cbd807e2c64719861f0dde1a94946832d063a388c70e81b91977045409e4cb78006085c2e985d51b420b046d681b919671cd42e14b0f894a2c3a658d331088d32a63778c1f99ce1fd25b3c631009609b411f4b298ce60ab258cc52315512b0e318862f10eb36649318db8903b124c2224217800635fc10b881d1aee13cc24988750dde365243acd77006a13cc30e84450fea1dac2b78650903b0274279874f1b2a34ac37c86ef0a4232a429b8d86842f35ec10b8d770c56175c2ec8c1f08c9085e0018d3b09e635ec6bf8493006a18742ec85d724c6357c2b784fb08921fd43b58217237a365210bc2611ab5000e04e81db03c6000c6c58d7f037e085a2b7c5d70bb218c43178d5f24c635ea10bc4951b2a13cc2e9874f0df21bbc2b78b670b223302001c003103a085c24a8d748adf175465e42178006085c40e84951a5213cc37785d30baa3b142b78cbb0bae17542aa8cb2903b13cc75988750dde207243ac74f0df120762e985d719464de464c44d98bae1764318862f1bde498c74c4475903a129a22ac5d70bb218c43178deb24c639ea10bc00309e61d3c37c84551cfe3a5c37784d91bd611d431882170dde186c219856f1d0e17d443a86a310b21dac32b82611b65136674b86ef0a22186c21985d70baa17649318e7b0c5e11d42b78e87087a488c2fa8e4510ea1a8c10d885710de1b2418e8db288eb174c2eb85d527da335a22ac74f0df2000c27984750dde00d430e850f16521fd43b58b1908a911d627984750c6218bc58b447589e600d430e850f16521fcc3ff8eb309b21fd43b587fd0f021da421785d70baa115437a8e67196217d43028cb7087a488c72c821b10ae11d46fe8dd9158632e468a827926ed32e601f82831643015403e44758ba617548f98b0f0aaa156423a8b20996f175c2ec84631d4932c62e985d70baa14a4762856f199e15546664b19806a18742e985d50bde18c43178b17196214642948b2919a2334c3fc858f163132c601a85d70baa176421e9223155213ec59487f910d61b2465892631c920c746dc4cb19bc20c746cc4b178bae17646fe92631d4921d62e985d70bb211d46658cc50aae2c5a2fac5d70baa21d226cc5d70baa17d43518d5110ea3b1222ac61d0ca1000e27985d70baa3aa476780870c36115427d800309b23a2c6588eb9087a488c72786a70dde4a3418e8dcc99633aa4043845509e63b3c00191e709b313cc767861b0e9e34a475c86f90dde32e421985d30bae17542ec8ca90a6e3a749318d651bea343410b804b04da195c43088670ece1dfc26c93eb00d932a62eb85d50bb2335c662846f196d000e27d8cb90002000c01a80291d1634346948d651d723a74352853727dd115622a80331b9911567678aa91d721a94279861b1d52021c6a7844d1d16142424985d70baa17646578cb11952112426c847508aa1fca226c0470899359e15f8e369a9f08546e64cb98bae1764318862f1bea498c74e44558ffe10cc23c876710ae012422a8cb89a1f09cc6b34ce78ed6194265cc62d244a3a725dac11506152c960ed8b1b88520e3a587c04f0c6e11722decc8b0aae323a279c5d30bae175476a8cb91ae23a443da86211d5a12442498ec91a9e2c3c58d85bf0b7a061c0db87211b1e00e46738b251d7e10f4911924b1ca61a8c2794b258d4a2c948ea4b0f961e360c6878d791ae23a446c18d0f005e13ec65c87b51d5a124c6a784911d923b543108b0f0ba6175429181b71d7e170c3528721088e1fe443586c70ab215845da4d839ae23a4465c87b51d5a122c75a85d90ba6124c6a780f709a535c62ec8cb90baa36346a7921f1d5a18ac97593c11a1e35c46c18ec89b1b2c3c3da8ead092a3b246ab862b1b1e4f040af8d0e8edf1dc43b74d71961e35c40af856f1b1e34a475f4d83961e149c6bcc15f1b1d32e66ba8b0f0ba6175c65c4d758ba6175c3a786f9232d32e62ac8cb89ae32c3c2e985d70e9e175437c8d7127d6335a6b8c5d30bae17542ac93f09ad3015c9124b1b8a3e142458d8d8e9acb175c2ec878c9ac317e474644f3863e174c2ea92eb09e616f42df8e910e42061c31086cb250a211a6abc62b24fd350e24984489a770274695c5d303b6078c2ea85bf0f2206f2279c5d70baa13ec28f850d1d223afc226800d09e534a62928aa8964717542ec80990cfa122258dcaa91d7d2c5e2e985d9162d2c6643586c6961f1ed47568b1b0ba61d3c2ec8b0f0df22c8c2378b17962e155458c4b238ba617545908b1b0e9e1be45914b0f9636174c3a786f9161d339e1988dd299ab175c2ea8aa6965312742244b238aaa2c8a592d2850d9504de09b8b291642168c5924b298b2216645944cc3a41e0d7a65ac0c926092ed62eb85d50ba633542ec8cc3196a487c5da4c63a47204ca41bc8370fe90b360648687059930ae0f681db0c564f048e680fc978b1c2c9c69202963717642eb8b130baa2c6c3da8b0b176b11bc7564ac38dd6174c2eb8561247917de6a78d550a261bbc2fb4ac18bae175435186a51a8e21d608b84f8905b21ac43245f78c3a21d42fb88670ff620b42234abf8ab230aa554c5d70baa045c2794aa7887a)) (q (ReplayFast.packedGroup 6 0x11126c1c2bd056243f26bcc1d303be04026bac2bd056243ea6b8c2e105be24aa6b4c2df113d35561fc8d518802353e0bc83c29a97187443d4d439e7e09bc13e8f0a9a7714542234d378c42111a695c579090d34a637393408c7318e431d87589a1b16c46864d238da60cf268dc5ad265d343e047808b05b53436271858582f61612681c74d0e8e1adc5634cfb80be119267cc64108cd339e3aa874d0bae054c2a58cdd80b607ba140c27b05024e2a66cc2e90832486c4414cd7840e03340f745078212141a668ccd106360cc48af4cd1a0860c748144ccf999e0c7418d903c999f409c198915a998b33148b183312055331618e831b20913306033825f04b633e20f1c1e303c232f6357830a97eb176406881ee91eb087421c86490e1d23ce47988f50c2d2eae3759380964f466c593919b0aa63362591c6a115c30a3c561c68b04ad1a46348861690eb07e43b2932888071d94201486f811e0ab242cc20f09a20402418c5950e0e4d349b3888703924c8a3a4c16d0c991b2610184bf272519360fc81968bef0cc418f8da48beb00ec68145f180aa01e2283c03723a208a226cc3a9054d11f664a846f18e910d61d482da842f085c17dc5d70bb221d210bcb1705f617cc016861f0c9a10d432784d906620c9c3a482170a0d10d658b82fb0be609e430f84550f521dac8de4391836a4b4a17dc2fb0c0e2c5c21a8d65072110d62eb85d50d4a1a9c2fb92230e910e466dc82151bda015458b861b05f6182430386050c06115432686c91062000c2398391007e17d42f88cc10bee3a6421a88570cd638340478025020e045423e8748906336e458b8331006e186c7158273175608a2364c61b10de1b2419893ce8d9321bc3d38ded0c360bec30285f90c9a11cc42c803f0be208a401d8e7b1972141c37886c909f611422f8c31d064e1d242838341233d0bee6b48db905f61d2441885070be20c9c58b45f185f61d2441885f08d57143436442fb9ad20bec2838db9061e17c62f88b1688fb2c8c74c8433011e041410d885705fa19a423e45f18a0e1d3c3268d4a85f735a46f68ac11b7217c46f6828300aa175c2ea861f063600dc715827304521e9c08282fb0d461aac2fb84f9001a01f242cc2731c5517c66f6864d197211ca22ac64d0c5a18c431784550be635a46f685f108e621643a48bf51972141a42cc62d0c6218bc22a85f31062141c5708b16906335a442c45f18c6218bc22a85f30be218b46f68ac306360c943a488310a0d2fe61e183f897eb17c41878ac288ab18bc318874f0c9a115428386ff02ca1bd458244558c5e18c43a7864d08aa057c58b86f91a6d115632684548e93175c2ec874895c317c41938ac28c9f09e411442fb866e0d04724810905f517be2f585ef251a111c32792e495532fd411448599bda20c6141805505f117c6318862f0be22c5a3a4ce4924c637822fbc5d70bb237cc9318e9a8be7175c2ec8d0724c633d22f8c74f0c9a4f4a283c5d70bb239749318de489b309e48e74455842e11cc00184f30baa18b42f985f10bd618c43178ac3162e0e449f084d90bee37b46f092250092004c02b850719ea00b48e787a70f5a1dfc3fd806b01be1d246ed80890ece043c6f98d2915523a8422a474980861d240f18673055a02040da83be8bef010c27987490bae078c2ec92630bee19cc04782ad1c060efa2fbc62f1c1a18bc1588e2a8723175c2ec8830842f000c27985d70bb2085c318862f106213cc10b863117f211cc08a8043072247a43a481e307824d0c1a08ddb056e379a1c8c04309e618c43178b170c5a187c3398391011e37b415692250752012402b8de70a0e33d4196802d04521eb43bf91e300d5085e5fc8473022a000c3a981ed042e355402185f7027a06d442c82dd21c5216673c82b71c3117de02181150e92078c1a0839110b24d0a10bc74f042e1be42fb4ac1850649922fbc4730682467c2fe9343022a33543a485d303c6175456083c10bee06d48c3844f196614a22fbc473000617dc69a8047268604541c991a302792b0623983412686045400181db03c60ea41c88cbd0bee34d40e1928e87230d048cf860b0722438a55fd1af0ef1141e130827919e9085e5fc8ae119aa11cc28382171989141e239800309e6174c2eb874f0baa351c55f8ac11a46141c13086f90dde33748cb4cc5822a1d240f18043027a06dc0da83c10e6e0c2c612c60b0bfa1a0a10bc473022a000c0ed81e30ce6438c15482ab197a0ea4005821697f311cc00184f30ea607b46908dd915862fe433990e305ba0e4604782ad0752010c08a822103b61d3c1a0919f0852184401282450df20e42561c5d70bb22b0a5fcc5d527c236fc6ce866b0432186c66a8dc70d4a10d442b88610dde1942571c08f05552b863a981ed05b92afe2398003197a352242cd1e907811416282849117f120b6025939c8f231e4455f8ae28f2315542b08ae08adf0d0418344738006346c2798ccf1aee356c01d8d95105a17549f08d7f0866187c10a856f19a21114223849109f6362c3c88d73065a11cc662885888e717542ec847308e23092668c7f5198b1dac6624ccf8006346c666c62b2399332e30f82730ca9331630f856f1a1e1952660c5d50bb20244244482d8bae175435286a71b0e2a9c6b546538d9220b43294cbd8bee355c69a4cb786120f0a3dac513088d) (ReplayFast.packedGroup 6 0x4a5a50fc27f04ca09c482b48898d1e287c4448a2d85c2294a444c88914f2287e44482ef05c61a3c5e74a1d94fe285e1708a58941f283c1708a16942716cc95c4889a42e17f42fd8889142612e43408a430bd21a3450f8a1d14c6299425d8a68943f4da454b4a1d8d1a1a3c50f9287234608241e282a9241e0e1c1838a33145a1d6c5258a9f0ac22872525c5d1097629c43698a769467295454c8a7523c629ba511c29705ea43aa50fca1f14460f9c516875b0d7e285450e84bb144928b655184bb1569288e51c84bb1465287e54a85611435284e4448a61242e290c4448a13151d0e9e39c83a69427222450c9217142647ec2fe8a511112284c3408a9124620f143ad86bf150628c450ac0ab025640f2509ca2d0812222490b868d0e8e1a145258a1d143628942e88761143e282c8d1922d04122854514920f19a21c241c3887f1426216a50fc76103f202ac1f385a10bbe212442588150f2e21c49848da103321934668846d144604c40b38a290b0e16bc50f4a4b9112485c3468a4b250e48b410483c5241e0e1c2b08a9f14e22ad42e886d30eb629da525c889149529361d482a89497158454a8a39015604ac91e86811569284e3698a12945b2224347868d14ae174450792170d0a292c5e291fb243248c4526838d078a101c52d86d3145a468c9168a4f166a2972516d21711121a3c52a8a0f178a47ec5169219071a296c9228a4a945b1a3c52585fd015628b4528d1a3060e1a745284bc58d1e29642b08a4314b52f0e3698bc491130b8c347888915ad2cd6384875b0d7e4752444c2e3242e48ac444868f166a48641c68be2966b1a3c5218bf091130b8c3478bbb05c6485c346868f0d0a2cd494391a3245a08241e2920f070e2f645f28bc3179217443ad86bf20d51f6e1be8bc7179a491c0a58d230fb62fcc38488890eb6472a59ac2e30d1e491405380a31669491634786812489491e5e382f517994916599812b17ae2f9491ec3e70eb61afc81ec5a7207a0662915d2170ac20b8c331868f23a22f8a912c12b240533463b083e90d7e167c3964b6f8036005406e4a51a50e4e5c0dc8cd09487198c8e84a3f96de28fc17582df14a128fe5b78a3f05c2290a5b7c2ed05de0b8c5b7522394a60b7c52252178d1e485c17682df14a5485e90b8a44a43f05541ad52178d1e481e1718b70a4070fac81451e983763f6a8f3c7610d7e4792835c6d320d547962d18d9d07d648aa8ead2450e493d967fb82bf1ec93d760cd80e11eae3d9418e8f5ca2f3018c147508b857e3f8253bc685234648b453b8ab50e12101435f902aa0d71c24202902a978b101c5e24f27a2f2177a74cd06b056a3dfa662ccc51e4e475485f4cd199a242ec7f9831f2115066e0cd8e988afb21c42be51e3852e0bd435f90ea9f17478c7b782b11f15478e15f82b520b9477e15a8f72a3ab0c7c1989090a3a31d341c686faa39f1cd497351cb8d7e1c9285cc3991e7d3d3e7a7827f04e63c1a7a7d0b904e23d3a3f8c765240e1fc2793ccc51fe9333e6678f26a37b16ac2c351ad851e090c8d5c3930525466e0958198889300ec2245197809a397e72f878ea30f044c0ab5163876a07ba8afc56118bd43ee0aa8358a16b00ec1145049802a01e2790c02d00763c82229c63708a53cee0ea91c69de73fec18e8ffc9a3b07dc43ec3e510f907260b6929b2699066e68e8ef306363cea0ccc1990392066a81ec79b110e1cb2815c87f0e4940a62d18d9d242e066a813d28701713e9e23380d705ad3d4e57c8c53070631ea7a6c17d06c53c2e01e8f0b007a386416b4f4b84fa098c82b4f4980ba095279ec31f1fc93c9e85a8ff1063e421a756c08d1d593c9604880b69e472b441ad4f1d96f63c6e565812b16553c3e01e8e9c9e17034c05b4f0983060f0a782c06104a53bd677a82671e151dee3bd80709d4301747504f039caa4a8405c47b18c622d9c3d886549d33347478641fd8ec607f474c469383be1a4c16b4ef1830605ec1ff4eed9b464dc2774c4e30a513b8e2b08c189dab15845f14cd39756334a768cc170ac22b72764c74d0dfd3b061558ebf8016004c03e4ebba38a07ba75ac3c307ed3abe85d831321153ab60d180b29a23010c6884ea980123a72750c34704a93a7604681a301753a6e02694009d334e149d7841a9d271fcc3b4845e9d23039ca004693875e02543494e8d83720502741c1bb0a6539f631886549cc7079407e4e5fa4aa01aa72ec20d241d34460da8d11027939560dd80b89ca71d3437c4e43805e390a728c05719d1390e035877b10f538fe06782d69c670fa46304e2b819e387610381029c33023c05b4e1583a6077c07e4e0f82320c22700c3c126c6060405d4abf805e012c5b38abf00d537d607b8def807a02da6f6c6a723513796377865a9bc3015c2334135826a11126eec0cf1bb7081c07e48318ebe20c23dbc2e10f6d37563a3936082ef08840bb4dd384024aca66cc20119b117be01d85ee903b00d440e4dc98b1e4df2431c03710c5370e30e93ca9b7f080496a4893a76a224a6b4c2e31ad12c9e2898d3683c704740f14ac995922c9a3a4c5910e91193e30f864e9b7718749494daf881a47926d5c4091ca1368e2b093729b430324985417382e64b7a6c6c6251b1908e601d82389b3b07e497d488d885e22323f8c7650fe1364606891ca9b1f17548d54d8d8076)))) (q (q (q (ReplayFast.packedGroup 6 0x238e7d486f11f55237646e838311c5466e1c1836b11b52f0e5c08bc324bd348e2b08af89487048429747298e1205ac5218728934310f40088437004614ae09e852a89d74d4c2e1417f82fe13aa1d2c9a111fd073669181cd074945fe25c92baa2fb16b49505165897622da5a8c079051d0906027824087a30f441e98b50a2bf16b495c472787d61c9a875c293068e0a3a835d1650dde459a82bcde105153c5e78b8af29c17048427b4a81a6ae2a0a539c03d00f129ae5398e0b07060dc45354a739502289c1b48a72a0ab074c2f350298a5e14cc27185c29ffb045c2944f4d801e007405a4f1786fa300a511ca2316052376471836b11b926864d0836912e53b560c08f4c9cc70d5c141835a9b4726ec4728561136d334e110811d06c531be3b1841a89d713ac2c44c6d8916390a275c58709d6171a610cc1b1842305a3aac7550ea6470a635c55f0ab2322a5dfcafd15fe15445824bb19a522cba5d5c64108c52ea60ea8e6297272cbc591938696930f1c1ee83df16912e260ea8bbe966b152c597d37b27012b265648eed19a50dde1c1837715b92bbe62c8c5f0aa2315a544c1f92051296633a848494ab023404581ee94a704741d58304926f016c233489194a60b8c91146778cee0aaa442c09503dd1f8e0fc92028d2b067405d43a7874e1a3c52c868f074e1a54392caf305c22b5a34ac8851e2e1a3c49b92291daa0fc4673922d066a1a541e283a716061f8c5778ad715761c9456e8ae9052e0bd42d085af269243a23f1c68511d223ac3f18ac70b5e13a49a48d02910b3c5c1d38eed160516160e9932a874f0e9c59a86890d1a2eac1708937066a1d1c76a922d0b722684635899f18de2b1c6d185bb0b0a31942408a8918d90e9e59a868d17560b7c49b868f066a368c4428a55165e2ea49148c19078a04ac6a18b9307e22ec45d38b890156168453284bb052e05ac3ca88910fba0e9a442cb351b462eac17089371daa3ff434e88849ffb2e4c8af8c6e910b0cd449b8da31daa1a3c91486950eaa1d1c3a9874d23ae1cd444293c100ea14cc294811702793fee9b782569b472cd478b8da319451f6e62e87db18a535d66ba90a50566419a78bd3a5126d2f7610f822113363c244ba4bd587ce0fb46054bab97562cd649b93a5166916e62dc93a6972716d49d34ad583aa2e4a49bcad5126e0b8c50c4ad58d1e24dc56b4a0f941e0b8c1778ad497571a3c5f14b378026119a544c69d22f9296e5448a5b05de2f52544c2e305c22a0249bc68f126e295e54782e317c524de49b82e3066a1a2c346874d0abe156445888af150e2cdc5444a5394a60bb45b849378d1e0cd4345868d0e9a295c2ac8937126a2cdc5ee4b358ac20cd4345868d0e9a157c5d58b351372323c4db84e5158d3c560a4835a8e4f1c1c2cc816d0e4d3b5634483350d0530862cf858f184138fe25d92c49a871a243414ce78cee0aa2668c05302ad3126055923c97e748b446a496583f2177c426884b0fae1e5c19f81cd0c9916162d8858491c7238c1b88964915322a41b8889897e3158444c4bef872a483a5f5cf1504e241525f3c21d05152cde59b8ac68e4f0654966872697a70b2c7fe4bcd83aa15225e4c5af24112f1e0ca8191093612549844bc589da363a5e1c18105552efe0f28102972707940804b9183a610a25bac67715c51a561c38e5c8d231a543484b738022007c05d458589d2161259bc4e5166b15242a2815308cd2c8e21e84390a8921de1c39333048621da586c03d00f92bc610f821d1c7d2b7e1d483049547350c13d8f3e953f2f3c1718a7894ef002412b4a1d943a0b8c5e940dd81ba07ba3f1c5cb16222bac56f8af1161a1d845e1472595f22aec57787e316010cd639283350d022c1a444c09305551c9644493a50e4929766538c930d86306a392c74d0e4a1a0452e47e3852e02ac3f1417382e6205e40b8da094bb0cd452e4a75845a3fea538ceed191e157c6514a5d994a15846534a5797b6157c5f1433591124e9419a4a43a59a065250ac6c518310cd619a8a1514fe0cd453b4a15942a19847294a15866a2c0c19a868d142a288e57c84bb15f5285619a8add11121a7419a8af90b3e48a458286bf23ce42ec8bf8abb057e47a219ac74d0e4a0cd2442c0ff16462a7c3e8c0090026081c05d4335866a1a3c3e88a7517c121fe43f82df14ad21fe5e982eb16e51f4619a8a710fa11f6e25d8c548fa31a3c76a43a38e120e8a19ac74d066a1c9633086f8866b290c60b88890d3a290c19a82df1cba48a41e2868f0bfa17ec5cf838718f2328c3ad86bf142a2d6c61b91a305520c1c5118c48866b1a3c5df868f0d1a2fac2e88bf10eb639741ae9229078a08342fc86850e9a1afc5f38a150fb62cdc1c391a314662dcc5e682230e121c94442887f0fa2101419a86d105e6487c5f74a43911229743468561195a0834914868d0bf2290a54fc103019a2c8a54cc561174d29fe1708af294ef1a3c56b4a7585c23172538c2e122bd2996055919a8fb71c845f887db0eb61afc8d18a15166d290e1e2874d03fe372477685610aae290c64f9375193129762b08c7a94b32b2c16f8ad694af0b845c84a5594aa0bac16f8bd494ab2dd41708b9294a3294417582df179d29465b882e11715293e35f8b7a9487378423184670012016c5218ce6949709cc12d8f1694873a7407e4a33a58e) (ReplayFast.packedGroup 6 0x1fc5658b2b172a2dec522812b1eba0a8292ac2551d42035c0f782db075e2ca2842c6e30a953f861d893509fab2e845278ba29f633fbc18f90849f0b1a3c8e4934105b13d9630185fb0ccd29763578306942b297450a8c110d7e324275dcebb23913b9600980d304aa472250ac6bd14292d9e8dc9345090915be35886ad0eb1153636f87590d62153217bc66f0d05028617b923124321a3c16482110ba6102c99586a1099a134497387352692395405092551fc209cc30f93611fa200ec1588f9718a217f45b3856f1dc92d9e8f08fd50f1e218443391af0ff6114c2238f850a2a32e47b2456f85623e5c30f8273059215bc7b281b907fe0ec41d787590f623e141688349022607bc02e81570a8614d47ea8863a79246ec3c7456f8c3e14540af8d3b10c61fcc7d891af07522d9c2b78f84a6c31cd43158bed26ab0ac47cb525585ee4cac34786a1099a13449a482bf014142de12c807e814348c49738e55216e3dfc9739231014249548e090b2a6932f2c8dc934581a60b6a92ac493248647fc0dc925518e50286973800b179642dc05090bd2166124c54180e11e1a00fc7fb851518e647fc92150bd8a424afa050d0bd268a355c0508ff701c2057c50c5345a17a42cc24984ff150631cc070852f007e3c329a0c0d305594cce6c687f709854cc6674863d126e01848e453238c7e095289cc63f26520e2412a485795062e540328af88fef20843fb42f7a4624864347932b0d421334268933105b20b6c0698bcb05ee45448a090e7227244d49918856a27341fc66682b91f55215e83f803b0c3e4ccc22283f50fea1a0c606876b0c06088c49b878f22710bde2fc86190bfa18ac49b91512282439c83f9135227210cc3358219007618bc9919333088a468c3f98c0d188e15bc42b82f7221d4cc6347932b0d421344266923123724cc42fc86190c5645448a0907f226a4d04991c49109264c8c8a75341807619cc22287f50ed64ccc8d18c0d055a088c009878f08ce44e2999c0b924863eaa998d231042231442f2532b8d3e17a2994c28515cd4c8e72a8faaa48331cc541923d03724902990c1f507da028c0cb531b8e260f0a985c3e3234149ee064927aa60b1a1c1168882a5ff1b6436b8616a5f74a0436b86fa9e471b9c79152f38b6a178a82dc6db0df13cf626693189c3b0fd491444ef840e133c06884ef0201363e7ab831f1ed92f1679e905a924b007424344ef9c3a133c0688d9108721a343d985d90b72081c04e80af016248b48d386a1239a19fc9f0863d232a363c2d9871127ae14fc6868bc509de4d940f7928124fa0e7404181b5124a4ab4538492580ce4bcc6b8825b12494bce7128e351c42143c5ff4e1d899e034470e52e5837e0274041453f8a7e017c23440718db6152a037c68d099e03448d387730f650006038800100dd4b7e0678858a1a31b0c35e8c1a98cb453c287913484d73194868827704d6413296ac6450eb12eae0c482dd0d322eaa93ed3ad004a49f402a82dca1ab096c13790d49bef003c00b807a988308048d042cf8ba210243438df7059d2ffe62083db07922ffa620cc41180d38ce7198c0307c6306a719c3db1c65406e30289368a37146c898914f0a3e406a632d11918ca41ba02dc46900b61eca33cc67909014b4e11190589e47055469491d31e0a3c8a966c7450df14b1e330865d0e1d4ade65a930910361f12959c65f0cc61c3a956c6650d41063e0eb91c88317062c0c79010a1cb3ea415c90e4a27f44cc7d48493227d34ee0158d3a903b187440e482f840a20ba8dec711237912a634384a8964f00bc593464f805a193a509c711142543ee37390fa9e0b1924782529b87e64d5223ac5d108e9115e0858456971b00f407b8b8ca1a3434412e907c98cb09848634b8da57a02ea1bfcb8d25360dfc632529b87020e1457a4b118de61bd48a8437f86fe2c4294bc00d002a01f2949c0c901561eda948c497091a44b291ed23d0a26145480f46758cea1202366c6ef0d994a3e007801700f949d602b8cf8a08f1384639441f883e49d428a84ff208d4a3602a9246a51300ec01a8f56a50b429c28490ac85cb189401d82e48d9b188401c851f25161b326f6c0351bd9499e93391288a3b126c24e912e8a37146c80f85192025146e28e851b2269499e83882612191498e34e80fea447190c1284a4b9496488a43dc61f009a21ea92ac5151fed492e3778dec96c302245b051a9a13e124c8514ef58a3246a255fc2cb157d292e50f8a4b1de92e9e31090be971b2b345d3838317193c4613a8f1095db042c2858aeca48f190c1295003a006188c3129134957f09b455f51d584be4752922c6a70d9548f689a85172025488e9108f3724463be2910d23d2442413291ec27904be4342915cf3704ee3be211bc00d046d488e13c82611e21485e35286ca9017202c23c5209a1ca44a415b907ca4072e242c2810317ea24da8f8cc970aa62c0a4d4c9a9136e12ec4d251e997422e7c2aa8b9aa3cf314c1bf8af89a47348c63d51e397422e7c2b08acaa3ab012c43d51cb85a619da43dc02d23e208a23bdc87b005e1dea776c0390a3e46a2705c6b51c152d165a28b4b07aa30fa64cd34526112d161f083c916891f863f087c3196931ae007801d01752efe14b8cb491bb2efc6358c910aa632621d2c8dd074929c67768a7116052bae1b5838315d5)) (q (ReplayFast.packedGroup 6 0x10e437186df022219c441b41cb8ba217340e781cb0e7a31a45b58a9d19562c546638cc907060f949d4931f083520de4928616906b12e441392f3238e075441585490db620d2415c5cd0b9e3252413c837104e20ac25c85e90bc64a8c95d92f30b1617442e681cf0e7a320c62d8ca118ee2d64545868d07ca02943d9829d155e0ba40b48bde906f209c25c92bb106e17142f148378b9a12e441391c703b210f42e885c90b9e325464189b3106a1b6c82d868d258e1d6241ac5cd191a327c2af8b00905712e40eb91c6904f17342e58c9c904b4f0407f47f783be16223dac18325b51c662d5905523791af664386bd19111c5638a87190c2d193e34687b28aff034425a456b8b9e172c64b45658c761b7c30b44c9889e14b2261c5171b11110640f880c822318ac0008111088236c42618db10c4e3a3c30c85d10b9615947358e5501be132441288671c4e09cc6f245659b620af471344c39a660afc713445984ee5012220c1110882189c747444380863d72220c1111d1200046d886190b9e172c37785110ac620e44328e2704e6196a088c0010aca044430c87f7092e372c01d85cf0b96144c377864f088d04462b280010c32044424c87b4822315fc2b280010c32347c41385090ad6130c013802f007220ac3b888010ff21164220848b0c0217fc2fd85c919be33bc6ac8db71b7a015c0db8091242200940888442904f00042b2857f1a3e17ec30c8dc527b236f424587b48fef18643dac5cf0b96144c37784410c9f20dc2b1457f8aca00043278f310916186401d856b0bf61ed441380b9036e15fc198803b0a3e1fda413c619007615ac2fe85fb1a8a34f469585790036148c27b8d1909f60cc43fbc4470bde32a23dac619007617442e580df0992207c3fa87b48c9f1264798457f9afa4f646c245658aca0002291c52324d5159630c857f007615ac79884970ac915ae284856a8aff189c6e845658932122c2b2456b888e493c26145658bf6189c6a68ec71d564f6475e44c38b9a173c35284da888700f490584af012215fc8ee81ee82bb0244012400180021fdc6c985cd0b9e057474a80390932125c2458d531d9a3ac433893d91d86042c28584dd0ee21fe422386251bad05763fb8d93279a344c2218ec30c5647340ae8d528887173c2e5815f0a0615947d8882910690576000848f09363ac476686710a4234ac00584508003110c74a8001279a344a000c5d10b9615ac2618e650fee364c0ae88270f0238ec073827b0001131604580910f65130e7d784c31da61fdc6c98f371a26209c3d78e3b1bae0afc158864f1aa6385c15e831b011e39dc68b8e5689871fdc6c98f371a2600ac2e885cb098609641428e3b1bf6039c02584c5104701ac3c0882689873cdc68985d10b96130c40188210ad7305426244c388863a543148f371a261fdc6c985d10b9e172c2618823107215ac99486671bf618f48f98ea28ad7173c2e586eb02be15aa79bc443279a3a5222cc5d10b9e1162221c7f71b2617442e785cb0a2a110c3f987f90fea1da441c881f0aca13140af80df1a263cdc5398dd71ef6354a7d8c5cd0b9e042c26e4faf8ba2172c2614f7b857e38ea74cc11700491fde3fb8e9519cb18ac22747f79bae33946898e99182a1fda7aec1b525493a6624c84970916354c7668eb100863a623fbc5d10b961fda79bc5d10b9e012402b845b1d4533966eb85d10b9638ec6728d53093203943fbcd8d0fee1312672cdd71e6200fc67285c9092e122c7668eb1036e19c40489211016a034407a811323d93cc62e885cb26653a660db92a4982b039c71d47f1840a1fc2540ca8126ae31e425f8c70981f103c36e875897831b3c3a6833f04560b725c6c68f25592ade95584d125be469c9098d0f171a2fb2557c09917812a9626780cf23921a4e03086929543198432e8616952f1b6c37d4335866a469a51dce99057e4d52238c00f003a02da0cad18904ad02861089219014211c41c6894b032a07242f241fb9f620cc418e9024839316dc50a419592961a3c90c8471071a0e1c99586a1099a4d2426884b9014248c41e280b925ce07ec0ca858b142a16a451d8c3916ba2c1463d8c87194e327c203814b03ea0294061846f02da072439d847494771afc5af8c7d19123284052846f0dde3f620cacc0f0b16289c51d8ab7152e2a840f9812b0d8a2a942d48aaf0e0e11bc0b6887925a20652607c6bf152107ee347932b0d421344530921908e20e3460c923125ce162c4a580a1078a2b7460d8c0d167a28540fd875b014a16a40e48c14929f029c0558a2e9297473c91846b99ef60c747d74471a462084423887350bc91a4e324846688e31a3c99586a12432134405085d308161a4c1c4807f1eba0d041a487591faa11c403f894b0d72253c35f82ed151d253e1768a90929749bc35f8a9100ca2c1a35ccef9063a3ca2238c68f0d4219bc341862b0c3213349a484d118322b7460d8c0d129e2984607894b21a21ae417680651e6e3cbc77c8f310bde00ec223847124193d7603f8a4b1fa91a4e995868f0d4235842669349243248c426882110ba6102c772925523920b6434980bf17da2ca47f0862b07de0ea43ac80b9243208442e9840b1eba4a7c5258395024a4b9c2c59231078a1b6c74685a917062e6c5658b2b172a29145ce84070296173c052819903e64b727aec07f1496) (ReplayFast.packedGroup 6 0x2d261f28b3896832ce45a48b408f1b062499d878c862f0c5c1968c68862f0c5c7fb83191fd10c5e18b832f212539ce2998a709cd71cbc3ac45c79da23062275c4eb0b8d39a6106842a9ccb42ac13390528eb71d6c03f4e578ade13da709cef1076648da43fce1706b11d6e43f85db0eb6384c8f14e37872a3972709c0571d7e2c3471b8f051c2633b270bc6450dce4f5a709c2bf056a385a43fc75b074e38dc43f84cf0d4121fe3ad83a700ae359423386451cae384c43f4e5780ae119c30285f9251e38dc21c84d10985393e0fc85911e4d0f361e693aa9c77034426781009c6f1d6c31e92709c4f168c0fc92329c4b38947bb8035215d3896019803b1f99354e32286db27ad35266a48f4b1aa5385e625904b04ce41a2709c40b24521d646c9c7311ac133b66768d8984b63622676cf8304e63d9a3adc75b099e015c7288d930df11d6e02b843910fa1a8431e8e5127ae03443ad487d8d1a49d23adccef0ce22c349478ad502022a8467681d90d622f320fdc1fb0eb515f62d1887d07ca15f43f44e078cda19bc3ac4e038b16179a06eca5501b936166c284289bf70b449898b288d2f1a5c30b867305b537963388aa89baf0d348b14dd1a62a081c0f78101015e05326e6c72f0a65372e3368673256136f699d8a591b793716655812123a536f68dc82d89b6f0c9428a8d1e988b083c0804ba5974a40c42899034974b145428b916e959b0fac6224a99974a2a645664db18db61b9c1ca4d938c8a1b6c2354d8b893200d422246cba5161b2a0bfc17f0b8534c63398d309b13099c7be4d8583ae0b726bec0d1019612126b3c0351ab3187431881349aa735248288267213535361d386a09a9309cc86a4d459a1e02ea69ed09b0dde4272699c74d0d41115e28184569a632ca4154809305b9347e31293e29a3347e48854d13a292144c8974cf3819e0b72677c0d10d1a133c3d94ced8db6152266fc1f90b22177a664c67310dd331e9d984cd03ae19c43d94cab8dce487a654d10f0636407a3adc75b2165325e0f780fb00fd321633092fe9907004c2414b3189462cc2640c31d065a0cc48114c6998d20c6c195915698d340d418a902c9687090c16e419782d60f640cb4b3996722d241e88b4298b7020c60ac40d081633ca5efcb2f179b175c986430d8d5e0c325d3c54102ad2dae27d81410a352d66055829c962b104c60c8ad927612aa62998d2b0a5d2a7601f8e989327019c67682651b3d24963af816d0b320a72475c39906b115de2ef93250aed23a61f38f9c917f02e476e488585c6030407448658d2634a21e9c31f20fd07361e981cc906f0a9c0498884906b097412f8f2a90633c44863482b87121b7437f482793262644012480b91d623a401247dd8ce2121a3e6d18703dd1d9e30786010d051d6e0fd9159063640ea3a0c61d174d1cf627f85131fb91c5623788308213129408446bd88221a3c3ac45cf8cca0e2c37f457b9c4a15ec6cb82b31c0d15ee734857b1c4a365c15a8e068af710342058d3119e6020a10cc113031b00fc0a1418b83163d6c0c68f9c810b08640428766820b04146e645798bae176425742fda7be000a114c537279104160828e13056238da084c48b10163632082c1051ace3522082cecf0b9e0cc408485790af6023c35e87151c9e08a408282fd07362ca2114c331006e188c3d382291c6e09cc8da84f28e2b023c68b46bd811e15e474586bd1a2e393a35ec5cf1d9e04242bd851f066200dc3118b2907360bf49fe87cc8b9f15e46c58e37057e173a348c6231552485a2e7cd49011e010c70145799ce60af471b4109821604242bc457b8d4e1a942bcce4f19aa3ae21b2c0a109a507361b282f50e121d6c35f902b0fa61f740e6456b9e0a036c34944ed82f6082c2d681c089872b1c35044af8c7a118a256c5ab0bc5057601e815c88ff083421141cf896212bc3d941cb87124922088c1830e3a0efa023c63d27ad000625c80010222072c25691c703ae15e40e780470c9d073e2bc84ad0972471c0ec81d703aa072c2f185a92546130c08885c909da073c4e489c708fd13b645f88bd08ff15ac23f874d0d2213b42a4447f8e2a1d643d986df08fe185a0e7c4ad0972072c2f185a90b56162c95d85e916aa315c6498741039e1cf41f292cf275115e625681cb0972178c2d485d118fe00040e584ad0972178c2d585d10d7a12b425c91c703b2072c2f184c30b921b6c413905b0af6475a2b5c6050c12118441544c38ba2173c64084ad039612e42f185a90b9e322c25684b9238e075c0e585e30b520444000844b0ad6193a023c56b09f611440238511098615e428b85011b0915ae28985110a023a242bc8e84895b17442e58c85039604442e485cb097212b421e856b09da26dc348882b0a7a118438a861708fe1ecc0f5875890571a4425884b508fe07948428616895b173c2e58c97039612e441588350e9a1d1c25693a10a9120d625c882b08c210e40e581110b9620d44db8714906b12e441588350a8617240f38758906b12e441584610872072c08885cb0a921d1436f84af0f6611fc4db8616895f077c2578588839717342e581cb193920ae2a3854503ca1d3425a41cb839620aa413d1c70db62f320e5c4b9104e072c79d8548839720d425c85e90e9a1b6c2f192a32576471c2c581d7106e1ecc0e54837904e12e48e381d50a8e))) (q (q (ReplayFast.packedGroup 6 0x1fdc45285bb13c92296747891e8fef1f4c3adc8e70aa626b22a8c75b114a154449889ad0b6a1fdc4e083eb12a11fde3ad88a512e61f942ac87f692631d6c45288c38aaa26e23f2c7e51276124c4e248a5837a26c23adc1bd12e610ec49f875b13e622944f385b50b52272c4fa89ed1262065c4ed846f1f8202949d288c292630fac4ab48a5830e184401180190bfe1834303801109f62514452818f131e24f4213838d071223cc09f893104aa255c4b6830912f1251627d8023086e00444ea8b49028a40c2452c3dd12ad1cf639e8fcf0a023f423adc75b127e25cc1f089448eb725cc49d88a5030e27145a4875b0fc92d260118011087a13ec4ea84ff028a40ca4f2c9e513d227fe64b88f093cb153c2a988fa93ab10dc21e85030a2a45aa4e7d1770a6e45d2452c437087a14bc0c388a4938b10dc21c843d22d614dc8b4493f937206f449c493b887210f47df85371f8924e64d889138aae239a3f2c439087610f48b8853722e506f60de8e8513790e962ae81ff192e16ec4ea8a0909764e4a0dec973087210f414d8b230a8e079421d874d096e07743a285890c22008c00c801f002206f42b088f711de202c18483a511b106f64b981bd164610e421e829b0a8e079421d874d096e07743a2858913f2277c30880230876274c184895d074b11bc8ae9155065a42220decb23087210f42a381d5087607743a285890046004449d83a50fa617140a181bc8fa716dc48943a5964610e421e854703aa1b3c14d8e85074a05244b4833d0fa61f9c3ec81dd08761d142c481e50e9a1f9421c843b096e008c00c801f0022202c4e789c503e605b45d68dab127124ee2da8b488fcb2c8c21c843d0a8e07548e384b90d9e0a6c74283a5029225a419e87d30fce1f6440d87e503ca10ec3a684b703ba1d142c4858b127623dc4808bf111dd24ee21c843b096e10f42c481f3175a24ec49f8d1d128b48c44c7493f93ca36844ff493b928a24ec49f8bf188de460a4b4c439087a0a6c4b443a586ba0e925d6c18f07c231ba5a4c9ad1683239c55bce850abe26f253ac27104b63c4a4bcc12b14e925ce2ff860d1759242e21c843d22c214dc8ad4909887210f48468537210d241613a8d1e853b0bbc051829c91a7189485a43558dba0d52463c179077522ee01d85090d210e9621183a4916f2d245a048a58046004409e489d803e0044a0145cf8dba173a3fbc0230032007c008880a89631d1437e42418c6e0902135cd4904d509362c68172832f10e421d868d099a12c20c7c18f032e09344c742f98d1e2ada126ce5d049a033c34782f905b90936067868f05ba0044590824c85f30a0c126cb73038d065e0c7898f003e18340cb83ef055a4aaa0cbc2070851063e4c7818f032e0be412647a1990231a217cc3370bfe028417c8ea3123e241446a856112424e3c1c681d7084a1cd45f6929c85f30064306860704b20954761825900221844011830905f2242446a9269027a01940cd424d832e263c0c785ff0c1a0934341479986920952126cbf305f23a64126879924d21fdc44e83890f41227600880231d56242409e890500ca0de47778efd06623d023fbd22d1241093674c8439087a1e8414d922d04991e86916890a8f3321dc48589730e6708249c7424d8ab224620cbc98f031e09340cb46998296101c3d0934e8c2b1744477419781420be434c89b9135607d44e083ed0146162c25f8d9d10961e5c0cb8749087610f44bc87b5136909364c7818f030e09322edc7990e910b5639a8424849b007c306824d241e10940eb83f1055a4a72126c6110046007c30682d510ee0c2474482ad253a1cd412642d5803e183421d843d0bb610a41f88733055a0b543fb929c8bb71a3c20881d703b630b48e487590692185217cc2f90142232a17ccbf1003e183417c82ad253a075c214873507fd0be65f885db0032181c21d843d0f6a2294425889d085210940eb91c9116e0be474485c2916f10941c68eb9119d22765f8889d0d3222ec1f888d322ca3672452cbf1113a229421e843b0f6a231c0b6858b0f2e22da452c3e7114922de32680ab116d2fc675e8bf1119d3af675e82090c1a4e3c30a8ec3a3463e1275ec2091d7a10ac4674ebd887210f414d855511853ae60508bf11195063e4c78ea3031d3ac621b843d0a513aae10483f508453a8e9168e98831f063c4c74e8f8aae235235cc6b91fbd3a2e886914f063a41ea616c01f0c1a1d1c38982ad05b5063e7478e99185a00643038e8b05aa0fc4744842508520be40c742d58046006400f860d0c0e3e14156818504aa4a740eb81ed03ca483c1a482d49d17007c30687130e620ab47458428985b10ec21e8c2c9d3317fc30686829d2b0bb405182231ed53a3e43b86990c22008c2ff801f0c1a1a0c1848e89055a3e1494e81d7241e0a141b292989d17075c94e4e8987e22e4492f4e178b5a385a34cc699087210ec06d84b69d0b1b6c5914e778d1a12c270bc17b2679359698e92e11969325e2b08557192e27ac36d89e6992f155c59189e69393036c8df475b892627222b5c3890dba0d5c0ea842a8773015c6b2875b082221f42b58c970eb219ec1dc933b1f0a119c6d785f90d05325e3228e171bc2469499d43b990fa15ac33d887d0ad61e349d684111aca10e41dc456b969e15ac16d43b98ad619248d281551d7e0ab46ea83b9192d) (ReplayFast.packedGroup 6 0x18943a046bd8ba61af2473c6d70df122a66b4883090f735c44184729811e3f821ecc3d90e511d6e055903c8b7307cc91245938eba4792238c27910f50f4650f9220878f0f1c1e841fd86d207f21eac8a913450f3e4188297128d05ce418821f079e11c414b90d9106211c41ea8767003a183c17182e1245a22b40b9899d09de264424289951426065c4cd44718b260f3c238875a8b27088410f8767170225ec1e783d51062007430785b909de38744c284850b2625d450982e1130616349544593930a25f425d897a82e71d9c1ea8831003a183c95e84cd132212e424289951426266c0b9859323fe265a46cc4cd2579235e7c382b71ed50f3e1ea8767245a0f3c110821f0ece2e0446b83db128d235e1e483cf8442087c3b38b8112ea0f3c4a4436ba3360dac4b843398042003c09e41d18f8a1f0c0e883390e8522c62e588310812088410e876526b61fb43f381d11162216a1eac221043e1d9c5c083d518d61d6a46ac0a71229233e41882e105c622b2465c8cf0b46232a467c91b0b1e2472465c59913ed231e38187070e122f72441c7030e0e1c24686898286771f9c3df87ed081203041008883067607421b5c36906d623f2461c1cd129122c63678f149153167c4c84355844208741c4835487cf22bc496806511c90f561ea83cf07ce24321eac94707aa241a452c5391181228644b8561119920ce00b800f00f10f361e685671065227698d83f691332674470855713312156110821f1a9d20fe45c80a5122d20d627b841e9067231421d88aa906324d43fbc21d043e2d3a3f2c31b03211d6e10f875b0ede1f4e7b882b520bd1dbe15882bf1f191d6e10f93588e5b1c4439b43bb97220eea21dc18308751cae00880d1081e05543738e6317ea334c04681008e37082c2db81be8c971b741c746158e5a1ce43954611871a01fa306c2ff0785181e31291d48bff18fc14392648b130efc1dd867b15c503160bc80c507821acc1848387249115d60688de284c318c430f82610cad156e312861d20f914ae01c852a8aa31b64325452b98c6111a27ec4fd252244f4245913089fb44ec8a28491225d0f7e1ef8b6889af462c895447580221c5c38d8aa08317062c93c443d87b2302a21dc221043e1c741e141f783ee07d44564439871a199414644378cca1bea216c0a3052e3e1a203c83510610e963ff8b6085371d1c39b424d8e8a1cda0e5c16d0b2e0f845ac4197897609320c7c3e714c9031e7f29001063a402a062c3ef118d02d6874831d2201008e7c58018803f0de41c28c188033435c83782b91f35004600c801f00223ac44ff4011803e0044742818e803f10e421e80110a8e075400c85e51d0a10dc47d8a030abe14a40624011803224e400f89f1254200640118437002210f42958939003e246430686070bfe18444798019004610dc008843d13ce04fc0969045207213f481b401f8032007c4d0875a803f006495089b88033031c4d88913137200649d28197018e26c400f8011113a02d40c38e17136a269c0e589ab087610f426b846f0536145481f40c7874a061c2a88e85018e239a1d2cb730031063e2ae855a803300640c789b88033244c00c418f831e006214dc437087210ec21e89ce831f1d6c4d385a909f64e940cb89b5039626ac458846f014a10e421d843d1fa614dc7eb40198032269a063c9b90ac226f2062cc9713d1006621c89b116461d3421d843d0a8e079425b81dd0e8a16244b4840703aa0524742829b0032162c1d280c7238e4e9425c8b41031e23dc477889903ea03120c7c9b1087210f42a381d5018e2d048e384b9274a00641d28969080e0524742829b0b1607cc0c780c5087210f42a381dd08762c8c3a285891369031621b843b08de3894062418f88722c8c3a6843b087a151c0f284b7135503160b685cd085a0314420884510321fbc3cf93090186228446788a91759031e00c89b1074a061c21c8b230e9a10ec21e854703ca12dc0ee87450b1225a420381491d0a162c21684370b7e13ec30a81f3018e280c4fd89e1097611bc71280c5108220ec40c88492612177c4a18765031d031e0a48437087615844fc89df08de389406384b9097a2b5446540c782da17340f98407085a031441f8841108a1f5c40c879f270a4c24061822b128249cc46540c582da086c43c85750e7e043c6f884751066031406380068c2b086c2168437087623ec47f88f711de18543b081f902da12ec2378cdf1c4a212441d87750aea0314063810f0ede37c21d2ce850aa20e9455b88fb0ab7156c47f43a588722c8c3a6843b087a151c0f284b703ba1d142c48969080e05243678e850b160e9447d88d511e223fc47b88ef0c2a1d842dd84bb08de2404383939f0fb2217434388d7031e0dac5e043a5887210f42a381dd16461d144b482f3086e0e942b0891f13d2257429782f503720efc4c343a588722c8c3a6843b087a151c0f284b703ba1d142c48e85053627ac501892113f627840ff85bb074a12ec2378a091092215440a87ef2612250c58a818e8aa32d040e5c7d3135906f61f2934f263e4daa00cc1bd136215443fb81cb0046006400f801113a6155c40541cb92e615443fb87e5114a24c4461893b0aae23fc49889730aa21fdc3f288a511b2184401189090612072c4c783df12012426484832d121524ee503895d07be4a1c4c749318aa2)) (q (ReplayFast.packedGroup 6 0xce441880eb13ba247414b81f5014632d4970888481d70074031800f016603ac418821f085a245a075c831052e359405188d480c70ce40b988310f6e056c1f783f500c623444c589e3140a0a5c6b280a713ad018e0b9815b07de1edc19c8831078a088410e817100c627744c2895b052e32d43e087df07460bd44b78cab06aa27bc47c85591401018e0b983ef1062088410e816f12fa251c0758981195625840bd80630da6262421c8929045a088c826417b910625fc2ae88de81d705cc1f7816f12fa184c010801d0c1e14d407580630e061c1c4c1848525722edc2d8925c80c7080c0b983c5258a018a075c6d10daa26241aa896080c720c4343875d0406172c204885b1116217442487850f8e206c364931d01d600a4031416f840605cc1e2870902de4b144e1416f906205bc3e28bbe82df20c434387090eba080c2e580c1081221443c5881b0d92177c98e80eb261212a42cf8029009a05bc0bd853911161f1c031417ba3e6117c31a82ce82df10cc0438173078a20c410988091006001c407816f27aa1f84976417182e60f1441884090442087445c88c91156228c2e886870eba1c2414b8cb50f8a1f043e1881b0fbe1d0c25483a305ea229c65588a482b71edc19c8173078a20c40ad88b9119222b42e886870eca4d6c95487ed0fce162c40d9309095211b40b888d10b36163c45e88c502f610ec2c188ab09c62294202417182e620c41f98a13115620bc462415b82e620c40e8824102b628144ee83f3130a0a5c95b8cb508da1f0450987df25de27da0adc831018205cc1e2876502b64bc44e1415b906205cc1e287651b7e4d6c3f6878b108600a43f387bf10364aa43439309095232d493d8495010e056c2b88063873e018a0adc04d086605cc1e2935b0fde1f9c3b282030b9620c406084090426222c29c91f31012200c003880f27aa05c43ba88b10676056c46d424182e60f14418899513460fcc4ba8297256e32d423687c114261f7c965899a83a307444db824112c608741108cab113109060b983c510624d6c95487ed0fce167c2c7878b10361efc42189c300c7018c418821d261212a465a927b27aa20443bb82410d720f420e8c173078a20c420481d1133a27743af85d10d0e31043f687e70fd21e2c40d87bf10e2210c98482e700c624cc1ea898510aa10ec38189f710b64d342b9833a87ab087420286d31402199414741d1906205cc1e2875d03a24d6c9548dbf0fda1f9c2cf858f0f16206c3df88430052270c1cfd309095232d493d82e727aa2044406878110024ddc2ab91f283a3080c0b983c5132a07444ba843b1b92266a0e8c8310d0e231c3ae82030b9603042048221043a087c461899f07aa24ac11682e7218243141cf81d087ab1d7410187210cca1f941ea85de8fcb0874427878922f203aa3dbc8cf067220c410e88a908720b8c45088c88bcf0b8c418433992e20ce43f2801d001e02cc0b988310442008400b860f043e1cc439a84850bce4e5c38c81f103a60f0c40b89c311662454413897b0192028c3db48179062205c44d88b911564a4c456481782e60f14418821f014e3e4c14b897d12ea1cec4c147e58fca005c10e800f0d3e2d423f2c8a9106220cc0608df702e60f14110801d043e003c0598817120624bc0fa80a301d21e143c387bf0f2e32d414b89292636059c4938f6b0fca3e6240bc21d102d20ce6fb821d113e205e52586b98d3e02f219cc9710672253234cce530d4117363328833051d0ce61108f4d067222bc4d289bf1222169c05286b886730ce40b985cd0b8a10ec1ff45cd8b16005c3048467001e18048d98173078a20c430980210a5e16a427c88171a5203044d9891112ce23942e6816d03ea1a6240bc8311166226c45c88d1118a205c47b4971a55e1d9a0f0c1e103b24b924b6c05f19b913a6274852892d7028c1778dd2837f1f640df467d813219f4155473b81860bbc10080a725e211bc074873b261e1e124b4d0ad063e420a4aec0d90049255e2098a5105de033c522457782da07e42bb495184e6187c0168945809a039c72f485f8a8a34a436f8308907b1c1c22f845b0c66129442f883d25691a5601d82751566234a046c08d0d291076170841c9287199498c465b8cf606422afc02f2792013440487690f022184036855f2789196632d85eb0cb11a5e0158cf68c83190496a401180221a5a4a0c0111ba124fe0088c84927b004454e415d802205722b2c0110ac9130e00884c29277004493e493980224c5a49ac011262924c600892b2924b004497d492180224bfa48fc0111da905d6008817492330044681491380224e6244ac011240922060088dd482ef00440bb47d980224cb23eac01125011f3e0088ac68e1f004444a4617802222021d0c011244d0d8e008921c867b0044387414d802205320a8c01102a10cce0088362804b004401241918022185a0a5c16b025607cc369814b05ea0cf43ec87d50f361f3c3ef819106660ae41d0490b92160ac497a490ba0ce0ad47bc490984461e463c88c1892033d641988f9691ff363c7bf43d387a641b21fdc221043a3bcc7f14147828e0fea47ec96f114e12fc4b548fb872e0dbc011475b8e8e1a821f6c3ed0eb523de2ca8bf0916f104c45b4317878a0c5a479c3e51249116630f845885cf0b9c982460d82fa1832478ccc1132523be3478b428e83) (q (ReplayFast.packedGroup 6 0xc7492242e78d4a1a9c6e38cd51b490b3e51e8a370b1e28e2166c8d30c4a4b8c224429d9c9a14dc724424188ca36e20fbc1f70482174c63c424183ee162c2e985d70bba3a7c12085d70e9e175437c86610d3e370475b8c0d063a0cc47258d81154e113c294424196122c2c2ae8cae845b08b45b4858f16c508b62c885a3197d084e76283311b8d080e1018d951ab60c746b542038bee396418d8dd883ef08b43a986a1042617642ea82030902174c12081f71cfd090610985d90baa080c2408e2f045a13cc22a85d3093a187469f84d301be03dc684802f04fe1954433877f00d6012c0268216845b084c2ec85d50406120411691b51cfe125c34f8ea6845b34fc34f849b1d4d084e2468495092208b434f8212845b124424a848d09e6174c2ec822d1a6a3a042698db31c5203dc682827f01be115430f802d056238248718aa51cf601346d3422d8ba6176466681f71a81084e7408ccd1a81080e301860b0c1e1f5410185d50b3e16346504205801235b2101c6030c1e182c3ea85d30baa32742ca8ca483ef30ac26941bd8c36187c6ec416b89ee1c3439b414f881a174c3898640827f28cc3e8825281d7167c3f840c1881615ba059c35d1cba0dba040c1af0101018e085850b09bd0086312803b0a121b2a00bc85f029e151a000c0171146008400b800102e6007410f800f0bce257c031894907e20fd41e789070166028c7c3406382e60074307841300c61d944ad868d11b213341fb93a30876121a031c413106203040b983c50442087c62087ed0f36018c48383f7014625ac21d931b097225640b381d30e920a74701895a80c720c40608173078a23644ad895309824bc2010c7210ecd005e00b8df707ce005c454813e802f08742e681f712ce005c1c989bb11ca0084007806302d604f4075891082d705cc1f783f512ee07344df40eb90620b8c0b54063802e20c41108021043e003c0758063027a226c09580c705960fea031c17307de0fd40de4017802e003c03141f7843a088465588e5137615644d741d1866240820a5c6db0df903ae1ae8173078a0e1c453889701d623441f883f51156052c44d40eb8442008400781cd0d7e22ac83f91a301d506f646881cd115505be8859149063a41e20accf6b1f320c747d5413f84420512064ca4b125901de110911b20de0c74881406380f22f9a000c063000201dc064813e828b3be49a58f28819312e406485e91329032600e84b90042005c00784bd0bd2209a03bc0770002018c25c813f257a1d9a03bc00100c604fc000883105d2032403b80630042003c7a6814502b205bc4e1883f11da04f40bdc12b1eb505be25c8021002e007400784bd10164bcc2f189d70b1616a40de816d139905664e384bd13b10516307801d090a20c41748021002e180400784fb0262051422882a102d6202a064c0010192018a09fc13f138612fc4e8413f897a13044ee4077800201dc03140c9922e12f448a407792aa12f44a940019146032444d8001027e234441882210042087410f800f00ee10e44668897027a1afc095816b17a6031a03bc001106222e40318221002e0074307821d0c12227c03b88ab08761224454822320ee4134252822d20ea229c655846a80ef01dc0b788a680ef227c4188221002e0874007822d05ea4314827807714e9032600081731062087c1f788ab11460a5c06488a925a6227a064c0c9000205cc45183ef1156082409f88d100c6087421c920f119a0e1c0e688fc819345fc0314001800222b409f88d11172018c25c80c9040a4aec46440c9915a1d7c0bd88ab08762314064858b0b1e4cbc46440c9915a1d7c4678173078a46843f488710799000644d81f7115a074444d813f11a21d7c41888b90192018c0008173078a102445984bb1192225c10188bd0b52231447b816d1082211440c879d0fde1e7c5e381590835080e2c5889b11a213ec09685c508760f6445541d19172018c25c88b30976178c464413f9172018c25c813f117a4bcc46484bb116504fe45c8063097205cc010801d0c1e003c27d8485116612ec46492bd0e32226c09f88c5112e04b42d2846f0e6a41020bdc173078a20c44678297059a46820b8c4e30a8d05be110821d19560d5446088970ab223320b5c2210256056e80f900d063a3f9a075c13d1951018e418815b018203ac031833902e60f140b7817102d6243c3b292f1122905ae1018173078a20c40b582e3014622143c4884f0fd636749ad89a312ea1c4c5ee417182e60f144ee8985133a10ec4fb873b13a105be0ad80eb00c60ce40b9883102de261448e80a308760fc40fa888513ee28143c3816d11961e5c990416f80c6056c0758173078a080c0b7890d08760fc448d8dc9124505be101883102d60b8c05188850f0a1e1c3c488150f2e213c6ce816f12fa262c4c18d6526120f3c23681710b4225ea0b8c71102e60f14326819902ce04c42c385af12fd05be0b9843b07e227f20b5c20302e60f1441880a30bb622120adc0eb00c60ce40b983c51136232445581f9087623142c8815b07e23724468415b82e60f1446792a9115903ae19c821d01d622a42f388c9119e10e445040eb81d6018c19c8173078a20c444d88b9119207e40b58297256e32d423687c50f82214440d8dab0fbe12a497687390e061c2c2ef88c50b16167429d8581117a138c46040eb80c6) (ReplayFast.packedGroup 6 0x4ba48f44003809e09d40ed81e904d207dc0828063000e393419d82131a1606e4746836f0a4e47ac65d802d09f63a1c6a3800b2712000c3f9823b235e0e8c16482b909b23842003c04f00c6001c13a8069021a14dc0ed81f7020a175c2ea83cd021606e410181070266013423e845a826734541988cea821b07dc08285d30bae1d3c27986f904522b2468a8d050662149c675410b800e0f3413a804f00c601a40ed81e904d207dc082810b1d1a0dbc2938e45047637aa085c007079a09d4027806300d214dc101810b0219041e0f485d50bb2041c1988d5f1afe320c11d41078baa17640838c831d65043674b83311aed042e31481e90bae2bfc5ab91b30256002411d8d5e80d314dc2eb843f09fe01a42978c8a80d313fc01d93890fe620a41e6853703b607a413481f7020a04940dc836f020e1a9426f800508be1154279806919fe08ec1e740698a6e13fc01d93890fe620a435284df000a117c22a84f308b6043426d87f9107221ac3fe8781079a18940ed83c503d209a40348163021608ec1428ce302661bac1cf413388be18d431981f70b9204ca085c45f0c6a18cc0fb85c919c2042c099c5630d8e1c1c3ae885b107a4cda085c1db03ee04142e985d70d7e158439a8cda80d314dc2e985d7163a2af40348569097e1bb4727410783d209a472c8d151bfa08a411d84f2800f018c02781db03ee04143b487f3000e3a3417384fb0465001e40288390ee220243c087930a6e018c10a8431009e07dc2e985d70bb2080c0838d951a2a042c281815f005604cc026800709be137458e8b1300d215a423b86a9097e1d842bb4107900a1dc429b81db03d21d4c0f683310c461a942808ceb08e6137c08382991abe0d041428305086a494214cc04d10121ddc4038215086218dc12f87a3047e19a41648299149a358a173c8090eee201c10a843103b607a413481f7020a04940dc8e8d06de149c74b8d051c8a188c352804d23d634d4001823b1bd618dc12f87a3047e19a41648299149a3822031c27503b607dc0828dd905ce371c29b850100c636cc17e88050ee2137c0858d5b0a4e3a3217ec04f19e2013413a8dc70a6e09a46d281db03d21d4c0f683cd0452117c6cc84f30c5a0d04142823b04a2005456f82da80c7013c67882751b8e14dc1348da51bb20b9c0ed81e903ee041459387f30ed220a41e6822900c636642798d5b047606e41b742618be6341c1f384f30dde098214ecd2107ce000a027c29d05fa07a42ec832304060cec6ca8d5b08e6140472883371af6357c027863707a235dc01d8e9327110f466fc8472864709d40ed826903ee04140dc803f1d1a04f465d84fb0a4e041c72c8da51c9a391435286230be90a7613a81db04d207dc08285d70bb20c8c0dc803f19760dbc232829c86470bf42ec833b08e614dc7288d7a85fb09d42ec8125042608f47288df90a5e0bf429b8ea5066236e217ec2750426140c2eb8c8a847b1d3c37c85d30bae2cba0edc1db1bb239e415e8e3c83b7076c17e82691c8236b41988d73022a0c8c0f481f7020a1764280823d007e394465d8e6f028606dc2938d2f1cda00cc9c487f30ed20f346f3833780aa08ea11ec1db05fa36b41988d7303ee041411e93dd1cd908f60ed8d0106460bf40f48b270fe61da411e82851bce0f342bc8e6e847b076c6d68d01164e1fcc8d783230a02188c1348e4103d2101419b83411bce0f44025823d28020b8c7114405964a07a217ec2691c8236b41988d73022a07dc082800305fa34ba0edc26903ee0414196832f1b4a356c08a81db0006348417ec1b723d9076e191832d05fa36cc284832f1ab609a46d281e908121fcc3b484051b320a1431f834124ca076a204c62104d236940fb8105164e33c401f8cbb036e348401a8446880b0cb419185d903b639441e68db884770a1411d41db865a33c419182fd1b6609a46d281e903b62c9c3f98769080a36641428341163510161e685791b710bf6196832f1ab607dc082852725d60bf4690432384ea371c762832d1ce109d60fb810509aa2c6419d41e983d2399c13a8e5b065a36a213ac1e903ee04147338da9066209d46b7431580360ab2134c26906320c546ec42f3944a28842aa8a2684d30bcc134832304050dbe0049334864707dc0828275837207dc08285d30baa32ca134c36f1b5907a6216840504d200fc1ae81e906f20dcc1bd874f0dfa32ec0fb810503b606e42118af684d307a413a8cf104d20bec0fb8105085a2c646e3837b06f20d742eb874f0dfa398213ac32704ea34520f4c42d03ee04142048dd9064636b40dc81e905f62c646e3840506ba175c3a786fd0a6e1bcc2198cf102ca2c7a204c42d080a07dc08281e906ba1d3c1938321162e39e40dc86fd081213ec2938e970c4a00ec22387fd0f0236d468a8433807e32ea204c5d30bae2b22202c40508123962216c42d1bb20ca46ad442d864a0c9c6ca41e986ba1d3c37e835d0e9e07a4115835906ba076c661441b863e3b2a1f3c5d70bb20f9a204c3271b491016189830f1bb10fee1328e9087cf18f423543d987b20de41b98af287b32b2c1ba8b8a87ab00fc09e436f86de39e418a8e5887a3379c12f8d00879f33d468583cd8a6e47ca1d1cdf31a16097c229439f8ba6175c48491e886df0c741968e4086ab2ad41768bb2867717542eb8203154e084c6c343398c46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9cc3b78c4b0016004c049807b0cfa3f047e182630b0203fc1418f810c62332c43087690d422c3c43e8fbe80f73f0c52883fb00f63b840738a448b930e341c383a70b91172e6b082568b93102c27b8e888b4b094c323858384ea358223fc2b1057a35d487e8f1f12a243da1fdc20d02010bfe02586250c0e0fec36190fe84f7012c3188da684c70bfc87182ff04c6312c005827b1ee2160c23f867d238216768d4859b98a60b845eb426385fe438c131858301fe1a7c131858308fe0a4c528426385fe438c17f8c4b0ce6002c00980950552098c03e826f8d3615aa131c2ff04f60afc625800b0cfa160c23f826304de3f2430f8a51051a33bc3498fbf0f1e21a43d791c11f7a00ec22c8fca8b1f18fc0b98c4b0ce6189c0098095055206448c78717077d05f601e805502f9142e7e08fbf094a3f0a0becae3011e180c0be82a68267122c09942ff85fe09ec2c78eff0a160a4c2c1847f0cca09bc0b28a7f0b29163e2c1847f05fe09ec82f850b04de163c0839053059619942cacbcf15ae0e0c5f1458f85fe09ec82f82b51ee2160c07b90a501ea333484f850b04c642ac146857f0b1e06222bfd0a11b2215fc6f490a28b1f1a4c39593e6874b00bc035877909160e922bfc48b0c3a1e3c25283a510c10bfe285827b04c605cc158876f1c0a0bfc3138ccd21ea18942c1858f05163c7c31f869b0d3e35d42bf869303124f9c67791db0ce209a40c8458f8b0609ec158876f05fe142c131826f020e199423f8ccd21ea4e945978a7121f613ec1af8d1e8b0710942c0457f81be15fc87b8de9009a31b487c42ff84f61dbc285826f02e60a4c14680550b0611fc07b858f255a0cd417f458f856243f437a858d97c60b8462f458394e61dba2c0ca9f05de28b22bcc48b05c915a644083c085ff1a2c34489250d0509ee0b982bd05660b0413d8f690ad211fc17f85790cca0a4c07b92ad0d16249471945798ad211fc13784150aef3c5c62f42ff85fe15a22b9c6652476173c2b8c21704ad15a6212826f082a2a7a2b1c2e7016d09ee0b98d970ce60aa413d85630e261a0449081e903ee1a2c49245638d06189c380427b84f611fc33982a91896025415e82c121c6365c137841502e60e9c528856b051a158c341822d0e26085c3ea45638ad2317a13dc27b0ac615be33287008ac709ec21286730552312c04a90e3058209bc20a82bd074e377c2b1856b82e6197c313822d032115a631385639efa1bc47bf450b84f60bfe23f8a5082fb05cc012825702fa0bfc2c4427b884a28fa137c50b057a0acc160905d21c63dba131c50b04de098c13d827d20a63bfc08390aa8a17425415882bf21da438c7d943d38a160f4a192c325065241fa2aac7310501153e83c8fa50586448a2a6c1d903d604021b5c36b133e23841b889628a7704640ab4539864a0ca485d450b866232a2281c623006e21ca280cb9b173e155c56544ffa5ae027448590790572438227bc269061113ce388818488eb103423a81e885bf2dec16f8bba89bf102c140432b86560cb480f432186420c3c88244dd8ed6196226dc543264d13661b483831879135614c936e897f3e7c897848f225912ee666862b104912a664c8d9c877b35441de449b8f4225a47f644958546060497c82da891b18ac0084121868214bc0908308891310cc13882731ea9017602e805903b511f609086b5053d11de30e862f0ca111ce28f8847247234da235c03f03d9116e31f85ff1102064437081e88893102c10692291cba033c939844903b63a842fc8603042e1156398868288934aac914843b875e10e604a8b28886b02540ed4433a0fe454413c8f38885b03e411e442383b624d40f6441b881615ac14e82690cb50306060816502be3faa060cefd02c23b9a001c00301811026001896c880b000c32041bf800606fa1f3c00314b90f460018dfa81bb000c06e43cf8006381a1e6c0031cad0e8e0018e6a8743000c6eb439f8006250219dc0030f990cde0018836861b000c186421980060862191c0030a990bf60018cbc85f7000c75d42e780062952157c0030add06560018194853b000c60742998006335a140c0030c7109d60018dae84d3000c357426180064b22120c00326c908f600188948237000c08d423b80061f62116c003260d08a600191f4842f000c93042158006224a109c0030f95080e00183a083ef000c8eb41ef800648020f6c0032385044e001811283d3000c3ac41db800607ba0dec35d05022a8c915419792421bf20b1cb97172a2dc45cf8b87032e2e72099c4a5009a208c263410d800625b4233410b96da08b2083c055050e4b02010c6a50041041627d8d1e80d31dac3c7404fa3e2153c2ae8afe8007000c0278adc80c731642ab8af2809f000c2e985d7055e304a024c02d04be20b2015c6210835001e3c086968007013c001800700c601240348dd91b7233c417d8d5b0056057c2bc84f308aa06f413686ef24ad01a60038003047a15e40344063800e000c031823d07ce01a66bd83311d49018e2eb85d90481001e00181db04d207dc082812503720dbc0038da51b7247ac14e4007809e000c0ed81f7020a3a3429384fb03720dbc0038d151a0a0984311803b1961001e00181db03ee04140dc836f04d2001c1f38e4923d632ec69c800b0572345c7064007809e000c2e985d70e9e13cc37c8279042e) (ReplayFast.packedGroup 6 0x18f48fe84830a1629241778b8e85ff0af415f82711f02096c03d933b047e19cc7c2868f05923f2430f86310caa1ec44308ee1235e114c7df8de10c8a160a138c07b0d1e08fc33982bf057a10440b982ff0c4e18fc0c88269055e3f2c8c68fc50d061c8430b81f70e6e1b842ff8ee1005a09c434885090a1a3ef49ee8f608b13189c339869f050e116c75f82ac85ff08fc33982bf057a01ec7e482730b12163c5528fbf05fe1a047e5861f0f1e219c43487fb0f5e140c7b0844f1f7a00ec22388d308b214248c68fb308fa3f1217fc61f04e6176c3418fbd007617743c78fb310d21ebc43682ff068246322c4c2bd057e3f24139807b0d1e10440b985d70e421a047e585df048e1f5419e8269055e1cdc8c68fc50b1222ec7de4589a78249fc8c285891ec1179e5e687d48bbf0af415f817300f6104411f86730d0209cc3478a45172a0bbc5c580a1250e2e7c5958acb0b423f1c1d189210ac22e822ebc2bd057e3f24139823f0ce6163c2ed8fbd0bae3b8426e8fca8baf01ec25c82bd057e08fc33985db1f7a175c1418fb30bbb00ec1398fcb0de2116498186588baf09cc2eb45db8c561a0a2ebc2bf057a29145d182ef171602849438b9f16562b2c544812b16f517565c582ef1489163e94c807a89bb2c9c37784dd0fe9162628686908aff09cc1388f468ad3248410142ff8bfa3f2c17f918c88bb2e9468f42ff8662467c7b0423f85620af403d81690ede37a487c868f25564a745a78d0f03ae1a4c21490f7047e360c34f8d75094a2a141778c54847f333487a803b0c4a09cc3c788670ff602dc9c480431749011602280b680f708fc21481d305fe05cc313869b00f619cc1548263845a064431d82750d0501ee11f9229250e01ec05c847e847f0bfc03d82630d3e117404e90e3199a35d42c6839d047e0acc2c080df0afe161477b802f14a20964142865f2096012c03587790ed20b2c5a28207015e15d49018bcb0bb6418a165c1730ad108fe03d845d013a33341ce90e30b1a0bfc34f826320be160406f85891dfe00bc5288259050a197c332905300960b2c0358779235e114c11f90a10bd6480ca00820f09f629c22c4c2ff04c615fe1448a5088bb0bfc03d847f1896163c2e6800b0026175451f42ff88ba48a42eb807b05fe438c666858d013a0e7422e80df0afe0acc8348ef70c3a09fc0178a51051e16242678693232e418a2c4c07b05663bdc13f82631aea16144a290630c924f9c9018341040e16245a2457f8bae01ec17f90e3199a163422e80df21563bfc82f861d04fe00bc55f90530afe133c34985d9a32e42822bfc07b0bae3bfc17f90e3199a1634855845d01be417c55f905304fe35d42bf93190d25175e22e922905fe438c22e80f71aea01ec666858d04c6176415990690c3a294412c8283209618c432a88610ed2175c6c890631bd2176e58790648baf03dc2eb45d985fe438c22e80f71aea01ec666858d2156417c52882590afe175e43e86a08b9317e430284c28b3b428c25290a085ff117403d845f08fe19f462586730016006c04980950552172407f80fd238208342ce82c11db23ddc7b9827f14a21a74267828f045a1a4c17f8f748b3b01ec23f8c4b0126172407e820d0016470433e859d1ee117262eb80fb085201ec2e4826308fe312c6cb8093012a175c07d81db0ce60aa434e822d1c6619cc1548c4b0036004c0b98bc304ea1f541a286e302ad175e03d847f0cfa17241608c4b01260fec0808c451ef2081c67787db07c20b8459945c980f611fc625800b0cfa098c7b891c12352427c75f82590506414c3188f71006a04d630e813488ff1f4c15982c11ed111762c090270b0201ec131845f0b92175c15982c11ed23b64625867304fe004c00d82a908ba11fa2ebc07b08be160491882631ee23bfc13f80e108fe2a341c685d1951e158450c45cba3823dca2e4c07b0b960acc16085c91ed1172e03d8f71056a417c2e4d1d91895163684f82b320c1117e85582c11ef911761c3828f0b92172a17fc62f009a00bc30e878f10c2219c3b4877f0ff6117422f806b1a96223429a82ef05c611bc27d8bd124ba1ed203dc5d12452174406f807b05620af413185d721c6333487a8a5105120a1478f90c30d3e19946ba82ff0b19175e15e876f1896163c00580130b9a175603e85d38d3e03fa2e8c07b0b02409c15f82bd0ede163c7c0825b08fe173634d8c4b0ce634c404a856a80f7174491482b1057a173487190fd199a01ec2e880f71e3e187c1398f2101be2944267828f0d26465c87b45d18b9a409c2c045cd8b9a48a42e682bd057e01ec3b78c4b001647047de801b1f9209cc26785d314a21744147862f0d263efa2e9c2bd0ede0afc625800b23823ef400d827304c629441418f810c62174601d861f0caa219c43487fb0f5e111c46984fb02863d841988fca8b9b0af415f807b0ede312c00591c11f7a00ec00d8fc904e634b41318581250e1a7423f8387027a13dc7b08fcb231a3eb40158473025a347a23fd207148901ee23f922908fe409c03d447f80f6438c2c0807b05620af41318d7521fa333487a8a510b9a0a3c23f8693128635322e6ce0502e601d414180ef00e6430c3188ccb10ce1fec6c6848b21f237a49528943073e0e4a03dc2bf057a098c3b78fc9189609cc0058013012601ec2e6838d1a99173615e82bf1f92)) (q (ReplayFast.packedGroup 6 0x9f603590271c6509be3478d0f082205cc06792ab24520be46e580f9011a332413781771c6509be347841102e609c434082750e26191c490801104d22f3418b8790847f01ac03d823f0d1e343c6f792ab01ea053a11fc07b00d6163c313863f0436333408280b9047e036c16889371bd235d4137858c84e309c45ea8b4a84e30f8c1f08b5e84df041413782b320ca3bdc831848b01ce30ea137ceff21461674073848b152508fe3478173253a004466481790459086e0b980cf00221a3c9558585045a3322046c0f9011905de0678411016205e494d824102ee01740a8853a800f14540af8d3b0a561ff40028006829f1a3c687803d127610440b983d1029a17fc350410f8a723fca035c10500f601ac06f810f154a1a7c22f814f1eea3dfc30d821b1db209fc8cb8027005e172a10dc105021e1a7c22f807b00d649cc0a78f7f0c362a947ba862f1ee2037c164821b04b20a0c32a8f6f10d210543e482f084370414035810f029e1a7c22f8f712452086c7b7827d082a2e2a10dc10500d6043c23f867304361a0c390807b029e1a7c22f93cd1ee649cc7bf8f7119723d5c19786cc84370414035814f1ee248a43408e32829f0414087869f08be01ec0358aa501be0b0485090ad0c36053c8e093cd004e3bfc13f9196829f0414087869f08be01ec0358aa50582428431784cf245211fc84f842d006a314c1758134821f01ac082847f00f610440b980ff0b1e1a3c2c4927280d7043c34f810500d60b047bc810f0c4e11fc339807b0822053c76c80e70d1e08fc0b9863f032209a47bf8f6d063229820a7c105021e11fc339807b082205cc347858905ba086c698410f80f6041423f806b0582163c0878673029e3dcc34e91c10bb6002c594826f051e0b746c283b484df19cc315817304ea2484389844b08220b4410b8737091a16d45ef414f820a01ac1608f7d021e3b6413f84dd1efd043e2c7810500d60b047be847f0ce601ec16493cd1ee61874087933b1ece33b43188f850caa21848d784531eea47846f084d3029e1a0a087c10500d60b040878f7f1efa4f347b9861d1eea42dc3c788670ff6015430e8513088e009c03c410f820a01ac1608f7d00f60ee43c682831ede10542128f7f152e1bc462f406b821e01ec035810508fe19cc347823fa3923e1410dc1df1b0a09bc1da410f820a01ac82990ab0c62399403d933b1ee211fc22e909f0d1e47248e08d850082026614783b480d701ac34f810501323bfc23f867300d6189c0b9863f032201ec208810f0d26062499c85650e2e07da087c105214a01ec9af8105214201342188f710052038423f86730c4e05cc31f819100f60b4c2088269055e420c85391b90436043c851859d010e123c26388210ed90266035869f00d60a1c1dc85ff020a11fc339862702e618fc0c8807b05a604147b890a501ca01ec9af90a108fe34a48dc859d14920bac54d8a7d0a6e000c853406b820a11fc03d82d305a23dc4339841102e642ac04c8eff04fe0384014806b213e18ac2ed90ad0c36465c850864911ea06245e6848c80d73bfc07090ab04fe01ac11f90a080d7187421f8029009a01ac721877923521da459891b8847f0b2411f90a50c3a10fc070827f04564f6c85191a9103a1dec3fe87f50f921dac523824314de0bc40fe8658847f1874070827f0932362c3bd87f50ed6207c32c8561099502660828099279a427a04cc105215611fc03d82d305a23dc43398035047e42941388417214218bc22e84b701322abc2098a830156127451890a90b6234ac9428a8688bb00d421f8135085b46e48d44417806a187421f93db07721a4c85191a90506128c0438445212a1fcc3fa87ff0ed611e42f686570de242b2209c0a7026909c60828259077242847b880350c3a310c7f68515088e1fd43b584770dde42b211fc61d0592039424c8d8b0ffa1fd43e4876b103e131c11f878f0cb20bc485086eb08260ee4121828314d6425211fc4a304b20ee48dc859c811b010c216808d00b907060ab81da820b01ec0b9823f0ce61a3c1388cc9020a189c0e091c904c7077c13143b5857a255c5c542bd85d60bb453c41c18d3e189c664868f0ce610440b9863f08b60644116858502f202e2082c23f04e201ec2c78ccd020a49cc05c8e19008647240ef868f1b0a4cec93982bd0382134a082c07b047e163c13882bd011e37d42bf810522da45bc0478df51e8600b430f83b501be2a948cb9168876b3864021903105cb140c3d4876b0dde1962082c2bd047e09c4047858f1bea15fc664807b0d1e19cc208817305ca1a0c13a87130e6e191c0c88269045a4a6c0c180b901760be402185bf0f420412172c2e509050e8628f82fe85cb0af411f8271011e163c6fa857f19920b941da81790176010c22e42e584e2163c07c807b05f248a434085fd047e0b4415e808f1bea15fc25c8cc9082201740ed842d05ca0e8470742e5857a0efc3d0850b0e060b9460b8c1b1806105c96244838bfa08fc03d82bd04e2023c2c78df50afe1a3c2088acf1c32010c241450b877e1e8438e8c21182e1fc46014483890633220e0c20b038216dc5d2850998ae0bbc543448388ba0edc0f4834f061111763d0845c85ff0cc468f427180f61a3c11f8673057e0af40b9827124e63e148e4933b1f020a8c0ef81d704b610a417f86270d3e15ac11681910c76) (ReplayFast.packedGroup 6 0x48e0f4821708f60952090c68f024605a495581210a77028426986a0802f47e400b450da3be418221fc2b1057e10fc18e8f88884b3dd415a906280d33bec84380692121031e0638fef05624012063c4470fea1dac21282b1018e347a090c123169e090c123850d1582048494e80d3059220c403583f9253224946fa8ad9004514360908123169e090c123806b07f219fc2c791aa8a1703940738ed905623b6a090c123169e090c123812115824a7402c81df25561a3c208807914e600340118ad9259a13dc1e1412182462d3c121929d03be4aac347841105260e4c96683c308fa13dc134800d022a470409084a2890719bc0bfc7170321048e34782c910621044035817f024619cc34087310e6a4f040f48921090602841f88f85233a091c0088003179a14a4564448380d6048c16488310d0219cc34784110e6207a4490817f09061cd49e0828d048e1f545e682af0a522372091c17f024621dc339850b1f0a2ca4123850923b1142e091867302fe01ac15183b10d1e10440f4850b0d0501ee004807a8a171a3c35085db014221dc2fc85fd0a120d9499d8245158201e4380803f0dd229c406d8aa90a1614ba216cca5085a329a284c50d24e5132e5e686e3032111e666281fb08bb32c432c442d8ac22c1a212cff10f1e3fd20dfcccd0a65048e03583f907620ebc1518401024605fc34782c910621044212933b2392075c06b8a7300f21a84006803f008206fc6288dbd09a617f48af871b106a1422212c06b07f20ec41d782a50752048c0bf8259048e090c1228ac105a229cc03c803f008211e427d86830c321094375845d08591096121817f048e2b041228a730c3201e401f84fb0082096456c8425085911e603c8041007e00340358401082211e410586bd03b6055c2a084a3883e142223cc70114e1048e067806b080205fc103807507f20a8c208868f1276046c13083a900e60b24418893511de49cc1238ac105f2160c091445d9aba33140fd865910ce1fec2238dbb251110b62168cc503f6196443387fb088e36ec01d8fea82471c0409143ed89f60f3420f417f8d1e0b24418841100d60a3c14982470486091429d842102fe1cc4251417f80d61a3c29d843b08220a3c16882930842076c1c686a10ce602841228243048e176c0bf83ef170a3324594845d038e002c00d83ed06ca46fc29f847887db01ac1f7868f0bb61044149842103b606e40a183ed099607a21f6c68f0bb614a400184e30e3d05fe347853b0ce6176c035843b08220a3c16882930842076c1c680a1048a090c2bf83ff03d20a8c53883ed0a662aa4297817f174d0fb6050868f08221a8425c8125047a071c03583c50abe0fb45ad8ca518f2312465143ed8ba20fb45828b5d194e028c2dc43ed8ac21d845838abb15f21afc1f6455f967a298460d8c1701462a2229dc28f0486091c149853b0ce6163c1c9453b882201ac1fc828f04860b4414982a3054a0ea4200835d048a0964164883107262e3482d86f90bb612e40c489210c320f4429d8ddb1d0616c229dc06b08020f440c483f907261bac1d4853b0abe29841778c028abf46140cd8cc503f6333c03492590aa6157a2d8c2c9106210441e280df05f2376c10380b1036a009408d841f0b62066c0fd802f0b2916c66038c29184e03ac60e459d8b623ba22cac19b198a465c66744a387e2128c3ea458f8d1e0b2441884110d0215a22c6cc2f18be4e0c579453b8a7606bc56781c08b0718ac5f6457f8e620ec41ff430386060f0c38e84f08ad73d7c0b08ed68247048c2978151159113667af8ede86e313641b88c308a770ebc0d183fc83ff1c240ff8e3e8a6f1014233452b87ee100427b931a88f71b94370819085e711ec1794069911a01a43fa43b5876a2cba286cac11cb9142e29e91be89b73edc15f90988997150429444a3979a1172246cd3105b1120e164883105060e4c16c86e50dc211fe339819088f314bc20f8c91191e158457e445f864e370a22ec41105a210ec59481db0036055a229cfbb057e427221fc2b1057e347c7c74431a0d20ad47be442d885a0afc68f8fb4885b425c84e8f6f1bda4202212c4250dea1bcc84590be884b34f415f8fb90dde3eea20bc7350801105615882bf1201104e0f483c304d21ba21dac2c910621044156815107690f4613081ab033e07021dac3af03b5018e0318c5c87471cc40f4405f80be136a1a7c1d903d6040a199c3331226026a15ec59505c20af2178c173123e0f02175c02f0c3a465a169c6830e1a0642160ca6b05de0af667e8af28567248437d414d8156029c51840b7829a058405b427d879e0e8c341426f9f8603940708f4484c7191c3cc423f81462d320a6d0052012124480341058456019c134834f079e064205bd0f321de124487840998456019c0ed814d0329022e15e85d480f7005449d406b80d601ec04592731e1602dc813869f0132472205bc07b011601ac0b9858f0c4e1a3c5a791c90ce6098c664408b80d601ec11f869f016e00f407b8df51c32022c94e40b780d608fc666810500f61a3c687826f1dfe427c855802f0c3a09fc13e80b70172010c0c380071fd909f606f8aa50bb109be035823f00f6041413780b9030e1a3c68780b70086409c1598ccd057a09f42c68ef720d23f9430e800684fb01ac05c807b0d1e05cc6648179045a09f413a86470fa9))) (q (q (ReplayFast.packedGroup 6 0xa3c00485708257101423486df0fa9000e055800100d219fc34080fd081601ac39885d1074e07a423d922d0e6a027c147821704ae1f541b780030a621432034c0fd05260e341498d6101fa027c1c380690c5646cc53b828e80d303f4205806b013e10841c3843100d204ac5f686830ce20eac19a91ff08f11436055809f083e2a1c1718bda88f3027c035828f0b26068c50a8a3a866b01ac07e838708420cd434e8d61081602ac04f84d3096e077c21fc195051d0eae07e809f070e4f9c147412b80d603f403483ef0816027c2108387086217ec154828f0b26068c0cf81a7147639cc8ff8a14818f04ac3934069815602e4035806917da03f42058387013e108421883ff04b20a3c2ea81ff14760ec42c9836f0c36144c37783ab230a11e460c406980d60ffc05580b901fa102c04f8421070e10c412c8619051e17549f3859306de10ec1d5918503fe28ec1d88a1509f610fc0638069084a1a9c18f86ef0c5e194a218cd610cde1a0c147819507663bc491a43b18a1a0ac415f8f8e85eb0ec4154427f855e4972131c09f0b0107fe21882b1057e3e5209fca5b0ac2283a07ec09f01561602066ca1d05de285a055c06b0156033407f809f1bb6032c62584d109720f1407e8a5105be0fbc916827f170e2e8c5cf8b9516e21c2414b875d0b3e4b0a07ec09f00d602ac0668e1503d62ea414c80ff09a2081c2ba828f05261a4c07e85db04ad03f61c58bb0819b02ac1038575013e01ac1e280af0162068c0dd93a7019a03f407885df07de48b46b087670132292c5658b97173e2e545d181ff170d03f605580fd245a0cd207ec0ab040e15d46f4806b03761d6c95c81a3069e2e2426a80cd274e027c43d85c904a6292c19a83f302c5033603580ab034602c404f90e3015e081c1478293043a08ac033805d004a0334078853b013243ac2d38d60819b08ac033821d013e01ac3ad85c9032a0e1c2bf80b58c1a0fe2055c5d7013e01ac05a80ff1c2a498c0f584b9099e13442ef820d1cba03f406680cb179602ac39a873107e2161c0f482630be902ae04f806b07fe16945258b2b172a2e7c16f8ba3015616e456540b58bae027c03590e30bda102c72e85f30e6a1cc4340867f07e231ac9b78237274e04fc34e81e905fa11ec13182df14962cac5ca8b71173e2e0c5c385a105ea0a5c05a908e827f4e9c10685751bd2027c2c285c9027e161c2faca4b02c517ce04f85d7013a4dbc6b0825314960cd425c84d105be2e8c5958b9f1e361f8a19ac6a1066a350a2f6c5d70bbd17ae29b8d9308cd07ae0ec81eb01f9177e04f8a508bbb0ffc6b084830785176620083f70a5619fc23d82748baf175c9318e1500d6027c14782930456019c2ec820d0b9606542edcd610e62164a2ecc22b00ce087403584010e621a0433f857f042e15a41c945d7a6de027c035828f052608ac03385d50e6215fc2b845d5851e10046b085cb04ad17461c682b28b970e1c14945bf8a662b222dbc0091d5a01722d8c05d049d169e11580670e623a742c9457f80d61cc42bf45958e8a0eb41ad4593842e06522bfc22b00ce0d241c583a703d104866e781d7024114ee07c80f103b514d66e78e151bb6081c090c8890c06065204fc09f02d21a3c955853b0241114e16487310429048604f81212556022a13fc223086209fc76c82b51ded0b2634782c9106210441aac67f0d021cc4179c47b03d10bb620882d905b601642af42c780b2095203dc01300f508c65658b9f0aba2e620c7d09d21020c7c7f5409f824201ac339809f0e62063c1f88230831f01ac04f87310ce604840c782319652004c091418f824201ac04f87310d020b24418867308221a3c0f4847b0b060e642db929908760ea41f98583059220c4208868f03d211ec56c81210732063c04585830242104434781e901be033c9398aa50152085c2bf936f06de114c8c28ba10d8216520c7c06b078a16fc5bc8ac516ee3064939822b03f904a611b91ec81530b24418841103d20b7423d864704a9027e03581210b62358404f868f0876104410483ef241e2ca46988ea10b95027e09085b10d1e1a8422484b90ce61a0c2fe8619014201ac6b0829508220f141ff83a9076207a4367853505da0bcc14e86db06aa1744111809f152a28e451285a70156063c8d882c6813f0bb403583c5013e282c2ab8a34813f088c0fc85a30b26389c6ce86bb0e0a213442587d70f2e1ee409482c7015602a404f8a1b14de22d411883792601174617680b900d60f145318a69142228bc52f859f0eba02ac1b68d8912c90d561aa8a290aae2aaa179c2ed0242174437382f28ba30e54551926504d514d6347841103d2048435084490972028403583c50a6a1b6c2e885d5173e02e42eb85d91572155c59645d981462a242c98125066223fa2ebca47141a28ac05585b88bab2b145bf855716f917461aa8ad30aae2eba29ac68f082207a409080a11ac2174429a86e723d114d6347841103d20e54374920f0a6a075c8e48215234a157c1b7819b198a218c66745d1958a3b8c5bf45cb81a6076a2dbc26b042a2a8a2d8c12100d610ec20083f9076235842d885b68b7f2de41778a408b6f048404545b18d1e1044067820724e6076c02e825506a607a22c1c68f059220c4208892103d1048e164883108221a3c34081231f0915fe93280fb06a6076a2afc21704a9) (ReplayFast.packedGroup 6 0x644208869b055e07fc251407d88221a6c34f86272662036c99c807d175501a605b8bcc80c7000c34d804100d601a403182030102189c9388ae709be1ca45a7408188160204907842b05c616dc991420380c60bba034c0410116000c332804100d61a6c313800100d2080c14282dd091a0a945a7420380d6000c02080690d36343c1c882030cca0a2c12183a90582078457282b101810ea6035800300821a6c03484110cbe199434f8e550bc6189c00086730e522f7c0c842dd83ca471416e42ad855a3e1431f8ee485df0104448408183ae0004330865d0d1e4a748e4841b0102002499142e38822084c39482d8854b0a941c942e187520c1c305886e854b0a941d4847b06b50b7e5d8839283c3010457982ef1431040602081e10202158452b410180820402131c0410b01080e6fc826280c701040358f03000619948da806b00c606ec0da8e7283c3010450c82e315ad040654682e317c102de331865f0e8a24c405b83fc80d301040358f030006199403440ab84ce0a2a034c0410155018e05c804180c60104001806b00d210440678af124e61a3c313869f1b9648bc07f810108b6114c10383fc80d3000c34f869b03c2010403180ff1af2153494792971d7e312c528820d1cd208ec03441e180c6000c34f80410a9a07ec035406385be000c03586270d360b8437b8ccd040606ec0da81e100c6084a101c09d0252020c10142e18006010403582e1081607ea170c2e105bd080e32e866118d611d410183fe876308a458642e180820e6216fce5d05be0104001806b019e189c6e5869b05ba4ac457387290b050b7e0208a50857b0fdc20685d8856b3c3c2c241fb8c4e3d9433385550d0501060fd8041056a000a139cd2318f101060358041036a04a2020c2730082000c72e82b58512174a139c0412722000c0358273037646d49d38e7284e7000c331804127220e9c0fd828519e60e1c035828908160ad426893a70b0a438c39a8272856b01ac0209391056a0ffc66687351ce50ad6035804107e2000c0fd82890cc64e441d3828519e60e1c205869f21c61614139c23718d613dc2ee41fb9cba01020cdcccf03f63a6c0cd42678c7e06520ffc2af0a5d065e339819683df1d3437e417f8c7a421205bc40d03d207bc0bf4041816e000c020806b036a06ec9d28665037e29c205bc0030cca4e9459780030cbe02dc0208665074e1a7c03a80bb098a37840ff875103ce152a0ffc0b700ea010411b8c6b000619941d3828719e6438c0358e9d0cc6176205bc0030d3e4e940208665074e198c32f806b069e2e242c284d5016e0a1467990e304ce081c05880af240611e40128273056a0fe41c989310cfe07fa15ac4830c1a104a139c57f0a8d099e0018665074e0a1467990e30d3e16141a7866300d6033663582370bb102de001869f171201048da8665074e01ac5f3828b013e081c05781bb036a38ac2ba807117961c942cd80c1056202da04fc69f0b0a0d3c5c484d5236a199404f80cc83ff11ec0fb40cda74a100409487350b7d027e331865f013e0ffc30b85e6813f120c0fb85650dce095c15292aa80fb120c5e64063879e1152020c0030ba64e94001869f15aa153433283a7050e33cc14486630082008c031887f0579010623c8003008201aa031c02317620af2020c2f50ce607dc2b28b2e8007000c031807f00d60104001803d00c62c3407a807d08163a74114407d80c6177a020c00300c6010403f4071989610ec6cb80cb03b5010603180030772027c75f8c4b274a01c4004802700820ec403e91e31762093c066407d83fe187404f806300060ee452882670dd639a423b824f10ce03343fd8acb173e157422340718006018c1dc8b2100fa033402991e300e21402034c4f704e60b7a031c06300d6000c0348ccd04c702748ec82630722020a131c03d1d5a476420a8a7282a3248437c40eb80ae04ac0f4406980c6000c04f80eb23b2312c034809f14ad03ae0318003013e054430880ea82a30a3402a850c81d7098c031c00300c60e9c07580f70d4103ae9d28063074e000c03a806b02a21cd439891c114e22cbc29484e501d607a43718da30fa9054603582e107fe10349d28063074e000c03a809f0d4212e407d80f3099e47043b3891f03b60ad40a8846d0cfa0bd496c81e90b8615042948a7088db027c04d806908da328c5f18b5d194e12a4643457f89ce29c2170c2071c764e9403180031ac2378417085738ea2079c59a42e1840e38ec0018063074e1a846b08de10ece05d403a91c101e64e94039809f00d60ad4694836304ae0a3417092f707de0e4a170c09b14e216743d242b580c64e9459740eb9b2e0ad2031d39100c61a0433f86f908f22482031c09f000601cc035850d06ba4e949c883c520b6394c03192ad05c212e45f08be501d62f5a286c28d0dfe1d442b942b58a1a0ac415a839c8a1b366c15f8d2488f320c4170898c884b100460080af12710bd633d82f4882b214c114415da1f62cba08dc03d012205740a8811b0a910eae08c84f686971c7478442739476105447f82b51789099e21282b1057e3e4209fc2e7017503360ff8ced04e6099c15a904a815704fc0664003800602ac04f889081fb10ec44482f503b60d2c0f4406983fe1bbc51d40038156000404f806b01fa102c03487310d0219fc2e883a703d211ec0018335a366)) (q (ReplayFast.packedGroup 6 0x26432f80df04b2000c39a9003015e08341c383f1245a15d4901812916d60f9c6f4819b09fa3032057c73500d2333434f8003016202bc0da84ef179614cc28d84fd18e502c603b869f0b0a0d3c034869b0cc601c4066409980ee1a7c5c48585051608ac0338be71cba197c331806900e24aac26a82570d3604141ab80b70e8a19fc5fc407d815e068c058809880ef01c4034807700fa03dc3ad80ef01ea01d40398e9d01d60e1c350874d0cda21f408087670d0617f408480af03764cbc5c94109846e32dc1ff41018d1a37a43458e9d0816076c66680030e6a48b45b584fd046e31ac3aa8c7302c2055a075c06900e201dc03e80f70d4203449d3887d05bd03460dd841681970224335810880fb03dc07780f500ea01cc11a8e5d051a08ac0338e9d03b608ac033875b2556033c1cf834d1d6901de9d2828900e24aac083815d00d21a6c1448e5d0cbe198c07b800300ee1a0c3388cef00fa387c0608e3080fb1a0c337860b0ece01a407780f500e607a421286e880ef1a6c0348ccd0512197c33180030e6a1cc403e8e5d00060dac03b894c80fb19fc72e81910d462f7c70f8d9f1c7215ec71a835f00761bcc77a406980d203fc26884cf0d3e07ac9318e15175201c4955828f052629c41ae809b00f902d61068387032901f63498a710972000c0758b2f0012004c14c805d02e247045e5820d0b86138403e409b843a1cd4398867f0d0207a410b847b0faa0cd4157852880d34e94038809b09fe01a43ad816500ea01cc00180b5041a0fec3508e3b0a6e1d3433680cb097635f407e89a481970fec0658b92816b01a404d9319016a0a0c04d806915aa0e4c06882210201034605a807101360e4c1418ad51af20342087c6810985034603a8b2f14e2371437393530f4a0cca05ac06901361d6c6bc807102ca01d495582351cba0a340688859274e083c2c989130e6a02d2068c069051a01c4955816501361d6c11a80d10006006472e810b09fd03ae5978bb1210a095a068ce5d00ea01cc6c8868d01a24f9c075839f0801042e3ed8a2307063d4c6568ca2813701c426784d101f64f34079810b02ca2cbc5388175021e11ac0dc852909c61d9c3d2809a82eb059403a922d03da043a085c4cf00e601c40b285eb0216134416f4165800637fc9ae8d2682c31cd43ea84e50a61043e03a8b2f14e214bc29984e709c61cd43d285c30ece05d4199410b89a2133c034807300e24aac14686931762033e115806704ae364c2b8406980e24aac001869f0512041c27f8e5d003201a46fc80cf10b2032c0018bcb1ea603f625f849909163e8a034c2891cba197c34f8ad50a9a1a6c3318d9119de38ec023887f0ce2081c1b580690321033e001828900321a7c27f8e51176203063ed8a2306d20e0c61c409f8c5a18c431784672195026e03a807302ea026c1b14071878a000c14a8d97087601c404e90e30e520b1493982f904861eec3de87d70fd6030404f927306ba08ac06783c5000603f490a810303e210642c640fd8d1e0be4067853b03d205245e08ae9186e158461c409f9cba01c487182f901820a4c03890e324e60be4060868f043e1a7c715809e8183438c067808f0ce601d407a83b480e3030407e807124e6090c0e3839280e3498c5d486731b2e087c17a888900e207a46ed820d07261004340847a81fb0304339807300ea0a2414192731112293407e8ad507f60e4c080cd3306b503f6339888910b219f4625801b05ea4bdc6cb821f00061a7407d93cd03d201c407e81570dbe1b8c2a087d50f6a0e4c1f781ed0b860fb429790468183030414980c102024a6408080cf11de1a3c17c8e5d0876365c00180fb03b62b641d5906f2236440c18e85c6820301cc060828d0ce6293417a8d97043e040456a8571016f0d5c05b874d234d040617a8d970d3a03ec2b881e906a601c2060c6731b2e087c331865f0d3e1a6c0c880ff050e33cc17a8889179a2164597408ba1d60e4a040cb0715e62aec4798b0080fb31e40858c790806314a035ce4700d62bac57a406b86e2313a031c16102ca3baa020c10f0a720c9c821400380d60104031800300fa189c177929d169e035c89c404180d6010403e8063241e075c94e889080d701f40018081050a2d3c34f806b00c6108433291c70201020603e800300c6483c0eb929d24321994080407d8006018c313806b081601f4045843b08420bec0498081165101f6045867300c6102c001869b0c4e0104000920f03aa075c8e4863f032209a403e80b788f60d5a03ec0630116483c001806b008200040eb91c90c7e07543138673032201f404082ac80fb000c8e4863f00c60284205869b00820004332807d06462cba045c06b00c6000c31392f701030fc45f640638082022c131806300061a7c02086650406000c332806b04c61a6c313804100020a94001804104c6020434d80b700f64d1a05bc00304c61994145822b048601ac03180030d3e01041e281e10582136c6048a79151e07f453640818082022c1318041000602046fc80630d3e19940608b4f050a090c05b84fe818301ac00180410002098c313869b0cca0304152c28505ba0a9424640c1800602046fc806303c2030415f856b09b10206020808b04c6018c001869f008219940408203969e13fc1428287048602de2858a6b1f15020600180410002098c32f86270ce6) (ReplayFast.packedGroup 6 0x313200ec003056e3c6487390dd065a11c200cc0b100ea0064147822b00ce01cc00e922901be0964666808d0b0a1d6c05a83c1168a02441038649240502460018090816b4a64871408d80e601d466680b100320a3c00e80df04b2000c2678693011a02469048091056e02d2046c01900ea01cc14780f901e21a7426880b10456019c04e801d245205cc66490e3011e02347198177048e1a040b98003067a1f5439b8269045a162c18b81671806305c43a8b3c816b000c9048f2121ba3c6430f9196816301d400c828f00e6007406f8259000641c404a8076815f4044198912a812b000c6668693223a1a342678575098a081c05d804322562e9417f901081233be483a82eb20e501de83891291e5a447c30f802d232d01d603a80730032007491480df04b2000c32f828524e61a7c66690e30b0a0d3c165807702362d141038575240637a4048904d1df2416483a907720e6012c25283a48123000c15b90df21b6437478c8f21026501de001912320e24324796911d00961894a008e4309f6125c245912722422cec04886711a56452a03ac07300320074914817304b20a4c14586630cbe08ac033869f0d36086c2c290e30596025403a80771689025634f8b8904361a6c66681730006448c8389111223a025408280b7064219c42bc9120812b3fec03bc5850456019c1038e2b04cd01ce00c801d245205cc06f8259000603fc0f58101099e1a7434f8673051e1a4c0398077015e03ac5a28e330e261a0410b856880ef1a7400e922902e6092c03ac0cd1c6501ce8388f9d2252447c796861f0052465a00cc0190cca01dc00c866500e6007408081290ce601d41c5828324e62224625801b012a02c407d81db013f416c0ab40758032199403a8ec9255901d600c8665051a007406881010ce61bac039922904b2000c26793cd016a1a4c941858f1c6641c4894911d2256117c88f401980ea01cc00e922902e609640018019021603bc060875b199a032c141927321c648241788393081e0e7c9528cef013e2d148919071223a448401d848b0269032e0858019018233343ad80ef01ea01d4039801d245205cc001828d0456019c08482f1027e0e7c9528cef0d262d148919071223a436489080cb223d04fe955822b00ce1d6c2b84109829e05f2060c10b01de03d400c807500e60074914817304b2000c331865f05120a1c93990e3199a1a6c060840f073e011c06692a5027e1a0c0ee83cf05960d44084811b02922d1c9d28a2307061f6a084d12320e2444488e9121064215e2060c10b050e49cc87182890cc60064039801d04b2042408d814902c24e940604161800637fc15b8d9e818348a4331807302e6011c0604149800641bc15b90d68237000c83c82b721c10426666922902e6000c8918e2120e24444864911d06be234c3d38769008e39446f4911f161e4482023c0ef01ea364467781090236011a085c01900ea01cc00e922902e6000c2a68d79020219cc07581490eb6042c141927318964bdc444801b077e21641cf813d0602043c13890712256404419885c68217007400c815d0202052407586732452034414682430cfa2224677885902150576001854e82930a1c93985cc81d700740a480ea8203000c080815d05860aec82c415d8006235a0a4d229072503ae00e922901d504266c88cef008e19c42b24019803a05cc26880f701f603cc34e8019050604a40848b2f195605540ed891f03c504a66cb81648213007491483930031040600193588033007407b869f24520a3400c824301d72b64068c00322223e6c161906e8033007407b869f051a133c34993cd0d3a1344039922917620062066c67f0d020cf417940198456019c00182570ae217e43238d610e261c4413e92f70f4a1384035801880e32c0c6478c79182e04bc15040698e620bda00ec0690cca00740668293051e0e2c115806700e216145c492990eb613542b8407180d21994066828f0456019c149838b06ba007404e83c501be096400184cf01e203e434e8ccd0d2601c414a843b0e52023417082c50a7607a491e87bb0292400c367819b0fae0cfc5fb40cd80d20074332807781ee02c200ec0692722199403b92ab02ca00745d48e1505260a3c931838b019e005414c852a803b01a433280b100e601dc0b292ab00d24e443328003099e1a7407d93cd01e602d41c5801d07f2100412083ab259a0ef200ec7350cfe026400e8bcb09c2269205ac6650a1901de034866500ee02c672992ac80ef19cc10f80692722199403b8293051e0e2c04c8401015f377429a40998d02054203bc69d0876365c034807301f603cc0ed807707160a0c93982f5189607a400d807d8db6055a03bc56f00d101c61158067255601c4398843080e308ac03385711d52164a034c07700d201c4955809905260a3c03e858517121d6c057822b00ce13546b08257016a0d046aa40af80d233343ad822b00ce01c495580030e6a1a8410b84d5274e1a3456180b51bd20d042c384fd0786026e63b8bd718f2314c4178c4680fb01dc04c828f043a01a403892ab09a203c407c869d0136358403e936f0ba9026e1158067013629c204cc069199a01dc34f85850132198c0388003015e1a0c305866f0ce202c41c38109037606d427e81bf0a3631ca058cccd00061004068932f09fa09ca057c69b00d2333403b869f069e)))) (q (q (q (ReplayFast.packedGroup 6 0x37a404a40478c4e00cc01381731ca2015c0234095a1b2447489190c9223e022489040878066026405690e3010e01de9398033004e000c06f90711e5a44a403b8279012902b604c80272452006406f92ab00064824719802c810f009c043402da0e23cb403b861f005a3c140bb90c8813301d404c803301ee1d6c01e8027245238040394099806601d401392ab01ee1d6c01e8019010a01540934085800643649338b71052e38045c34075806603dc07a802721c604249394033804e48a400180df020200cc07f92630d3e01d403b80851a6246746ed8b44810b0264340803301fe1a7c2688027020219cc931922902e6006413a892108f6021203ac099006603fc9318129004e04040b98aa500ea312c13a8713002604aa04cc027245238cc01980ff004e040434f84d1099e0a5491480190006037c8388f2d225201dc13c8aa502e100ce01381010ce604a40b9801901921a0404c80c90d0200cc01381010ce648a400c80bb0d3a03ec07980b700aa02b438980a90b4902b633992f702461cbc0568b44816f009c080801924e602da064c0270066021e9148e328067009c0808673025205cc00c80870d0200cc04cc69f013100ce0018027010e4f3488e90711f3a00cc0809229225202ec25c84cf09a246e489084930192447c31781350196499c13b858b0a1e0344639873719723732064c67300322a9476040bb80324a6405bcebf1895026634d858924e634c40f68132810f009c00190711f3a00cc08086732452006406f86830c56189c895911d225202dc0ae84cf09a247848dc911f224218bc2498087026a03ac0c386ef013102de0018f9d20e212645ca8223181902b60b981c3038a00fc49a4099844a089c6c687fd0fea1e0c3b580ad0ca23f22038c003249a15b459581cb173901be27a841e804f009c0ba876707ea31ac05b4027804e01bc33f80bb013101be0ba8027041a10ac05d80191ac23094038806f07fe059c10692990d421d6c08180ff0b0a1a244448237196d01be0388d6102ea01bc013820d085602ec00c80c902cf134422482511496416c28040c982ea468c10680bb00324a64350875b020628cc07f85850d1235f452581bb0b0e4e9c0b14071984a35840ba806f004e0834215840b01760064001850900e20ffc06484d10d3a03dc07993cd1d7e4a5c2358c4b179613dc1a585c30a361384639905b267d01c60138175041a10ac612806f081602ec00c80c909a203dc07993cd1d7e4a5c5e5807120b6059c0cf81a71de24cfa038c18d0006416c91e8afd00e2155c6454175804e02ec38080270176006432586f882cb122c0b2416784520702064c02701761a6205bc0b70e62009c931829d0d0219fc2c180bb003207ac0f486d91242094406440b78cfe009c05d8019251e0262059c1bd1e7d009e05980b709a2083c17c93a70e6a358420780270176006400180ff0aea28cc9018de914962e5c5d08ba3149e494a093c019248e1a8205bc1270032112401380b3017602dc5258f051761049e05b8027017600640de90b8816f00648f140b3803238dc00c83970166009c05d800301be3cac88c906f0c3e00b40b38177222a46948634085872e006405980b68107007c041837306f62bda041cc19070a0e0456d40699f5641fc15c90e6804f009c07b82b501ea006425d8082804f01a434e8ad51af21a3c00c928d0d1a1d3409480bb0006037c43e84bb1d7e4a5c947867714b213fc0df81c701fa10bc2ad83fb041a2be45eb8b9503c2244c11d822f004e05d422287f3181a088c0938f6b010a4162034c06901761a82034c4d1099e01a42fc91e11762006475f80b324ca49cc62581fa80d3133c00c8ebf17964a3c07d93cd09a204a405d800300d207a40cd8bed165e1b9c05981fb872a008a0cdc67f0e6a11ec270821517de2a641cb826a8177066c34f80bb01fe0d3c5c485850d36189c00c800300d2135414e81e90426157c36d8e5d274a496c83784070a0107b64908474827f41e48979019222e36dc83c90cf04ba445a05dc13f01ea333434f8019056a020e01e809d1d7e2c3405d8229036a020a09fc1ed0d3e15340cd869b0c4e006400180690d062fb425d82130ce213fc72e802301fa04fa0f6c69f0a9a066c32e869b0c4e19fc39a87310ad24e9c0fb821f1aa613fc6c889a883c741cc89a831d220d078686690cb02ca43020cdc19b0c4e00647b286828337066c34d80190e620784205820d07ea137c63580cd17dd07860cd81e1036a1a7c04e801903c60d3c0fd41e39bf2020c0fd41e18336078434d869f056a189c63582370579078600c8cc921c60fcc164927326de4c8a0e3c8eb11f506fe0018f9f20e60ae486d4175a02e3d6c80a81751ffd066e34f854d003207ea0b3c61f02cd05f6138817900e5059e016816682e3000c5cb8b7117162e7c0b88ba282ef09b413d4175891e05920b8ccb5243610720b3c279232d059625284c708822d82044c48b0cd60224252877d161d053e2ab8c74827f479c5ca413381fe3d94760410b90ca32aa077cb2f17621a4c65540eb98f231f45a985a3019731e49548c52818331ec35f8c7c80ef41c48948f2d04f201da05bcf3f23c502c631d86e880eb133c55280748123332433990e3011e1a0c6a2817724e5023612580cc80eb0aa41538603166d01ce0398c6107ae30fa039c3e30792) (ReplayFast.packedGroup 6 0x453413c8f348123025459c88b70121025645b80951671099e2308d2881ab03544ae405980b212d2131c3011701097e25a80d50fb908d611a854884bb002c1b3424b8e82188c30f917a8487474c564423f8e8a1d3403b42378a5e47e40f542358e8a1d343a88076845f01bc0f541a58352158a06ec1b1034a0372116c251003a1c4c115806704a2093c2d8801d0026005427942278cf60edc18a830c844b315c6398a871926081c63f421d80262ca20fec21d080607f210eca9501462d92086c40903b6043406a802481cb09bc07280e71dc1086e7ce912301c63cb210bc40d04fe1ed2049c093086905360a69242842b12bc234801301b21f743d9420f9506314c1748bd683fb08fc53d40bb8aee0ddc05d8c1883873d6c0719018832f1cd4299417f97422b2c2ac8b9a816f05fc0c88565016d061615784f0809f013c0e1405b80b612ba0a4c0150309007e619822d1709001e00387010d3e007c003814924324a8c95d85e30002065c20b810082931a7c95192bb0171001e00380030291001e003801f24321a7c95d84170bc505260598133174103465fd8aca811f00647814083836e02e2003c019000d011634981fc800f007c21380d1003e083c2138215010602cc0c3800322224464795906f0292187c04780452226001c80780431c31085634f92ba841f007c05c842701a1081e06193108397072c8a9405f80be12da0cbc627032d080e00c84d283fb43ec2318cfb0c8a0d620fcc469002607e20fdc019017107e600c93f508d107be29785330a7a13aa0f6cd1f1df10616009818500b90736001930a8397459c18e909882971664556401f8296478c0a585c70296088c001801f20dd052e0f681cb029614020e5c1ef0395007e0e6801f160a0dec56e41f3a3a646942a285470c8e3d220e6c1cd1741072e0a581ca83df000c111906e83db07bc25881f3053a07b20f9c1ef09621bf414e86db0a020de41b08ae883db2fdc56e836d16f5034604180d0836706cc6028b3f07ca308a0f5c317093506ce0d98c6707d62d320d9c3dd07bd06be0d981a703b5068e0d781a303b506f60e081331831050e808912b063e441208cc1bd1fcd02d608c80b481ff404488e912b01fe4412089c1130285078610e8347084507365bd837d1595072e60b8add0aae304a0e0c1c120de403c198911a838f0474377913e838716f457e40398dba1be2018c031007200d47ad41c1864a3f9c193901e837b0cbc83f417782ee41f20ddc29d0abd02be0579070833717e43018150830341dc884831d228102360468c78822f045c1ea417d822a290a0bbd01d066245420adc40f0dba0f3a03ac07502b505d620782f282e30444557416782223a248d185c282cb05a45c289c8824b00ec092415d98ca144c2889130829f04a41d1810082672c4488c86ef223500c67cf80312025049e7d4907d058644a2092c0351ed5048e07f906c824314cc29785a909f101be27d806e823b44d48a084931f55042630e8c1f088d00463fb801081db000c07641078cfe163a081c2d1024103fe01c847281fb16bc27440fb8006072a07cc689198d03de3fb870e80971acc02540d381a6125207ac6810cfe00640008190803b08ac00e40c587de0312079c1f90af903c67f38fff05723d6a075c0fd097e44ec2498fa481bf006403f40cba26a41cc19890128083010481740c798fa31ec5a98af918ee07cc063408381060f645bd40c99496478a05dc375160902de1578548816b04740ed401b8036060465b40ad981a31ec6238c7d039a30d2054d31f0331025621e8bfc81230f1c566408d829e2be2044c6810faa0cf45e640878cca08d4340867f056502161158067043a023203bc4cb03d101d609283d280e31a3c911404b875a0c1a023c3ad05f900ce47386f90db21f52016c89d0801009e1158251003b019c10b40198032009c0b992290066012c33f8681008e3334016801d0d3e1a6c05b834f0132438c31f863d015a046a00ec02d008e012c340867f0066009c91481730032037c03a84cf09a21a7407c80f11bd20074955886f01221c4c00480a8803b1a74666868102e6000c871920902c201c45258f05003a41cc83b80770c8e085c13a827d0e22026c248907a80ef0334128407197162e7c5ca83c90eca01c45c34075805a00cc6668047004e48a400c858517120d3c94c86a1016a1354346924719f2022408d402d80663334023804b0d0219fc01381730032000c710802d0d3e1a6c05b809921c618fc31e8281012a36443888678805b011c01380190006037c89480770059011e0258033004e48a400c80f700ea4aac666808502c2046c0438107008e02b66c880899bd2022204cc56924e102260448c5307b63032043c11b199a00f4350875b0d1a4a3443e8e011bd22d1404492bd1426026a042c03300ea4aac07b803d004e006404c86a10eb64a34042404b8066009c9148087015a02dc8718e33009502de313869f24e618fc10d404b804e000c0568033199a4474043869f224641c400c80df255643640258d91223e37a40b2912080971894796834f01be18f478292032192083c12f804b173e2b2c2ae94008113000c05b82b720e641d483b8089209902de86d848b21bd02b600c8027245200cc043809900ea058407a817d0761026603a92ab020e00cc8da869f004e000c71080471b22)) (q (ReplayFast.packedGroup 6 0xe3c06a804f246202841e2825114962dec5ca8149233e01bc0be8b98809f0e3c00c80ed024605f40274123803205640a6808d027a4a1a076cc171836303456e8a6116f61d742cf806501d9035600c8acf017208141848157030e09540d28a4b247a01d4091408f8032012c9de869d0732035456780b9250e468c688808f05fa040e03a85c681ab012c00c83990c4e18ac34e80d524620284973810316f60f141ca93bd172a05fc0a482cb1e45040e00c86810c4e10cc09c81c9029903561ca84d30b8e478c5d8827303e60a5c5258139095611f424981808097006431586810c4e0a3c06a8103024e000c0259191072638cc08584cd0b8e0524139404b8c4e18ac001869d0d02006406a8103051e09642e5804b0b8e09cc21683e9029205f4538414989ae04f603a815903c6053424e81b91d15012e1158067003218ac2fc92310422028497380cf009606540048015034e04f403a81fe824f040c06a86270c561a0434e828f0456019c00c85fd0bf22cbc266812707261ba4918821101424b9c0f482b104ae069c77883b30291049e147825906820e1c719800311ba13ec1bb8321080205348c6410381aa189c14782590c561a0434e85fd0c32416c9668039071a06140818e33024e013c001817d09ad040e115806708020fe40c381790346467c0d58d5500ba040c1e841a3809e000c27d817d05b1061600c862b0c4e0a3c82d838d00720354115806704b21a0434e85fd097213340d1840123fe45f495081851d1a07b20d1c1270346467c719800309ad068e11b822f04490356313828f0456019c00c869d0bfa17e45678205053e035482d8039071a068c0ab8203034a023c0fa40d5803217f4313828f159e0a7c05c80d5036a395418b81f881ab006405c8627051e08ac033928701aa47fc0fa8b3b2541035600c84d3040a02e45678627051e1a74300823d00863c9406a81e1096d08f600c85fd0c4e0a3c567829f0c5607ac14e41e18456019c02181a9047a078415f429d84b20d3a0fcc5f90c4e1a7400c862b051e17f4567829f01724a8426981a304b206d41a741a38032081405c8acf0456019c82d92cd007207e41b0815701b6068c186425b8526001a05ec25b017901f614e807c86ef47fc1014319882207a413a833d048e3e1207cd3b3234e03e418c86a086eb037c003437380fe001a1b8c03f0be10db65af85ad191211bc650436b83d20d141f343698cca23721b3c00301d50d8e06b89c880b34f9c02c825684971a7404441ff829a3dac7cf8fab0a26347a090c1ff024107ce8f18b2f03e6292a091c24b024507d634e8ccd159e02e425c84cd09da47fc95783cd03db107c11241099f563dac7d48f9f0dde17bc084413b8692094209ccf6b1dba09e47d44127800604e409d81270a2607b20c9c1f5014a064a1b0c1e9069215c21adca7120522cba1acc64716690d4e1f08b5486a32d7462f8c9f11e6329a1a7c003247a0c8219acbff06690d3629e86450d5a1ba212dc25b17d50d2e21c8100867f101423440ab81560a4a19ad125224e44742829120812f025c242404d809a1a5214cc0d705310cce5a2925f04e1051e9cd8146865f0c5c3c843238ab641cc30f91328643306419186ef06410c96872907c864741f468f9132864344d468f907e802f34a400b42eb862a04020bbc2eb1cfa05da0d8c0b90362158a178ceeb05e23ce216cc075024505f60be82c9859213da0f6c4dd03da3cba0d2c0b900860692091c12320e6404c28391068247347c091907e827b067c09e42c7a53a0b1c16c431983aa02da00dc671237212045e5871d0035048e68f81231fcd0c5e0018074852b0a5425b430388f60e4a070cf511fb603848a44221803a095a036c0e11ec500163bf800500d903c600180f0819b103c066411f89ea047a0e6c75f0399040e0ef8102843f087c23f40998d360262082c2210209011e3a3804685ff05cc019411f823e0c0a09cc13920e504ee00182fe827344741618f9e804b04ec09c80248043008483c43158ce62f0c97b430d853204440b243079a3e3daa08dc11b224503ee3b180fa85ff41fc89582c31f5507f607581fd1f490bae17590d285f716ac39642f9814e28ba17bc31920d90bd683586f30dea460205ac0b506090bce183840f068a0f3a178c3311df10bbe00e8a768097012c5298592809340648a49079066240648a48f3320f2433c311815f00910bae7fc833120990ba617185210bc50b8e79d854685c346dc7d442dfa77615ca16ec693096609fa16bc36f268d0b4600690488497092c3a090b30c3642c2165c345075a07a2164c40d06090b16289857a85830a0c06f42bf84364f9a13dc529057613e210dc1690435035e5d580d701b61192132c3bb07821c5c184421b84f61a4c2fc8fa680434524897802122850396072821a84b7099412d8f06857b0574746923c85773ff429942b582ea0e4a159c489217e2ef478642b188160e1c21f40c9851e0322086c13902760432156c27b1e090a9e1c38ae0854b3e7488e849322410a865d281eb18210a660b48aaf13910a5e839913304f23cba14ac0d904ad0a1e1a093f684ff06248e993e684f705a434980f720360b5a13bc277254e451213bc51d1f3e125c7d24143806244ac0a19129223a492c882426f851e0e62136c5c3012909ae7a79079228e09e47994095a0f6) (ReplayFast.packedGroup 6 0x20650c8b0715f62be41038af280d7003482d40638042178439a84290032000400686810cfe054495780b90b6a112c2d5814d00c61814035873d0a460352035cc7319222d5462b80fb1919018e00c814d0d3a000407a8063168a103412582af15de1cf41a9406380063e72010c021009b003434c40218042471c0ea81d3257617a40068019000202e40a6804d0d0219fc97985ab0e6a08d46a68e0b06663e72026c021238e07640eb801900023584026862b23664afc85e817705d2055c004864f0a6d013695d804d0b8a13ec00c80b90032053400686a10d1a000c33a8367018e03b2026c5e9257609c400c814d0172471c0f8858b001a16a400182e1194e2c146488c5f16ba073409680a88043471c0f892bb0bd2006446e92f30b5248fc001827106a202042ac8c75192a326c9b38c58801b1a7c03f866502c60084031800c809331f463b856718a5003603f800d0cca2cba006c07f00420a140b1865f0cca04a434f869b0c4e00640008049001a0abc0c8821f01ee19c41e7834d0a8239dc026805b00c717a41c9405b950213fa026c20501ba02e2006c0490d360064000807f0cbe04a4044869f0c4e01340c8821f0ce219bc00682e31cee2ee454084ff199a020c297400d80320004313807f0cbe01340c8866f0ce2008410f80490d3604a404481630cca1a7c02d844f236600240068ce901f2073c2e18003072603141b5810280b704a400c80010c4e01fc32f804d03220f3c2a1866f0ce20084142821f01ee012434d808905121a7c02d85e9257602e41b38401041e026202dcbb9000214bc041805b0b861ed41ff810080b706b40d0810c809b1a6c00c800100fe197c09480891849012634f85e30d360064000807f0cbe04a40108289050a058c3328627009a0abc0c8821f0ce20f3c1a68e771502000c27f80491a22046a026c627008201fc332869f0bc629c2020c4c90a510086313869f0042178c8e381d70d36010425a804d00fe075400c92bb017217a40b18665025209f402d860b0ce602c42a390bd00d5016e313869f0042471c34d807f03aa006409480010d0602dc9798368809b19c43d284ad0d05010603f869f0042178c8e381d703aa058c32f866502521a6c3138019000209f41a680410ce21a0c05b85ab02f1010632782dd20ad00860b1807f0cbe1994094869f0d36189c00c800101fa055c0fb804d0dd2016c1578269184a39dc3908a810082000c0b780208083189c22780410b8d013609480190002189c03f865f02ae07dc07e81630cca1a7c34d823f179a19cc0828e771502054c2a08063009a333427f4063803247dc05c84fe809b04fc00184ff226e445c83c912f1e660694031835f009904fe2ff813e82a7189c2a381dd03aa07940a9801104ae02ac6fc813e820b04a400c80010c4e01fc32f815703ee08fc339869b01fa058c332869f020a0a2c6fc8e5100ae1ecc0eb920f14e601ae1b3806b004503f6313807f02521a6c00c80010cbe19c40c882af02ee1a7c0ab868300ee05e407e836882f3085412f87a482ef19c422791b3257e1a0c005852d0b5e121a0b1c01900021a6c03f865f019a04a434f862702ae1a0c0fb86710ce61b9c02d816323f64aec05c8401020104fe00184ff0236344409f41638cca2ec20b0c1570e6e1a0a0abc66f05a502660758a830366039203fc69f0c4e0584341812902ae1cbc2f186170e263e1434d8d310032000404c863d0e8a1c4403f814f27c239dc54080bd02c505860948019079e3d9437b837282af189c00c800103ee0a0449f86668253365c0018dff02ae367c09481610572316c7104157999a04a2082c21b0d36189c31e82ad04fe062415f82850a7e14f408283568293006472a41198006443a057c0af065604620a1c05d264504f628d82d882470a3406f4121a45a0e4a064c1090e221a7c3978dcd0a52032408b825a8213134c34680010d3e19fc090807702110486205840d00062d14710410985fe2cba064c4d3000214cc15d8529049a1cdc34f86f9067a1ac4064827b04ce0e4a02fc1e500bd03263018001007e10a40a883d503aa0324324835881db04240928f9e807f189c018825b01da00fc00c80df0be20a32076c627006201ea047c3ff23ee0fe203dc00300971c040de40318096037c141808f0062173c65588dd00f6012c00c862b0d3a037c01885f90506023c65593d705a2173c2078121176101ee02580190bf2037c141808f006232ac9eb82d10b9e0f540c691ff176100c602580190d3a189c30085fb00624d1c009801500a2015c102807b1cea0dbc62591ff06ee12dc8ca80ed05be08ea076c1ab020100c6047804b0c4e18ac34e8681003217e407681d503ae47646fa80310a6637942f084d3096e4f5c82d81ef04120e4a018c019000648f403a803114ce3074053810881db023c31580ed03d6048c001923d1821048e0768429011e012c00c868109f6000c0918127840a29ca091c62b0c4e38cc0a140ed811e189c31580ed000600642998e5500ea13ec0188109003201ba076c08f0c560354001807518210356001923c811f012c00c85fd011e032e1688308811f012c34e801901be0a0c2fe840f068a0d0c8ec82d103d237d41858595076e0402037cc0d014e2982027cb7b02ee32c4065404b8006006402593bd0c561a0434e86270bfa17e4047905b0072))) (q (q (ReplayFast.packedGroup 6 0x1d41f481b509ad03ee30e844680e701cc1fc80fb0541030e0018c7118a631f454180c30ebe0f8c6e9418d874e03220b3c05d02cd0616110828e830705d41644129831e04a404c831b023104a618e81d08127024c7f0410982520422089c1290225024e0948092828704a40a141818252092a0bfc129067d05ee0948360815704a405540b5825202d20bcc129059505de094835481f304a407c4171825206ba0b7c12903750226094808882db04a41d14077825201da0b3c1290abd059609485b080bb04a402e4163825209f20b0c12907cd056e09483ce82b304a419d415582520cda0a9c1290431053e09482fc829704a417341478252098209fc129045104ee0948212825704a40fb41218252076a08fcc7f150e12f4639411d8ce6045e01f8682821b003494c40a98d1a032202fc25901be292a01ec129007a06c405c80a900be4abc10140dd82520372002c3310009042614086fe820f05c45c240e181c2038c0738faa806f291425e8b96800b00dc28193c7000a1eb2082c5bb0b66382a027c7ab10d61eb401b83310d4a115c0274103801a1c02041c0830349018e3a6806280bf1d3402f40478e96011a07ec751025503ee30582f281f31d1c11340f7a462059a077c68d040503b6260801914c103a6061816d08de064c3ca88151076129c39f887881bb024c15540d78d1a035600c8a80818f0e9c02540ad8006031c056928716a602e40a688e91819032600686a0818f48a4056c0190006032463e80ad172a031c60683ff04460824907907f0d7e31ec30888571df1031e0568b9515060fbc6068b5301723a52056c0c9184a000c00680ad188e468c60680b9029a031c1b793470b96467c0ac40ad87360ffc8fb8733070e02b2064c00315060fd45a980b90192031c02081408193303474a8b94818b18ac3b940bfa55e053205bc0e3150502c612c80de815300f4792409d861e046204cc003203d019e6b08c250d06087c33882bf02d20a52020c0410d024f04006828f00ce027434e8085052646cc005800901320064054801f048e041c1b283928153312c0678100813b4f0414782932366002435092990d1a2b0c1c583410bc603ba033c0410d024f04006828f052646cc0058009217a1cd439785b5003a03d403386a1253202748e582631585019e115806700321a74269801f06c1027600c80010d424a641438918808319fc340809d016201042dd85b50132003400c80a90d4235343468a81029a3e92054c0410e6a1a042dd85b50e5e0064084409d808216bc2dd85b50e5e1cd404c8681001a006404e838d02121a846a6868d0cea03ac139409d86ba01042d785bb0b6a162c04c8019013a1a7434680030cea2a040fe409d808216ec2da872f0e6a1a04006801902121a82020c0a901321a0433f800d04b2006400080b7017e1a8406a84d3003e03140208c4b249a032404e81c5233218145da8025051e4e5402b85510241032600686810cfe0064000873102ea05440904041801a096404c80b7017e1a8400c80d50d0203240cb8041022e0a3a06ac003001a096404c80b7017e1a842668019018a2f2c95784e1051e0b441ea80c7829a303457c817b16a503168ec828e817f006434e868d000609dc05f85e3150102fe8978fa5228e359c86740b781520d7404c86810cfe003400c822b016e1a1434e868b0d1e000c04e8277078a2a0c5eb8cd918a647449cb8272816f08ac03380990d0202dc00e8647048e1c4c06240a981321a0433f8019000202a434e80bf0e8a1c4c18c80c5a5ee053a05fc0a90d3a1a04006828d0456007403380b781ea0abc02040b180320004490843681530264054800d0032021c6a6827718f6238c0a6922d1ea502a6006801900061a8488b8f9b0d1a05349578a80814f0c9437780688133006405c85bb199a14cc666867f001a0064000868102a202e491685bb040a06d40218025013a3c9403c86051426029c04c827a814f003412d409d803200040b04099810606a41738155072502462d1814a810730540018e390122020c1624091813a020c1ce8e39013a020c1e58e1b014e06dc041857b0076103420580991c4247bc3d5886b06721c8404840a7813a020c1e5857b01320e7401d80031c72386c71a8519063a47bc16687ab092221ac716833908861c8c710409984b2037c478408381061d448da86f8810711340f381d90ea2149429385490bca2cba040ce530df21b6436b86a10062087a035c745003a04ea031c3450591013e35286aa803f104433f86810032000434e8319047e035c0b4933b05320d8c0b282470306007c1f980f50e6a0fc435681468093018c0108049184a4afc01f8d61043e133425c80190006013c112923d010604040dc8416809f4afc01f86830ce248c472a8a151f5604749204049a57e00640318d61004200fc341800d02b6000c0249219246202841c686111caa3a3412882bd230a0c8c525804e80930084031806b007e0064266869d097208940248c590aa60202024c6830ce230946b0821f0002055c25c8049150a31c464480a707c64c443af8dbf017e00445ec404980064afc25c804915062a441f187151516457c05c82a507fa1ed408f821680930894001858b0402030c0248c7d014e03a43c387971026127c250851506da0f840cc40498402000c1f193110ebe374c024915f0299) (ReplayFast.packedGroup 6 0x1a618983291fd1015604c8119062204a2019c8e31f3500b60518a62801f02b4046802d0c56112c8ff91b3001e02c434f8032805b18ac046844f01621a7c9e68003005a486414980b306fe0342016c62b011a113c22580b1239a1a7c9e680d300d216d444792af25ce02f40e98055012a00b2034c00318f631f460686bf012a01a2069c0ad07310236058869f011a416c13940c786ca46b205ec003031607145a940b1809a008413940939f463b747d48fa11f5604e430d878f23761d5a043c00d052500be04981ca805300bc11c8f0100523dca010c0210bc5013e347868d16dd012e0768c168077000c002402b80ae021a002d1490076406483c83310c460014897804b009e02c479980bd02be00aa058c0b1009d00ae0158aed221611f48a1404f800a44bc01d9019074241e2025c005225e41e401d90190a2e445c9ff803b2032445c83c8517000a44bc198890501623cca002c005009637e48a386ef01be00ec80c907906623064311851704b20e2c28187ab009e21ac8a193bf1a31012e002803b1bf2012a002cf330076406483c8005001a451a002c15f0a2e001201dcce501a644bc83c800d04661ff43d7803b228e031c88b84592291031e83c800d228e037489780c7219e0b0479984dd2291031e897803b0c62031c8a440dd84b2037c13540d39a2645242888d572289031e8978d1301f61bbc2e040ab952228c45468a6114f22a3c35f80f2813f0be45a9409d8032007c05c814d00063e6a04ac04117d9024e193809c80ef189c1494011801a1a3c35080190002024c008882b0e0200c41c680768023004400c8001006700cc0394093803200040cd40118d1e1a8404a86030bf6182c339801102d2075c10185e50d1e1a84049816904060ddc024409580320004350810300620542049c68f0d42006400080330ce6040c018868280ef0b1c339815080e71004138800300e300640a692fc804f00fc033401d803a096406f800d1495007612c807104b2007403b8421004e024c966807302ce0ebc17640938286024c09d4027804e007c116409383be07743a3809305b501de12c8374803b096403b805f003a01ce37c8e53259a01ca03bc25900fd019619682f6803b096403f842903a6096402f801d04a2093c3018013002a0aac132401d84b2017c214820d03a64a1c91880df0006034c00e8255002a09948e582c90222497c032826c803b096402f8429041a075c943923101be000c36c8643003a47f416d80f90e26019407b809480cb096406f813700ee01947968ef9058622fa013c25102ca384c013402f806a00bc01d8ed881231a9c18f8eec8117022c0488aba812f025c1ae91f70175026e871867d043e18ac0754097801a0d743804091825a04c456e408b825a04bc59e40058c3609e4002403d803200f2043c051096d020e25a81e50a9501b60e180e700d901de16780911562164455a405b859205e40a74055a32209ba01ec01f017100de00c80010f9d007e01e8055036e06e400f807705d6020c305805b0c16015408a803d034206b400f8037012e493418080dd19a202aa041c5bb176a493412e8c4a80ef01dc01e8055034206b40db81b90b76007c01b80970106021c94d91db0156054c0f281550201021e8e9919e810701dc01e80550b76007c305870d0dbe1adc041924d04ba0aaa041d1d3268501de01e8055036e06e42d9801f0a460414305929b00b70aa40804055806e000c006804a807b007c01b80970032000401e8087001a0a34149805500b6033c063817680b7022c0e2403d806e025c00c800d051a0dc4149401f821a025c957801f040500de01e83f3006e020c04b8019245a1a0433f800d00b605b4001869d0d1e4bdc27f80a717d1016e0008302807b00dc02d81c50e5e020c00c8001245a1a0433f800d007a1a84087929907260404175830119cd00f6000869d056900de041805b012e0064000922d255e1a0433f8041159e4bac01e808b07e61cc403b80030d3a1a3c01b8a1309fa026a03bc07703060cba045c09700824bac00c8acf245a093414d927727c205ac13a841f00060cd201ec09700320814006867f0d02000495785b30e6a1cbc905808b0192058c03b8175007a134c1b181848117000c346869d0d1e2dd4540811a8107003437c88e70db203d202dc097003248b402d80830356067c0a3812101de027c006808a813f0484077838b001a0a3c02e809e8107025c041815902bb00341474159812e00649a380411ce903be02993468107025c0778285050600649169191072646b41a3831501060402077c097050a016c1c586f9049a1b6c2dd81ad034239d40ac405b8032079404b92af0106003402d80ef09a6007c06c9347051e02140bd80cf0e5e464a02dc67f03ca075c94c86a101ba1a3402d409786ea48b4040c38f07321b7403f86f880e7009c3238255043a0bb201bc69d00e600da03ec00300d100de338868d09022964009800b242246e400c80790d361a34345868f003213fc54080371a360a4c1538400806f094c02f8037172901ce338801900021a0439a80c900061a343e7848114b2025c9088bc90016114413b845102ba31ca01cc0190002013434e80b90d3e08145678ccd0df200fc38092cd007202040a88a73059219fc0b78733051e0ef403e806701060ddc039416f82de017c0018b7b1746)) (q (ReplayFast.packedGroup 6 0x2c003800d000a0dd4091856f001e1a7400282d5013a021456c400b800e037c0038019024e001c001800d000a0a3401f93cd0015001e01d8007000a1a7c149400f800a080c90c804906ee01ca005c69d0406002c270867116ce1e945e5868305f6004c04280ce8017001410192190032002c0618bed029a025c011400b8d3e006400280bf020600cc63d4001803200141b9800500020114346801121f61b9c0058085001d00460c480148017001400080a90089000600580190002005432481890d264f9c15f868d01b619cc04481170c9e19cc0028c250d06041c06580768017006c0058057003a003400c800510fa007c00a81890d26004454b8f3d23a60b7413f82bf018a4ce415193471bca29c200fc019000202640b6400b801a002a00ec00d000a007400d801f03120a4200fd3d71b2601e200ec01b0d3a00740b6800e803b1b8c00c80010302045c3398005001a1b9c15f828c8037037c0034015800a00341464011801a0184002801900020a4c8ec893d000a01ea007c15b022d002600280090d3e4f340598087002100260108005002a003c006804b001100560028ce500a9004602a8b7a800f0014003400b800a0a4a004c70105ea00bc60c40058022006c00f80191ac23094004867321c62224625800b0006007400a809b000a0354105936d181a2a0c8ec811300c5007600d801f023a00260128ccd0036007c6128d61004a18ac01b80190002055c008801d279a0574004817a804b000c00d8019005600b434e8027004a01d4567805b015d009e00e801b003e000c013800d064609640df808d00fa049450a84fb088e1fd43b580a70cb100b6013802b0036007c0018019000a00b403e80a901824d5c9b68a14805b006c0128047015d00ae0138c190036007c001801d003209640158025037e01f4868802c8057006c00f8c25003200740158031159e081414f8a7302b900c60138c1900060034053402d80de0c1a015c0271832006c00f801d001a000c19181870032096405182d900de434402190e720fe052415b80fe804f007400680030646006c00f8c251ac200440c3801904b200e41c5800904ae05749a382d1061201d416c806f0085004600d801f00222d3c3398026802300ac00e800d00320a0c0868011018d00ae0b486730036007c013c11702190056339867d1112193a004c027002a004c004801b003e0074612815d053e01840158bcb005a47040068019000600140758093181a02dc0a2402d8056006c101820b06ee01242f2402b803a009c0ae82450492006c00f8d610d1a019c0188058804f0144029801b004e082c9508121048205c41a5402780ae014c00d801f001a009c699804d1669009e08b86710d3a00ac101401b8032000400d86810cfe0074020802d0d3a009c00681510726017446e402d8282006405c80c90d1a000c002814d023e022c7ad4027805a006e00e8019006a01cc1c68387003600f401382d706b5009e00e815d006a01cc1c3801b0d3a009c101403d8d3a007431593cd02ba019c101401b803a01cc1c38019000202846b0801b0c564f348e0815705de057200dc003003200d434e801d001a309403983871e7a48c41ff801b071a02e412c814d015a3e7c7d58a15006205f40278bed038e3e6416b809101e100d600e800d003209641ae803d00ca07ec034840104e201ac1c58003000a44748948f9d006a12640558d5900bd01ae006801904b20324086868d0006001488e91291f3a4d5c01a81351ab218bc86493e7223d01a600e8065071a03240c6868d00d1019600185e904e21004038405fa1920a0c072403d8c56003434186890d4100b64a5801d071a00a60208a70803b020400e85e9005a0074006800301020064000869d2462017c0148ba1072a05dc9738e55007e2fb4053402d803a0204050806b02b600b434e923102da045a016c021003b01b40018005012a00b400e8394805b037c03f8095013e00640368003011e0d241a0815b022e00f400f816d056604e4032802c813f01fc02f809580fe0064000803f012a19fc0a891e2812b00fc341815b1b621402047c69d000901e602b817e80db035425c80a880c70014178806d01c603841988f6a808f01d40e080050292006456780b900c6011c997812b01ae1a82034c0d50009013e7cf8fa91dba13747d54029a5ce08449d98029003248c41e2858b148a2dec5958f1d172e2e54052809503322e743cd85a90b56221c5cc8ba30d8a1852014d28707de00a400892f680534a1c1fa83ef011e01a4943823109f600e41f7800304121bac1c480df009e00340148ce5007203c4006808d01be000c03e8075158a0b9494a4029805206fc046832308b901a69739219071247fc104928707de3a34027831716f5013e0b08305009e02d2016c09f129e00b202ed1d31a5214f4066827504ce2b44085402f839600bc757405582520154193806880873d6c7d5851f1f3d00960d481b70bca06a40ce807900ba06d40b980d10086009405e803901a5034605e80d100f20a140d48283029643ac01c839281a7034c1c94079803206740d4804301ba04fc03c40dd82ba0342069d3b90485007600e838e81a300e40d481b508520e6205ec1b5250d0196032918a81631b640844095897a0252027c019009d028e801813c81331d1407e40958b2e03a2046c0030649) (q (ReplayFast.packedGroup 2 0xe003868d0002002c25b80d9139200ec34f8019000a000c37f923b01621b7412b828d06e5000e01d8005000e1a34000800b096e075c90784cd0d3e0064007800319ca002400b8b2e8007000c05d91132232446c795813324da1372007c03b000a001c06c869f00324d1c03d400b8ce2045c01d40078076) (ReplayFast.packedGroup 1 0xc25c8001000a003469986ff00121a3479e80068013002406a80028013000c25c8020800f020c5974003800e00ec0018019000a040c266802906e5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31216 : (runProg 6 (evenMask 217) (s31216,get4 s31216 0) p31216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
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
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h118 h120 h122 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31216 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,Z7069,(R u1 Z3 1)⟩,⟨(R u15 Z766 15),Z4714,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5531 u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2529 113),Z6298,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3874,(R Z7215 u82 82),(R (R Z193 u76 76) u100 100)⟩,⟨Z990,Z4857,Z990,Z990⟩,⟨(R Z1918 u102 102),(R (R Z5762 u36 36) u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u120 (R u118 Z2790 118) 120),Z6544,(R u120 (R u118 Z2790 118) 120),(R u120 (R u118 Z2790 118) 120)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4120 u76 76),(R Z7485 u122 122),(R Z403 u88 88)⟩,⟨Z1274,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1274,Z1274⟩,⟨(R u44 Z2139 44),Z5988,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),(R Z6754 u82 82),(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u79 Z658 79),Z4490,(R Z7831 u122 122),(R u79 Z658 79)⟩,⟨Z1412,Z5236,Z1412,Z1412⟩,⟨Z2342,Z6144,Z2342,Z2342⟩,⟨Z3359,Z6921,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,Z7095,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4745 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1644,(R (R Z5554 u90 90) u102 102),Z1644,Z1644⟩,⟨(R u49 Z2549 49),(R Z6358 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z256,Z3992,(R Z7239 u82 82),Z256⟩,⟨Z1049,Z4881,Z1049,Z1049⟩,⟨(R Z1950 u54 54),(R (R Z5782 u36 36) u100 100),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R u120 (R Z2910 u88 88) 120) u128 128),(R Z6598 u122 122),(R (R u120 (R Z2910 u88 88) 120) u128 128),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z452 65),Z4184,(R Z7514 u88 88),(R u65 Z452 65)⟩,⟨Z1299,(R Z5047 u76 76),Z1299,Z1299⟩,⟨Z2167,(R Z6036 u82 82),Z2167,Z2167⟩,⟨Z3177,Z6783,Z3177,Z3177⟩⟩,⟨⟨Z704,Z4548,Z704,Z704⟩,⟨Z1468,(R (R Z5275 u36 36) u100 100),Z1468,Z1468⟩,⟨Z2363,(R (R Z6180 u82 82) u88 88),Z2363,Z2363⟩,⟨Z3462,(R Z6950 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3738,Z7148,(R u65 Z65 65)⟩,⟨Z941,(R Z4770 u90 90),Z941,Z941⟩,⟨(R Z1733 u36 36),Z5656,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2632 113),Z6408,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4026,(R Z7293 u88 88),(R u15 Z308 15)⟩,⟨(R u22 Z1090 22),(R Z4917 u76 76),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2045,(R Z5812 u102 102),Z2045,Z2045⟩,⟨Z2980,(R Z6670 u122 122),Z2980,Z2980⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4356,(R (R Z7545 u88 88) u122 122),(R (R Z508 u76 76) u90 90)⟩,⟨Z1369,(R Z5114 u90 90),Z1369,Z1369⟩,⟨Z2231,Z6076,Z2231,Z2231⟩,⟨(R u63 Z3239 63),(R Z6828 u122 122),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z720,(R (R Z4588 u36 36) u100 100),Z720,Z720⟩,⟨Z1497,(R Z5430 u90 90),Z1497,Z1497⟩,⟨Z2397,(R Z6208 u82 82),Z2397,Z2397⟩,⟨Z3538,Z6984,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R Z7192 u82 82),(R u65 Z130 65)⟩,⟨Z974,(R (R (R Z4816 u36 36) u90 90) u100 100),Z974,Z974⟩,⟨Z1808,(R (R Z5716 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u120 Z2684 120),Z6482,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z365,(R Z4078 u76 76),(R Z7404 u88 88),Z365⟩,⟨(R u22 Z1184 22),(R (R Z4973 u76 76) u90 90),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2108,Z5890,Z2108,Z2108⟩,⟨(R u127 Z3057 127),Z6720,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4422,(R Z7622 u122 122),(R u44 Z581 44)⟩,⟨Z1396,(R Z5159 u102 102),Z1396,Z1396⟩,⟨(R u44 Z2261 44),Z6110,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3270 63),Z6890,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4644,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u22 Z1514 22),(R (R Z5469 u36 36) u100 100),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2495,Z6244,Z2495,Z2495⟩,⟨Z3594,(R Z7035 u122 122),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,Z7078,(R u65 Z19 65)⟩,⟨(R u79 Z787 79),Z4732,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5540 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),Z6312,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3879,(R Z7219 u82 82),(R u1 Z213 1)⟩,⟨Z1016,(R (R Z4862 u36 36) u100 100),Z1016,Z1016⟩,⟨Z1923,(R (R Z5767 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6555,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4136 u90 90),(R Z7493 u88 88),(R u1 Z414 1)⟩,⟨(R Z1285 u90 90),(R (R Z5022 u76 76) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2144,Z6000,Z2144,Z2144⟩,⟨(R u63 Z3128 63),(R Z6760 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z688,Z4506,Z688,Z688⟩,⟨Z1427,Z5256,Z1427,Z1427⟩,⟨Z2347,Z6155,Z2347,Z2347⟩,⟨Z3395,Z6933,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3697,Z7100,(R u1 Z36 1)⟩,⟨Z888,(R Z4750 u76 76),Z888,Z888⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z5571 u90 90),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u113 Z2570 113),(R Z6364 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u22 Z264 22),Z4000,(R Z7244 u82 82),(R u22 Z264 22)⟩,⟨(R Z1071 u86 86),Z4892,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2002,(R Z5789 u102 102),Z2002,Z2002⟩,⟨(R u49 Z2929 49),Z6616,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z465,Z4206,(R Z7519 u88 88),Z465⟩,⟨Z1304,(R Z5053 u76 76),Z1304,Z1304⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6048 u88 88),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R Z3201 u54 54),(R Z6793 u88 88),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z708,(R (R Z4558 u36 36) u100 100),Z708,Z708⟩,⟨Z1478,Z5290,Z1478,Z1478⟩,⟨Z2375,(R Z6188 u82 82),Z2375,Z2375⟩,⟨Z3489,(R Z6956 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R Z7171 u122 122),Z88⟩,⟨Z951,Z4776,Z951,Z951⟩,⟨Z1737,(R (R Z5668 u36 36) u100 100),Z1737,Z1737⟩,⟨(R u113 Z2636 113),Z6416,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4034,(R Z7309 u88 88),(R u15 Z320 15)⟩,⟨Z1129,(R Z4926 u76 76),Z1129,Z1129⟩,⟨(R (R Z2055 u36 36) u56 56),Z5831,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨Z2989,Z6692,Z2989,Z2989⟩⟩,⟨⟨Z512,(R Z4378 u90 90),(R (R Z7551 u88 88) u122 122),Z512⟩,⟨Z1376,Z5137,Z1376,Z1376⟩,⟨(R Z2238 u108 108),Z6088,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3255 127),(R Z6838 u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4596 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u22 Z1502 22),(R (R Z5444 u36 36) u100 100),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2401,(R Z6218 u82 82),Z2401,Z2401⟩,⟨Z3551,Z6989,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3800,(R Z7199 u82 82),(R Z163 u36 36)⟩,⟨Z978,(R Z4822 u90 90),Z978,Z978⟩,⟨(R Z1815 u100 100),Z5727,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2700,Z6494,Z2700,Z2700⟩⟩,⟨⟨Z377,(R (R Z4086 u76 76) u102 102),Z7419,Z377⟩,⟨Z1190,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1190,Z1190⟩,⟨Z2115,Z5958,Z2115,Z2115⟩,⟨Z3068,Z6733,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4432 u36 36) u100 100),Z7688,(R u15 Z619 15)⟩,⟨Z1400,(R Z5164 u102 102),Z1400,Z1400⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6118,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3318,(R Z6902 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z753 79),Z4660,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u22 Z1518 22),(R Z5479 u102 102),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6254,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3615,(R Z7040 u82 82),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R Z7084 u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z794 79),(R (R Z4737 u76 76) u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5544 u36 36) u90 90) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z6328,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3884,(R Z7224 u82 82),(R u65 Z227 65)⟩,⟨(R Z1021 u88 88),(R (R Z4867 u36 36) u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1929,(R (R Z5772 u36 36) u100 100),Z1929,Z1929⟩,⟨(R u127 Z2846 127),Z6560,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4150 u36 36) u100 100),(R Z7501 u88 88),(R u65 Z434 65)⟩,⟨Z1291,(R (R Z5027 u76 76) u102 102),Z1291,Z1291⟩,⟨(R u44 Z2148 44),(R Z6026 u122 122),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3153 127),(R Z6765 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z692,(R Z4518 u102 102),Z692,Z692⟩,⟨(R Z1442 u90 90),Z5264,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2352,(R Z6166 u122 122),Z2352,Z2352⟩,⟨Z3418,Z6937,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3704,Z7118,(R u1 Z40 1)⟩,⟨Z925,(R (R Z4758 u36 36) u100 100),Z925,Z925⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5599 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6374 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z284,(R (R Z4012 u36 36) u100 100),(R Z7254 u82 82),Z284⟩,⟨(R u22 Z1077 22),Z4897,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2024,(R Z5797 u102 102),Z2024,Z2024⟩,⟨(R u113 Z2955 113),(R Z6627 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z478,Z4232,(R Z7527 u88 88),Z478⟩,⟨Z1308,(R Z5088 u90 90),Z1308,Z1308⟩,⟨(R Z2187 u122 122),Z6062,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u118 Z3212 118),(R Z6798 u88 88),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z712,(R (R Z4568 u36 36) u100 100),Z712,Z712⟩,⟨Z1482,Z5308,Z1482,Z1482⟩,⟨Z2381,(R Z6195 u82 82),Z2381,Z2381⟩,⟨Z3498,(R Z6970 u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R Z7176 u82 82),(R u65 Z115 65)⟩,⟨Z965,Z4802,Z965,Z965⟩,⟨(R Z1763 u102 102),Z5688,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6438,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨(R u79 Z335 79),Z4046,(R Z7317 u88 88),(R u79 Z335 79)⟩,⟨Z1167,(R Z4935 u76 76),Z1167,Z1167⟩,⟨(R u120 Z2076 120),Z5845,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u63 Z3024 63),(R Z6706 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4384 u36 36) u90 90) u100 100),(R (R Z7565 u88 88) u122 122),(R u79 Z555 79)⟩,⟨Z1383,Z5147,Z1383,Z1383⟩,⟨(R u44 Z2245 44),(R Z6098 u122 122),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3259 127),(R Z6868 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4606 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1506,Z5459,Z1506,Z1506⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6223 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3566,(R Z7000 u122 122),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3847,(R (R Z7204 u82 82) u88 88),(R Z167 u36 36)⟩,⟨Z982,Z4834,Z982,Z982⟩,⟨Z1874,(R (R (R Z5753 u36 36) u100 100) u102 102),Z1874,Z1874⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6512,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z383,(R Z4096 u76 76),Z7426,Z383⟩,⟨(R Z1207 u56 56),(R (R Z4993 u76 76) u102 102),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2130,(R Z5964 u82 82),Z2130,Z2130⟩,⟨Z3086,Z6737,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z631 15),Z4462,Z7697,(R u15 Z631 15)⟩,⟨Z1404,(R (R Z5212 u36 36) u100 100),Z1404,Z1404⟩,⟨Z2303,Z6126,Z2303,Z2303⟩,⟨Z3324,(R Z6906 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z758,Z4680,Z758,Z758⟩,⟨Z1530,Z5504,Z1530,Z1530⟩,⟨(R u49 Z2516 49),Z6270,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3620,(R Z7044 u82 82),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,(R Z7088 u88 88),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1627,(R (R (R Z5549 u36 36) u90 90) u100 100),Z1627,Z1627⟩,⟨Z2541,(R Z6348 u122 122),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z239 65),(R Z3976 u76 76),(R Z7231 u82 82),(R u65 Z239 65)⟩,⟨(R u22 Z1027 22),(R Z4875 u102 102),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1937,(R (R Z5777 u36 36) u100 100),Z1937,Z1937⟩,⟨(R u127 Z2852 127),Z6572,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4168,(R Z7509 u88 88),(R u65 Z446 65)⟩,⟨Z1295,(R Z5034 u76 76),Z1295,Z1295⟩,⟨Z2153,Z6031,Z2153,Z2153⟩,⟨(R u127 Z3164 127),(R Z6779 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z696,Z4530,Z696,Z696⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5270 u36 36) u100 100),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2358,(R Z6172 u82 82),Z2358,Z2358⟩,⟨Z3455,(R Z6946 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3729,Z7133,(R u1 Z44 1)⟩,⟨Z935,Z4764,Z935,Z935⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5615 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),(R (R Z6398 u88 88) u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4018,(R Z7275 u82 82),(R (R Z297 u86 86) u102 102)⟩,⟨(R u22 Z1082 22),(R Z4904 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2030,(R Z5806 u102 102),Z2030,Z2030⟩,⟨Z2966,Z6660,Z2966,Z2966⟩⟩,⟨⟨Z492,(R Z4336 u102 102),(R (R Z7538 u88 88) u122 122),Z492⟩,⟨Z1357,(R Z5103 u90 90),Z1357,Z1357⟩,⟨(R u44 Z2197 44),Z6068,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3232 63),(R (R Z6805 u88 88) u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z716,(R (R Z4576 u36 36) u100 100),Z716,Z716⟩,⟨Z1493,(R Z5420 u90 90),Z1493,Z1493⟩,⟨Z2390,(R Z6200 u82 82),Z2390,Z2390⟩,⟨Z3528,Z6979,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R (R Z7188 u82 82) u88 88),(R u65 Z126 65)⟩,⟨Z970,Z4809,Z970,Z970⟩,⟨(R Z1786 u36 36),(R (R Z5711 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z6448 u122 122),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4068 u76 76) u90 90),(R Z7400 u88 88),(R u79 Z344 79)⟩,⟨(R Z1177 u88 88),(R (R Z4966 u76 76) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2096,Z5858,Z2096,Z2096⟩,⟨(R u127 Z3049 127),(R Z6714 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z568,(R Z4402 u90 90),(R Z7596 u122 122),Z568⟩,⟨Z1392,(R (R Z5152 u36 36) u100 100),Z1392,Z1392⟩,⟨(R u44 Z2252 44),(R Z6103 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R (R u127 Z3263 127) u128 128),Z6886,(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨(R u79 Z745 79),Z4622,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1510,(R (R Z5465 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6232 u82 82) u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3578,Z7013,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3861,(R (R Z7208 u82 82) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z986,(R (R Z4849 u36 36) u100 100),Z986,Z986⟩,⟨Z1894,(R (R (R Z5757 u36 36) u100 100) u102 102),Z1894,Z1894⟩,⟨(R u113 Z2743 113),(R Z6532 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z394,(R Z4106 u76 76),Z7436,Z394⟩,⟨Z1248,(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),Z1248,Z1248⟩,⟨Z2135,(R Z5974 u88 88),Z2135,Z2135⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R Z6750 u82 82) u88 88),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4476 u36 36) u100 100),(R Z7758 u122 122),(R u79 Z647 79)⟩,⟨Z1408,(R Z5224 u90 90),Z1408,Z1408⟩,⟨Z2326,Z6134,Z2326,Z2326⟩,⟨Z3351,(R Z6910 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z762 15),Z4696,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5514 u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2525 113),(R Z6290 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3637,(R Z7054 u88 88),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,Z7070,(R u1 Z5 1)⟩,⟨(R u15 Z767 15),Z4716,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5532 u36 36) u90 90) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),Z6302,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z194,Z3875,(R Z7216 u82 82),Z194⟩,⟨Z1004,(R (R (R Z4859 u36 36) u100 100) u102 102),Z1004,Z1004⟩,⟨(R Z1919 u102 102),(R (R Z5763 u36 36) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 (R (R Z2804 u86 86) u102 102) 118),Z6546,(R u118 (R (R Z2804 u86 86) u102 102) 118),(R u118 (R (R Z2804 u86 86) u102 102) 118)⟩⟩,⟨⟨(R Z404 u88 88),Z4122,(R Z7489 u88 88),(R Z404 u88 88)⟩,⟨Z1280,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1280,Z1280⟩,⟨(R u44 Z2140 44),Z5990,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3124,(R Z6755 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z660 79),Z4494,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1413,(R (R Z5237 u36 36) u100 100),Z1413,Z1413⟩,⟨Z2343,Z6146,Z2343,Z2343⟩,⟨Z3380,Z6929,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3692,Z7096,(R u65 Z32 65)⟩,⟨(R u22 Z875 22),(R Z4746 u76 76),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R Z1653 u88 88),(R (R Z5558 u90 90) u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2550 49),(R Z6360 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u22 Z261 22),(R Z3994 u90 90),(R Z7240 u82 82),(R u22 Z261 22)⟩,⟨Z1063,Z4882,Z1063,Z1063⟩,⟨Z1977,(R (R Z5784 u36 36) u100 100),Z1977,Z1977⟩,⟨Z2912,(R Z6599 u122 122),Z2912,Z2912⟩⟩,⟨⟨Z455,Z4186,(R Z7515 u88 88),Z455⟩,⟨Z1301,(R Z5049 u76 76),Z1301,Z1301⟩,⟨Z2169,Z6040,Z2169,Z2169⟩,⟨Z3196,Z6784,Z3196,Z3196⟩⟩,⟨⟨Z705,Z4550,Z705,Z705⟩,⟨Z1469,(R (R Z5276 u36 36) u100 100),Z1469,Z1469⟩,⟨Z2364,(R Z6182 u82 82),Z2364,Z2364⟩,⟨Z3465,(R Z6951 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R Z7157 u122 122),(R u65 Z66 65)⟩,⟨Z948,Z4773,Z948,Z948⟩,⟨(R Z1734 u36 36),Z5661,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2633 113),Z6410,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4028,Z7296,(R u15 Z309 15)⟩,⟨(R u22 Z1093 22),(R Z4920 u76 76),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R (R Z2051 u36 36) u56 56),Z5824,(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,⟨Z2981,(R Z6671 u122 122),Z2981,Z2981⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4364,(R Z7546 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1370,Z5127,Z1370,Z1370⟩,⟨Z2235,Z6078,Z2235,Z2235⟩,⟨(R u63 Z3247 63),Z6829,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z721,(R Z4590 u102 102),Z721,Z721⟩,⟨Z1499,(R (R Z5433 u36 36) u100 100),Z1499,Z1499⟩,⟨(R Z2398 u102 102),(R Z6210 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3540,Z6985,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z141,Z3794,(R Z7193 u82 82),Z141⟩,⟨Z975,(R (R Z4817 u90 90) u102 102),Z975,Z975⟩,⟨(R Z1812 u100 100),(R Z5719 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u120 Z2686 120),(R Z6490 u122 122),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z366,(R Z4080 u76 76),(R Z7407 u88 88),Z366⟩,⟨(R u22 Z1185 22),(R (R Z4975 u76 76) u90 90),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2110,Z5902,Z2110,Z2110⟩,⟨(R u127 Z3061 127),Z6721,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u44 Z583 44),Z4426,(R Z7631 u122 122),(R u44 Z583 44)⟩,⟨Z1397,(R Z5160 u102 102),Z1397,Z1397⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6112,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3271 63),Z6894,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4646,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u22 Z1515 22),(R (R Z5471 u36 36) u100 100),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6246,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3595,(R Z7037 u82 82),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R Z7081 u122 122),(R u65 Z20 65)⟩,⟨(R u79 Z788 79),(R Z4733 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5541 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),Z6314,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3880,(R Z7220 u82 82),(R u65 Z221 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4863 u36 36) u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1925,(R (R Z5768 u36 36) u100 100),Z1925,Z1925⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6556,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4140,(R Z7494 u88 88),(R u1 Z415 1)⟩,⟨(R Z1286 u90 90),(R (R Z5023 u76 76) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2145,Z6008,Z2145,Z2145⟩,⟨(R u63 Z3140 63),(R Z6761 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z689,Z4510,Z689,Z689⟩,⟨Z1429,(R (R Z5258 u36 36) u100 100),Z1429,Z1429⟩,⟨Z2348,Z6156,Z2348,Z2348⟩,⟨Z3397,Z6934,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3699,Z7104,(R u1 Z37 1)⟩,⟨Z917,Z4751,Z917,Z917⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z5573 u90 90),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6368 u88 88),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u22 Z267 22),Z4002,(R Z7245 u82 82),(R u22 Z267 22)⟩,⟨(R Z1072 u86 86),Z4893,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2004,(R Z5791 u102 102),Z2004,Z2004⟩,⟨(R u49 Z2932 49),Z6619,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z471,Z4210,(R (R Z7521 u88 88) u122 122),Z471⟩,⟨Z1305,(R (R Z5063 u36 36) u100 100),Z1305,Z1305⟩,⟨(R Z2184 u108 108),Z6050,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3202 u54 54),(R Z6794 u88 88),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z709,(R (R Z4560 u36 36) u100 100),Z709,Z709⟩,⟨Z1479,Z5292,Z1479,Z1479⟩,⟨Z2377,(R Z6190 u82 82),Z2377,Z2377⟩,⟨Z3493,(R (R Z6958 u88 88) u122 122),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R Z7173 u82 82),(R u1 Z91 1)⟩,⟨Z952,(R Z4799 u90 90),Z952,Z952⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5670 u36 36) u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2645,Z6424,Z2645,Z2645⟩⟩,⟨⟨(R u79 Z328 79),Z4036,(R Z7311 u88 88),(R u79 Z328 79)⟩,⟨Z1130,(R (R (R Z4927 u36 36) u76 76) u100 100),Z1130,Z1130⟩,⟨(R (R Z2056 u36 36) u56 56),Z5833,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨Z2990,(R Z6698 u122 122),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4381 u36 36) u90 90) u100 100),(R (R Z7556 u88 88) u122 122),(R u15 Z518 15)⟩,⟨Z1377,(R (R Z5138 u36 36) u100 100),Z1377,Z1377⟩,⟨(R Z2240 u108 108),Z6090,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3256 127),Z6860,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4600 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1503,Z5447,Z1503,Z1503⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6219 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3553,(R Z6991 u122 122),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3823,(R (R Z7201 u82 82) u122 122),(R Z164 u36 36)⟩,⟨Z979,Z4827,Z979,Z979⟩,⟨Z1817,Z5730,Z1817,Z1817⟩,⟨(R u49 Z2719 49),Z6495,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z378,(R (R Z4088 u76 76) u102 102),(R Z7422 u122 122),Z378⟩,⟨(R u22 Z1193 22),(R (R Z4982 u76 76) u102 102),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2116,Z5960,Z2116,Z2116⟩,⟨Z3071,(R Z6734 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z621 15),Z4438,Z7691,(R u15 Z621 15)⟩,⟨Z1401,Z5167,Z1401,Z1401⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6120,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3320,(R (R Z6903 u82 82) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z754 79),Z4668,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1519,Z5484,Z1519,Z1519⟩,⟨(R u49 Z2509 49),Z6256,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3617,(R Z7041 u82 82),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R Z7085 u88 88),(R u65 Z24 65)⟩,⟨Z811,(R Z4738 u76 76),Z811,Z811⟩,⟨Z1606,(R (R (R Z5545 u36 36) u90 90) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2538 113),Z6336,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R (R Z7226 u82 82) u122 122),(R u65 Z232 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4868 u102 102),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1931,(R (R Z5773 u36 36) u100 100),Z1931,Z1931⟩,⟨(R u127 Z2847 127),(R Z6566 u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4152 u36 36) u100 100),(R Z7502 u88 88),(R u65 Z437 65)⟩,⟨Z1292,(R Z5030 u76 76),Z1292,Z1292⟩,⟨(R u44 Z2150 44),(R Z6027 u122 122),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3154 127),Z6766,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z693,(R Z4520 u102 102),Z693,Z693⟩,⟨(R (R Z1443 u76 76) u90 90),Z5266,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2353,(R Z6167 u122 122),Z2353,Z2353⟩,⟨Z3420,Z6939,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3706,Z7122,(R u1 Z41 1)⟩,⟨Z926,Z4760,Z926,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5606,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2606 49),(R Z6380 u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4014 u102 102),(R (R Z7256 u82 82) u122 122),(R Z294 u86 86)⟩,⟨(R u22 Z1078 22),Z4899,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2027,(R Z5802 u102 102),Z2027,Z2027⟩,⟨(R u113 Z2956 113),(R Z6628 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z481,Z4238,(R Z7528 u88 88),Z481⟩,⟨Z1309,(R (R Z5092 u36 36) u100 100),Z1309,Z1309⟩,⟨(R (R Z2188 u108 108) u122 122),Z6063,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3213,(R Z6799 u88 88),Z3213,Z3213⟩⟩,⟨⟨Z713,(R (R Z4570 u36 36) u100 100),Z713,Z713⟩,⟨Z1483,Z5309,Z1483,Z1483⟩,⟨Z2384,(R Z6196 u82 82),Z2384,Z2384⟩,⟨Z3506,Z6971,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R Z7177 u82 82),(R u65 Z116 65)⟩,⟨Z966,(R (R Z4803 u36 36) u100 100),Z966,Z966⟩,⟨Z1782,(R (R (R Z5708 u36 36) u100 100) u102 102),Z1782,Z1782⟩,⟨(R Z2669 u56 56),Z6440,(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨(R u79 Z340 79),Z4048,(R (R Z7319 u88 88) u122 122),(R u79 Z340 79)⟩,⟨Z1168,(R Z4936 u76 76),Z1168,Z1168⟩,⟨(R (R Z2078 u100 100) u102 102),Z5848,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u63 Z3025 63),(R Z6707 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4386 u90 90) u102 102),Z7571,(R u79 Z556 79)⟩,⟨Z1387,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1387,Z1387⟩,⟨(R u44 Z2246 44),(R Z6099 u122 122),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3260 127),(R Z6880 u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4608 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1507,Z5460,Z1507,Z1507⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6224 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3572,Z7001,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z173,Z3848,(R (R Z7205 u82 82) u88 88),Z173⟩,⟨Z983,Z4836,Z983,Z983⟩,⟨Z1879,(R (R (R Z5754 u36 36) u100 100) u102 102),Z1879,Z1879⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6520,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z386,(R Z4098 u76 76),Z7430,Z386⟩,⟨Z1235,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1235,Z1235⟩,⟨Z2131,Z5966,Z2131,Z2131⟩,⟨(R u44 Z3087 44),(R Z6747 u122 122),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z634 15),Z4464,Z7706,(R u15 Z634 15)⟩,⟨Z1405,Z5218,Z1405,Z1405⟩,⟨Z2304,Z6128,Z2304,Z2304⟩,⟨Z3325,(R Z6907 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z759 15),Z4688,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1536,Z5505,Z1536,Z1536⟩,⟨(R u49 Z2517 49),Z6272,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3632,(R Z7046 u82 82),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3686,(R Z7091 u88 88),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4742 u76 76) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1629,(R (R (R Z5550 u36 36) u90 90) u100 100),Z1629,Z1629⟩,⟨(R u49 Z2543 49),(R Z6350 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z244,Z3978,(R Z7235 u82 82),Z244⟩,⟨(R u22 Z1031 22),Z4877,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1939,(R (R Z5778 u36 36) u100 100),Z1939,Z1939⟩,⟨(R u120 (R u118 Z2886 118) 120),Z6580,(R u120 (R u118 Z2886 118) 120),(R u120 (R u118 Z2886 118) 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4170,(R (R Z7511 u88 88) u122 122),(R u65 Z447 65)⟩,⟨Z1296,(R Z5042 u76 76),Z1296,Z1296⟩,⟨Z2154,Z6032,Z2154,Z2154⟩,⟨(R u127 Z3165 127),Z6780,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z697,Z4534,Z697,Z697⟩,⟨Z1447,(R (R Z5271 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2360,(R Z6174 u82 82),Z2360,Z2360⟩,⟨Z3456,(R Z6947 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R Z7136 u122 122),(R u1 Z45 1)⟩,⟨Z936,Z4766,Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5619 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),(R (R Z6399 u88 88) u122 122),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4020,(R (R Z7277 u82 82) u122 122),(R (R Z298 u86 86) u102 102)⟩,⟨(R u22 Z1084 22),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2032,(R Z5807 u102 102),Z2032,Z2032⟩,⟨Z2972,Z6662,Z2972,Z2972⟩⟩,⟨⟨Z503,Z4340,(R Z7539 u88 88),Z503⟩,⟨Z1361,(R Z5104 u90 90),Z1361,Z1361⟩,⟨(R u44 Z2198 44),Z6070,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 Z3234 63),(R Z6817 u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z717,(R (R Z4582 u36 36) u100 100),Z717,Z717⟩,⟨Z1494,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1494,Z1494⟩,⟨Z2393,(R Z6202 u82 82),Z2393,Z2393⟩,⟨Z3530,(R Z6981 u122 122),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3771,(R Z7189 u82 82),(R u65 Z127 65)⟩,⟨Z971,Z4811,Z971,Z971⟩,⟨(R Z1787 u36 36),(R (R Z5712 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6452,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4070 u76 76),(R Z7401 u88 88),(R u79 Z346 79)⟩,⟨(R Z1179 u88 88),(R (R Z4968 u76 76) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2104,Z5859,Z2104,Z2104⟩,⟨(R u127 Z3050 127),Z6716,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4406 u90 90),(R Z7604 u122 122),(R u44 Z574 44)⟩,⟨Z1393,(R (R Z5153 u36 36) u100 100),Z1393,Z1393⟩,⟨(R u44 Z2254 44),(R Z6104 u82 82),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3265 63),(R Z6887 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4628,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u22 Z1511 22),(R (R Z5466 u36 36) u100 100),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2454,Z6236,Z2454,Z2454⟩,⟨Z3579,(R Z7021 u122 122),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3866,(R (R Z7211 u82 82) u88 88),(R Z190 u100 100)⟩,⟨Z987,(R Z4850 u102 102),Z987,Z987⟩,⟨Z1896,(R (R (R Z5759 u36 36) u100 100) u102 102),Z1896,Z1896⟩,⟨(R u113 Z2744 113),Z6536,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z397,(R Z4108 u76 76),Z7437,Z397⟩,⟨Z1259,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1259,Z1259⟩,⟨Z2136,(R Z5976 u88 88),Z2136,Z2136⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z6751 u82 82),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4478 u102 102),(R Z7767 u122 122),(R u79 Z648 79)⟩,⟨Z1409,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1409,Z1409⟩,⟨Z2327,Z6136,Z2327,Z2327⟩,⟨Z3352,(R Z6913 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z763 15),Z4704,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1549 u90 90),(R Z5519 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2526 113),(R Z6291 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3639,Z7055,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3647,Z7072,(R u1 Z9 1)⟩,⟨(R u15 Z768 15),Z4718,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5533 u90 90) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),Z6306,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3876,(R Z7217 u82 82),(R u1 Z200 1)⟩,⟨Z1005,(R (R Z4860 u36 36) u100 100),Z1005,Z1005⟩,⟨(R Z1920 u102 102),(R (R Z5764 u36 36) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2806,Z6547,Z2806,Z2806⟩⟩,⟨⟨(R Z405 u88 88),Z4124,(R Z7490 u88 88),(R Z405 u88 88)⟩,⟨(R Z1282 u90 90),(R (R (R Z5019 u36 36) u76 76) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2141,Z5992,Z2141,Z2141⟩,⟨(R u63 Z3126 63),(R Z6756 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z669,Z4498,Z669,Z669⟩,⟨Z1414,Z5245,Z1414,Z1414⟩,⟨Z2344,Z6147,Z2344,Z2344⟩,⟨Z3392,(R Z6931 u122 122),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3694,Z7097,(R u65 Z34 65)⟩,⟨(R u22 Z876 22),(R Z4747 u76 76),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5561 u90 90),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2551 49),(R Z6362 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z262,(R Z3996 u90 90),(R Z7241 u82 82),Z262⟩,⟨Z1064,Z4887,Z1064,Z1064⟩,⟨Z1978,(R (R Z5785 u36 36) u100 100),Z1978,Z1978⟩,⟨(R u49 Z2920 49),(R Z6600 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z459,Z4194,(R Z7516 u88 88),Z459⟩,⟨Z1302,(R Z5050 u76 76),Z1302,Z1302⟩,⟨Z2171,Z6042,Z2171,Z2171⟩,⟨(R Z3199 u54 54),Z6790,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z706,(R (R (R Z4554 u36 36) u100 100) u102 102),Z706,Z706⟩,⟨Z1470,(R Z5281 u102 102),Z1470,Z1470⟩,⟨Z2366,(R Z6184 u82 82),Z2366,Z2366⟩,⟨Z3467,(R Z6952 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,Z7159,(R u65 Z68 65)⟩,⟨Z949,(R (R Z4774 u36 36) u100 100),Z949,Z949⟩,⟨(R Z1735 u36 36),Z5662,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2634 113),Z6412,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4030,(R Z7307 u88 88),(R u15 Z315 15)⟩,⟨(R (R u22 Z1100 22) u54 54),(R (R Z4923 u76 76) u90 90),(R (R u22 Z1100 22) u54 54),(R (R u22 Z1100 22) u54 54)⟩,⟨(R Z2052 u36 36),Z5826,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2984,(R Z6672 u122 122),Z2984,Z2984⟩⟩,⟨⟨(R Z510 u90 90),Z4368,(R Z7548 u88 88),(R Z510 u90 90)⟩,⟨Z1371,(R (R Z5128 u36 36) u100 100),Z1371,Z1371⟩,⟨(R Z2236 u108 108),Z6079,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3253 127),Z6832,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z722,(R Z4592 u102 102),Z722,Z722⟩,⟨Z1500,Z5436,Z1500,Z1500⟩,⟨(R Z2399 u102 102),(R Z6211 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3542,Z6986,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z158,Z3797,(R Z7194 u82 82),Z158⟩,⟨Z976,(R Z4818 u90 90),Z976,Z976⟩,⟨(R Z1813 u100 100),(R Z5723 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u120 Z2691 120),(R Z6491 u122 122),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z369,(R (R (R Z4082 u36 36) u76 76) u100 100),(R Z7408 u88 88),Z369⟩,⟨Z1187,(R (R Z4977 u76 76) u90 90),Z1187,Z1187⟩,⟨Z2112,(R Z5951 u122 122),Z2112,Z2112⟩,⟨(R u127 Z3062 127),(R Z6730 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4428,Z7670,(R u44 Z585 44)⟩,⟨Z1398,(R Z5161 u102 102),Z1398,Z1398⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6114 u88 88),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3274 63),(R Z6900 u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4648,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1516,(R (R Z5472 u36 36) u100 100),Z1516,Z1516⟩,⟨(R (R Z2503 u108 108) u128 128),Z6248,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3613,(R Z7038 u82 82),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R Z7082 u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z792 79),(R Z4734 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R (R Z5542 u36 36) u90 90) u100 100) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z6316,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3881,(R Z7221 u82 82),(R u65 Z225 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4864 u36 36) u100 100),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1926,(R (R Z5769 u36 36) u100 100),Z1926,Z1926⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6558,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4142,(R Z7497 u88 88),(R u1 Z424 1)⟩,⟨Z1287,(R (R Z5024 u76 76) u102 102),Z1287,Z1287⟩,⟨Z2146,Z6016,Z2146,Z2146⟩,⟨(R u127 Z3151 127),(R (R Z6763 u82 82) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z690,(R (R Z4514 u36 36) u100 100),Z690,Z690⟩,⟨Z1438,(R Z5259 u102 102),Z1438,Z1438⟩,⟨Z2350,Z6158,Z2350,Z2350⟩,⟨Z3412,Z6935,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3701,(R Z7106 u122 122),(R u1 Z38 1)⟩,⟨Z922,Z4753,Z922,Z922⟩,⟨Z1659,Z5591,Z1659,Z1659⟩,⟨Z2594,(R Z6370 u88 88),Z2594,Z2594⟩⟩,⟨⟨Z269,Z4006,(R (R Z7247 u82 82) u122 122),Z269⟩,⟨(R Z1074 u86 86),Z4894,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2015,(R Z5794 u102 102),Z2015,Z2015⟩,⟨(R u113 Z2952 113),Z6620,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z472,(R (R Z4214 u36 36) u100 100),(R Z7523 u88 88),Z472⟩,⟨Z1306,Z5067,Z1306,Z1306⟩,⟨(R (R Z2185 u108 108) u122 122),Z6058,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R Z3203 u54 54),(R Z6795 u88 88),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z710,(R (R Z4564 u36 36) u100 100),Z710,Z710⟩,⟨Z1480,Z5294,Z1480,Z1480⟩,⟨Z2378,(R Z6192 u82 82),Z2378,Z2378⟩,⟨Z3495,Z6960,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R (R Z7174 u82 82) u88 88),(R u1 Z92 1)⟩,⟨Z960,Z4800,Z960,Z960⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5671 u36 36) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2647,Z6428,Z2647,Z2647⟩⟩,⟨⟨(R u79 Z331 79),Z4042,(R Z7312 u88 88),(R u79 Z331 79)⟩,⟨Z1153,(R (R Z4928 u76 76) u102 102),Z1153,Z1153⟩,⟨(R u120 Z2064 120),Z5838,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z2991,(R Z6699 u122 122),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4382 u36 36) u90 90) u100 100),(R Z7561 u88 88),(R u79 Z550 79)⟩,⟨Z1381,(R Z5139 u102 102),Z1381,Z1381⟩,⟨Z2241,Z6091,Z2241,Z2241⟩,⟨(R u127 Z3257 127),(R Z6862 u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4602 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1504,Z5450,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6220 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3560,Z6993,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3830,(R (R Z7202 u82 82) u88 88),(R Z165 u36 36)⟩,⟨Z980,(R (R Z4828 u36 36) u100 100),Z980,Z980⟩,⟨Z1871,Z5745,Z1871,Z1871⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6496,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z379,(R Z4090 u76 76),Z7423,Z379⟩,⟨(R u22 Z1194 22),(R Z4989 u76 76),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2121,(R Z5962 u82 82),Z2121,Z2121⟩,⟨(R u44 Z3083 44),Z6735,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u15 Z622 15),Z4448,Z7694,(R u15 Z622 15)⟩,⟨Z1402,Z5186,Z1402,Z1402⟩,⟨Z2295,Z6122,Z2295,Z2295⟩,⟨Z3321,(R Z6904 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z755 79),Z4676,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u22 Z1520 22),Z5489,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2514 49),Z6260,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3618,(R Z7042 u82 82),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R Z7086 u88 88),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4739 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1617,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1617,Z1617⟩,⟨(R u113 Z2539 113),(R Z6346 u122 122),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3886,(R Z7227 u82 82),(R u65 Z237 65)⟩,⟨Z1023,(R Z4872 u102 102),Z1023,Z1023⟩,⟨Z1933,(R (R Z5774 u36 36) u100 100),Z1933,Z1933⟩,⟨(R u127 Z2849 127),(R Z6567 u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4154 u102 102),(R Z7503 u88 88),(R u65 Z440 65)⟩,⟨Z1293,(R Z5031 u76 76),Z1293,Z1293⟩,⟨(R u44 Z2151 44),(R Z6028 u122 122),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3162 127),Z6772,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z694,Z4522,Z694,Z694⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R (R Z5268 u36 36) u100 100) u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2356,(R Z6168 u122 122),Z2356,Z2356⟩,⟨Z3451,Z6943,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3725,(R Z7127 u122 122),(R u1 Z42 1)⟩,⟨Z927,Z4762,Z927,Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5608 u36 36) u100 100) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2608 49),(R Z6386 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4015 u102 102),(R (R Z7264 u82 82) u122 122),(R Z295 u102 102)⟩,⟨(R u22 Z1079 22),Z4900,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2028,(R Z5803 u102 102),Z2028,Z2028⟩,⟨(R u113 Z2958 113),Z6644,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z483,(R (R Z4330 u36 36) u100 100),(R (R Z7530 u88 88) u122 122),Z483⟩,⟨Z1310,(R Z5093 u102 102),Z1310,Z1310⟩,⟨Z2189,Z6064,Z2189,Z2189⟩,⟨(R u118 Z3223 118),(R Z6802 u88 88),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z714,(R (R Z4572 u36 36) u100 100),Z714,Z714⟩,⟨Z1490,(R Z5418 u90 90),Z1490,Z1490⟩,⟨Z2386,(R Z6198 u82 82),Z2386,Z2386⟩,⟨Z3525,Z6972,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R Z7181 u82 82),(R u65 Z117 65)⟩,⟨Z967,(R Z4804 u102 102),Z967,Z967⟩,⟨Z1783,(R (R Z5709 u36 36) u100 100),Z1783,Z1783⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z6446 u122 122),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4052 u76 76),Z7340,(R u79 Z341 79)⟩,⟨Z1174,(R Z4955 u76 76),Z1174,Z1174⟩,⟨Z2083,Z5853,Z2083,Z2083⟩,⟨(R u63 Z3037 63),(R Z6708 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4390 u90 90),Z7580,(R u79 Z557 79)⟩,⟨Z1389,(R (R Z5150 u36 36) u100 100),Z1389,Z1389⟩,⟨(R u44 Z2248 44),(R Z6100 u122 122),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3261 127),(R Z6882 u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4616 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u22 Z1508 22),Z5462,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6230 u82 82) u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3574,(R Z7008 u122 122),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z179,Z3849,(R (R Z7206 u82 82) u88 88),Z179⟩,⟨Z984,(R Z4840 u102 102),Z984,Z984⟩,⟨Z1885,(R (R (R Z5755 u36 36) u100 100) u102 102),Z1885,Z1885⟩,⟨(R u113 Z2738 113),(R Z6530 u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z390,(R Z4100 u76 76),Z7434,Z390⟩,⟨Z1236,(R (R Z5003 u76 76) u102 102),Z1236,Z1236⟩,⟨Z2133,Z5968,Z2133,Z2133⟩,⟨(R u44 Z3091 44),(R Z6748 u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z645 79),Z4470,Z7733,(R u79 Z645 79)⟩,⟨Z1406,Z5220,Z1406,Z1406⟩,⟨Z2317,Z6130,Z2317,Z2317⟩,⟨Z3327,(R Z6908 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z760 15),Z4692,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1542,(R Z5510 u90 90),Z1542,Z1542⟩,⟨(R u49 Z2518 49),Z6280,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3633,(R Z7050 u82 82),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3688,(R Z7092 u88 88),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4743 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1630,(R (R Z5552 u90 90) u102 102),Z1630,Z1630⟩,⟨(R u49 Z2544 49),(R Z6352 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z247,Z3980,(R (R Z7237 u82 82) u122 122),Z247⟩,⟨(R u22 Z1032 22),Z4878,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1942,(R (R Z5779 u36 36) u100 100),Z1942,Z1942⟩,⟨(R u120 (R u118 Z2888 118) 120),Z6588,(R u120 (R u118 Z2888 118) 120),(R u120 (R u118 Z2888 118) 120)⟩⟩,⟨⟨(R u65 Z449 65),Z4174,(R Z7512 u88 88),(R u65 Z449 65)⟩,⟨Z1297,(R Z5043 u76 76),Z1297,Z1297⟩,⟨Z2155,(R Z6034 u82 82),Z2155,Z2155⟩,⟨(R u127 Z3166 127),Z6781,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z702,Z4538,Z702,Z702⟩,⟨Z1452,(R (R Z5272 u36 36) u100 100),Z1452,Z1452⟩,⟨Z2361,(R Z6176 u82 82),Z2361,Z2361⟩,⟨Z3458,(R Z6948 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R Z7144 u122 122),(R u65 Z62 65)⟩,⟨Z938,Z4767,Z938,Z938⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5623 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),(R (R Z6400 u88 88) u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4022,(R (R Z7282 u82 82) u122 122),(R (R Z299 u86 86) u102 102)⟩,⟨(R u22 Z1087 22),(R Z4915 u76 76),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2034,(R Z5809 u102 102),Z2034,Z2034⟩,⟨Z2977,Z6663,Z2977,Z2977⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4348,(R Z7542 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1364,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1364,Z1364⟩,⟨Z2229,Z6071,Z2229,Z2229⟩,⟨(R u63 Z3235 63),Z6825,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z718,(R (R Z4584 u36 36) u100 100),Z718,Z718⟩,⟨Z1495,(R Z5424 u90 90),Z1495,Z1495⟩,⟨(R Z2395 u102 102),(R Z6203 u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3531,Z6982,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R Z7190 u82 82),(R u65 Z128 65)⟩,⟨Z972,Z4812,Z972,Z972⟩,⟨(R Z1788 u36 36),(R (R Z5713 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u120 Z2678 120),Z6460,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z349,(R Z4072 u76 76),(R Z7402 u88 88),Z349⟩,⟨(R Z1180 u88 88),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2105,Z5864,Z2105,Z2105⟩,⟨(R u127 Z3051 127),(R Z6717 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z579,(R Z4408 u90 90),(R Z7611 u122 122),Z579⟩,⟨Z1394,(R (R Z5155 u36 36) u100 100),Z1394,Z1394⟩,⟨(R u44 Z2255 44),Z6106,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3267 63),Z6888,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4634,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1512,(R (R Z5467 u36 36) u100 100),Z1512,Z1512⟩,⟨(R u44 Z2465 44),(R Z6238 u88 88),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3589,(R Z7026 u122 122),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3868,(R (R Z7212 u82 82) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z988,Z4851,Z988,Z988⟩,⟨Z1897,(R (R (R Z5760 u36 36) u100 100) u102 102),Z1897,Z1897⟩,⟨(R u113 Z2745 113),Z6538,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4114 u76 76),Z7441,(R Z400 u88 88)⟩,⟨Z1260,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1260,Z1260⟩,⟨(R u44 Z2137 44),Z5978,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z6752 u82 82),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u79 Z656 79),Z4482,Z7799,(R u79 Z656 79)⟩,⟨Z1410,(R Z5229 u90 90),Z1410,Z1410⟩,⟨Z2329,Z6139,Z2329,Z2329⟩,⟨Z3355,(R Z6914 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z764 15),Z4706,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1550 u86 86),(R Z5521 u90 90),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2527 113),(R Z6292 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3641,(R Z7067 u122 122),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z7074,(R u1 Z18 1)⟩,⟨(R u79 Z786 79),Z4720,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5535 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),Z6310,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3878,(R Z7218 u82 82),(R u1 Z201 1)⟩,⟨Z1006,(R (R Z4861 u36 36) u100 100),Z1006,Z1006⟩,⟨(R Z1922 u102 102),(R (R Z5766 u36 36) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2826 63),Z6548,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z406,(R Z4134 u90 90),(R Z7491 u88 88),Z406⟩,⟨(R Z1283 u90 90),(R (R (R Z5020 u36 36) u76 76) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2142,Z5996,Z2142,Z2142⟩,⟨(R u63 Z3127 63),(R Z6757 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z671,Z4500,Z671,Z671⟩,⟨Z1425,(R (R Z5248 u36 36) u100 100),Z1425,Z1425⟩,⟨Z2345,Z6148,Z2345,Z2345⟩,⟨Z3393,(R Z6932 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z35,Z3696,Z7098,Z35⟩,⟨(R u22 Z877 22),(R Z4749 u76 76),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R Z1655 u128 128),(R Z5568 u90 90),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6363 u88 88),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R u22 Z263 22),Z3998,(R Z7242 u82 82),(R u22 Z263 22)⟩,⟨(R Z1070 u86 86),Z4890,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2001,(R (R Z5788 u36 36) u100 100),Z2001,Z2001⟩,⟨(R u49 Z2921 49),Z6604,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z462,(R Z4198 u90 90),(R Z7518 u88 88),Z462⟩,⟨Z1303,(R Z5052 u76 76),Z1303,Z1303⟩,⟨Z2180,(R Z6046 u88 88),Z2180,Z2180⟩,⟨Z3200,(R Z6792 u122 122),Z3200,Z3200⟩⟩,⟨⟨Z707,(R (R (R Z4556 u36 36) u100 100) u102 102),Z707,Z707⟩,⟨Z1471,(R Z5283 u102 102),Z1471,Z1471⟩,⟨Z2368,(R Z6186 u82 82),Z2368,Z2368⟩,⟨Z3488,(R Z6955 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R Z7162 u122 122),(R u65 Z70 65)⟩,⟨Z950,(R Z4775 u102 102),Z950,Z950⟩,⟨(R Z1736 u36 36),(R (R (R Z5663 u36 36) u100 100) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2635 113),Z6414,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4032,(R Z7308 u88 88),(R u15 Z318 15)⟩,⟨(R (R u22 Z1101 22) u54 54),(R Z4924 u76 76),(R (R u22 Z1101 22) u54 54),(R (R u22 Z1101 22) u54 54)⟩,⟨(R (R Z2053 u36 36) u56 56),Z5830,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨Z2986,Z6691,Z2986,Z2986⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4374 u90 90),(R Z7549 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨Z1375,Z5136,Z1375,Z1375⟩,⟨(R Z2237 u108 108),Z6080,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3254 127),Z6836,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z723,(R Z4594 u102 102),Z723,Z723⟩,⟨Z1501,Z5439,Z1501,Z1501⟩,⟨(R Z2400 u102 102),(R Z6212 u82 82),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3543,Z6988,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z162,Z3799,(R Z7195 u82 82),Z162⟩,⟨Z977,(R Z4819 u90 90),Z977,Z977⟩,⟨(R Z1814 u100 100),(R Z5724 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2697 u100 100),(R Z6492 u122 122),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z372,(R (R (R Z4084 u36 36) u76 76) u100 100),(R (R Z7410 u88 88) u122 122),Z372⟩,⟨Z1188,(R Z4980 u76 76),Z1188,Z1188⟩,⟨Z2113,Z5954,Z2113,Z2113⟩,⟨(R u127 Z3063 127),(R Z6731 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z618,(R (R Z4430 u36 36) u100 100),(R Z7672 u122 122),Z618⟩,⟨Z1399,(R Z5163 u102 102),Z1399,Z1399⟩,⟨(R u44 Z2265 44),(R Z6116 u88 88),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3317,(R Z6901 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z752 79),Z4652,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u22 Z1517 22),(R Z5477 u102 102),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R Z2504 u128 128),Z6252,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3614,(R (R Z7039 u82 82) u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R Z7083 u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z793 79),(R Z4736 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5543 u36 36) u90 90) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),Z6326,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3882,(R Z7223 u82 82),(R u65 Z226 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4866 u36 36) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z1928,(R (R Z5770 u36 36) u100 100),Z1928,Z1928⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6559,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4146,(R (R Z7500 u88 88) u122 122),(R u1 Z426 1)⟩,⟨Z1290,(R (R Z5025 u76 76) u102 102),Z1290,Z1290⟩,⟨(R u44 Z2147 44),Z6020,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3152 127),Z6764,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z691,(R (R Z4516 u36 36) u100 100),Z691,Z691⟩,⟨(R (R Z1441 u76 76) u90 90),Z5260,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2351,Z6160,Z2351,Z2351⟩,⟨Z3417,Z6936,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3703,Z7111,(R u1 Z39 1)⟩,⟨Z923,(R Z4754 u90 90),Z923,Z923⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5598 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),(R Z6372 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z275,(R (R Z4010 u36 36) u100 100),(R Z7249 u82 82),Z275⟩,⟨Z1075,Z4896,Z1075,Z1075⟩,⟨Z2016,(R Z5796 u102 102),Z2016,Z2016⟩,⟨(R u113 Z2953 113),(R Z6626 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z475,Z4222,(R Z7524 u88 88),Z475⟩,⟨Z1307,Z5071,Z1307,Z1307⟩,⟨(R (R Z2186 u108 108) u122 122),Z6060,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u118 Z3211 118),(R Z6796 u88 88),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z711,(R (R Z4566 u36 36) u100 100),Z711,Z711⟩,⟨Z1481,Z5302,Z1481,Z1481⟩,⟨Z2380,(R Z6194 u82 82),Z2380,Z2380⟩,⟨Z3496,Z6967,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R Z7175 u82 82),(R u1 Z104 1)⟩,⟨Z964,Z4801,Z964,Z964⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5674 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2656,Z6436,Z2656,Z2656⟩⟩,⟨⟨(R u79 Z334 79),Z4044,(R Z7313 u88 88),(R u79 Z334 79)⟩,⟨Z1154,(R Z4930 u76 76),Z1154,Z1154⟩,⟨(R u120 Z2066 120),Z5843,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z3018,(R Z6700 u122 122),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4383 u36 36) u90 90) u100 100),(R (R Z7563 u88 88) u122 122),(R u79 Z551 79)⟩,⟨Z1382,Z5146,Z1382,Z1382⟩,⟨(R u44 Z2243 44),Z6092,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3258 127),Z6866,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4604 u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u22 Z1505 22),(R (R Z5454 u36 36) u100 100),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6222 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3564,Z6995,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3842,(R (R Z7203 u82 82) u88 88),(R Z166 u36 36)⟩,⟨Z981,(R Z4829 u102 102),Z981,Z981⟩,⟨Z1873,Z5748,Z1873,Z1873⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6500,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z380,(R Z4092 u76 76),Z7424,Z380⟩,⟨(R u22 Z1196 22),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2122,(R Z5963 u82 82),Z2122,Z2122⟩,⟨(R u44 Z3085 44),Z6736,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z630 15),Z4454,(R Z7696 u122 122),(R u15 Z630 15)⟩,⟨Z1403,Z5211,Z1403,Z1403⟩,⟨Z2300,Z6124,Z2300,Z2300⟩,⟨Z3323,(R Z6905 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z757 79),Z4678,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1529,Z5495,Z1529,Z1529⟩,⟨(R u49 Z2515 49),Z6264,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3619,(R Z7043 u82 82),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3682,(R Z7087 u88 88),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4740 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1623,(R (R (R Z5547 u36 36) u90 90) u100 100),Z1623,Z1623⟩,⟨(R u113 Z2540 113),(R Z6347 u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z3974 u76 76),(R Z7228 u82 82),(R u65 Z238 65)⟩,⟨(R u22 Z1025 22),(R Z4874 u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1935,(R (R Z5775 u36 36) u100 100),Z1935,Z1935⟩,⟨(R u127 Z2850 127),(R Z6568 u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4158,(R Z7505 u88 88),(R u65 Z441 65)⟩,⟨Z1294,(R Z5032 u76 76),Z1294,Z1294⟩,⟨(R u44 Z2152 44),Z6030,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3163 127),Z6776,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z695,Z4526,Z695,Z695⟩,⟨(R Z1445 u76 76),(R (R Z5269 u36 36) u100 100),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2357,(R Z6170 u82 82),Z2357,Z2357⟩,⟨Z3452,(R Z6945 u122 122),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3726,Z7131,(R u1 Z43 1)⟩,⟨Z934,Z4763,Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5613 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6388 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4016 u102 102),(R (R Z7271 u82 82) u122 122),(R (R Z296 u86 86) u102 102)⟩,⟨(R u22 Z1081 22),Z4903,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2029,(R Z5805 u102 102),Z2029,Z2029⟩,⟨(R Z2961 u122 122),(R Z6652 u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z484,(R (R Z4332 u36 36) u100 100),(R Z7532 u88 88),Z484⟩,⟨Z1341,Z5098,Z1341,Z1341⟩,⟨(R u44 Z2191 44),Z6066,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R Z3226 u122 122) u128 128),(R Z6803 u88 88),(R (R Z3226 u122 122) u128 128),(R (R Z3226 u122 122) u128 128)⟩⟩,⟨⟨Z715,(R (R Z4574 u36 36) u100 100),Z715,Z715⟩,⟨Z1491,(R Z5419 u90 90),Z1491,Z1491⟩,⟨Z2387,(R Z6199 u82 82),Z2387,Z2387⟩,⟨Z3527,Z6975,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R Z7185 u82 82),(R u65 Z118 65)⟩,⟨Z969,Z4805,Z969,Z969⟩,⟨Z1785,(R (R Z5710 u36 36) u100 100),Z1785,Z1785⟩,⟨(R Z2671 u36 36),(R Z6447 u122 122),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4064 u76 76),(R Z7399 u88 88),(R u79 Z343 79)⟩,⟨(R Z1176 u88 88),(R (R (R Z4956 u36 36) u76 76) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2084,Z5855,Z2084,Z2084⟩,⟨(R u127 Z3045 127),Z6713,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4400 u90 90),(R Z7587 u122 122),(R Z562 u76 76)⟩,⟨Z1390,(R (R Z5151 u36 36) u100 100),Z1390,Z1390⟩,⟨(R u44 Z2249 44),(R Z6102 u82 82),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3262 127),(R Z6884 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4618 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u22 Z1509 22),(R (R (R Z5464 u36 36) u100 100) u102 102),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6231 u82 82) u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3575,Z7010,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3854,(R (R Z7207 u82 82) u88 88),(R Z188 u76 76)⟩,⟨Z985,Z4845,Z985,Z985⟩,⟨Z1886,(R (R (R Z5756 u36 36) u100 100) u102 102),Z1886,Z1886⟩,⟨(R u113 Z2739 113),(R Z6531 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z392,(R Z4104 u76 76),Z7435,Z392⟩,⟨Z1242,(R Z5010 u76 76),Z1242,Z1242⟩,⟨Z2134,Z5970,Z2134,Z2134⟩,⟨Z3106,(R Z6749 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4474 u36 36) u100 100),Z7742,(R u79 Z646 79)⟩,⟨Z1407,(R Z5222 u90 90),Z1407,Z1407⟩,⟨Z2319,Z6132,Z2319,Z2319⟩,⟨Z3328,(R Z6909 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z761 15),Z4694,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R (R Z5511 u36 36) u90 90) u100 100),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2524 49),Z6282,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3635,(R (R Z7052 u82 82) u122 122),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3690,(R (R Z7094 u88 88) u122 122),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4744 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1631,(R (R Z5553 u90 90) u102 102),Z1631,Z1631⟩,⟨(R u49 Z2545 49),(R Z6354 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u22 Z255 22),Z3982,(R Z7238 u82 82),(R u22 Z255 22)⟩,⟨Z1037,Z4879,Z1037,Z1037⟩,⟨(R Z1948 u54 54),(R (R Z5781 u36 36) u100 100),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u120 (R u118 Z2897 118) 120),Z6590,(R u120 (R u118 Z2897 118) 120),(R u120 (R u118 Z2897 118) 120)⟩⟩,⟨⟨(R u65 Z450 65),Z4176,(R Z7513 u88 88),(R u65 Z450 65)⟩,⟨Z1298,(R Z5045 u76 76),Z1298,Z1298⟩,⟨Z2156,(R Z6035 u82 82),Z2156,Z2156⟩,⟨Z3175,Z6782,Z3175,Z3175⟩⟩,⟨⟨Z703,Z4546,Z703,Z703⟩,⟨Z1464,(R (R Z5273 u36 36) u100 100),Z1464,Z1464⟩,⟨Z2362,(R (R Z6178 u82 82) u88 88),Z2362,Z2362⟩,⟨Z3460,(R Z6949 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,Z7146,(R u65 Z63 65)⟩,⟨Z940,Z4769,Z940,Z940⟩,⟨Z1712,(R (R Z5653 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2624 113),Z6406,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z300,Z4024,(R (R Z7291 u82 82) u122 122),Z300⟩,⟨(R u22 Z1088 22),(R Z4916 u76 76),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2039,(R Z5810 u102 102),Z2039,Z2039⟩,⟨Z2978,Z6664,Z2978,Z2978⟩⟩,⟨⟨(R Z507 u76 76),Z4352,(R Z7543 u88 88),(R Z507 u76 76)⟩,⟨Z1366,(R (R Z5106 u90 90) u102 102),Z1366,Z1366⟩,⟨Z2230,Z6072,Z2230,Z2230⟩,⟨(R u63 Z3238 63),Z6826,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z719,(R (R Z4586 u36 36) u100 100),Z719,Z719⟩,⟨Z1496,(R Z5427 u90 90),Z1496,Z1496⟩,⟨(R Z2396 u102 102),(R Z6204 u82 82),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3536,Z6983,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R Z7191 u82 82),(R u65 Z129 65)⟩,⟨Z973,(R Z4813 u90 90),Z973,Z973⟩,⟨(R Z1789 u36 36),(R (R Z5715 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u120 Z2680 120),Z6470,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z353,(R Z4074 u76 76),(R Z7403 u88 88),Z353⟩,⟨(R u22 Z1183 22),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2107,(R Z5887 u82 82),Z2107,Z2107⟩,⟨(R u127 Z3056 127),Z6719,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4418 u90 90),(R Z7617 u122 122),(R u44 Z580 44)⟩,⟨Z1395,(R (R Z5156 u36 36) u100 100),Z1395,Z1395⟩,⟨(R u44 Z2258 44),Z6108,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3268 63),Z6889,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4636,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1513,(R (R Z5468 u36 36) u100 100),Z1513,Z1513⟩,⟨Z2478,Z6242,Z2478,Z2478⟩,⟨Z3591,(R Z7033 u122 122),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3873,(R (R (R Z7214 u82 82) u88 88) u122 122),(R (R Z192 u76 76) u100 100)⟩,⟨Z989,Z4855,Z989,Z989⟩,⟨Z1911,(R (R Z5761 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u120 (R u118 Z2781 118) 120),Z6540,(R u120 (R u118 Z2781 118) 120),(R u120 (R u118 Z2781 118) 120)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4116 u76 76),(R Z7443 u122 122),(R Z402 u88 88)⟩,⟨Z1273,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1273,Z1273⟩,⟨(R u44 Z2138 44),Z5980,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R Z3122 u108 108) u128 128),(R Z6753 u82 82),(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z657 79),Z4486,(R Z7829 u122 122),(R u79 Z657 79)⟩,⟨Z1411,(R Z5231 u90 90),Z1411,Z1411⟩,⟨Z2330,Z6140,Z2330,Z2330⟩,⟨Z3357,(R (R Z6916 u82 82) u122 122),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z765 15),Z4708,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5525 u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2528 113),(R Z6294 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3642,(R Z7068 u88 88),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31216 ok31216)
