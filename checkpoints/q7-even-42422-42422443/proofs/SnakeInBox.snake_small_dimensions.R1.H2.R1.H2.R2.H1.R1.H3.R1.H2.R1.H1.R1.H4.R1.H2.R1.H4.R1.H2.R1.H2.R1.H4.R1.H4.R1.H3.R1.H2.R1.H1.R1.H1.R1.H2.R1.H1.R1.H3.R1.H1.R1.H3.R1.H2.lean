import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s26346 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506553) (lf 90117) (lf 90117)) (node (lf 1319069) (lf 9150449837458353291292) (lf 1319069) (lf 1319069)) (node (lf 6912860231) (lf 7453151213295266594824) (lf 6912860231) (lf 6912860231)) (node (lf 1941613) (lf 8117450188125295378468) (lf 1941613) (lf 1941613))) (node (node (lf 92368171745412) (lf 12483584058) (lf 92368171745412) (lf 92368171745412)) (node (lf 828755251310133384) (lf 117660629778496) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100949364644900102929432590) (lf 8707773004689676255240) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554707312852) (lf 891813885987192880) (lf 138554707312852) (lf 138554707312852))) (node (node (lf 114909770817677) (lf 6198808649475800924176) (lf 114909770817677) (lf 114909770817677)) (node (lf 1387141674337337364) (lf 1135023662652096588) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 118211594469526) (lf 7453367388276404027404) (lf 118211594469526) (lf 118211594469526)) (node (lf 2056431) (lf 8707773031077955321912) (lf 2056431) (lf 2056431))) (node (node (lf 14698111115) (lf 1134999473395925016) (lf 14698111115) (lf 14698111115)) (node (lf 7010609527555859234970) (lf 105015708942384) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876645) (lf 8117414150532183326740) (lf 876645) (lf 876645)) (lf 3424565))) (node (node (node (lf 7158066364012550996100) (lf 878297594512916496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026913085091496068) (lf 116559507521576) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 581641) (lf 6789149491433807593480) (lf 581641) (lf 581641)) (node (lf 7449731119) (lf 765703203097755686) (lf 7449731119) (lf 7449731119))) (node (node (lf 7453250302387237781643) (lf 16107724912) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 138552290541646) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965263) (lf 8707529812508821061644) (lf 7583965263) (lf 7583965263)) (node (lf 8121032761) (lf 936857579513495600) (lf 8121032761) (lf 8121032761))) (node (node (lf 12013756563) (lf 95667175669776) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 860277697908342792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104575551798932480008470554) (lf 8707800028486463782924) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3211529) (lf 7748542341442337062972) (lf 3211529) (lf 3211529))) (node (node (lf 86322065875085) (lf 864791188308672536) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557187741) (lf 882810542942093372) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990851) (lf 8707800032884510294036) (lf 1990851) (lf 1990851)) (lf 3178821))) (node (node (node (lf 11074117765) (lf 13086851096) (lf 11074117765) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 1116985074618302504) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99740291179273090748661770) (lf 6789203534629336137736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 111225898279995991999184944) (lf 8707755006783841157158) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 85771370446980) (lf 864793393975787578) (lf 85771370446980) (lf 85771370446980)) (node (lf 35737416572945) (lf 7822284274044454305838) (lf 35737416572945) (lf 35737416572945)) (node (lf 102158438002440724053245970) (lf 8707610877302113878028) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846250203) (lf 7748461271151486107698) (lf 16846250203) (lf 16846250203))) (node (node (lf 116558702747794) (lf 7084387473004291375120) (lf 116558702747794) (lf 116558702747794)) (node (lf 3825541145) (lf 882810539720867852) (lf 3825541145) (lf 3825541145)) (node (lf 1126020317460381850) (lf 7305676346494193844244) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3391773) (lf 936856481612562500) (lf 3391773) (lf 3391773))) (node (node (lf 8117414157133615939732) (lf 1135024762163740696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564855) (lf 108858631249990) (lf 1564855) (lf 1564855)) (node (lf 15369543845) (lf 7305676355290286866468) (lf 15369543845) (lf 15369543845)) (lf 3342675))) (node (node (node (lf 13355835527) (lf 954870333855924252) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128485) (lf 138550143057966) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551710733) (lf 7453331357280361742344) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880275) (lf 7453331375972059414570) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892968591) (lf 981902379597906006) (lf 13892968591) (lf 13892968591)) (node (lf 1089973376620322978) (lf 981890277923455040) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5704818709) (lf 6936804511016068513804) (lf 5704818709) (lf 5704818709)) (node (lf 139105067049149) (lf 8707854092572713254962) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 3825410057) (lf 9298275985030361579536) (lf 3825410057) (lf 3825410057)) (node (lf 33539064487979) (lf 882795693293994020) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733455517) (lf 8117369114535909539860) (lf 121510733455517) (lf 121510733455517)) (node (lf 3162407) (lf 990902975675990090) (lf 3162407) (lf 3162407))) (node (node (lf 1564833) (lf 100066027552796) (lf 1564833) (lf 1564833)) (node (lf 614467) (lf 6567671468958578475016) (lf 614467) (lf 614467)) (node (lf 8121032745) (lf 7748434241857140441124) (lf 8121032745) (lf 8121032745)) (lf 3178861)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 303139) (lf 981870486714155036) (lf 303139) (lf 303139)) (node (lf 963883583311200390) (lf 6125057697579801018376) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 139104396091627) (lf 891802893152731172) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2885787659) (lf 1335372) (lf 2885787659) (lf 2885787659)) (node (lf 10994736874783047434250) (lf 138551351017536) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405666967751) (lf 8707854069482969071624) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986667575) (lf 1062950674377408560) (lf 7986667575) (lf 7986667575))) (node (node (lf 936836693155233932) (lf 92368640737296) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 65424633258023) (lf 1117024657037197388) (lf 65424633258023) (lf 65424633258023)) (node (lf 712789) (lf 8707745985290935238668) (lf 712789) (lf 712789)) (node (lf 1958079) (lf 8707854095871248138296) (lf 1958079) (lf 1958079))) (node (node (lf 15944730714125) (lf 12885426200) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 107758515421232) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892581) (lf 7453367392674450538516) (lf 1892581) (lf 1892581)) (lf 3506487))) (node (node (node (lf 4630585349) (lf 1116999919636250640) (lf 4630585349) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 136350717116456) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436383241) (lf 7305676339897124077576) (lf 5436383241) (lf 5436383241)) (node (lf 16175194287) (lf 91266444820518) (lf 16175194287) (lf 16175194287))) (node (node (lf 42333143965709) (lf 16913031292) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384971407) (lf 136353669906516) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436448785) (lf 7231862344203410636812) (lf 5436448785) (lf 5436448785)) (node (lf 2056315) (lf 936859778536783920) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 9664299024) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 828737104602660872) (lf 1515577) (lf 1515577)) (node (lf 138003542139091) (lf 6125057704176870785044) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326221) (lf 8707800054874742849596) (lf 3326221) (lf 3326221))) (node (node (lf 121508719730843) (lf 927847081589604376) (lf 121508719730843) (lf 121508719730843)) (node (lf 105565801365660) (lf 891820484734795844) (lf 105565801365660) (lf 105565801365660)) (node (lf 1876069) (lf 8707854076080038838292) (lf 1876069) (lf 1876069)) (lf 3244363))) (node (node (node (lf 13221798021) (lf 117660831105048) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663461) (lf 9298113868637915480104) (lf 26940786663461) (lf 26940786663461)) (node (lf 981897982089117834) (lf 801715507442368520) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 111225898279994892218925104) (lf 936839988938145830) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1140973575) (lf 116561319460940) (lf 1140973575) (lf 1140973575)) (node (lf 11215908654132681310224) (lf 8855401021365870575662) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 133605361377491) (lf 846753699786522636) (lf 133605361377491) (lf 133605361377491)) (node (lf 2072701) (lf 8707709977384637136946) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 8043645186436697161744) (lf 1237015) (lf 1237015)) (node (lf 66524816023577) (lf 76972794044428) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718605901) (lf 828743699055116308) (lf 68725718605901) (lf 68725718605901)) (node (lf 3522845) (lf 990899677141106756) (lf 3522845) (lf 3522845))) (node (node (lf 270363) (lf 1135039055815114776) (lf 270363) (lf 270363)) (node (lf 96716463925156082222497824) (lf 111057654505546) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6912794663) (lf 801730896981262372) (lf 6912794663) (lf 6912794663)) (lf 3490139))) (node (node (node (lf 1122313) (lf 1134996726765027356) (lf 1122313) (lf 1122313)) (node (lf 31339370061833) (lf 131953610063926) (lf 31339370061833) (lf 31339370061833)) (node (lf 59929625501773) (lf 8707709954294892953608) (lf 59929625501773) (lf 59929625501773)) (node (lf 16309182643) (lf 7674737340853250474026) (lf 16309182643) (lf 16309182643))) (node (node (lf 26939175854089) (lf 1117012567442522202) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094107699) (lf 9298113881832055013440) (lf 4094107699) (lf 4094107699)) (node (lf 14295916741) (lf 7674674273965792755724) (lf 14295916741) (lf 14295916741)) (node (lf 139104127525053) (lf 7305793459875714990136) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1946378251) (lf 864776894657298456) (lf 1946378251) (lf 1946378251)) (node (lf 94905178124558541550665754) (lf 105014500917286) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353181) (lf 7231952420594004721684) (lf 16980353181) (lf 16980353181)) (node (lf 3375401) (lf 8707854109065387671632) (lf 3375401) (lf 3375401))) (node (node (lf 1237135) (lf 113260167282716) (lf 1237135) (lf 1237135)) (node (lf 1663171) (lf 7305541231908302716936) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 7231952429390097743908) (lf 7315742763) (lf 7315742763)) (lf 3375473)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 1351843) (lf 8043744272225569259548) (lf 1351843) (lf 1351843)) (node (lf 5436399685) (lf 6789140484234552836104) (lf 5436399685) (lf 5436399685)) (node (lf 131957302051044) (lf 936838889426518052) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10403029131) (lf 14228414548) (lf 10403029131) (lf 10403029131)) (node (lf 837765199679471754) (lf 14630469708) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071971074416656582) (lf 6789068428839538032652) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16712130743) (lf 103361072824368) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570207763) (lf 756683907336044560) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 9298276019115222040654) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120885273) (lf 8707754992490189996044) (lf 8120885273) (lf 8120885273)) (node (lf 8658067521) (lf 7674728343549600366652) (lf 8658067521) (lf 8658067521))) (node (node (lf 51131384569877) (lf 14362001432) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311931) (lf 120959097602096) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876131) (lf 8707745989688981749780) (lf 1876131) (lf 1876131)) (lf 3350935))) (node (node (node (lf 2483200005) (lf 1335320) (lf 2483200005) (lf 2483200005)) (node (lf 96218610196615) (lf 7084369471799921393704) (lf 96218610196615) (lf 96218610196615)) (node (lf 860241) (lf 828737101985349640) (lf 860241) (lf 860241)) (node (lf 16040911023) (lf 828753597881057318) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797112474035109892) (lf 981891932828155950) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1071961176664260750) (lf 136353804124246) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027448465) (lf 7748371178268217606156) (lf 14027448465) (lf 14027448465)) (node (lf 8389615675) (lf 114356189265968) (lf 8389615675) (lf 8389615675))) (node (node (lf 5704458261) (lf 119856431841296) (lf 5704458261) (lf 5704458261)) (node (lf 35737953558569) (lf 909801897895477256) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003542139035) (lf 7231862348601457147924) (lf 138003542139035) (lf 138003542139035)) (node (lf 3490065) (lf 891820485338775620) (lf 3490065) (lf 3490065))) (node (node (lf 121506840682637) (lf 1116998268757737496) (lf 121506840682637) (lf 121506840682637)) (node (lf 138551150198940) (lf 945863680263340100) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315693637) (lf 6789149506826970382372) (lf 7315693637) (lf 7315693637)) (lf 3457357))) (node (node (node (lf 2617368583) (lf 138551552344088) (lf 2617368583) (lf 2617368583)) (node (lf 31339370061863) (lf 102266258800686) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535388921925) (lf 7305739390291907379208) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507124990160) (lf 1062940778773151782) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 5301723143) (lf 136352529055820) (lf 5301723143) (lf 5301723143)) (node (lf 1466419) (lf 9150449851752004452406) (lf 1466419) (lf 1466419)) (node (lf 8929206032956583854226) (lf 936825693676109836) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 14020102025499227422780) (lf 882803390479368242) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12282159251) (lf 7822347307946563190800) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184553) (lf 81370236190740) (lf 136902151184553) (lf 136902151184553)) (node (lf 51132995575837) (lf 936830091722620948) (lf 51132995575837) (lf 51132995575837)) (node (lf 3473695) (lf 8707773038774536716358) (lf 3473695) (lf 3473695))) (node (node (lf 221207) (lf 756690504405811228) (lf 221207) (lf 221207)) (node (lf 96718788228421268019740704) (lf 120959097700444) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16577781927) (lf 891802890870849572) (lf 16577781927) (lf 16577781927)) (lf 3277149))) (node (node (node (lf 2751602697) (lf 878301994170105896) (lf 2751602697) (lf 2751602697)) (node (lf 89464347826477860678582280) (lf 12482871354) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 51132458639373) (lf 882780300735184904) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980582629) (lf 936842187961401386) (lf 16980582629) (lf 16980582629))) (node (node (lf 82209907429028706310520840) (lf 702640708586242064) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 4094058517) (lf 9298276011418640646208) (lf 4094058517) (lf 4094058517)) (node (lf 14832803989) (lf 7231970430594467725324) (lf 14832803989) (lf 14832803989)) (node (lf 1056863) (lf 8117450199120411656248) (lf 1056863) (lf 1056863))) (node (node (lf 6107389979) (lf 11274616856) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393267) (lf 882810541465698342) (lf 138001394393267) (lf 138001394393267)) (node (lf 778327) (lf 8117396136133673811988) (lf 778327) (lf 778327)) (lf 3359023)) (node (node (lf 2214830105) (lf 131951865233436) (lf 2214830105) (lf 2214830105)) (node (lf 97926681115943859833552900) (lf 8707493781512778776584) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906726091) (lf 7453331372673524531236) (lf 15906726091) (lf 15906726091)) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 102265856147496) (lf 1351717) (lf 1351717)) (node (lf 663623) (lf 738665112659066888) (lf 663623) (lf 663623)) (node (lf 1957999) (lf 990882084955062308) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 14631067738) (lf 13624270987) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 116562057658446) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1712209) (lf 7453151215494289850380) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 936856480001851440) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 8043537100045640073232) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 860264503768612872) (lf 101717107859607) (lf 101717107859607)) (node (lf 991257) (lf 909804097522712588) (lf 991257) (lf 991257)) (node (lf 3195139) (lf 8707746011679214305340) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736280084) (lf 16912449560) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362575901) (lf 891817741525762098) (lf 4362575901) (lf 4362575901)) (node (lf 1892515) (lf 7748542319452104507412) (lf 1892515) (lf 1892515)) (lf 3473729))) (node (node (node (lf 10000343173) (lf 107214597963800) (lf 10000343173) (lf 10000343173)) (node (lf 100617059360903) (lf 7896071247040891846696) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 909801896485978120) (lf 1663051) (lf 1663051)) (node (lf 62129722695729) (lf 882796793409601574) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 702640716170477700) (lf 963877534855512118) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62125695688745) (lf 138553095848026) (lf 62125695688745) (lf 62125695688745)) (node (lf 50033618231379) (lf 6567788564747913576460) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980599003) (lf 129749620686896) (lf 16980599003) (lf 16980599003))) (node (node (lf 117108525670547) (lf 7084333429808762830864) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524279136281) (lf 74773770788872) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003407790235) (lf 747678905225494548) (lf 138003407790235) (lf 138003407790235)) (node (lf 3424537) (lf 8117477227315245695044) (lf 3424537) (lf 3424537))) (node (node (lf 121508719730837) (lf 963883575726948376) (lf 121508719730837) (lf 121508719730837)) (node (lf 516151) (lf 1062957277017636932) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 7674593222366639472676) (lf 15906676933) (lf 15906676933)) (lf 3490127))) (node (node (node (lf 10134560903) (lf 13087506460) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999399) (lf 116559910174766) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710789) (lf 828737105206640648) (lf 59928551710789) (lf 59928551710789)) (node (lf 2023667) (lf 7231925411090868355114) (lf 2023667) (lf 2023667))) (node (node (lf 11745239183) (lf 1135020368882270286) (lf 11745239183) (lf 11745239183)) (node (lf 63225878470707) (lf 8043645209526441345082) (lf 63225878470707) (lf 63225878470707)) (node (lf 5704933397) (lf 6936777489418304241676) (lf 5704933397) (lf 5704933397)) (node (lf 16980599005) (lf 8117477217419641045042) (lf 16980599005) (lf 16980599005))) (node (node (lf 14429905047) (lf 9298113855443775946768) (lf 14429905047) (lf 14429905047)) (node (lf 136351858475176) (lf 105013293416468) (lf 136351858475176) (lf 136351858475176)) (node (lf 12839492372788972978204) (lf 1062930883168043028) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3195173) (lf 1062958370959196230) (lf 3195173) (lf 3195173))) (node (node (lf 86441664369572614215221262) (lf 8855193845887406506012) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 106115624304800) (lf 129749620686943) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047258153) (lf 6789203550022498926628) (lf 7047258153) (lf 7047258153)) (lf 3162467))) (node (node (node (lf 92918464454789) (lf 11678277678) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716168319113) (lf 138550948364346) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827939109294114897932) (lf 891787499989942280) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135043461781422292) (lf 846774590507466800) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 114908697059469) (lf 864770297587499024) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825508373) (lf 963886874261880908) (lf 3825508373) (lf 3825508373)) (node (lf 5839151175) (lf 7748479264659274694668) (lf 5839151175) (lf 5839151175)) (node (lf 974959) (lf 891813888269008952) (lf 974959) (lf 974959))) (node (node (lf 14698127515) (lf 927833887449874456) (lf 14698127515) (lf 14698127515)) (node (lf 102816351084699) (lf 105014501376038) (lf 102816351084699) (lf 102816351084699)) (node (lf 1802400) (lf 7305757411287486660628) (lf 1802400) (lf 1802400)) (lf 3244337)) (node (node (lf 4362346521) (lf 9150404801462079504412) (lf 4362346521) (lf 4362346521)) (node (lf 1026937276495052932) (lf 6789068426640514777096) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846250187) (lf 7305793448880598712356) (lf 16846250187) (lf 16846250187)) (lf 3375481))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 12953329809) (lf 9298023790048298139676) (lf 12953329809) (lf 12953329809)) (node (lf 5302181895) (lf 8117233999950018412552) (lf 5302181895) (lf 5302181895)) (node (lf 68727060930637) (lf 882795693897973796) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 92368641532038) (lf 13087752250) (lf 92368641532038) (lf 92368641532038)) (node (lf 101166412513416) (lf 119859653066816) (lf 101166412513416) (lf 101166412513416)) (node (lf 114912858300615) (lf 936823496263729160) (lf 114912858300615) (lf 114912858300615)) (node (lf 138555109966036) (lf 909828284765110320) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 114909770817673) (lf 85771570872336) (lf 114909770817673) (lf 114909770817673)) (node (lf 1499191) (lf 981902372551442508) (lf 1499191) (lf 1499191)) (node (lf 135254360342678) (lf 7674728317161321299980) (lf 135254360342678) (lf 135254360342678)) (node (lf 2056383) (lf 8117504242315940200504) (lf 2056383) (lf 2056383))) (node (node (lf 14698373275) (lf 11677319192) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 105015977410608) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942181) (lf 846758100785922068) (lf 942181) (lf 942181)) (lf 3359031))) (node (node (node (lf 1089541) (lf 878301992559493136) (lf 1089541) (lf 1089541)) (node (lf 125355399856260) (lf 117659019165736) (lf 125355399856260) (lf 125355399856260)) (node (lf 7047012361) (lf 747672311913824264) (lf 7047012361) (lf 7047012361)) (node (lf 16175194347) (lf 828753594659766310) (lf 16175194347) (lf 16175194347))) (node (node (lf 1155085) (lf 16644333688) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 117661971955796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436465169) (lf 6125057699778824273932) (lf 5436465169) (lf 5436465169)) (node (lf 13872528070710259417144) (lf 990900775847247920) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161240211) (lf 100065222246416) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 860278797419986952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961242) (lf 990868890815528972) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178765) (lf 8117477222917199183932) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186389) (lf 100060658843672) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472891) (lf 882808887433527356) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990819) (lf 8117513229723985657876) (lf 1990819) (lf 1990819)) (lf 3293509))) (node (node (node (lf 13221601413) (lf 113262784528408) (lf 13221601413) (lf 13221601413)) (node (lf 8486322021408760414342) (lf 1134999473396219944) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99740291233316286277107722) (lf 7231925392399170682888) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 111225344864161882050265136) (lf 8117477210822571278374) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 85771571798148) (lf 1116999922857476160) (lf 85771571798148) (lf 85771571798148)) (node (lf 62126769446953) (lf 7896071250339426730030) (lf 62126769446953) (lf 62126769446953)) (node (lf 120410953392339) (lf 6567806579146423091212) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846250171) (lf 828760194950823986) (lf 16846250171) (lf 16846250171))) (node (node (lf 116558232961156) (lf 7600923328666862616592) (lf 116558232961156) (lf 116558232961156)) (node (lf 8120639529) (lf 882782499154460684) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 7748398204264028389396) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 8707800059272789360708) (lf 3440925) (lf 3440925))) (node (node (lf 8117414157133615939724) (lf 1117012562409111576) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564847) (lf 990902975072010314) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 7748398213060121411620) (lf 1892455) (lf 1892455)) (lf 3359067))) (node (node (node (lf 11208417415) (lf 963877533110681628) (lf 11208417415) (lf 11208417415)) (node (lf 31338833158153) (lf 105565330604086) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132727140421) (lf 7674692286165279014920) (lf 51132727140421) (lf 51132727140421)) (node (lf 16577880243) (lf 7453367404769078444074) (lf 16577880243) (lf 16577880243))) (node (node (lf 7600842263877932630150) (lf 1080981571400237142) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1089971177395601554) (lf 7896134310629814681664) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51132995510293) (lf 7231952416195958210572) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980484317) (lf 1062947375842918450) (lf 16980484317) (lf 16980484317))) (node (node (lf 84626873552489231146975240) (lf 756690501989793816) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 32439015923739) (lf 891817740586237988) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053766813) (lf 801722104512135188) (lf 139103053766813) (lf 139103053766813)) (node (lf 3211559) (lf 8707854105766852788298) (lf 3211559) (lf 3211559))) (node (node (lf 1269911) (lf 102265050841116) (lf 1269911) (lf 1269911)) (node (lf 680003) (lf 6789032397843495747592) (lf 680003) (lf 680003)) (node (lf 108807751488355205487820840) (lf 801730900605157412) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3244397)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 319523) (lf 7896134290838605381660) (lf 319523) (lf 319523)) (node (lf 1035941177349128326) (lf 6272631650169745866760) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104396091621) (lf 8707755005684329529380) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5033271307) (lf 1597516) (lf 5033271307) (lf 5033271307)) (node (lf 10994736881380117200906) (lf 13825065036) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912858267791) (lf 1062924286098735112) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712130803) (lf 882808885621522480) (lf 16712130803) (lf 16712130803))) (node (node (lf 936836693155233928) (lf 6420223621556246741008) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 93694038668630720082395158) (lf 1135043453861691468) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839167513) (lf 7453376395475658784780) (lf 5839167513) (lf 5839167513)) (node (lf 137455464202430) (lf 1062950674377801784) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 18143888187405) (lf 622616) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548349) (lf 108864469516336) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 7748515297854340235284) (lf 1925349) (lf 1925349)) (lf 3359035))) (node (node (node (lf 1409392645) (lf 107212852920344) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952419553314) (lf 138549740404776) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 860229) (lf 7674611221371986198536) (lf 860229) (lf 860229)) (node (lf 16040943823) (lf 6936777503711955402790) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887580933094851559428) (lf 107214061273134) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 131403384938639) (lf 138552693194836) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843418129) (lf 7305649320498383061004) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389615731) (lf 990902974870536240) (lf 8389615731) (lf 8389615731))) (node (node (lf 1946329107) (lf 113259361976336) (lf 1946329107) (lf 1946329107)) (node (lf 4362543159) (lf 882780300131205128) (lf 4362543159) (lf 4362543159)) (node (lf 121510733439131) (lf 738671705970737172) (lf 121510733439131) (lf 121510733439131)) (node (lf 3375377) (lf 8707854098070271393852) (lf 3375377) (lf 3375377))) (node (node (lf 88521223348365) (lf 954868679756480536) (lf 88521223348365) (lf 88521223348365)) (node (lf 138551351550138) (lf 909834889686761540) (lf 138551351550138) (lf 138551351550138)) (node (lf 7315726437) (lf 1062930883168501780) (lf 7315726437) (lf 7315726437)) (lf 3260747))) (node (node (node (lf 7231862348606289805445) (lf 119859854393368) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31338833174565) (lf 9298122875837170237480) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053955576127045770) (lf 8707664918298619166728) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192107217) (lf 8707800042780114944038) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3154255887) (lf 117660831105100) (lf 3154255887) (lf 3154255887)) (node (lf 11216124835161333678120) (lf 9150666020136072118318) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 120410953375891) (lf 882782497342357516) (lf 120410953375891) (lf 120410953375891)) (node (lf 68726792364093) (lf 7305793456577180106802) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3691192343) (lf 8855301925681393827856) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719529) (lf 1062954524816015372) (lf 106115288719529) (lf 106115288719529)) (node (lf 51133398229021) (lf 846758097833033748) (lf 51133398229021) (lf 51133398229021)) (node (lf 3359007) (lf 8707854102468317904964) (lf 3359007) (lf 3359007))) (node (node (lf 270359) (lf 1135043453861691416) (lf 270359) (lf 270359)) (node (lf 96718788228421268288241712) (lf 1062960575552520266) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040911047) (lf 828752495148138532) (lf 16040911047) (lf 16040911047)) (lf 3539291))) (node (node (node (lf 1140924423) (lf 1135014318951071772) (lf 1140924423) (lf 1140924423)) (node (lf 57728186064937) (lf 136351656640566) (lf 57728186064937) (lf 57728186064937)) (node (lf 51132727140365) (lf 7305793433487435923464) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980582643) (lf 891806191687614506) (lf 16980582643) (lf 16980582643))) (node (node (lf 26939175837705) (lf 1135026965952036954) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825623077) (lf 8043744292016778559552) (lf 3825623077) (lf 3825623077)) (node (lf 14295916693) (lf 8117396131735627300876) (lf 14295916693) (lf 14295916693)) (node (lf 1139548160517701820) (lf 7453367412465659838520) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3959660571) (lf 85767007469592) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 860285396503117862) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053717661) (lf 7305739396888977145876) (lf 139103053717661) (lf 139103053717661)) (node (lf 3162411) (lf 1062963868517335120) (lf 3162411) (lf 3162411))) (node (node (lf 1564823) (lf 116558702215196) (lf 1564823) (lf 1564823)) (node (lf 1728707) (lf 7453115184498247565320) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 828752498369429540) (lf 7181262891) (lf 7181262891)) (lf 3408241)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 9150666010240467468316) (lf 1368227) (lf 1368227)) (node (lf 581701) (lf 6936714436824497684488) (lf 581701) (lf 581701)) (node (lf 138554573168874) (lf 8707800041680603316260) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 11476770955) (lf 14228676692) (lf 11476770955) (lf 11476770955)) (node (lf 1053944579064422562) (lf 16107044940) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071971074416656526) (lf 6936642381429482881036) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16577880279) (lf 1062952873400696880) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570453523) (lf 7600815242275805528080) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957927) (lf 9298276022413756923988) (lf 101717107957927) (lf 101717107957927)) (node (lf 991317) (lf 7674755338759085572108) (lf 991317) (lf 991317)) (node (lf 8658034801) (lf 7748515319844572790844) (lf 8658034801) (lf 8658034801))) (node (node (lf 51131384569869) (lf 14630469656) (lf 51131384569869) (lf 51131384569869)) (node (lf 4094124061) (lf 12818645040) (lf 4094124061) (lf 4094124061)) (node (lf 1925351) (lf 7453376399873705295892) (lf 1925351) (lf 1925351)) (lf 3375425))) (node (node (node (lf 4630683653) (lf 548888) (lf 4630683653) (lf 4630683653)) (node (lf 127005338443943) (lf 819747496258879528) (lf 127005338443943) (lf 127005338443943)) (node (lf 663561) (lf 846751500763267080) (lf 663561) (lf 663561)) (node (lf 16040714415) (lf 7453331373773036159014) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887797112474236461060) (lf 1116999921649516590) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1071961176664227982) (lf 138552827412566) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16174948497) (lf 8117306059743079727116) (lf 16174948497) (lf 16174948497)) (node (lf 8255135803) (lf 1062963868517138480) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946329093) (lf 131951059927056) (lf 1946329093) (lf 1946329093)) (node (lf 35737953558553) (lf 936823495659749384) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003407855819) (lf 7305649324896429572116) (lf 138003407855819) (lf 138003407855819)) (node (lf 3522833) (lf 8707755023276515573828) (lf 3522833) (lf 3522833))) (node (node (lf 121508719763613) (lf 1135012667535654936) (lf 121508719763613) (lf 121508719763613)) (node (lf 138551351550108) (lf 990899676537126980) (lf 138551351550108) (lf 138551351550108)) (node (lf 7315693605) (lf 6936723459416915230756) (lf 7315693605) (lf 7315693605)) (lf 3359055))) (node (node (node (lf 2617434119) (lf 878294296783290396) (lf 2617434119) (lf 2617434119)) (node (lf 26940786663433) (lf 105564793733166) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162635) (lf 7453313342881852227592) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175186128) (lf 828755793683021866) (lf 16175186128) (lf 16175186128))) (node (node (lf 5301985295) (lf 954876383787122766) (lf 5301985295) (lf 5301985295)) (node (lf 3959873587) (lf 981884780365316150) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 990868890009862156) (lf 1744981) (lf 1744981)) (node (lf 114852675792889672121417788) (lf 8707746006181656166450) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429642899) (lf 7896134284241535614992) (lf 14429642899) (lf 14429642899)) (node (lf 105565532897448) (lf 882786897200971796) (lf 105565532897448) (lf 105565532897448)) (node (lf 68725718556701) (lf 945837291111579668) (lf 68725718556701) (lf 68725718556701)) (node (lf 3490079) (lf 936857581124190278) (lf 3490079) (lf 3490079))) (node (node (lf 221199) (lf 7822176177757792567324) (lf 221199) (lf 221199)) (node (lf 106115557171361) (lf 120953259155548) (lf 106115557171361) (lf 106115557171361)) (node (lf 15503777959) (lf 909817289648767012) (lf 15503777959) (lf 15503777959)) (lf 3293533))) (node (node (node (lf 2751668233) (lf 963877533915988008) (lf 2751668233) (lf 2751668233)) (node (lf 101716168335525) (lf 116560715481146) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551661581) (lf 8707745983091911983112) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980582613) (lf 8707800044979138199594) (lf 16980582613) (lf 16980582613))) (node (node (lf 82209907429036952849072140) (lf 756683904919994384) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3422855189) (lf 954876376337989708) (lf 3422855189) (lf 3422855189)) (node (lf 14295802005) (lf 7305757406889440149516) (lf 14295802005) (lf 14295802005)) (node (lf 1007735) (lf 882806689014251576) (lf 1007735) (lf 1007735))) (node (node (lf 10537361555) (lf 783718697226534936) (lf 10537361555) (lf 10537361555)) (node (lf 103916399583387) (lf 882796792805621798) (lf 103916399583387) (lf 103916399583387)) (node (lf 778319) (lf 828743702276407316) (lf 778319) (lf 778319)) (lf 3457327)) (node (node (lf 2214830097) (lf 136349911810076) (lf 2214830097) (lf 2214830097)) (node (lf 125358554259650) (lf 6051198663690790535176) (lf 125358554259650) (lf 125358554259650)) (node (lf 15906726059) (lf 7674692301558441803812) (lf 15906726059) (lf 15906726059)) (lf 3506545)))) (node (node (node (node (lf 1335435) (lf 107212047581200) (lf 1335435) (lf 1335435)) (node (lf 10773348921001831055364) (lf 105564391079976) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047094343) (lf 8707601867903835865096) (lf 7047094343) (lf 7047094343)) (node (lf 7584211047) (lf 8707854084876131860516) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476885643) (lf 14631329882) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 117661569302606) (lf 1433647) (lf 1433647)) (node (lf 5436465229) (lf 7748299120674179547148) (lf 5436465229) (lf 5436465229)) (node (lf 16577650871) (lf 990899676335603760) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 8855193839290336739344) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 630578720997998600) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 8707773006888699510796) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 7453376421863937851452) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736280076) (lf 864786790262095896) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389140541) (lf 105015306682418) (lf 8389140541) (lf 8389140541)) (node (lf 1990891) (lf 909808495569223700) (lf 1990891) (lf 1990891)) (lf 3506497))) (node (node (node (lf 11074084997) (lf 107214866432024) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 8043645199630836695080) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 936823494652854280) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722499121) (lf 8707745999584586399782) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 702640716170477700) (lf 981891933365026870) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416622097) (lf 136355548954736) (lf 35737416622097) (lf 35737416622097)) (node (lf 63228026200147) (lf 6936723446222775697420) (lf 63228026200147) (lf 63228026200147)) (node (lf 16980598971) (lf 6936804531906789441586) (lf 16980598971) (lf 16980598971))) (node (node (lf 117108525670533) (lf 7822203192758487072784) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362543145) (lf 860278797688422412) (lf 4362543145) (lf 4362543145)) (node (lf 990912328639266970) (lf 6567788569145960087572) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3473689) (lf 909834883848290372) (lf 3473689) (lf 3473689))) (node (node (lf 121508719730829) (lf 1080980466318344216) (lf 121508719730829) (lf 121508719730829)) (node (lf 516143) (lf 1062957271447494724) (lf 516143) (lf 516143)) (node (lf 15906676901) (lf 747687705076613156) (lf 15906676901) (lf 15906676901)) (lf 3539279))) (node (node (node (lf 11208302727) (lf 878301993364799516) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241161) (lf 119858445107246) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 8707691939896383438856) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056435) (lf 7305739408983605051434) (lf 2056435) (lf 2056435))) (node (node (lf 13892722831) (lf 963886881576763476) (lf 13892722831) (lf 13892722831)) (node (lf 102816619585683) (lf 9298023806540972556346) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995625029) (lf 7305712370893166362636) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980598973) (lf 909824988243640370) (lf 16980598973) (lf 16980598973))) (node (node (lf 963870385950048390) (lf 8043744265628499492880) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1116998273120780456) (lf 81370840555540) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 14832853205) (lf 7231925398996240449556) (lf 14832853205) (lf 14832853205)) (node (lf 3227941) (lf 936859780147445834) (lf 3227941) (lf 3227941))) (node (node (lf 1319067) (lf 9150341751067296202780) (lf 1319067) (lf 1319067)) (node (lf 106115624272032) (lf 5460866824533992112136) (lf 106115624272032) (lf 106115624272032)) (node (lf 8121098345) (lf 6936777502612443775012) (lf 8121098345) (lf 8121098345)) (lf 3309923))) (node (node (node (lf 756683911430455428) (lf 13087653934) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 828755251310133384) (lf 12885524544) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695823) (lf 8707754990291166740488) (lf 1695823) (lf 1695823)) (node (lf 138555110080740) (lf 882803388063301680) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 114908697059465) (lf 954842291477086224) (lf 114908697059465) (lf 114908697059465)) (node (lf 4093943829) (lf 981901273039798348) (lf 4093943829) (lf 4093943829)) (node (lf 135804116164807) (lf 8117414146134136815628) (lf 135804116164807) (lf 135804116164807)) (node (lf 909407) (lf 8707755016679445807160) (lf 909407) (lf 909407))) (node (node (lf 12550627475) (lf 954855485616750616) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109995) (lf 1062954526560845862) (lf 138001260109995) (lf 138001260109995)) (node (lf 14765654176) (lf 7453331363877431509012) (lf 14765654176) (lf 14765654176)) (lf 3326257)) (node (node (lf 4362346513) (lf 7084387479601361141788) (lf 4362346513) (lf 4362346513)) (node (lf 1026937276495052932) (lf 6936642379230459625480) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846250155) (lf 7453367401470543560740) (lf 16846250155) (lf 16846250155)) (lf 3424633))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1319057) (lf 954848888547278876) (lf 1319057) (lf 1319057)) (node (lf 127008023109831) (lf 666607518621007880) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429734148749317144652) (lf 8707745998485074772004) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 92368641532036) (lf 12886237248) (lf 92368641532036) (lf 92368641532036)) (node (lf 101166412497032) (lf 131954281152576) (lf 101166412497032) (lf 101166412497032)) (node (lf 131405666967755) (lf 8707800026287440527368) (lf 131405666967755) (lf 131405666967755)) (node (lf 2023543) (lf 990893079265738800) (lf 2023543) (lf 2023543))) (node (node (lf 720655664502898824) (lf 7084252365015470014480) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772796967) (lf 1080981565829988428) (lf 31339772796967) (lf 31339772796967)) (node (lf 135254360244374) (lf 8117450174931155845132) (lf 135254360244374) (lf 135254360244374)) (node (lf 2023663) (lf 936849884542795832) (lf 2023663) (lf 2023663))) (node (node (lf 8043618171440365453450) (lf 12214255640) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 103360468844592) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 8707709960891962720276) (lf 876647) (lf 876647)) (lf 3408183))) (node (node (node (lf 1409359877) (lf 954870333050617872) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 119858042454056) (lf 1368103) (lf 1368103)) (node (lf 663621) (lf 8707610875103090622472) (lf 663621) (lf 663621)) (node (lf 16175194343) (lf 846767993437683750) (lf 16175194343) (lf 16175194343))) (node (node (lf 42333143932939) (lf 16644595832) (lf 42333143932939) (lf 42333143932939)) (node (lf 91277957943850287122137102) (lf 119860995244116) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843434513) (lf 738667307924226060) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130745) (lf 108858631045168) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161436819) (lf 102264245534736) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 105012487651336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357895706) (lf 8707854071681992327180) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244301) (lf 8707773033276978577468) (lf 3244301) (lf 3244301))) (node (node (lf 103914386186381) (lf 1116992771199516696) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021021) (lf 105015977771068) (lf 139100906021021) (lf 139100906021021)) (node (lf 1597603) (lf 8707809040083765051412) (lf 1597603) (lf 1597603)) (lf 3342661))) (node (node (node (lf 11074183301) (lf 116561319460888) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 7822347321140702724136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 7305712368694143107080) (lf 129207314800843) (lf 129207314800843)) (node (lf 111225898279995991998988336) (lf 909818391173873702) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1171471) (lf 1135012670153392192) (lf 1171471) (lf 1171471)) (node (lf 62125695639569) (lf 9150449847353957941294) (lf 62125695639569) (lf 62125695639569)) (node (lf 133605092925651) (lf 765688909446594572) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846119099) (lf 8707691962986127622194) (lf 16846119099) (lf 16846119099))) (node (node (lf 954848892909928580) (lf 7822284257551779889168) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120639513) (lf 909832137485139980) (lf 8120639513) (lf 8120639513)) (node (lf 68725718605909) (lf 765693307493105684) (lf 68725718605909) (lf 68725718605909)) (node (lf 3473693) (lf 8117513256112264724548) (lf 3473693) (lf 3473693))) (node (node (lf 8117414155484147122316) (lf 1135026961187029016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 111057654333503) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 765702103586127908) (lf 7047274567) (lf 7047274567)) (lf 3391835))) (node (node (node (lf 13355901063) (lf 981891931620196380) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999397) (lf 12214435894) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928820162629) (lf 8117414143935113560072) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846315731) (lf 882798992432857130) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187857) (lf 1117010368419266646) (lf 1187857) (lf 1187857)) (node (lf 1089973376418857106) (lf 8855392024062220468288) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510330785989) (lf 7305739392490930634764) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980484285) (lf 8117414170323392626744) (lf 16980484285) (lf 16980484285))) (node (node (lf 1269787) (lf 10469212184) (lf 1269787) (lf 1269787)) (node (lf 67623924949035) (lf 105014367158308) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980353237) (lf 8707664924895688933396) (lf 16980353237) (lf 16980353237)) (node (lf 3227943) (lf 1062960569982451786) (lf 3227943) (lf 3227943))) (node (node (lf 1269903) (lf 105563585773596) (lf 1269903) (lf 1269903)) (node (lf 1614019) (lf 6936606350433440595976) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 8707664933691781955620) (lf 1925227) (lf 1925227)) (lf 3342701)))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (node (lf 352291) (lf 8855392004271011168284) (lf 352291) (lf 352291)) (node (lf 1035945575395639430) (lf 738665108900970504) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135039063399416036) (lf 909817291662245924) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5033517067) (lf 13825761358) (lf 5033517067) (lf 5033517067)) (node (lf 102816082649227) (lf 14227767372) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717255) (lf 6051198665889813790732) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130791) (lf 909830483788398640) (lf 16712130791) (lf 16712130791))) (node (node (lf 936836693155217544) (lf 6715371526736136437776) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 93696104730989123407855654) (lf 7896161339924160348238) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 991319) (lf 7674737324360576057356) (lf 991319) (lf 991319)) (node (lf 8658067577) (lf 7305793462074738245692) (lf 8658067577) (lf 8658067577))) (node (node (lf 33537050976269) (lf 13825064984) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575931) (lf 111063492804656) (lf 4362575931) (lf 4362575931)) (node (lf 1990885) (lf 8117450179329202356244) (lf 1990885) (lf 1990885)) (lf 3391803))) (node (node (node (lf 2483134469) (lf 107213658325016) (lf 2483134469) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 783718699239850024) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 565257) (lf 765686710423339016) (lf 565257) (lf 565257)) (node (lf 16040943791) (lf 7231925408891845099558) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887797105876965343236) (lf 927848737299611694) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 855780147877691534) (lf 119861129461846) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7583965201) (lf 7453223273088327909388) (lf 7583965201) (lf 7583965201)) (node (lf 8389615723) (lf 1062960569982206000) (lf 8389615723) (lf 8389615723))) (node (node (lf 1946361877) (lf 116557896908816) (lf 1946361877) (lf 1946361877)) (node (lf 3825655833) (lf 891817738707189768) (lf 3825655833) (lf 3825655833)) (node (lf 138003542139083) (lf 6567779561946705330196) (lf 138003542139083) (lf 138003542139083)) (node (lf 3408145) (lf 7453376426261984362564) (lf 3408145) (lf 3408145))) (node (node (lf 103914654638229) (lf 981890277923356696) (lf 103914654638229) (lf 103914654638229)) (node (lf 1135012671898730652) (lf 909834883244310596) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047258181) (lf 747687701318516772) (lf 7047258181) (lf 7047258181)) (lf 3342667))) (node (node (node (lf 1105927) (lf 131954482479128) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 9298140890235679752232) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173196812426) (lf 6936804508817045258248) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507124990160) (lf 945847188192903206) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 5301739535) (lf 119859854393420) (lf 5301739535) (lf 5301739535)) (node (lf 11216124826914795094032) (lf 9298276001523035996206) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 133605092909203) (lf 891789696731316236) (lf 133605092909203) (lf 133605092909203)) (node (lf 14020102025499227553884) (lf 7453367409167124955186) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 5838675991) (lf 9150449830861283524624) (lf 5838675991) (lf 5838675991)) (node (lf 136902151184567) (lf 860278798225293332) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718605853) (lf 882786895388868628) (lf 68725718605853) (lf 68725718605853)) (node (lf 3408159) (lf 1062957271447568452) (lf 3408159) (lf 3408159))) (node (node (lf 270351) (lf 92369446043676) (lf 270351) (lf 270351)) (node (lf 96718788228421268288241696) (lf 114356189388880) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 846766893926055972) (lf 16040911015) (lf 16040911015)) (lf 3178845))) (node (node (node (lf 22541666230281) (lf 11275624488) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727649128457) (lf 138550679928886) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928820162573) (lf 7453367386077380771848) (lf 59928820162573) (lf 59928820162573)) (node (lf 16712098005) (lf 8707755008982864412714) (lf 16712098005) (lf 16712098005))) (node (node (lf 44533509398541) (lf 1117024662070427760) (lf 44533509398541) (lf 44533509398541)) (node (lf 3825623061) (lf 8855401031261475225664) (lf 3825623061) (lf 3825623061)) (node (lf 14832804037) (lf 828739304229896204) (lf 14832804037) (lf 14832804037)) (node (lf 1056887) (lf 7674728341350577111096) (lf 1056887) (lf 1056887))) (node (node (lf 6107144219) (lf 1080949679992307736) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648939) (lf 860288695038050342) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135028616763703452) (lf 7453313349478921994260) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3195179) (lf 1062970465587101788) (lf 3195179) (lf 3195179))) (node (node (lf 1564815) (lf 117658213859356) (lf 1564815) (lf 1564815)) (node (lf 1613893) (lf 8117197971152999383048) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 8707691955289546227748) (lf 16040960235) (lf 16040960235)) (lf 3441009)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 95668786282536) (lf 1400995) (lf 1400995)) (node (lf 7047012421) (lf 7231862342004387381256) (lf 7047012421) (lf 7047012421)) (node (lf 138554371817700) (lf 945846088681275428) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624254603) (lf 14362632278) (lf 13624254603) (lf 13624254603)) (node (lf 1053937981793255562) (lf 16643981388) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1071971074416623758) (lf 7231790286609372577804) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16577880247) (lf 891820483057057840) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659219) (lf 7822176171160722800656) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 9298276023513268551766) (lf 101717107957911) (lf 101717107957911)) (node (lf 696345) (lf 7748542315054057996300) (lf 696345) (lf 696345)) (node (lf 8658034753) (lf 8117450201319434911804) (lf 8658034753) (lf 8658034753))) (node (node (lf 85835946946058649289785356) (lf 16107044888) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107771) (lf 129755190755376) (lf 8389107771) (lf 8389107771)) (node (lf 1990887) (lf 891794097059708948) (lf 1990887) (lf 1990887)) (lf 3408193))) (node (node (node (lf 4630814725) (lf 1597464) (lf 4630814725) (lf 4630814725)) (node (lf 100616656707719) (lf 864783492532666408) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047094281) (lf 882780298319101960) (lf 7047094281) (lf 7047094281)) (node (lf 8855513644349823500462) (lf 846767996390572070) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 86321394720907) (lf 1135014320159031342) (lf 86321394720907) (lf 86321394720907)) (node (lf 35737416622121) (lf 131956025983066) (lf 35737416622121) (lf 35737416622121)) (node (lf 131955422773392) (lf 738667311682322444) (lf 131955422773392) (lf 131955422773392)) (node (lf 16980599027) (lf 120953259130928) (lf 16980599027) (lf 16980599027))) (node (node (lf 5704491029) (lf 136349106503696) (lf 5704491029) (lf 5704491029)) (node (lf 66524816023607) (lf 990866691188293640) (lf 66524816023607) (lf 66524816023607)) (node (lf 120410684874907) (lf 738671709728833556) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293461) (lf 7674755369545411149892) (lf 3293461) (lf 3293461))) (node (node (lf 103914386137229) (lf 116553870311448) (lf 103914386137229) (lf 103914386137229)) (node (lf 532543) (lf 107764958167108) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 7231871364596804927524) (lf 6778560549) (lf 6778560549)) (lf 3408207))) (node (node (node (lf 4765048839) (lf 10940022812) (lf 4765048839) (lf 4765048839)) (node (lf 57727649128487) (lf 11677564974) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388921869) (lf 7674674271766769500168) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175169744) (lf 846770192460939306) (lf 16175169744) (lf 16175169744))) (node (node (lf 9731956875) (lf 963883583041880142) (lf 9731956875) (lf 9731956875)) (node (lf 7717969971) (lf 9298276005921082507318) (lf 7717969971) (lf 7717969971)) (node (lf 6241820755) (lf 76972793659404) (lf 6241820755) (lf 6241820755)) (node (lf 14020102025498287898684) (lf 8117459203021131530290) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 12282159239) (lf 8043708236831480463376) (lf 12282159239) (lf 12282159239)) (node (lf 1116998273120780456) (lf 891817739512496148) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725718491165) (lf 990873288056373268) (lf 68725718491165) (lf 68725718491165)) (node (lf 3522847) (lf 8707800060372300988486) (lf 3522847) (lf 3522847))) (node (node (lf 188431) (lf 7895963154052764991516) (lf 188431) (lf 188431)) (node (lf 869299194305118368) (lf 1062970465587028060) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1108016365720617126) (lf 936838887815643172) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3318163))) (node (node (node (lf 79790579942186610048679940) (lf 1116999921246863400) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92919941079177) (lf 131953878499386) (lf 92919941079177) (lf 92919941079177)) (node (lf 59929625468941) (lf 7453376393276635529224) (lf 59929625468941) (lf 59929625468941)) (node (lf 16711983317) (lf 1062942977796407338) (lf 16711983317) (lf 16711983317))) (node (node (lf 82209907429036952849072136) (lf 9663873040) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094107685) (lf 963883575726948428) (lf 4094107685) (lf 4094107685)) (node (lf 990909030104334484) (lf 7453331359479384997900) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007727) (lf 8707746009480191049784) (lf 1007727) (lf 1007727))) (node (node (lf 10537361547) (lf 864783491727163416) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393259) (lf 909832139229970470) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832771233) (lf 8707691946493453205524) (lf 14832771233) (lf 14832771233)) (lf 3178801)) (node (node (lf 4362346525) (lf 138548935098396) (lf 4362346525) (lf 4362346525)) (node (lf 116561454579844) (lf 6124985639985762959368) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040943819) (lf 846766896878944292) (lf 16040943819) (lf 16040943819)) (lf 3539313)))) (node (node (node (node (lf 1597579) (lf 10939924496) (lf 1597579) (lf 1597579)) (node (lf 92370051022980) (lf 11274911784) (lf 92370051022980) (lf 92370051022980)) (node (lf 5436399625) (lf 747672308155727880) (lf 5436399625) (lf 5436399625)) (node (lf 7584211023) (lf 1062939679261524004) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 16107462768) (lf 13624369291) (lf 13624369291)) (node (lf 26941189349415) (lf 131955220676686) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843434573) (lf 8117234002149041668108) (lf 62127843434573) (lf 62127843434573)) (node (lf 9150697582724241866934) (lf 107759119401008) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013723795) (lf 9150341744470226436112) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 860268901815189512) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 8117504218126684389388) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293443) (lf 891816087292264508) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663780156267462668) (lf 1080959575597105176) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311901) (lf 882806688410271800) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925315) (lf 8707773011286746021908) (lf 1925315) (lf 1925315)) (lf 3522881))) (node (node (node (lf 13221568645) (lf 107215269134360) (lf 13221568645) (lf 13221568645)) (node (lf 6715398561535624495238) (lf 9298023796645367906344) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291233317385855918146) (lf 74773770403848) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 62129454063665) (lf 7674737338654227218470) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 79174300680324) (lf 1116999922186387510) (lf 79174300680324) (lf 79174300680324)) (node (lf 62126769446959) (lf 138554572243056) (lf 62126769446959) (lf 62126769446959)) (node (lf 102158438020456222141603906) (lf 7231871351402665394188) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315739) (lf 7231952437086679138354) (lf 16846315739) (lf 16846315739))) (node (node (lf 85771907383428) (lf 7895990169053459496976) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362543129) (lf 105012756086796) (lf 4362543129) (lf 4362543129)) (node (lf 1126020867820241050) (lf 747678908983590932) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3490073) (lf 8707773037675025088580) (lf 3490073) (lf 3490073))) (node (node (lf 6936696433977169445004) (lf 1117009263874179096) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1581247) (lf 945864779774967878) (lf 1581247) (lf 1581247)) (node (lf 1876165) (lf 8707610890496253411364) (lf 1876165) (lf 1876165)) (lf 3227987))) (node (node (node (lf 13355786375) (lf 864780749122306076) (lf 13355786375) (lf 13355786375)) (node (lf 31339370061861) (lf 131953073193006) (lf 31339370061861) (lf 31339370061861)) (node (lf 59929625469003) (lf 7231970428395444469768) (lf 59929625469003) (lf 59929625469003)) (node (lf 1990867) (lf 7674674290458467172394) (lf 1990867) (lf 1990867))) (node (node (lf 11745222795) (lf 981901280086278228) (lf 11745222795) (lf 11745222795)) (node (lf 133603213631667) (lf 954868679756578880) (lf 133603213631667) (lf 133603213631667)) (node (lf 6241820741) (lf 8117369110137863028748) (lf 6241820741) (lf 6241820741)) (node (lf 139105067180253) (lf 8117504239017405317170) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1677893641) (lf 8855401004873196158992) (lf 1677893641) (lf 1677893641)) (node (lf 136352328261800) (lf 860278799299035172) (lf 136352328261800) (lf 136352328261800)) (node (lf 16980353243) (lf 7305712375291212873748) (lf 16980353243) (lf 16980353243)) (node (lf 3309861) (lf 8707800062571324244042) (lf 3309861) (lf 3309861))) (node (node (lf 1319063) (lf 9297915703657241051164) (lf 1319063) (lf 1319063)) (node (lf 1597507) (lf 6051162634893771505672) (lf 1597507) (lf 1597507)) (node (lf 66528037642281) (lf 7231925407792333471780) (lf 66528037642281) (lf 66528037642281)) (lf 3211625))) (node (node (node (lf 79174032212100) (lf 12215148598) (lf 79174032212100) (lf 79174032212100)) (node (lf 101166412513444) (lf 113262583201856) (lf 101166412513444) (lf 101166412513444)) (node (lf 100948774286038799349235726) (lf 8117477194329896861704) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 138555110080724) (lf 97863514603568) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 88520417976457) (lf 1080943082922508304) (lf 88520417976457) (lf 88520417976457)) (node (lf 1387141674337452068) (lf 1080980466318344268) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 118211661586583) (lf 8707709956493916209164) (lf 118211661586583) (lf 118211661586583)) (node (lf 115457138689183988937637950) (lf 8117477220718175928376) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111123) (lf 963862685005709336) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109979) (lf 882810541734133802) (lf 138001260109979) (lf 138001260109979)) (node (lf 1704096) (lf 7674692292762348781588) (lf 1704096) (lf 1704096)) (lf 3375413)) (node (node (lf 10805813393) (lf 9297996768450533867548) (lf 10805813393) (lf 10805813393)) (node (lf 1630279) (lf 7231790284410349322248) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 7674728330355460833316) (lf 15772246187) (lf 15772246187)) (lf 3449251))))) (node (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 1581217) (lf 963856087936237596) (lf 1581217) (lf 1581217)) (node (lf 1035945575865442498) (lf 8707529810309797806088) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788191944845590604) (lf 7453376408669798318116) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1138699) (lf 13087801408) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 136352327729216) (lf 1400875) (lf 1400875)) (node (lf 114912858300559) (lf 990866691792273416) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121147447) (lf 101162049536048) (lf 8121147447) (lf 8121147447))) (node (node (lf 936828446616682632) (lf 7822122127965194256400) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 30239992635415) (lf 1080983764853276748) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108003719927611542) (lf 882782499758440460) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023615) (lf 8707800052675719594040) (lf 2023615) (lf 2023615))) (node (node (lf 1286173) (lf 12482723864) (lf 1286173) (lf 1286173)) (node (lf 9224227824150619963546) (lf 107764957872176) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106994141370981130044981282) (lf 7305793440084505690132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424567))) (node (node (node (lf 2483101701) (lf 963877532305375248) (lf 2483101701) (lf 2483101701)) (node (lf 30239724216359) (lf 131952670539816) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047094341) (lf 765686706665242632) (lf 7047094341) (lf 7047094341)) (node (lf 16175194319) (lf 882796790993518630) (lf 16175194319) (lf 16175194319))) (node (node (lf 42332338626565) (lf 16912769148) (lf 42332338626565) (lf 42332338626565)) (node (lf 131403384971431) (lf 131955623329876) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965261) (lf 6936714439023520940044) (lf 7583965261) (lf 7583965261)) (node (lf 16712122552) (lf 1062958370958917680) (lf 16712122552) (lf 16712122552))) (node (node (lf 7748434236364146507923) (lf 105562780467216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 860285394489851912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439179) (lf 1062926485121990668) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293453) (lf 936852083566051388) (lf 3293453) (lf 3293453))) (node (node (lf 121506572230797) (lf 105558217064472) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472861) (lf 891820491177246788) (lf 139101174472861) (lf 139101174472861)) (node (lf 8929278100447367282850) (lf 990873288862040084) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162443))) (node (node (node (lf 13221666949) (lf 117658683621400) (lf 13221666949) (lf 13221666949)) (node (lf 1384489) (lf 8855392010868080934952) (lf 1384489) (lf 1384489)) (node (lf 1053962173398212802) (lf 8117369107938839773192) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 111225898279995991730552880) (lf 8707773021182350671910) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1140973579) (lf 113262784528460) (lf 1140973579) (lf 1140973579)) (node (lf 62126769446929) (lf 8855392014166615818286) (lf 62126769446929) (lf 62126769446929)) (node (lf 133605361361107) (lf 828739301008605196) (lf 133605361361107) (lf 133605361361107)) (node (lf 9298289549712696230074) (lf 846774593460338738) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 116558702747780) (lf 7896071233846752313360) (lf 116558702747780) (lf 116558702747780)) (node (lf 35737953443865) (lf 105012756545548) (lf 35737953443865) (lf 35737953443865)) (node (lf 51133398294557) (lf 801722100888240148) (lf 51133398294557) (lf 51133398294557)) (node (lf 3490077) (lf 8707809066472044118084) (lf 3490077) (lf 3490077))) (node (node (lf 8117414157133615890572) (lf 1117024657037197336) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738222010417) (lf 111063493050442) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047274535) (lf 8707628904894762926116) (lf 7047274535) (lf 7047274535)) (lf 3473755))) (node (node (node (lf 13356032135) (lf 1116999920441557020) (lf 13356032135) (lf 13356032135)) (node (lf 57727112224777) (lf 116560447045686) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388872717) (lf 846751503716155400) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846315699) (lf 8707746001783609655338) (lf 16846315699) (lf 16846315699))) (node (node (lf 26939175854093) (lf 1135024766928781398) (lf 26939175854093) (lf 26939175854093)) (node (lf 8929061901273685835922) (lf 9150539929242110165056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832804051) (lf 7453313345080875483148) (lf 14832804051) (lf 14832804051)) (node (lf 16980353213) (lf 8707709980683172020280) (lf 16980353213) (lf 16980353213))) (node (node (lf 1946378259) (lf 819740897712504856) (lf 1946378259) (lf 1946378259)) (node (lf 94905178124558541550665770) (lf 860280998456541222) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832803997) (lf 6936804515414115024916) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 990906274210873424) (lf 3309863) (lf 3309863))) (node (node (lf 1564827) (lf 10469605404) (lf 1564827) (lf 1564827)) (node (lf 1630403) (lf 7231754255613330292744) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 6936804524210208047140) (lf 7315742795) (lf 7315742795)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (node (lf 417827) (lf 9150539909450900865052) (lf 417827) (lf 417827)) (node (lf 8486466157489704943750) (lf 6567779555349635563528) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135039063399416036) (lf 8707773020082839044132) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9597722763) (lf 13826023502) (lf 9597722763) (lf 9597722763)) (node (lf 129205167055019) (lf 14362001484) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405532717199) (lf 666609713886167052) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130775) (lf 990895278289027120) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422724115) (lf 7084306408210998558736) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 9298122896727891165262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 712729) (lf 891789699013197836) (lf 712729) (lf 712729)) (node (lf 8658067569) (lf 7453367414664683094076) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129237020685) (lf 14227767320) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026781) (lf 114362027737136) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876163) (lf 882786897804951572) (lf 1876163) (lf 1876163)) (lf 3440955))) (node (node (node (lf 4630618117) (lf 286744) (lf 4630618117) (lf 4630618117)) (node (lf 100617059377319) (lf 8855220874082240544808) (lf 100617059377319) (lf 100617059377319)) (node (lf 7046995977) (lf 801715503818473480) (lf 7046995977) (lf 7046995977)) (node (lf 16040911055) (lf 801732000116785190) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887797112474236461066) (lf 963877534318641198) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1071961176664260774) (lf 131955757547606) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16174948559) (lf 7674584201973245181964) (lf 16174948559) (lf 16174948559)) (node (lf 8389615707) (lf 990906273405468720) (lf 8389615707) (lf 8389615707))) (node (node (lf 46731190542357) (lf 117657408552976) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639543) (lf 891787499385962504) (lf 8120639543) (lf 8120639543)) (node (lf 121510733373595) (lf 6789140490831622602772) (lf 121510733373595) (lf 121510733373595)) (node (lf 3457297) (lf 7674737355146901635140) (lf 3457297) (lf 3457297))) (node (node (lf 103914654638221) (lf 1080969471201902616) (lf 103914654638221) (lf 103914654638221)) (node (lf 1135012671898730652) (lf 936856481008582724) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047258149) (lf 6567788577942053109796) (lf 7047258149) (lf 7047258149)) (lf 3391821))) (node (node (node (lf 2617319431) (lf 136352529055768) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241189) (lf 100067235512366) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058124478159274122) (lf 7231952413996934955016) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175186156) (lf 990883184466690086) (lf 16175186156) (lf 16175186156))) (node (node (lf 5301723147) (lf 131954482479180) (lf 5301723147) (lf 5301723147)) (node (lf 11216124835161333678096) (lf 864791189114060854) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8929188018558074372242) (lf 909804095509233676) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 14020102025499227553852) (lf 7674728338052042227762) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 5838921751) (lf 981863889644388368) (lf 5838921751) (lf 5838921751)) (node (lf 136901614297257) (lf 105013292957716) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718556749) (lf 909808493555744788) (lf 68725718556749) (lf 68725718556749)) (node (lf 3440927) (lf 909835983359918150) (lf 3440927) (lf 3440927))) (node (node (lf 778273) (lf 7084306414808068325404) (lf 778273) (lf 778273)) (node (lf 96718788228421268288176160) (lf 115455701016658) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16577781959) (lf 882795691481890852) (lf 16577781959) (lf 16577781959)) (lf 3195229))) (node (node (node (lf 1677860873) (lf 13087604776) (lf 1677860873) (lf 1677860873)) (node (lf 57728185999369) (lf 105565599039546) (lf 57728185999369) (lf 57728185999369)) (node (lf 59929625468997) (lf 7674728314962298044424) (lf 59929625468997) (lf 59929625468997)) (node (lf 16980533461) (lf 909820590197129258) (lf 16980533461) (lf 16980533461))) (node (node (lf 82209907356971112272592904) (lf 1135043458626453624) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4094058533) (lf 9150666030031676768320) (lf 4094058533) (lf 4094058533)) (node (lf 121510330671253) (lf 8707691942095406694412) (lf 121510330671253) (lf 121510330671253)) (node (lf 1056879) (lf 7748515317645549535288) (lf 1056879) (lf 1056879))) (node (node (lf 3959644179) (lf 1116978477548142616) (lf 3959644179) (lf 3959644179)) (node (lf 103916399648923) (lf 860290894061338662) (lf 103916399648923) (lf 103916399648923)) (node (lf 778331) (lf 7674674278363839266836) (lf 778331) (lf 778331)) (lf 3309867)) (node (node (lf 855771900466610318) (lf 119857237147676) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 5704884293) (lf 630578721601978376) (lf 5704884293) (lf 5704884293)) (node (lf 16846266603) (lf 7231970443788607258660) (lf 16846266603) (lf 16846266603)) (lf 3457393)))) (node (node (node (node (lf 1597575) (lf 3473791) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 100066832859176) (lf 1466531) (lf 1466531)) (node (lf 4765294601) (lf 7305649318299359805448) (lf 4765294601) (lf 4765294601)) (node (lf 138554573168868) (lf 8707809048879858073636) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 11476787339) (lf 14362894422) (lf 11476787339) (lf 11476787339)) (node (lf 1053944578863022218) (lf 16912449612) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071970524325265550) (lf 7305577262904345001996) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577781975) (lf 909834881834975280) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 7895963147455695224848) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669491) (lf 9298276037806919712880) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120868889) (lf 8117477196528920117260) (lf 8120868889) (lf 8120868889)) (node (lf 8657969217) (lf 882808888037507132) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127537679366701088780) (lf 16643981336) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570860061) (lf 882810542271004722) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 7674755343157132083220) (lf 1892547) (lf 1892547)) (lf 3440961))) (node (node (node (lf 9463472261) (lf 107214061027352) (lf 9463472261) (lf 9463472261)) (node (lf 127005875314855) (lf 7822284270745919422504) (lf 127005875314855) (lf 127005875314855)) (node (lf 860169) (lf 891787497708060680) (lf 860169) (lf 860169)) (node (lf 1974385) (lf 7453367402570055188518) (lf 1974385) (lf 1974385))) (node (node (lf 86321394720901) (lf 878307492667850806) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941189333009) (lf 136354072559706) (lf 26941189333009) (lf 26941189333009)) (node (lf 1728595) (lf 8707601870102859120652) (lf 1728595) (lf 1728595)) (node (lf 16980599019) (lf 1062970465587003440) (lf 16980599019) (lf 16980599019))) (node (node (lf 83418980732527781374738436) (lf 138548129792016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339772715033) (lf 105012488110088) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003407855771) (lf 8707601874500905631764) (lf 138003407855771) (lf 138003407855771)) (node (lf 3408153) (lf 7748542345840383574084) (lf 3408153) (lf 3408153))) (node (node (lf 121506572181645) (lf 119852807847960) (lf 121506572181645) (lf 121506572181645)) (node (lf 516155) (lf 107759119622212) (lf 516155) (lf 516155)) (node (lf 1941733) (lf 7453232293481722200100) (lf 1941733) (lf 1941733)) (lf 3457359))) (node (node (node (lf 9597689991) (lf 10469531676) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174537) (lf 113261375242286) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132458688581) (lf 8117396129536604045320) (lf 51132458688581) (lf 51132458688581)) (node (lf 7718199347) (lf 6936777505910978658346) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956871) (lf 1117005970372755534) (lf 9731956871) (lf 9731956871)) (node (lf 7718002739) (lf 7600923351756606799930) (lf 7718002739) (lf 7718002739)) (node (lf 5704933445) (lf 1062926485121531916) (lf 5704933445) (lf 5704933445)) (node (lf 16980599021) (lf 891810589734125618) (lf 16980599021) (lf 16980599021))) (node (node (lf 14429642887) (lf 8855391997673941401616) (lf 14429642887) (lf 14429642887)) (node (lf 136352328261814) (lf 990873288258060308) (lf 136352328261814) (lf 136352328261814)) (node (lf 12839352759550854397980) (lf 81370840170516) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3178789) (lf 990900776652734534) (lf 3178789) (lf 3178789))) (node (node (lf 778255) (lf 8043537106642709839900) (lf 778255) (lf 778255)) (node (lf 869299194305118368) (lf 129755190755432) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047274537) (lf 90166933192740) (lf 7047274537) (lf 7047274537)) (lf 3514795))) (node (node (node (lf 92918464454791) (lf 1134999476013858856) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168335497) (lf 136351925076026) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344827939109294114947140) (lf 7674737322161552801800) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980418773) (lf 828760191729549360) (lf 16980418773) (lf 16980418773))) (node (node (lf 82209907429036952849055752) (lf 783705503086870544) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094107669) (lf 981897974504865868) (lf 4094107669) (lf 4094107669)) (node (lf 1761367) (lf 7674692288364302270476) (lf 1761367) (lf 1761367)) (node (lf 1007711) (lf 7453376419664914595896) (lf 1007711) (lf 1007711))) (node (node (lf 12550643867) (lf 92364077334552) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393243) (lf 990896932522786854) (lf 138001394393243) (lf 138001394393243)) (node (lf 1802448) (lf 7231970434992514236436) (lf 1802448) (lf 1802448)) (lf 3211569)) (node (node (lf 2214797329) (lf 7084369465202851627036) (lf 2214797329) (lf 2214797329)) (node (lf 125357547602052) (lf 666607514862911496) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943787) (lf 8707709969688055742500) (lf 16040943787) (lf 16040943787)) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 13087408144) (lf 1597587) (lf 1597587)) (node (lf 125355601207458) (lf 113260972589096) (lf 125355601207458) (lf 125355601207458)) (node (lf 860231) (lf 6567788562548890320904) (lf 860231) (lf 860231)) (node (lf 7584210991) (lf 7453250308979743342630) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624500363) (lf 16107044931) (lf 13624500363) (lf 13624500363)) (node (lf 25841409253391) (lf 136353267253326) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523155985) (lf 666609717644263436) (lf 44535523155985) (lf 44535523155985)) (node (lf 2039929) (lf 1062957271447273520) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 9297915697060171284496) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418967) (lf 666607518017028104) (lf 135801968418967) (lf 135801968418967)) (node (lf 104576584825608357357961290) (lf 936825695286984716) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326211) (lf 7674755365147364638780) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736230924) (lf 1135002771930857496) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8389107741) (lf 101162049855544) (lf 8389107741) (lf 8389107741)) (node (lf 1925283) (lf 936830093333495828) (lf 1925283) (lf 1925283)) (lf 3547567))) (node (node (node (lf 10000375941) (lf 10939367448) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707362447522) (lf 1080956277062467624) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99739700883462732043010058) (lf 1062924286098276360) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 111225898279995991999184976) (lf 891803992664358950) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 85771571798154) (lf 1135007172595253302) (lf 85771571798154) (lf 85771571798154)) (node (lf 62125695688721) (lf 138555109113976) (lf 62125695688721) (lf 62125695688721)) (node (lf 102157552558725185994768402) (lf 747674510937079820) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315707) (lf 7305739413381651562546) (lf 16846315707) (lf 16846315707))) (node (node (lf 954848892909928580) (lf 9150368766067990708240) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120705081) (lf 846753702135431180) (lf 8120705081) (lf 8120705081)) (node (lf 1126020867820175514) (lf 765693303735009300) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3375389) (lf 8117504248913009967172) (lf 3375389) (lf 3375389))) (node (node (lf 8117288054694580748428) (lf 1135023662652096536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564859) (lf 108864469794886) (lf 1564859) (lf 1564859)) (node (lf 1876133) (lf 6936741473815424745508) (lf 1876133) (lf 1876133)) (lf 3293523))) (node (node (node (lf 11208351879) (lf 927848736091652124) (lf 11208351879) (lf 11208351879)) (node (lf 26940786647049) (lf 136351119769646) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132458688525) (lf 7305757404690416893960) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990835) (lf 828755796904312874) (lf 1990835) (lf 1990835))) (node (node (lf 11745222791) (lf 1117009268907638868) (lf 11745222791) (lf 11745222791)) (node (lf 837769598262853778) (lf 963875879145537600) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241820693) (lf 801717706465624076) (lf 6241820693) (lf 6241820693)) (node (lf 139105067180221) (lf 936846586007912498) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3825410069) (lf 9150666003643397701648) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 105014366699556) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 7748434233061047418900) (lf 14832853149) (lf 14832853149)) (node (lf 3326245) (lf 8707809069770579001418) (lf 3326245) (lf 3326245))) (node (node (lf 1319055) (lf 95667980976156) (lf 1319055) (lf 1319055)) (node (lf 565315) (lf 630578717843881992) (lf 565315) (lf 565315)) (node (lf 7584161833) (lf 7305712384087305895972) (lf 7584161833) (lf 7584161833)) (lf 3342697))) (node (node (node (lf 756683911430455428) (lf 13087719478) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 92919873962120) (lf 116561118134336) (lf 92919873962120) (lf 92919873962120)) (node (lf 100949364644900102929465358) (lf 909801898499457032) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136355684057300) (lf 882806686598234160) (lf 136355684057300) (lf 136355684057300))) (node (node (lf 114908697043081) (lf 1134986279256260624) (lf 114908697043081) (lf 114908697043081)) (node (lf 1387141674337452052) (lf 1117009263874179148) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 135254360342726) (lf 7305793435686459179020) (lf 135254360342726) (lf 135254360342726)) (node (lf 2056439) (lf 909828286778523704) (lf 2056439) (lf 2056439))) (node (node (lf 12550627467) (lf 1080956277062172696) (lf 12550627467) (lf 12550627467)) (node (lf 138001260044443) (lf 105014769811498) (lf 138001260044443) (lf 138001260044443)) (node (lf 843877) (lf 7748479269057321205780) (lf 843877) (lf 843877)) (lf 3391797)) (node (node (lf 12953329821) (lf 7822284264148849655836) (lf 12953329821) (lf 12953329821)) (node (lf 5839118407) (lf 7305577260705321746440) (lf 5839118407) (lf 5839118407)) (node (lf 9224444023324234301610) (lf 7748515306650433257508) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p26346 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1238cc71900090da61db836886d70edc1b545238ade148a23ec57308f912062b98480887f0f8421f444387c2110a21ec3e10879368e2708da2a0770efc81d43f987ca0fe2815c21320553dc61f28f70a06b0f9481a5025877e4092819c3eb2065401e1089006a01b17ac806505584063fda7f1c3e91fc53f961f48fe49f9b08047e6503780ba3ed27e8c3b71fa13cd61f48f3487ef0f941fb41478786051a7ccc3bf1f310abe1e182ae843b084410e421f8422087a148c21505210a5610a82948527085414943f587ca0fd21fdc3e507f50fce1f283f2889f0fa4227444987d21122223c3e9088d0c861e08320864b0f04192432787820c9a1c4c3bf07110e0e1df838287030efc1c042438426090a11fc213047d09161098244852f085414b42df842e0b7a171c21705c508f6109823c881b0f9c206432387820c8a4d2c3bf13490b9e10b82e685c3085c17042e5842e0b9214cc2150531103e1f3840e88170f9c205440787ce101a204c3e70811112e1f4844a889b0fa422644d187d613421eac3bd07a93f9e2dd8fe6a03f085480f45a58b4a40da110c5bf04413fd60ff8ff49f8f085c7e34fad87823eb27c2c0471f09414e31486528e731ff439c42b1847a090c2e682b0a0a30ab406f80d900f51d363a681d8a09f165433d47878ffa1e1a826c6290c9d412e0bb81bc8ed33f743b4504983fe0f62823c6090c16169a822c18102810aae38582ab03dd410e06f80dd004141062b28578a07f3554747818d19a5133e1f584cea07b060406a81ee8e931e7c3a4503b8d760e0a1fcc03d07f1300e31286230b4d1fee3fe87fa97db40ec5f6819103262f6a5f6cc03031a2fb281dcbfb17ca063c63250018b824002267c669024a133a81cc875109e01b441450378b2e005c1214385877e0e1281ac04907f540ce08d84d0a063003c00b807aa05f40a4815502d802601ea815c05b048540a62e885cd0e152b1615f8ac4a04f0fac08d84cea04b1aec1c24f8f87d6133a3b8cf8f0ee1408e06582a4870f0efc1c35021877e1aec1c3501f8bfa027c14b501d8e1a1b42159c3c30565406e1de81ff07a9088e10885bf0445406615790178c6218b42d35015841a02241454d179a2e405468284591a49405668b901508ae342280ac45d1a2f346c68b846f1a01404e7c48722a0231bfc353500f88be116c7a5500d841a0234145500584224012805c5b107e11dae23985b10bd20f7c1068089005e0a2c3b583f08f471f543d150098b7e19ea39ac7d50e69401e020821ca00b010411150038b6e1b9433d500180923e2a7ffc5930b2a1b1a568c5d315a13ff609a819887af0ef410383d69ff7081c1ec4ff99012202c3f54ff781b204227fac3a707b13fce38883cc9fe3080c1ec4fef9f121d5a7f6cfd50e153d761028f5c821b02341444107821a077c0834221842201141104feb840e15f2187c3b9061d3fa61f3806101c2103a7f3c0411f153f9604a84489fc705e40ba84489fc3185c010817303dd3f7e3c98fdd90261dc269ccd2b049a34e23a0c80b0e813f5635b86b50b4d3d7606c810a818717d431a40bf817e002406142418426090279ac09508952b461098ad087b70ef41a683da9a27344c7a18fd51e69344e689845b08b23482689cf5d08e6344a7edc3bd07b53f660e980f29faf05b42924fd588c211646814f698c3e089c15244c78d7a131c29e4f3f9e7e3d0c2388d209e7f11bc23a8d029a3b34747b484731e7d3f4e01f8f9700413f46359817106d13f3e1df86c30c461c2a7e6c5670af13f2e1df86c50e153f2610383da9f8f19a409282e29f8b03641018104838f19642d3868d0cfd07160e281db038d3f0e1a38337159d1c863ac88050e413f0601f813c9f7f1aec3854fbd837603027ddc7e30eb53ee637486129f6f098410d4fb58b1e16242054fb38bce18127d8c0b9034206ac0f74faf86e607ba3f1c7f70fc53eae0d780fd01711dae7d5876a9f5b1a6c0ac83228f4f1e9c7d5c8030f413ea631b84b49f4f0044004807c9f4b1e9c40187569f471a6c0ac85029f431e9c401872287ef010c1fb4f9f83be077415987050649051e31482b282831ae429e4085828e002c0a04083810a001c0414f9b87d23e6a7cecf9702793e6e2fe809f08953e6636183829f2f045c08a81ee9f2b0f942dc83f69f270f0c31982b29f230f0c1584f798c66125a3dec2171ef1000e00180010f793e3e40987e89f1b200c3d34f8b842208823d8c7f10f613e161f28f849f13200c3b547dd88ba3a6a38dc71b0fb93e1e2e08f7e8f7b179c22047a98f521fdc3de4763900a1d8a7c2c5bd09e60fe2156c3c305593e0e1f283f69f031d8c402876c8ec3200c3b04f7f8422088a397c7f10e5d185e0a981570041184e30b858b0c2505460aa815100410f661de83d89efb032c15d80f495a3019c12149a5874207fc1ec43cf876a0f3a341c07700f2008233ec6830b1a19f24d0c9a515a20d1419789a095a32694568832d1361269619f832b067a26927bdc63d0c763c2a7bcc1190cbe0b8a77ecf791de2116c77e4f7988be11c47754f019ef23c042398eea9ef3118422d8ef49eef11cc7874cfb99f633f42388f2a99f711cc2378cfa9eeb0c4c1ab421b8412086a16ec2130b2a0b741224f7380be018c0f7493f857a0b1c49f4f7180860fea7b7c03f0289368e26b84dd1b45) (q (ReplayFast.packedGroup 6 0x1b4a8abc0a903e6066a8aac5bd07ed454e10284b30af545463378677202d453e258857ca29b0814259857ca17b034c85e514b8e0a193a8a4c1830d8a14f28a3c0d501ae00820b4d06d07a102960528169033545160b586b106d1450e103857aa28312d42be46898d12053c188513f840644f61a88fdaa277269484e5139872e29d289bc7870f1d44d66fb8c6904be3a4a899c2631bad44c689891331bd6097c743513384da099c6e55131986231641308c10a25f185c2824fd3812608547e9512d81260302895c33902961a1c1884f3982b2141a091cd170ffa3ce42398f62823f048c08f81eea253180c51551278c062afa892c03d0101448e4cc86031329448626184fea23f001c00880c0a23b07e41cd8711067a0f327e4c3c106963f2288dc3bf02ee07ba88cc177070d43e60a790f8a22f17cc14a50b18cbe19fa7fec16d0a8e3ff27ecc1f30e1e02a4858474b83e61cc43a38fd8832b00dc05c40e98986140a073c16b076e07cc074819501ce03ac3a5873902c503a63a1873f0e721c7c0748162a22316dc33d4fd1a2222aec7e88a86a1fb18cc87e510383d20c9a7e8cfd107420f627e8ca951fa2440c2a18578a22b17ec14b51038c061b243098eb70ace19f27e8ca950c063f442a790a39f9a2aa27e8c3bd0e1e3f2453b91030d620d2c3698a6b100e0b4c3c58fd121462ada888d1111269444e09681f10331444655d870f0d9202fc3098a9513e6180c05481f3132e04b465080850aaa34940cf87470ab6203455b910f8d5e1b4a886c2bf0c89442e01c807ca2131d4c03e510785a63f42882c1590a09440e1628a28a203410c15950ff87d60fa429d50fd81c20aca87dc1d501e943e6344830ea1ef004c09e50f58e9e1eea879c34b1fb543c609a819ea1df1d240cd452382da148a875c22f055e0ab438290eaa1db08bc15990eb83d20c92805c4c31f45059e070900a825704ac0b350e9813e0a5285dc3bf2175439e01e83f4a1cb1d040cd50e38232050a870c58b0b3619fa86fc5bf043d437601d90db8b763dfa86cc3cf0336435e3a3879aa1ab30ec74c842f1d6142c630190b082eb05cc0ba86829fc302dc7f0436b82d60daa869c17302ea00821b5c39706d53df62ef80710c863df407b50d18f8a1ed2867c5df00e23fca866c6ff0dd5432e39487e4a1931aec37550c78e220e4484250c599a6332c22b8ccea187116c74f50c18d261c2a85fc43b217b188423f50bb8d7e0e14331c6630e1542e60228f7ea16f017403e50b5a16a11c422f8e96a16b3a6c22d8eaaa1671ae42ae86eaa163032c30f8f9ea15f05ac1c7819aa15b0e7438883ce86d71ac41b550ab8be60a4a854c711214f0f3c36990a58fce1e52851c55f0af1428603780f4a13f010c1fa509d855a0acc3168296a137081c2bc509983a6421284bc75f0f4942567ee872aa12715742bc50918d6610ec292508f81a61202846c6c50a81059e0b38198a117033424084230c8d422600582e2a10f00fc05d5085879e41b40794fbb8c061c3c2aa816d0d5e10ec3698fbb0a491d263a4880ea107016c1204fd99fb2066a840c5b907e541fe10085690af541f6100857ca0f716ec10f507982f214fa83bc5d3081941d60b6854d20e71abc2924fbb8f222032377cfbb0c0d19260c186c50a7d190e32486ef0c8541c60fa906f8e2e0f3a836c7310f3541ae06c8f90a0d315a4811506780763e2a832c0cd08fd418e3f78646a0c33a6c2338cd2a0bf0254060505d88ca332a82dc6b90a7d1fd63ce87f4a0b3150c82bc2050af140be102857c8e7b1cf43cd5023840215e280cc7b30e55403e3148f90a01718cc7c842a58c420a927f9c0f51efa191a7ebc25b1bad3ede1de8fc89f6307fc7ed475380ae01640f7471d8e3a1d4a7d5c1d90fb13e7e07986451efb1ccc3fa4f698d5e1f5a79fc0cd01e934763138652903300ec10e48178c520aba40ac1250cd20b92409c7e70da90aae1e182aa902300fc7d842b184260ac2405c3c320312026109902e900b0ae47b448039e7e34723fec461201d1fde1dd90228fe30ed47f943df87be402a086c5eb02191f5e2b78fd68fab07847cf47c9806e3eaa3cfc5af1f6d0f461da83d085470eec151428b841a0a2a144c20d051113060fd8f7c86230ee4188422b841608aa116c20b045908a61058228854b0eec152444187c21102186c3b906190c2e1dc830a86cf0edc1b343cd876a0f321e5c3b507950f261da83c887e30f7c1f843e387c6130225ec3e3097912fe1f184be8a4315bc29045258ade149223fc57308fd147e2b7851e8e9f1e7c3a7479d8f3e1e72399c79f0e6507663eb81d88e8f1f5c3a347b98fae1ee23c8c7d70f911cc63eb87308e7b1f5c39e40058f2200123bdc7910ef51d7e3c8875e8e531e44394471d8faa1c723e9c7d50fa51c9e3ea87268f7f1f543df47ef8fe21fba3dbc7f10f6d1dce3f887728f031ff43c047e7901620223e2c80b0f891ebe40587ae8f1b202c3c6477f90161dfa3aac8130ea91c7e409871e8f87204c3e147b390261eca3c5c8130f151e0e40987828fa31f9c3e847798fee1de2392c7f70e491dde40287768b0f200c2c346fd902e1bf23edc8150df91f6640c86fc8eab204437e45878fb2161a3a9c7db0b0d07663a981d88ea31d440ec474f8eaa07623a5c74f03b11c7e3a581d8800b1c7c002471d8e3a) (ReplayFast.packedGroup 6 0x221415a886ca4830eac1d981770711417e021905ea47f44c412e826b183148f604485e90511441634d9104a4771a1c18752398126023c7c8523780ca1022266c01302a61332227c5f5089d48d62e5840aa4631c2438281570a0a44ce03081ee846b08d41924fdf84d209bc8994c7785760f247ef87f6883b48d463b92310846107263bd23518ee31bc20d8c70a46b48dc9189235083948de63b8c6aa46b48c421a8f2e883b10747a05231885248c2919c5c7045948c621784171ea5107621a841d1e6131de9188c83082a31da918c427082231e2917c087049a0924592522d81b607ba424c21307ce174c7ea4847908e21242d34f2383ea07ec0fc88f0941f283c23784591e45283e78a845d1e1d27fe4b78131141d26ae4ff8135025a26aa4ffc969026227fa915c2d305fd48a62fe809f0ac61132845c61d019a1e6c3cc87310f721fbc84580f4a44f18ac2d34721813a14bc2264075805a097c075821b0e4201d2912c093052d42be0fa90aea447016c03e52218cbe475290fc65f0cf540367f7900ca43b19cc1d9521b84ee40aa90cc59b0b1a185290bc20d053a04328f4c0930529136e26d845723d1485618982e0a42716e41fb5191841a16ac8c85211803204f281ac11902791e7e016879e8b83170481a502d807240b40a1520f8b5e086a906c5f3052d482e3738680a1eb43d423f520980b60202903c65f02320b92902c5bf2405477e32f91dea40700ec7bf52018b7a45ca5d3c589174d47fe22d83f0a3fb197c1724f8780923e1a84bc035212e0fc28fdc45f031e281a8fcc3f7020947de1e89063a0c61e628fad0a50da1419e2dd9066a17316ec85c51f38be2111a86cc05d081142662aa84ab015207cc387839d058e426486c50c58d8a060c1c350a78e221abc85350b5a16a43128f8cc8f1a9e116c6a651ef8426084413e507780ce41da8f6c055045946b6045845f23591e363c68368a3d716f41f951e98a3a2bea8f3c5f30c2147963ab821aa3c717c42254fa98bfa1132302c5e708c2475c8f08fa90c09478604584610159477e1b682e4a3bb3e8c17151d78116179c8eb51db8626090a8ecc4b108151c663b18718a3af118422051d586260b8a8e9c09d013e0e1a79cc69b1e7147462c585890906102c8e7c0110895473601f81452397006406051c98492086a8e0c3bf077a06e48e051c789ce15e25a5c4591695471638f8792a38707d486c5171877e0ef48b851c18dce0eb28dfc6e3237b16dc34051bb8c722ed28bfc5b722fd46e623783dea18f07ec86351b78ec208b28dac011017945ae01b916aa367002c00c80baa363002c00c80bca35f0a741654f9f8c063e7a8d6c51d088546ae7c68440a3531dbc393918493370afc163899aa34f19747c749238666248a8d2c59b0531468e7c4828aa2fb0ce41a48a62974f164c30a4b1d877e0f041e1829322fa0a42043cb1d174e021a8d0ca150576286a8cfc5930c1946760dc813ea33716dc33c859b0c191dc615f910d0ee21fda560c2c7057e2b028ccc5f11e69465e30691958b3619ea8c7c0070026050a5dfc01304892e9e5d38bb5231e104c5df5193811202b25d3d18f0856107c5d34b2d8bfa027c14c4b1d810e2c741e183c10b12091402d918f165946462f48586965b2cb42108437177d2cb6596841f166d2e662f5844096c7164c2254b1d810e2c747c14b558d4e2682593c57301a6076258ed18f077e0f041e180070016011c01e8049048a16541738b1d16aa2d8c1798b98963b2c9c5ac842316393ea623d80e51f512c9e1df83c105ce108459082f3164d1efe3df875ca31f0f041e1918d8ba6019c1225189888e11248bec593002209128b5c07d2157004405d40b181161d7439380b09ee3120c7cd4b7b80ba10325bcc08b01612dbe2de84ed1ee12db62f8860c96d70efc1e1917a96d32a1c1998a6a96bb0efc1e190aa969b0d8453c4b238b5618e43024087a312021c5ae8b23167716fc8024b2396d22dbc5bd8b4d010e2d748b5870903da078459d8b6b16da09e4591810516f2193c075863912652dae1df83c105da2daa5b7c3bf077a45f41d58b4d16de0efc1e0918ca2fb2d340438b5d077e0f048be8b6f231b0bc45b5d16716d545f68c583bf03c2079c1de86e922f9462e2dd9004a313021c5ae9187808a088a8c2c089016145be0db808496ef00640a14b7586c22d9e2f49014810f45ac123916916d60bcc1778b4d16de46145bc85af16ce06d459d802d0436021c5b8c7250eb52d9e1df83bd22de0212043c3bf0786061c0dc81b516ee2cec5b880b1010e02240458b6716ea17f414c4b7188e23e145b85185a2d22dac1758b6d0782460e1de8356a3031b8c33e517f8cba1b8c340517d837e0ea28bdc09305210b6616c8586a2f31d6438d875b0fc616bc31c86050b0a178a32bc7070d4d0f8e32b811307c545de01c917589d6046c0a15173807a3e0a8b8c6e5075540ce32e9032a2db0f041de8352a2d745ac8b68b5ca2d745a45b583c1077a0bac8b5516f8ce60eb28b6d16916d60f041de8221169a0bb48b5c35316d945a61df83c122cf197c170516587820f0c8b1c05b0479443630f910ca2c312bc2be515f87361fc28aec3b70d621d528adc7830f25421638b81fb058e421284bd097043513362ca840b0999141e10a8213055d133626685068cc7199c33151598d62))) (q (q (ReplayFast.packedGroup 6 0x298c1618a16a51b1c2417182e106de04740f7528b83720212944c09305594a1e4c482c711e94a161d182e4a50701cc4845281a5020af41618a14a503286c15c8a52a4ff14445574df78e1206d47ce47ff9bee1ffa07ec3a70c6603f293ec92d058e29fa392c72524f707a40825279821649de06d8634a4d712c431a526784063f6a928ca87058628a2924ca871fa30b1c49a4a77867e24d21d3c935057e297a07ec3c5071624d44cb8a6b153e3f440a58573074e0e8c4f980fd14ed48b669080eb190948a653082bf126d3f4655f8fd11269404e06d84b102153d8e7b182bf057a249a7b1ca53058e24826f8c2c7126d1d9e53e8a8314f6152421d8f6281fb04b4073400181fa499c00083d70b7e1d9c5428df5078e37aa609c22f06491d9e6fa800107ae37ac1e38767151219c45438b75868a26223b3cdeb078e0f5c93547658692262a057c33f157d00062df8df5000202bc542904913e20e7c55e8677154e021409a8d34815f16fc6fa85bd1c061c041cd8abd0dd64944609839913e248a40578a9280033fec00040b3826227aa000c0b3048e00042df863b1c2216f47018765196a11cc0178b7504ee497c6dd8e090b922a5c3388df101ca0d5c53d8303057a08ac3b38727232647846e28e0d090a3e6a6f8c4731be1371e39391e096eb16f42df8e03196a00bc2398df50b1a162c60c827f01d6371c90a92491bc637148c9901316e91d9605985bf0c7638446fa85bd1c06162c9348e0d08b249e453d827f1b8e0e3453840b3800216fc6fa85bd1c0649b433b80b31fe2412405f8085196a34d40c689cd058a240a059c58b016632d423992728e4b162c2c4870924c2041491680d90c6902ce31d8e1124d249cc057c4591c1900067fd80af048e16fc6fa86030c763844059827724be36ec70480550b9249e465a872501ca000453d47258b9201543019277124e000615e839d045a00043928764a4f303fc6f8d277125102ce2df8df50c0609fc3808a7b057a0e741c88a5513ce37c453840af8c063fec9394001816600040575277858e29ea936ca2b24da0b0c7f88a88a4eb180c9395271a4e2249c1618908a4e729ec1618a1ca4e30b141638a1aa4df28ac3018a1ca4db28ac1628936a4d7180c53d526781fa16fc70e525381b20ab2926c43b144937de3f7863e9be7116c7b240fd81fa37cc6fb51d3a3a60cfc19e89c6a3a72bbc1a289ae9be718e41eb858b150a16f42df8e0f1bce37a48e9827d24a2304c1538295013e024c6f98a92a3a716fc1eb8a851c1e379c51382551b62493c60992509c1f0cf44ca4dfd857629726fbc0fd07ae1c142df8df71bda0f1c35386a1150d37c615391189bdf0a9c31a4a799bde0e6c1c68a789bdf29bc1ca8a88969b2a1c19e8996924b286c5158391143103f649280fd169932be67a845919e1329e06c81fd021503f631c858b152616fc6f785bd194e494c3388dc704fe03f46f88caf23a637cc6fd8461195137ce2398459195937c6232846d195132be6fe8473195d304e38083872232076c4f883d907322a1207ec701006e304c0498295017a030415480fd1fe205dc88d8357062a0e126f7ca930b1616f49288ca79bde11cc22c8465194e37c49348df2996f116c67e4b4d924a16fc2de8e05169a371c13f8427196e384a6e3c58d0b161624380924d06260b8c009817b048a0a9c1c34b4d8b7e16f47028df724a218f47098b4d04fe32de92f84151c152d362de8e051bee16342c587012492371c90a8de506c22d3453886eb0cee0bc469b916f196e116c70784850896111c00480190ac604f25a6c361169a0e6c1cf8a6f2092278a928d25114e949964ef82bd13c949860ed81e5020949762c6858b0e02304c0498295018202f4154817702020e1488d83151b7304741714c13870e44640bf80c0924b16fc4928639144e09541368a930b16162460985bd1b721194229846d1b6a30546fd9267195136e62de858b24a229d49308db8a4a30e4c1c6925113e136e66da8db908b2474c6db524ba4964932609c58b0b1236cc60990830c6616f46f7847308b2329c79a8df0924b16fc92e89251bed49762df925d24ca19c42ed8a28a3a71c0424291d3089549962df92651bed49a62428f34a4cf420c3198f34a4cb28ac1cd839f143641244e6526380ba102a92ecdf7144e249612a826d1b7a2494338925ca4c316342c58701249e49341c3831302420b8a929d13924a62af292fc489206d493e2c58589249d49762c585891836016c84191db054e49346f28dc706c229d42ee8a76924b162c2c48c1b00b6420c8ed82a7249a37946e39139124a0d841618a6ea4b707f408252599456495e4e6839d143549561608a84a4a70e6c1cf8a85134a27c289ccabd14ea44e41c89251a0922a12927c2a70482004414a524d8e020e0c1c282a701360a52925c313101149261538292924b0f648249139058a080c4818925072e24da89cc9f122722af28ffc58d0b120c4c8ed801305cd422e256908a9efb0b147be4c7783f631da8bcc26122f11dc630f87709fb312ac7ec4809a2ca20228bfc02d0435451601791fe9f7f0efc7df4b2787762c9a85fc0d3217d42460b89090900b0eec402423589ce45fa0aac155046942b61cb9144841b07d4856410d841a0432819c4eb2065491e738829d1c9138f62e285c71c79491615b886ca487) (ReplayFast.packedGroup 6 0x493c21d90c515051fb62c59279182e39223b3d02f01fe49d489a41738e1e4a043198a7d01b2163c2c587090c3202d405b817324e63cd49478603093a18fc3f687870d122a0430b81ef034e05e43b34ee79f4a110a60bc70124951cde96b8a270e6e499c60b90691dce1b9c93989cd257219dc9618a21239a04d46b84ee7939a286c33b8671073228848e69251026a0cfc6b34c17a5ae289c39b9267040a4a043198a1f01b2163c2c6858b0b121c243808a2b182e273492c8ee7075e49cc79a86031f7628940c185410a7e07bc08f855b14423e3c0ab81592522090c947812f24a64a647e98d749dcf289c97692810c66287c93986031f763cac512855b144214549484c179456081493392810c66036450d858f0b121c2405a80b702e649cc947860321e23b9c0d281ef259a185c9488c1725264a6477d4ee7a4ce4a0406c80b7016a05cc947832b1dcd43c6102928101b2286c2c78589078e249488d8617080e4a4c77d473781464b5c000858b0b1243c41e2820307b24bac4e6873714560e8c91292ef01ca16a42c4829b24a60b24895877725661d64011821aa573154495c4737878a289c072858b0b52162439b821b0eb61de4164829b25df4afc31a4737a5da080c1ec838b065200c439b8a29255206760ce81c9033d4aa638787430e8e1fec406901d0daa1bcc95452ed8aaa287239bc031004e1c3c194834d142e25c40f8814b02c61cdc3f392ed14394bae10192cf07b143c651392d7250243c497483b3040a1b9c2bc52e981b2163c97450f1944e286c38b92810652028c96b858f0e024bac4e681f507320f343cd87950e8e1f9c93992ed24da1bac33b854321e22882976c6030aaa1b52975c0d925d307f405a80b702e60d4a11cc205093215f20b9c70902a2446c0f7909d02e608e401052e795763f3428b8aa6a5cb150c84d52e385e63122970c4151a214b7e64f863919414b5e92a92d71f6d4b760548a1ca5af4b5c938863324aa0f4c8a052db82b2288a96ccfcd14414b5e7fd9254a2571c04382912b05554b560dd9022a59f06ec84d52a98c721a8a938d2a9144e24cc15b8a5ca4ab49c45139255126549de20580df05593fde94480670c6648d27bdc58b0b123fdc93b426b82f61a0a128c26b04a236ea783cf7b1e0e18e478252cd80c6090a82ac58b0b12415493bd27702114b2e2ad909aa583024496052c9812a02f295dc03d00f944267d3803725823e9c38480370f92442295bc0d907a6482495b52b184f2206294bc18307114a260338240a323302412a8c18a257018c95d50ab81ba4a22816c71503f244aa709c1e5252e0ab2707c18302f20ec2704c36f05c936be3c08742982f18cc384840f1fd200447094c0b982e302a6d0c633096a3faa1b9c63306e534a62589278982f18f431d8daa9817368431c8d9e800316fc704800118163edc5424c0ba5a616f433a8e0f154e37a41f78a92859f1c1435340019c120004167889f07162a1496692d2859f00042df8e0918160b3a607c00900220202605cc0f1576302c4ca83590a222abc7f5925f2209303e6058701069a20241e98a27181e305c4ca8a690b1a162c2c487090c6a297406d8227251a36bc1698a75074227c40968d291f5f00e47ce4c17932a1c041a6880907a618cc06c92b1256e48d4004803d007244ec4f8812d1f5d303e4ca8a270cea2a9c81681311a6a09546944c0ba59e0d72167ce090b7e000496582cf113f0d4496942d58a322aea167c2cf05aa26522ebc00721550b5655d92c9144d0b3e51383d3078a16241a68a69132a0b3c52e823f044e36ec1368c08859f29a4513889f0b1a0a6c60b80e501b20b3c946877500e6306c60c8c0f04aa175c16a8c092322493c6054c17944e24cc0368c1904aa30245688c16a5a72aec968c51913294b2e00085bf1c124b2c13f92cf044a2a14194838b0b161624380861906ae3dd4117863514ba31dc49980db0962041c08591e903b607f41c483a8a59f0e2c54292cd865226543388675157a2a9c88e81310f2e1e041804c17926601bc60b8c18a59738242df8a85144e26541a982b514ba18cc0398c1904aa302411c9235182f107c60b52c980e6178460c52c7867a286a962c9a1045e4a8c1a292a0a587286c19e9290a24f449c54a52c1834a02e2954d2a905720b1449052bf89623faa95ec983057225c2957c9e70c0627d27d7cd33082634c27c0c2bf00de260a709c065213a3ebc1564373a46a101c00880df246242741b982ac9c173e041164e098b7e384c957925f1c1618e470452b781024ac6384801125621d4a704ce090b7a4ada958d2b124a54abe2df92aea5770c6412152a992120afc50a528380de4a0a709ce130c764aa2709ce1d0c7a384a60ad2bb182a104c60b52bb884210b46fc52b98cee288295bc4131c054ad6244806708154ace04881a501814abe9578639183216f42168e02a5630dcc84e52af9c3a10dc60d4e0b9c3a18f4709925f083e382a956c51924914aae0dc9022a55318e470852a791ea0afc4c152a58a1a2642951c989057a260a950d29b150d4a7e53d915b857a2952895d12b22b60f3294ec4131c114a6e15e8a5ea5274a4c1618a7d07fe2a02949d293143d4a661998337143549e6102858b0b123d7493c4025804a305294bc3730136427294ac373052d4a4e1ff8a22a52325c41618988a51f)) (q (ReplayFast.packedGroup 6 0x3942076cc4b01da129c3199193052a39d207ec2290bb63fec7db820706520d2c1a880fc80eb08a41e282470432162c2d48589050a09fc1a58351080618ec31c90550eae1d6c7c48f8d0ef210746428635048a0e9c23d804d23ae3e3c31c85a9090a146403a8c7e990b0a6c15382c9247a03ac616441d97de443c3198f8088070864114828506a2100c31e8c4b1916349c31980eb1e85100e10c827f04520a141a8858908064ad420e8c8b08423d6220ec22904320a141a88c850bb60e9a201d22d1ed6176c49a4229845218e42c48fef1ec618cc9318c4b083a0a6c12385a91f4a44a48bf87570ec212d472484031ea544a631c8f630c66312c8874fa58c723d8c3198c4b0536091c1538fa4a21f12d468f5109997e100c6874d11843645fc01a8d06998333042018d10845316f411450f1a36e1d5a736c01300f908a62c48fef1ec618cc9318c4b096a08a2201c403080208b2733ce751cce105473650c59a4e4b84684422984523dac20a8f54a0ab086c8bf802717dd414616389289fdf3d8c3198c4b0536091c10c85a904fe0a9c64286391f4b12d468f8e7122fe3fbc91e4c858c66086413f8231246a12d46428f6b08463d5220eca7d058e24aa0aac41d02a93e3e1428c8306a23e067c08f43874e351628c88f4883b02fc9679048874b1c041d286ea84533d0c31e8f4c82ab10740aa8a8512660aec52e8633153a24cc06684a30c3207ec03480a301de1cac3d9848107fe2abc1fe84b51a89055620e817300023d8c1148154902317248f64155806e16343808705221201f47d3801300ae08c40aa8195213a05dc171838484533d8c31984b504ee3d8c3198c4b053600dc123858d0b521c24380910900fa3e9c026801300ae01640ca909d102205dc1c28c0b0062086c3ab876105c60c0c1a782292492176c724441d883a2a1449982bb14ba24cc31980a3096a3902771c7b9090139063198a9d150a265425180cd03f6186403780ef0e561ecc24083fd07fe2abc6a2c7050a0a07742be441d9ec618cc25a81730002086420e4c4b895a1284495441d9ec618cc13f8231246a16f420e417380024b5c0b98c4b1a8a265416a8e3b8a2a19d45534d45840641542588f8f0492098410190550e4a497c07d83d924ce162c2c487010c6a4adc004803d1a8a38ec404834d132e143488289909c77262c84e83a31332180c71d84131c8135162c582030e4a0f6493385890c6a4adc82a803d0072001c07d909b20a20d34373867d09a63f341d8835f1a8a494c1b68fa49a8b162492791db1dc6327c6a28d8f0ed636aa771c12d05e64abc77150af9eca349c22d8f4ca0a30f642c6870110124a347d2cd3d05e638ba7c7c20320aa1c942c585a90b123e3c9354e09824238227c7c20307b2499c1e280e505364adc164802318cb1ddc3ac821a989705cc96b800118ca2a1451382b504ba297431980d9153a365c10281091896265279ac1f5073a1fc2625d25f15261c140fc85150a1e15e45538aaf0a86159c2ad856509fe27c455a8abd096e05b421d839d0fe2312c2904c6598ca0b0c000824925ae05cc94892810c6603646cb8a7d24e6162c38082050212497c28a850f0af229fc540855b0aca44142238a831512202421d86031c8d365e102810498cb4b0c96b8205252249cc9408633143e127450d87170c3207e46328c87183e0f343cc85150fde15e4510863f0aca44a2643c51525b131962ed92510cea318628a8a2098971f143ca411f823e134260fca1b0732273260bd281144d2dc6016919316e2086a603cc0705e6312a11cc20307b202d40d2823898033b8c1798daa97eb05b4877910e8e6f39b42118e74872f10b478c4173a5ae00042c585890e6e0984124825f02e64afc31a8c0104060f64933858b0b122fd41d19225072e305c929803f23fe1d9a5facc0104060f64933858907620e5c60b8007007e2fd48ed876697eb494c5fa836d05e6307a60bc0c12566024c89592529803080c1ec858b0b1202d40d281bb047249ac8a147ed825a058a3b3d2e318090e5e10183d924ce00dc06092b3012644ac82842398406499c06c912b227505ce000873704ba4b5c10c8173040a44c407f857c82e71cdc96b8173150a0ad452e823925d20ecc373905725ad08e60b98a8500021cdc130870104721bac33b8569154e45bc4f881350732360a11cd2d702e61cdc54282b514ba036410280010492097405187090e022af411c89f103ea0e743f887970f361e1c3a38a930aaa42bc0cd8a7503a205941c281ef05a20c541858a68847305cc39b8a85056a297431992d701b20814000825f0432163c2c58709016a02dc5498f350472159c0d38aa703de185c4ca850b155d08e605b82050af603fc11c925d227108e689a8c6108ba31920b9c0010e6e097c124826125ae162c16192810c6629f411c817325d227941cb92731e6a1d9c2ae8565150629fc8b7843b026a300407f8d968ecf08142bd867701fe29fc2a88c86872f27941c592810c6629f4102858915120ebc93986031f762a0c0c1912b1c9603fc61241738e6e0b0c940863314fa0004130858b0e0205cc93686eb24e63cd433b855d0ad229fc8b78a8313ca04d421d8d9a82e74b5c000873704c20b0c11c820504be092412e821902e6279416192810c6629f42c58767072e29bc3f680ff24d249cc3018c251902) (ReplayFast.packedGroup 6 0x1a9a71dcbdb000218a44c186291f6e384e1a8851914bd34366868e13124e0ad44904e13921234368d082c1056e294a5eec159064d2f6e000862917b62f746948d0d1f9a344628a892c9a1b000431482b70a2a3f3452c4bdd990e25c25edc0010c52020c05f8e131a5234340968bdb000218a428c85151a2219d44964bdb8c520adc0368a5501522f6c1108bef04c22f72709c0bf0106189c314861912e2242450a8a1f143a273494184a303ee032c05480ef0e562fbc3d98dfd883e12026fbc25f1a6934a647a82b7130534465148935056e297a686c903056e277a676d0ab213928360968131141932166428ffa816704b40594cc58a22245a660c22f04f90dce7fb8372997b036410183d924ce1c0495b880900124272642c6130dd2426a63dc12d13fd31d60ed853c9897494428c9290985b41a43094c2b86ae09f2614c4a1094e2a2a60bc15309a100062db80009817078c1934b99829648ea44fd0410a262882409c55d0a7d204613f822f06ae0a123efc5190a2a15e42b28aa88ef73d8c49987759bfa2a123b0cc1725022a1415a8a5c8eb326244c182bd13291c9670981ee8c7b42ac89d80c084533e5c0ad4173807e37da086c34b1311000600089951c7604320aac515154d043600092d280eb08148a74055824207ba000c0750b2201540008205021a40bc92f85790a8616f433a867102aa262c4c789990c060fbc7a6841f1e65055633886750e2e14545558a8d0736447430188130f2904362c8805500ea000410283c50b121c1408692a3132e18cc931850d0a2615e44c8898f09ce13fa086c59100aa05cc03a822900020f140aa83570b1218cc931827724a61c14086863b8a3217162878ab082ab164402a82050b1616240aa410d84ee16442c78f3902b20c9c0928815051a1a0a000c0750b2205cc114827700aa01dc1238001021a0d4410287250b8a18f431d472581ca163c2d48589053618cc06c92530592498c53e87750eee1d843ac821b006200b439291090c723302392c70901fe3f4c605463b8b220154102858b0b1218d452985c5096218e47bd8e4b23d20a74739410d80ea16440b9822904ee015403c80e5048e00042c585a90b121c2408682030c7603fc07d925f096218d414d82c90eea1ddc3b08759043600d4018802d10224b7c8738f971f9a04f231dc2030af917162c88055040a162c2c4863514a612c47bd91e9248e18ec728829d1ce908a638286a70b2205cc000821904fa015403a80e5048e162c2c482291e0e03fc92f84b10c6a0a6c2e28639083e3bea2e2c58b0b523c2c676917f005a1d5c3ae8f890e4e48f48f08e5f1dfe0a9c87442298b2205cc000821904fa015493392c482ab453c31a410d9312146454340ed9e0233bc671845919cd01d62c8805501ca05cc12380010432162c2d4858900ea08a42e2869f04fe081469492790e4a18d493492b505360a9c16681550eea1dec7c487df01da04322e2c0750b8a164402a8173000208642c585891a5218d444f827f045e0d5a114c0750b2201540728173048e00042c585a90b12009c10d875b0ef208a416640fd991631fc2308bee80eb164402a80fd01b201d46cb4811997a204467f40fd8b2201542c5858901f91cde28c89828b93086414245c58b22000410c828502e50436614810d18e901d6000817300ea015220ec45907bd100e0c1817b09a101d62c5858900ea08a614d80fd9a5218d203ac21904fe091c2c5858924f2040495a926901fa47a452a80750c7208a463f84590b7a31c2114c5a9045103f62c592690b124ad42d482a701fa18e40aa8229804e086c3ab8f89045210847354229821a10847a74155985a31fc0868f890eae086c0118035006231c460283f509de15e207ec58b24d201d62d4807501fa31ea03ac02704361d5c7c48075021a1cda03acf6508463d4202ac00102e6055403a8055126618cc52e82bb150a227c7db40fd883e322a046c159064901d625a800102e6055403a805512662a74251858b0b1218d412385a90452498c07e840322fe1d5c3ac8f890ec21c6c04685a91266128c71e92d10bc5100e686841f1a3d03f62c492630b1618d414d82470b520a9c117827714d2100c8bf87570eb61d647c487610ef21c6c91e808d0596397407e8e688807343468f84150b7a340a114c29b02e6091c00082190b520a1413f82a7045245fc075875718563e2491e4229913e390203ac05512662a7425184b500e903f619a80ed8b8a178a03ac5891ed648b4931841f1ea9015611482470b1616a403a8fa701da18e402a802d22fe1d5c3ae8f890ec23e3439380fd096a11ec319848523ae0a54737923d053a391413b8fb681fb18e431d8fa70b16023431982951ce2022491e82bf053a02b4724847300b64aec7a0408d8b16162431a926305363d4c91e8e71054e204472440558c7218ec7d382470b1616a468f805508f618cc24282951a32331404685bd0bce3444683875708b246aa02ad25f1a1e091c2c585a90b121c2431a829b1ff63edc1038277197e384c02a85c90ea608b403e876100464792076c22900ea3e9c123858b0b5203f4693802d04361d5c3ae8f890ec23e3439380ed1ed6497c201847b0c66121414a8f65083a39d401e810d00fa0a7402d8e50883b022c7a68e6708b62e62201d25f1eb2091c2c585890c6a0a6c7db82771022)))) (q (q (ReplayFast.packedGroup 6 0xca452d8d6115622acc4c2899713161a1c2ed84a70ffe41044cc47ff8e26180c3ff86a29ac305cc1d387df14b635847fa867c9ac305cc1d387df14b6080c1ec80011b4a0e8c5588ab3130a263c4b28085130e262c2a8813505a634ec8588d609b4b05cc1d387df14b619f2558c1730fbe4af252dd13f25791f7e1d381730fbe08145588fcd253e15e42be92650aca156c2588e6b14b60e7c7dd8f06956305cc3ef85151b49296e7808a7c8fbf1f7c1d38173227e296c77d8fcd0a2a2ac252dc20307b20e2c89f851515623bfc2bc857d0aca156c2588ee31e863eec52d82b914493d0e50f82b914ad1f7e1d3863702e61f7c2ca859b00ea18d2783ca5b057a2a0a3efc1730fbe146495047df874e080c3ef8f069e67156c2bc4f07800219ea307c5ed0c1d3c0615e8a569dff287415c8a549df7273415c89de9dc728ac15c8a608fb71f143ed4e6b95120af45304e69857a277a6d2ca59057a29fa6d0c5ed0c212ace1a592669563296415c8a20874f18dc0b98f6324e239040b983a7156205cc7b18fb71ff60e2c1948207254e3f34559857903e204b42a185650ab648a4954819902da296c15f8930997b18bc9134ab182e618dc9388f631c822ac2559c9df057e240a558c17315624a9c28b83a69563296415f892c82e718a40b9800115622654314889d1142405c319863119b61c142624ab18c5205cc65e463b9dc61e6a263c9f1073a2af21d7c7970f020bfa0b9c1730c6600041d78e4115623f346d082050af215942ad84c70c6639047e682050af215942ad87050c6218b471d8da50a1e27b45408ab3073a18ea6d2c4c51896169a6d0c3af156205cc720862d0c6218cc00087051cd21314943850f1cd52ac60008da11b4a2ac473ac98f0a1226426d2c5150a1e2ac45514da182e60ebc720928702e60ebc720851524f932de7928cb71e31330e6d284d71b212ade007801d01812ac671d86310c661c1462590170cba055a37ec39f13c90ebe31980011b4238ec10286fd0af208e47e685650ab60ebc28c84c7931225944cc839d1ce90ebe314862d0c2218c43198a9f114a288c54a9151224e3f3455f8a8713e60e747dd8555156e156c2638f2b03060eba37ecda1040a18b4318863300021c147fd838b0af21bf411c8fcd0aca156c73a850f0a322ac46618a229ceb26344c58e7312c936866d092871b424ab2739c9991f76264a738c22f069e0232735ca81058e24ba734cd11058e392e44288870b4d131626281578a0613fc0ab840a98970fac1f384fe96d345f45b447d5869643cc11787d4955b20c441a85a69447228c45285a682e718a4000817324aa38ec51188a1132a405c6258aad19b7143c5574c4b8c524b4a54dc0370101288e314800102e6495471d929114460b0c443901715362ab42878a80944705cc948800119b62a6c556850f14452ab638286a70cba3e8c1a94a9b82e6312a31dca9b151e27b45598fbb15590dce1b9850d0a122aa21b9caa30a262ac20b9c0010c62368493382031c760f641b981730c7620d480b866d00020d644cb8e4b2549399e24d8a928c7705cc3188da104060f641b980011c7618b4382863b213619b4273850f0b4e13fc44b463b800236849338e3b0c62080c1ec837302e60d64725863a82e718a40b98cbd82aa26520b9c6311b42080c1ec8373000238ec3828173106a263c80b865d0a1213fc4c841738002368411c8c610bbe499c1a6820307b2087c380807302e64adc65e8809007226940598d3d049234d211cc239132e144c4c742398a2a1464554417384060f643188fc502e608e40594e5f92e2397628c8a2882e703641018fc502e63012630cc6112e1392e79c83eb098a405a6d0c6291b4139262ed85e1144d38ee10a821324a537f6059898f026a25926a2c65d0cfd34ee373867c9a23207c40e85a699b721b443790169987131427f4269a47e09a48984cb9926a0aec52f4c17856e24a25f0c92d056e28825edc505182e13fa5bac097052920ce848882fa1a242fa400c13113a51cee1138d3a86cf1d240cc406b8d620d9a000c001229a01aa37ed263080e102c00380610dfa48c238ec2610492308a37ed2b302091ab619f8b748d5707f48a3911a880309b4129825f1b7501ae03588f50a3224d433a8d1080d700040358629021a100415d80010c52146452f86750a2a2962200c0010c5201ac0868519150e19d428a8a7e8267158c83c412b94f60aec52a410d93060aec4c4406b97b638f40358d45126901ae000862700d6128c2548a8a80d738ec06583bb078a2f6c00086270c321cec4c6857300d626947fa81ff130e26647ed913d0d620ca40868997130a1a1c386915d0dfa1fe43db8dfd0d4501ae00086270e762634419882f1c762f6c314858d0b1616a42c4861912ca3f247db8ffb130a0ca41a8838b132e1a1c4c580bf015201ac4cc860b07461954149898705c20b4c6618cdf053a32e413b92b517c2108c66d406b815207cc065870d00d61a8c20f84370902029680c80ee80d7155405481f30ae6032c1dd88010ff21d1c39887b90eaa04ac052819d01de120435586ad026601ac200871c8e7738ec5ed806f0a321cec0ff913d0a2a428a39dc1f701963f247db832906a227cc535812d0296058c39d872f01de02a472440e38032004c0714e3d8e0a38f2724ca951c830d447db4e3d86a2) (q (ReplayFast.packedGroup 6 0x133634984cca24f16cc8bf41338d7204ca046c69b0119443e2e99288a1eb15cc87a50cf895a433a884ce871cfe105474050e9806e03fc8744e299c52092c6eb50f3891248d2711c24f1c4543a683f80c09a373a2473f8473198d344e6898d1b08ca11b42298d00a1ab08142bd4ce988e2118c67450918016004c04050458bea111a7a9ca7b2122279a68dcd1b08aa119c79e4d1b9a12114468d4f2f9ea63cbc20f8f409ea710ac2098f529ceb003400a80809bdf017491a4c25882610ac2128f52984716e48b9473d8e7a0f22246c5cb091a498a610c46b08e23a6260ec0d9020917362e6823e84c7098c60e497f92fe25d415e89728e3b1c745774c1b8b9a37ba52dca5b1ce930663ff898e981328749268a1e869325dc51a83331465096e50d8971069228a2126c25b1ca238741268c8a84b7096c60d824f1849096e133825a8fd741bc38ec7f50fd5100653f89eb071e29ca137d04523c5098e200871d2321096e6de825b1c39095e12b82631832302412c8c1084c7098c132824b1845098e6108c5884af4354137825704c636ea86ad0d51b62096c6f550d584ce093471845b18b6216b470e4fd78b5e16cc2da8f4c9843093c6104c1d9fae30f460e8c0c9faf43547eb8daca1ab099c1268e289aa730f41328c0c89b7353c6aa8d4d09b6354a868c00b23953076133824f183942ae86a90ab084e10d461a50ab987a10a474e50a39dda31542178f04a13b101c91a88c3213a14ac9184b098bc2177c58440c3891a030a84ed2351186004c268495d8cd22572838c03117f9418e8318ea508263a72831c41f08563a52750c41b187a10b474e441b886e10ac61a44119d42106c74e84111d493a8674c8ea1082a3ac24b7c71720c641c24b3c96712dd42461c78a709d771fbc3a849678692259a6f3c00d0036030268bc5db0c8d230e38285cb02ae3dea1d3c3a711852bbe38b83d0874f42441a483a68fd71c5c322441b8836109c74a47af8f5e1faa576c15d1acd27e63fa906e86cf0d9c369496f93f20ccc4b74ae581fe40ba565c3eb001e0f9400f8ac9827a13d2461c8c3109d2b1e2be85790aba17d424284468f0b1e1491d4ac5a4761ff60e883688247345c09187fd08ea11c479e4ac38abe408a3c6c07d04fd039e096814b06720b4c0b580e717321bdc3c2c78d0f092b060ee857894070e4c1ca8a028e930e7c3a4419f825a067a53bc6770cde300a4abc5650dd52516560894515c924160fc81f11209251615d8ac6927725144ab82bd127526be6b38ebb05e6379a4cec34511ed266e8d98fc092bb0494268494d94ee25341a288f8927f00dc03e493d92ba24fc49e495d92ba0afc15d8aec92bb2b0c1638ac8927f251c15e895c91fb23f449f8aef05762b2a49fc93f158923f684e895e91ef23f44cd88f9057a23da47ec9af11fa0aec4ce509d927e25324b3c969066a259a848c3a7066a20e2461c8c3066622f283cc45708e2346282ac6e320ad40762db860c80ab047402a4ffd81f640ba135c17f04d53fde10280db096204221e6c71707993fbe1918277064d3e967d183568617052c1854f8f8b96103a7c0c45b1b2131ee32f82e293ff31ec4ff4c5d9f0210ac21b8c5c9f033c5c2168c669ef7172c2034f6b83ba49ea31ac5890c6931ee63d813513791dfe3bf87949df7312c89749fd871a0e641cd89fc833f0e6477d90d7033d18d62c586349c971c243808e4a9ec717d422547258cbe4022047c091011e07ba153c709054e0aa43924f5982420dbc16f406180c2102a783c10501b21d82733c09b03dd392e8148244834306840604e3d89ea197433d4d1183ca0e22551c12d0e9129761029040916f15948a9483d82920c9a3a4c6af0a9a05b43a448238a1a25f23bac56521350e9e41e8339116d05ce4118339103500061d3914d02e634443ba8e3d0cda00020b9c3a7229a05ca52dc5150ffd21ee1cc8ffc8fff143c551417382e634443ba8e3d021a14545584001874e1894311800110f6392a3bac775229a0e9a3efc6e50d011dd61d38d1102e6296c33687df0a2a1ffa1d3c173074e297468889951e0e1dd47338075227e2a1454e82050af215f454985650ab6126455e8ab5223a42fc7aac7b90f35399e3ba83a71e0e2654450889d02e6297468880010ec2499c7338a9d0c5e18ac7a1c66d0b4d399e1a68a690296080c1dd86190ae6034c7e685791cce2a4c4f8855b03e23d0c55a4775874e05cc6889271126639043ba4f43887605b487a4f07874e26541d381549e03172c95a4eff802a102a095c12b12513bee0fa839907993b8e37186149cd7084c108827a9a2334444cb8239074e26543138001106a20c460186250e0a13149524d118a3208e41d38abb0c4e000445288a31806189438284c50b89305e60b8a548fb716542cd86348d6715cc84886b30fb521ee312862302e60004688887b057621e243dc6250c4605cc0008d1118060aec43d4da594fa29ec21d8a829ac32a64546843b15492ac653f8a59057624b252dc0010c46189468881731562296a3a4c1990e92407252dc6250c4605cc0008d1114b6300a694c1dd0a0532e61f583e71e72225a4f1c399071a278a086c10d11e92f8665c8a8681cf0e4c0734ab380d2058a558c87b056e21ba52dd24510f11ffe5f08a588fbf34a44b843a782e61f7c95187df074e05cc30c92670406) (ReplayFast.packedGroup 6 0x13c115433589ce3eb2166cc4708e61184766804d013e3964847846d1d9e303c7d3824701ca39ec31c90f11c5a371c14e876d0eee0b32115d1c31cf501366238473237638b4847846d1d9e11847668e7b009a310c027842323863b2c7b88e58809b311c2398e7b237638b42308ecd211e11b4767922b0f3e377402682791d7a08ac72c85fd1f36121c7c9422b84aa18e42e385ab1b8e0a743b687630e361ddc11585e3066a46ba915d08f08e611b46238ecf08c23b343ab8f891b8e39647b890ee809b423c8dd803b0102311c2398e7b1c5a1184766804d00ae470c72c85fd1f263e6a8e1c2551b8e0a743b68763246546ee847846108e6311c766846d1d9e43c685c90ef883e3b2a296c5f90a5a113285cc48300cd42b62bd816708913e4e7c98294a11f11cc6238ed0a10b157c042506d8a5a1e1276ed1d109063e0c003800916c6102a623cc471db3002476ac5bd1f05311e76e8c4720da162c2c991eb08c211d47c1800708423b54205848309da3b6276ac4ed1da93b768f5846d08ea13b476e4c47a3d611d4836858b09da45cc623506d8b7a11b42308475248a3b6476e844b22e6120c62384211da93eb632e852709a1148e11782b2897312e437a85229f3f41b407846d5873e1b527bec333057a1c725fac54d17e93d1e2568f7c9c53162c8774e0b89da34ea6e3c29d2479342627685c093f727f450189fa9987149c8194c2b8cc60b9a5dcc70f1f3d2c862db8610839b056434d8fad064e08bc1ae40f787620f62078c0f1039a03da129c0871642094c5af4bb58e2205b42a691c29757033484247dd88b21f725d0c06722092e662c485950d0104de1ca8136823f198408f429185222e5e04b8e66970f0d34420c6910d4d20fe420883f00412df623584691a112b3e4d3832d159d08a611481ee8c0f11943034b5d8b3a163c306476594f61d9454a4b41a20a443c0464ac5878618a43854a4f867e0e6c17f47fd869e1a9a38ccc030c9d08b638c822c8e6b0f041e182d3149d1ac66e3875c85b31ff45c38ac5057a0efc1e186b10526166c1e0829100320b9c5cb873517722dac5a0901f175611841f085e5010e082c3848bb50c9e171c59185ab14d229d416c87e0958b2e1c39a8bb923760ef439a87090c9e2a12358cb870d621ff61e083c3149e0efc528916905a62e5a39acb87077e0f0c1de873516ba1ac4529838d14a11fe61df81e103ce0ef485c83ab0752462c714477d9f4e478a39ad17117411ac6043829d16f9181e1f6880308ce118c69245e99f2e15fe01c814286d3330c27084d91e8d0c362f486068513423c64781911991072680184b482df05bc2c0857f1c160a220b7c21b02de1d5c2c28f89051105be878821a826f0cbc16986870d621c34562877d0ff2201c91582fd0d461b4436784df0b5607243c790ad06d205bc2f0803104361d7439a8519026d0726358870d05a60cbc56288070da2150c34387f90d461df417e87fd03921fc4181869f0f0e0c345cc824f2492089410c909b1855492684d897483930cbc16981c8958b1e0c3c58ac4838305e4100855f0381148e2a38522a48f1a3c27f4f438cea3d0a91fcc030ca547b68f6923f248b13b48f5523f893215da0c0c55d0aed05f60c0817ca1df166c340501ba1de1b4235ec20307a914fe1a6901a888b1af42d384450a7d48ee2b88a06a45b060c84684cf245948c60c1922d8d8a0e120cfc33d033d489e1f485b7244d196632d865d0cb207ac281417d82fa0082908c00924211326264869302ad34a62be868f1a5142360c1908c8d7b1af436085a6a453189c2494557887e063c3d587d10aad489e2f885a6a3ff164c308443f8ae615bc21f51ed884a10c45db443d8ae615bc2f3843c887f022c21f44bf831e155a088c56f0ae2044425f51e9887e3e343e651c98b6a47228f2c66b0ce232f28f0c3c10d221c2a7d4c6850e0a0c4411282b28af7027c7d4406780ce478224ac6270af6077c24a47439ee60912397c06f03ab07dc09680a9033a1d0c3a287390e5e058c0ea80eea3c3174c2054c79882631e288ac37522293196314814718ca0aba8e6c66305c1472e2098c368ccb3adc755846119a5198633286610e15400e1de86290cb63fec7db904d0dca16dc80186a50e1646de2f78614a357478c7cd91a181ba3e42632c0dd052d0b2e63282ca8cb7196c32c870aa33f16fc34051938d760e2209cc1390276410a152c0d305491a2e346868b0b4d05a60fd8168a32315942bb416982d203d28bec2c715dd34762578d1c9c531ba40df4e238d1e14124a2c5930b3625126d6c5890b1a055c5ed894589a2004c205493b928a24ea132ce231c52099412c8dac9ef7101c7bd916f8b9e1c2a718d077056618cc7bd425d84920974718407f801a005403f43cf83f60f3a68bc7131a2d453e4968a7f058e2a9a77fc5991dfd450e28488dea273165403051358b12467a842c4a52109388e7438e231b9544be02383f4a2570e6c38891f522391e162fc844683970b0c30e84a10c8d07260e581c90f091ff63cb87930f0e1e2c3fe830ea2531c04327463f84be449a292c43b0c3a1c3c30185490d5e18fc3f987910f7214940e9c1d308fd423e0c781931a953c16776842b1e093f6615f8fd8983717dc60d45b18b6a16c2482c1f71209204e35c88129ce31a447384b9986722e62310c621211d))) (q (q (ReplayFast.packedGroup 6 0xc863488320874f0f541d347fd8b6a425a2d2d13f01011246096883e8607007c007919c854f403410d42658d221ff20e4c25104c903de1f383e90c4e12bc24840bd81ee02f444392670392036415383030565072606c82a70566003c90481c8854f005c0078ab71f8a020410183d90b4a0a9c382801f002e1f54625815a8b4b2adc06c82ad24ce165c7e2921b19720f7c41a851111490c0e13b81c9956e3f1207bc0bd110e07f406c85a10b1e00747fa913b01ee169489e867a81ef3fd42d0858f07be19ea05ec887017a03dc0e483030b42163c2b385690d010c0e18180170b2e216c121885910a5216e2d0858f1f6e0d44433882b0a2e21842b2867a90b3163c0078f8b2062098a0e4c0f7110e02f40e48834903f0c6c12141c9839221fc2888cb8839307243ea885b117a14fe0ff913c8393207c81881c900da40e429f88528393072442988750a7f21c40ff83da83930d042c7800f1efe168400f885910fe22941a6853f182206e41d08bf905ca0bcc62040f7910e072440f81f310de22a40c385a10b1e16742cb83e907d6081c7208ffb01ee2ab4511838b211a2a8c44d486f903e21bc054888a90df21bc44182c520062282441c7a5111e033445481f320062284252861d1772222a0e4c0bd030e207c3d2801d001e02ec2b2855d07ca0fa41f5888f1136224c517888a817b221c05e81c8809f226c441887f009e225a05ecff50b1e00742ce83e5001e0fa405e861514bd0726443801d001e02ec0e448cf8e6203d20e4c7a507ca0fa45b888cf0f4a163c2ce86110392414a467c123119e18a40e4865096e318dc2c7859d0c220f941f48a5f8246222a39bc55f0e6d28be21d80a91a2a135c68047a58c660f9c1f480e1092d1de63478c4a8e6f05e487f472381c23de236ec45b119117661a683d68b530d34348832303ba0f6a2c2c5890b2a1c6201dc03b00ba161425d80d90105161e35c867309a11616041806700ba2a6c7fb44bba1fa48d415944438e1614cc16444418dba1c2a1f0c5b71fa10f7e10183da807700ec04142d78906478a164c66109a10a6670783771ffd09762e7869b16f5095639b8a5e8077017454d8ff700ba102c2e785950b12436401d80011cea424488783e704aa3fe41de8ffb1f6e1c2c1ac82cd06e20b9212ac4b3247d08265eb8473168d01ee52a8a1d05722a4a028c47308b62f2a01dc05d00a200ec0404051a05e01ec028820900ba43cc0b783bd0e16040c1ec84b1081640dc2ca909b0db61a042ad8c08841345343b0405180a2046e0b786a680a7014c656802f1bf5014e01680351a01014602e811b041240bc07f80511a32082481780ff00ba44942158d0080a301ec0288053229a09541de876084ab303c0b7902f00ba43cc0c5c70b031317ec14a416f8b9e1a3c5bd40ab8bf60dd414c4053a29a40bc081805d01ca443c892876107b202ac0298a14815738dc6db8e1f0b6a2dc423984711c8e3ee47214053853a014a044c42b05b1014e2158e6280a301ec8a680e5221e01747228e0d178a2f241948081181e449401c8f3b1b3647242da875d0eb61c9c3d1877900a239bc02984e107e1014e23991171ec90146044829d02de02ac51782c900a601440c5818d031247141e6407ba21e0174128811b00f6082472c425184ba09446d84209a05e0174241840b0b26303c225411b8046020203dd10f205e03fc651808b229a039408d8db508b601ec05685850b861c8c9318f8d08f6110208dc05d224901ee07f8ca30116017487980e508b602b439487a504120854215811b049216d403d83f11c6a021c32d86a50e16135c26e85fb06ea1b6c7268e4f0a521b1a08dc05d01fe328c215845b21e62d9408d83df228a09542d485f30d4a1c2c36b860c8413022c072845b015a1ca43d287231f1217642158f8d1f12116c04583e11b76082412485b51c4217ac80a858708860d7c16b84bb1c5e205472645d9a28a17642da8dbb9b8a485c6dd4cbf8dbe2e9a651cca3049238b2651ccbf04c2328a518c33d065a28c2847c5ed0bde1c2a7fcc76124aa3f5e000879e998b33144794d119a223e427e8d0170b4e17cc7c84fad8be216dc913866f0c2925b6506813512d93e4e2f685f320d536ae2708daa9ee3162c8ca4ecfa22a1c2a728c1530ed9387632e84d08b633f5c2d88e050b56380a70ac66b0ce2169a084c205021136f693f89949a7b2a1c7e88aba9a6b43f47cd4adb873e2b6a355c68f0d360d622bfc5fb0709103e2e7868f081d046623281188237134c26b84e11c2a34d408d857e84ab1aac12a82611b791aae70e82491ca104662298f3a80f701741f382fb05de34f47178039240e1ef408c807b206a0c543554ecd89e24a2a04bc5f3012d38e604580ac9bc734d41788de29b6b38e46da82551c0538e613082491c71396672c82610492391272cce0d04aa36da716c2551969371e06d80d5089536c612e8db104aa37aa623c0010ca52f7650e8a7b058224a212ec26104b90d8691c80c085270a741b08a50812f4834149809705652d9e34786a68f3f0364159477780fa00ec13e476d8d1e140a292c49d0a491d8e255910c8c831b347fc86408b8f00043274395872a242403988f4872b01c40378970859b1a6c5ee422ba3522d9a027c39505a6441c89b90f8809b311c23984611d9a013404f8e59211e0b3462191bb1c5a) (ReplayFast.packedGroup 6 0x1402780531056159c33c40538ef2014c28c828a80a716842c784d30cf1013e8348565105614544304005912e033c3bc804f05a206e428a8173112e013c16880cf037214541f383eb0a0207742be814906061de42a180d1022607c424c83b907ba0f941f4843b00a600143e387b7217a146447788b311da3eec1ce80bc83730f9c625870507d20fac28081e9092e078c37f854106060ee434287790a86213c4258843109a1c4c30e86b310760e141c58fbb0dce2142067c3e7112e312c38283e907d614040f4849703c61bfc2a08303077207740a487791e72013c2a184f90afa453424c81b9041e21144258843103615940f980ce841f225c1f383eb0a0207740dc857d0932453402784f906060ee40a487791e72150c0f880d10226033c0b9c5650a32237a089c3e707d614040f183e918961bfc2a087790a3223a2067c3e507d210ec02980ce81a30f9c625870507d20fac28081e9092e1de428c88d6819f05b42b783dd000a1f1c3e587b70f3a1d3c85e80cd104220a40b983d4800b05b410787d70a421bd408983e321ea1f0406780d1000913e63bc81b905161464415856710890a2e46f856710cd06e63bc81b883330e7488990d72239013e0cc804f0516218c248c56711b616842c7859d0b2e1454423428b809e0a2c1f8c50f0a1221121d7c50911b905161f383e907d60512145c5670a1e20aa0a2cf5f09f23d42027c1450a1a05140cc804f0b42163c2ce85970516239c2b288db0a2e211a145c3e507ce0fa436488cb0516209c8a688e316ba180c2ed8f4d1be64312145c39f119602a41f283e719e6104c67841458332013c1f4828b11ca051446d85650ab6232c47388e1073e0ebc46a843b1f7633d447180a9229a209a1d7c7a500ea03dc45788271fb2238a0a2c1870b42007c00b858f0b3a165c00784d3028a0e6405e8887115e0f5c1a8834d108e04fc439824311720b8c2f5414589a6007c1f2800f0e761dac0a28d768517013c14583af07e20e6444343f1830e168400f800f07ae05141f882e3069a450a1f8c85305f621621d7c28b030e06640278565075e221c1eb839f0b42007c00788ef069a214409e82e30b690a2e027801f002e0074007828b07e2169422d86dd09e212441f383eb0edd1b760c385a50ed61b74145476f9af213e46bf476b803e003c1f584d30e76135c0a28d7e8e770f941f584d909c23c4a368cf3709f23cb22d2c3e507ce0fac78984f91e190fc61f383eb19e613e467c43af873a22a2145c3e707d20fac78d84f91e41066602783e707d20fac79c8c4b0a021de434286ff0e0a05240f181dd03d2150424b828b06060c3c3c487830f260ebc42788e911ae0fc443381f102da2c9c45980bd1e6a066447743f18ef2213c2b3851511bd0ebe0278c4b07ce0fac28081dd07d2078c37f8541003e003c0cc83af07e215b40a181bc87e3159c28c882a875f312c1f383eb0a0207743428f390ef20a2c0a48303061e1e0c3c9878903c60fa437f854103d21c141d783e707d2125c00f8017003a003c41f88cd118e07c40b683d5164e22aa0ccc56503310ebe62583e707d614040ee857d09321a1479c877905160524181830f0f061e4c3c487b90f2207a438281e30dfe150c1f383e9092e0fac2a083d5075e0fc479a8ffb110d0fc646c90bf11d50f5605e8f3511510ebe45a88ad11620e9e21d8f6886070f9c1f587791e7220e428c88bc85170ca41d341998ef206640dcc5150a26213a0ccc77911be1464422404f809e1de437385a10b1e19ea027c3d5009e236c2878844809f007c00781b9009d02b60fa816d0331013e05683290b42005c2c78597001e1b9c33d828b009e0c0c1a8824307e2143c1d7887287e316842c786e70cf6005c007882d075f098c2d290308607221c1f888e111d622ec87c87830f263cd42b38864809f16842c7859d0b2e2ab428d80ad0dce16842c7867b06060a2c194838b002e165c1d780bd110e09141a8804f0a1e218c43988b9115e17ae096873a8b6b21ac473812d10a5013e1d0804f11510a2e194838b0a860d34443828b07e30fa41f5908d0ac20eb21d7c5430a360a2a181c5a10b1e1b9c33d83290716150c00f83e907d60b8c172834d211a221c145c567051621ac42888eb025a05b417f8daf22250a2e14586af10ca212c09683af1e690a2e388912b0da220ac407879d1e6902b61ea85a10b1e16742cb883510b6211c2d0801f05ca0db41af83e70dce0c0c2da80ad051617ac3b583f119ca0be464b476b87ce0fa46c982f91ded17ae72d82f91a810a2e1f283e71dd20be46c340ad802e0f9400783e707d234cc6fc8e071b8232ac019808b08b617ac145876f0e4e02b4072807d182916d62c7859d07ca0fac27c886f0b6a37fc6588dc30ed6185470b45b587ca0fa41f582f91936362c6cc8d4307e3022c22d802d0b6a17ac1f891a30f4121be1f283eb08263bba42dc86f09e2216a437c8350b42163c2ce8597108d216e1f383eb10a6216417c8ebf09f23b0242cc3e707d6378427c8dde906b16842c786e70cf6143c41a485387ce0fac6af84f91ab920d62a185a1003e0fa41f5883505ca19cc84688e711c21abc8958fb7110d20d61f288351bba3af417c83031ab520d641a8fcd10c520d600f800f07ce061c096813d082635721eac4d30b42163c90541b9837204f2181c4f10605)) (q (ReplayFast.packedGroup 6 0x20a345c68b02a6140238ac4751d3d165e38786030ec5092e0b6824a8423180c38e407f825a323a00ac07f002a0844109800d0f1901fe03f859710d91b762098d0e8da320bc1d346cd8b6e1f7a032c06522651ace054874a8d6316d40df409f813e17f414a464d8e021932349d11f0209100e373865d0806409231fc0eb004e1ac431f468b89fe441434982e283430dfc0c2409181220682074c55b0af2077407443e18b9645ba002c00507c11a0e0028e148b0b00142c24647800a440230bc0051e85111600284448c0f001438c417d800a05f209cc005027117ae0028fe08b6b001486945a7800a1a2a2d2c00523c9168e0028a7684d700141354175800a05d22d0c0051979167e00291508b3b00148a34591800a3f4a2b4c005202d1486002904689f3001460144d9800a202a264c0051fd9071e00281c6898b00147ea4151800a0542259c0050c2d125600286828043001401043d5800a169a00fc5490c3a180c38786af003e203436643cf9f3642b482291a0879705041d643af83ce1c2a145c2c705150e9e2a483a6802f187c00b438f873a2ed21c6c4990c0d0e062ca84c8842b1a4c10a4253a45e094a1b2c1fb22f90d8e25784948643024c88a4307a3da2eba182d1ed16650ad68f68bcc8543001414d84d520850a7e2e5909c81cf0e4c0734227878a259a0cfc1f9033d08562ca84c483b30e34501413383ea21ea05cc3332059006e11380b903b20a840ec80b90b3e006c2258133053e135410982151112223444c843b1cc238cc14e8e8c844f089c05c889d056a0c1414f81d90b22006c2cf800d20fe12c4308888908963e0c5078e92860b07642b480b8844f02e40ec8ff5053e089c1c084d50776085c1098215103a227444280cb0c3e0afc0fd871720de39547128b850f260d8c1b2871f060e1d540a4852110f90ad605c81d909aa0af47fa8884854312bc83f429f817207647fa8217042a076481d8881071a221205cc855017220740ec85910036167c0068de711123fdc446844b053e22dc8a984b307f61b8c689429f9112085c10a81d92076220426a85910b3e184444e90b3093a22642a5883281733fec15a8381017221f40a58830817322140b582b509aa0aec15081f3019603941dd82170036084c00680b910fa22240548cd919762cfc182829e856b221415081f3042e084c1668321071e0ad42b88894871f22540a688308703076410b821520762202190c1d9042e085481d816b11010ad626a82bb01960eec10b82130e3e1e4c1e783c90e2a0ca419088a285433fec150838f11090a8610b821503b240ec7fd84d911810a7e8e283c88497153488941d983b2092c45382a1053e168c2c8867a853f0ca41088213069e21f4418814b073644740fc8227053e1e5c1798739156609fa150d1ef03b10a7e26a8211042608546e68dbf053a36ca125cffb1109089e26a82170426085472b8e79053a38aa0eccffb110a135443682b507023fec2d182110b22167c1098599114e220411387111c4a2e146e6824b07961e6c3c981d903f22ab2113c4f91109076626a83bb042e084c10a8e251caa39e411382a1053e0d8c43e915d03b21a1441e4381875e21dc2ce88bf042e08541c0817710d213541138ffb118a0ad410983991c490ebe10b8215070205dc7fd83af07aa0e6c42e43d59ff60ebc1ce8884875f0ebc2ce887c875f085c10a838102ee0e0c35483af1ff61354921888510da226442a83310a9a0f522cec217042608541c183810dfe302a138c227100a1da413845978422084c131458f9a6e0bb46f2430786ca0c1c1848faa8a83464c1d445218d0a0c9a27cc39111010a2e0fd87170515136642a838f1101135643c84919c76084c87e8215102e0ab40ef914087e31d043ca83c887d7150c81143af83060eba1f4c71502d10f9e1008567037d0f961a8808287c7192c32d43dd8d1a17521eac71123ea0f2a144c289207d0ebe10b82150d8a0e22181cccf1d2e11cc75642a58e2e47da145d08b22f9083e628841518b1074e3109019098106e626090950fed04fe77e8cea81ef3adc3ee8eaa81a33d24683845f1e75033e0548d02817b189c32740a581b2148a029c2c5219d007e3dc8791093a10ec0e99072801f0894152400587ce0fac007850103ba00142bc401d9b46363426c8f44801f00148118005003e0f9400783eb15920074431859d0b2e163c2d08847000a007c1f2800f07d6236c09f812f1b463634027c4d51b150076002801d15960fc200ed023000b0014027914d003a014c052401d803a003c2b380ba814b06e4068820e80a706e41078509009e453407b80050146007400780bb030e06ec0d885670e6e41f41ec8053017a209424c8887087603341ff81fb019e11f421680a4809f06e4027820e837306e40c384f8841f12440dccab7000b00142c7800f1efd05ce3888168828b10c4798411387fe188200bc717057a191a002c0170009034628488c8819f0f941f383e907d61b4205ec8d30ace217a029c8650ace0eba00bc3e707d2013c07b914d07e2159c2ad80170a1e20ac425884310360ffc21d80a91a15013e1f885670aca156c5ae80170a1e213441588511096180c0a2843b10861e9403a88371fb2206a00bc01f002e0074007850f107d001644b8005003e005c00e800f107e1de428c88d0800b225c3bc85a10b1e) (ReplayFast.packedGroup 6 0x430c66b49db88b2276a360cf63089611243608850941f000483549db88c2332a173c379234a0b9a465c167203e1c8a45dc8cb117525de2098e809197232c5318337131122d601788b4908f00b40188c948a0b15ec9188b2c866b141427f815306690b164948a1d058a2a4a1a4ca2d146a28fc4bb884714650cc6198834893b3276c74e474f8e9e284c2f089d8940715a4159488b8b6e222a4edce27049e373a4dec58923fd0ac68b2805b22c6036415849bb93760bec1778d6293773b1c1798d829363355c6eb82f31cf925b67068edb05e6366a469c6a5211e185a44cce83198e116c73f478981f21e222c3c6b50b0d00162488004908f07e444c48358c1220d23f6c4ad0fd9191e77f88468807139c20145078a0e191a0e5c7170395136624884d88ccf199c46948b78c1618248a6801507a9190611288b6845b1c3c320420b841608b24b3c3bd1d9d226630f8f7c83730aec0dc480589a625b236ac70d0da9072e2ef81ca858329fc51082c112590d0e44c88051d52116c668425b8686096a49dcd4d1b9e0bcc73d4907a29a020a198cfc306611d260f8874891f723ec66b905d19a123ee47d8e9908e63aca47dc46d08ce3a7a478c011048123be1a28ae6867f0cfc19e89bc91db3e1c14248e988423ba2235c8b311d211ac6714331934e0cc44d148eb989e11cc62d48e991663bc2473c377075d23961a883ac91c70b7c26682e083b3076456d48e1a31a09fa259c4b30a05237e2c2864f0c461a0a41ec83d17d611645f8483d88e6116c64046ad8d5a2d32290c60b107a148246ecba10119236e08180fb03dd231686e828291530894043821311511a5e34b870a87230e444c446fd918a1bf454448d9826e261a46bcc150d320bec62e48d58b4e1b5c38548d386e20b82468c09d089123367b98240918f231c4c44411800210423efc3b30fbe0eaa465c34706622612464c7010dd50e464cc8391130d231e4cc839d12c923161cd839913e923067948cf708e63c4245fc46508da33c245ecc67083e317a2a0c541076522ee50d89710666285a45cc225047e22de04390288d9f185c8f5438393162a3c2888a9482f71c4436790a5223905461c3817b102e0e0a010c3c102a200840f78121064d1b7e2db91710dbd20ee21b8c368dbf1b7c42846798ea620ea1f8c3f12261106632d8678828b3cbc6128419028922d60198c8c86870d0419d8343136122ce6748f0308ce33aa458c3bf03dd10d685188b1086a10a477948b1989e109c62c48af88a63462443ccaf08c23dda3c2c8870f0922b65d082cc914b3a444528c32915730c474084231d0d22a611b88a2914f40dc90148a5885e3a2a451c6090c16131443646df8dbe46da0adc68f02b522868a586a69137194c208c62708212266402846708a2333a44bc4311d3922567c38ea09127107c751488f9cfe10ac743488d81364a520a3d103028d222e847861091131c1c0f585048bff1bfc2ff45eb816a17aa2ffc5ff0d29221e362929691071a3412248818b6e0f8c34040c18b6e465a047c08f01810e260bd81ef023a0e2243fc65b22211d26096874890fb001c7bf827e90eb21d440b487b941a25b44dd48798cb6402243bcf730479162e2c58f8290eb0c7418b828290e740a43a1453d8a7a048a438cbbf05c51b86370870a90df040407c81ee90db1a54385485387860abc7c8805f10cd20fe02f82428f3b0f4c3ce421f9bda214c6ba421d843a087c003883e90d743447e048698c520a6c26a83c30b4e1c2a433d02904851a2e7e3868a8d2f430434b83d490cb3b4c1798d9090c7166c14b46dd8dba33fc20f8d068dbb10ac36e486190c237e420f8e0290c310ac94e485f86ea0eaa41ac629053613541e1860b106921767c08d9c90b732546508459193121661f0840a8d331a646c78c05082e365234cc699085e10545ff469997fa108c6c346958d321a541ea462d85361354318862d0c2d17e62fc870a90a70bcc76248518d4a1c2a427c437083e2fa2374c6e90765028624a859d01412136384864e9097212c78b841f1e19212e209842b1e39211e259923684d7006c1358386908b423c2208614908742247bf483f8b12090a40fc5d1103d06c65768c4c834f06c40d381ee81230404048483d898a4302048c03f0f1202447b9483b82b607ba41cc5b71dc520ae2db86150c160f8c36b882a906f16e430a48358b4e1322417c313231920b61678652905740a41ea48298d4e16dc2d3482782da1abc80d47a98f5204c409a88f08f5323ec09689068b07107c666458185f2375228ec11d02b512f628e85810b0646b43d484bc904b12cc2804821805a38e240ec68f02ad206e2f38ee6902f198c17145378a6e0eba0c2c6b90309203e0bf817b0041202e27491ea900b332c74c84551d2d104620887f79bde42aa3f6c61f057e345a3efc1fd22351f2e1b688148a5713ec294852b0f831c2c03290f28f4b049433491d48f43140c0a981428f3b0ef418d83191cce3b3a3c6c1f5067a1fb229ec44b089217e429e4789820216423c1c1ef0b6a3e721f8c3291fbe09a46a9413383ea0e641f881328ef3019420547778b2a19fa3b7c019052d1dae47b813112751da600390f68ec700e409e474f8bb6177c4ed474b8b361634308473b800e46d239bc3f507e6001c7da471f8ad2191a0cfc7110aaa02a40cf47198eee))))) (q (q (q (ReplayFast.packedGroup 6 0x47321c3c38702a207943ed885c868b1bfc38287070d2d047608e82e2830b116c2398f64802308fc32086bb044a021c11f823d10ee1904008801303090cbe197832d068a29aa3b7c5fb06f61dbc6154aad88ca114c7874a5f939e02a448740cf89520fbc0674a418a2e2a52203c4070812164c8e74a3f947e2fbc2158be6947f10b421b8d06881f103c3534a339cfe331c2388e849463262c500c5191529194627c865090071a3440149f7890e07ba4b9c96506662782491c92311e922ce1bd88b29247248c49348eb9e223c7c22c8f28865f2614197899684f709ec12d439d921e24041ce891e91d323ac5f143398506096a113c22713ee25a419c8a00916f196c36b83e1116d195e32b88e908e211cc78448e999de11bc67548bb93ca02a4493485399f633c478c84751e292066337867707a9195e77a8ef108ea338a15dc2bb11e5141e662891c841f083c4748c4e857725d415d8972891f18a4283433b8dc6184a12dc48f10820cec12d8fb71176195c40c896b20ad096e19d914d002a096c42082cf202220a42f98fb710a634341ca88bb1861096e7db914d0676096c1ca8c310002343411c86531f9a2f7425780bf23562f8c629845b1462313a19dca33059e193c420833b1f6e22ec40c924520ad28ce19d8a31a0020fc472f433b8676195e7db848f1082195c80886a711761a3c40c80751ef628ba247ce5f1f6e096c1f88219091d25fe2ef8aba867728c4257914d1f6e0e5419d8fb71862313c62d8bdd08e611642378be318a6315c4bf80be94631944511c0012155284e9378a2692ff157c7f2496b8b72183a49dc5bd0c1e426a483c4970969239e22b8eac916717ec3634899922a145c479480980ce202242ec05505c5216e21b8c6a90330e5492a8c309013023420392370b9e0c92401c68f08191d3e7cb8f6e8cf32b449668e228c1f13b41f945d19f462b4427f85010ba24b32107c42d041d14d620f8c50891f123c21b842d1bd64004779448f98223164800842b189d11ae02a82e486770cec573446788d622cc776444b8bea112c29a848f03dd013e2338f18803b368c00e84df009d0ac632d82b08bff02a486343df9dbe0bcc708438d993e0bcc66f402182fe00821b7c803071a2df47a5846d1a090d0609a813112d50ac6363885084a30c541b781ee82ff00640bf81ee849326ec6fa41b38c663e3a0d4c1b3035207ba059c0b315ca020a0e4d14d1fae1d820d7c1af034a07ba0d0c7050bfd050e2c4904e82073e5c0a140b3a402020c08180b30076206482b81a103920f7c5b8824918c1068608180b3007606841a9874e8343441452d410390b6183c04190570ab62b2c8488c0f1cea040c8208fcd01f602cc01d8907103219d433684e7248e06848b18251077a3edc1ec86790d4a000447383b084a30d4c1288a2f068225fa0d0c3c30562280c33c81a11011216e041860f15961a441ef8e7501f602cc48386a70ec219b433a83c1140615a411d86c11f211d3e45d8a2e849336d4430842b0826092471f46c1956e185a09fcefd027e28cc22b8ce68c1f183c059803b1f6e096c517460f86b202cc01d91050b8b183c2e289968c1f143428c89908a6f35cc6f582f31d850d061a08a3087bb216c42e846108e63622198c23b07b907267fd8d3b213502ce60780b282ff0c9c0bf91fc818317d422340b3816600e484881430102017427990628167480429b860f0182020c0599267066102ce29b860f0166020c5658353077a12c43608303212214dc40c8907039114de5658083018202cc34885370962436483145378782040c07d910502b23e8c02e90f30a6e236a307c0c10c1e020a158c2b124a5183e5658103120e2b6c37185788a6f14dc08f40c18182418c5658083096243621a4c9b1066b10ac49d40c1818202cc565868f06920c0c38a8a2306690d2640c90911596020c08189070392471c7d141c998f62a4c50e85df1361030605980830cea19cc8338601159612644838b2d16da183c2f78f9314be2ab493381c923c20d24509889905f247c2059c0c121ce241c0418acb01821d3c33e81030962424c8348449060628fc6ab80b313151d3e8c09056818348044838acb010620640608103096241047b8844b060628fc4d8921f206e418a060c0c10b6e38f437281c505123fc41ae825b0e9e3a1a458cc7b0cbe0476090811d11620b8251fcb09147e176c5204b71a05620242c485950db21a0259fc5f50899276e17d89da8e2b2cfc66587151d352cfe59f846f08e2335a59fceb708e6334a198c3311176346a198c331167e2a3219dc341067626224edc2f31cf10c0e4ed830296c713742708d5496bb1b941eb4b4d8cbe1a0259fce7f09c23522599cdcb1a920bcc73b4b2d8ce64072593c6810bf31f6c32d45f58bea17e2265c4cb0ed92bb6000906b0ec12b9e96389708b0316046a84adb9c524072565d02f01052b268f08866912f2b2444b8e98959310942158eb0899319c42644ab78bf617dc4284ab3a3c20d4a556d16d10a1030637180c095470f04348908e94ef1404272905688ab29dc551845519ad2a8e2368453199d29de6688ea908c23aca22ac4551d59297e2c98f93210528ce77e8ce2945f28bc77984131df128be20f842b1dd1211e01a8846945b1bd48544a2389062d8c931486d878221b2509cca51b9e116c6e949db93b6) (q (ReplayFast.packedGroup 6 0x27bc21d851f0f8e1edc23e83fd09ce2f6a145c01f0d1e15f42bb8d2903c21984385864d09ce46fa108c61d093a0842089d0bf13dd007e00f89f30a32259200fc01f022627a431389f1094e279a089c4a30942161200fc11313e21c14145862b003e27a2145c6cf0c5e27a408989f10e0a007e35383290f5e19cc4fa801f20ae426c145401f8ab627bc00f89e68f5f12044b246cf92ca215430b84818a2a27aa089c0010c3221548a686270c4618a4312890313d2277c066896500de07dc79f872b0f66044c23f848113da10e41fe8e2303ba15f432580bf13ce1b3c18144778c061c3c32287af08ed1ed6059825a8b0b27c48a689028a1317c4590410b8166042a08bc1b7022d141e7d185c489ef13dc04284f1213513de9558ffa857b211c45a4017857a27e400b405180a22d2c5a243a79cfe1ff46e541658106096a074d14d002a193c312862301d2247430b89150a2a23ca074c64f0c3245348a59129158a242c32a8911095e244c27b8917109a141c48f8165123203a444c41658e1a0eec2b984990876152485f86af0f6a1ee43ec87c50d0e41cc1d3851f121a059448084b71e7208043e04507a29a00542d1889889ef13dc8a6864f0c46161400a85090c2e245227bd14d09ee141a391c55b098603a42bc86ff18e9118e06f872286870d0c231855d23e50a2e4f2828b120532f65f08519021932ee02e910a98f310ac2168c78995732ac61e4cb99cfa30bc1338dc8996f08fc65f88b899630c6c11f4c2d985a02fa657c39511a230f23b7c4970ede14120cbc1f30152065a656cf73103d319e18d8c668d27035c349436180860d82655c15d1aad06d60da811698d3080c8204397872e31a2652c421086e3d3a651d14d191a04b45ba4c9b8aca08e2442c885057a227257fcaff0a3226d2438c2052025126e614849b1539172e2c4858d10e1030e32485cb01853266189811c81370c5404d81ee98df27c42a88aa68a8f279c5468547152115165468a910a8a2a5a28ec68b0a3920ee637841f10750c86380832120d5131e2638a84991b32344f24a6f93c629ba41ed14d1079325e0008ea09167198c459870a937726ec6a64be7a29a00043cf885c96eb45343ac485d94f6456c549483d800229fc553879f057a29622bfc5f51b8d0a465ba857f05211bbe2d986ef224d10361f0840c889b1bf462e43af907a2f9a068c85d20f2034204ec497013a11341d74aeda29a2bb2646ce6913e130ae5558a7f154a0e3c4f548639856273229cc5bb0c21113629c844c8eef16243bb409b81360de4431846a98cf306c38549bb9aae10bc5fb497f88de1ff2468cc671c9225fa124c9bb1bc60922297c52f11a106160c284611e7529be537839313c9221e4438cb69907320c6838d2708de348a641cc831e9a11c47b64c8388ea11cc7a443cba2920f2a637cc3d08423a92636c3bd24c23f1443b4c6ba29a3c1a633ce4914510b9e0f7805505cd22f645e843708423c72010c3c1004122fe70d8da905e63b823bfc77f0791013e45f804f19f92f9e6398c6d08c22f9a345d1050d1531861778d468e9716dc3a545238002148c3bd4c5f845e43f25f4c0010ef60f0c38549db9a96276c6e6481797d2205a628cba711a53136807883f055d1d2e3a5867e8cf716dc90c867a9897032c069892a883316dc20c4c17982e28724b4cf2312d1089e0c78226988b41a40424bf383c6409258ec6410489280e0fb80ee84db09841368bf291470f0445142e781360b9a318d14d0c210cc631883308bef1244501459989e234ea265c153099516162cc8584855317dc154489d802a453444e482b842620aa048cb1d0121028603c80a0904f1534413417b873605ea620ca891be22af261bcc25032606446484c2b87262862612cd671dca063c6704b7794f64144549476f96ee48c4465469d8ede1c2a170c001055e1dea090c2e305c2048481042ab8d3a0aaa610cd35013d0aa61548b74982b0d7412d4c0f845e02324cec5691f2123f64ce88fc9817015416f41518bde0efc7cc815118130f0418b908e8b9b2b4439185cc90e7199c7ac887298070b341b94bff83b2212a0d6c1ad03461d4a5fec76922152fc60058e6c97d70c5c1b8870a97d30efc16f4bd780ba43ca5e6cd8f05e63b422f4c2d908562e4a0dec5e903792f2e13b80b2978b017449f4bbf81b2365a5dcc0e123192ed62168f3a975f2ebc21691ca975f30d42108e9496db105462240e182ce2db206fce3101be03842044b6d96da019c2c492769743063c0c98d8291c30d2c4704b8599923a2c22d8e8c96fb43f43cf84b496ef059c2bd8722805300a40198bf293370bc44ed8dc8822f3f044cd8115022e21ba5b8d0771f4646325b6c16700ce136489c82ac966f08bc13f446388c6418475744639842332c2318cd0965b089404349fd84fe0d3c3a149fb84fe0d72219c43313f610ac21b8c6e93f710cc7a0842d19050df618a831706fa0ebc0f741d993f627f40ec45cda21e08f42e6805f092d2c263de8fc709e92bbe82b84b484df09bc8f949f785b210b42158b368e431c844fb4ae7868a140a219c433084a10c4638400980122dda1bec1ef06fa11aa56dc01323b527464e885530aa2290a4e8c9dd0a9e2742321c64315dd2b2e0fc861f0e3921767a48d2308b63d823fac6ff0e0a1a5a321c7f50c850e1e1c382e10fb6) (ReplayFast.packedGroup 6 0xc0a00bca5b04720024030815702c62bbc2ba868f002e07a40f5870b02d2014427f41698a52047a028c1eb03c615d427e877903a62e6200bca5b04720024030815702c62bbc2ba849b0226388c39b8051077a0f0c1df82d908560fbc4c78a7f0802296455381f1002d014671187370eda1a3c295856d088201420b1c68f0afa15dc69481dd03c2388c39b81630e1641b42948d13088215b20b1c0010fed055e03080090472296c347914d017e055c0b1857d0aee06040f08dad01820fcc0b88d1300020d0a0b1c1690aea15741058ac702c5082e347820b1c4613fc44481530591082e3478dad07e6074c4a2883900a1074e3b6881d03d61b641f04051928a111c0b8805105b105c634786d90e1505a6347857903ba0784711873702d21c2c35c80c10dae048a0b4c0010c961c520abc009229a02fc31b889d00c208e452d868f02ae05a42bc81dd03c2388c3b6873703a60e040b884f923a2058a0e9c7371b5a03044a28615024505c62bc81e10e16198429991bd024505a652d8239001201848a680bf02ae044c2b6838102d220742c4868082d312648a6868f0a4e14a456281630e163f2c1de88890e6e0b641f7892d15322aac53f8a73156203342ff41638002192c8f5830282af15f42bb8d2903ba07842b68e230a521cdc1f080cfa4c610ca030c009022608e452d868f00ea02fc03085510a2a23d406781570c4e458425781df03c215dc69492290e1614cc2b64157933202a425481f3132a184c30190991a4a34847a389890aea44f44b840cf8472296c03a80610a2a23d400480bf0226033c2578156819f34a440580ce82af08e403a81630472296c3478075001202fc08980610a2a23d4054816907de15440ab84370e161b646914169877a1c0c5f48b3c82af1a3c0b4870b1632439c16c4061801208e452d8075017e044c347898f125a07c425480a900c2055c0b181690e160ef48a78b3c82d3005434786b90d6a1adc5ed84050d05058e00a85a482af189c8b08fbf095e078410384010aee1b8467b4061822601d449680a9017e1a3c03084cb02ae189c8b084af03be078469484430925055e5558555015212a455386130c0642647a38d211a4a29fc5108575227901862b68577213612bc8a78c2a801308e452d868f20d20804811907d1586150c004851511222aac55286af02c61c04381806122c201d45538613125a180c0fb81570d7e1b0c5ed840509160f5408f8fa316ce16fc0bd8a7f06a20f9451086790499055e38187010cb62b0c5528a7302e20edc8348aab040245845538075125a1c0c380856f20fa1a3c5ed86c7091617ec08f876d0292059c52c80cb1d76165a030c7030e022b0c10090690d1e05a47ff81570cc2047c0308bda82d31a3c5618dad20d21afc34041638a2a2a9455584990d1e058c54c81690e160f0c1df8a59106629ca0b4c68f1b5a358454c8aa51122126430c800102d22a9c27c8625099a38740ab41698a4a10ac23b416395561a3c8b08075154e184c49686030e1e07dc03781630e16186400086330c8a29643f980cb119d058e1de914f1729002611c8ac320fa08048348a5b0d1e263c4cc899307de1abc004816922c201d44ca861311ea180c387816303a61c2c1de8be91729074e4c9856f0932000431984890c8a260c5ed84ff220a1fa41dd87710b1a19a44c2875507e60c247694169932626346d6843b07e60b6438580c100023a5a004c98f07de08e4561899320d226648118a5b0d1e1c043818009131a36b4836843b07e6211479e86030c9e2652004c23920fa296c00481e90916388a004c201158641a44cc9161132a180c30987030e02263c1f78831023e002452d82010e021c0c561811f1f46263c811906923d619641b4919f00723b343de8e05072e0bbc76940098472296c34783f5096600241b441638c32187c38583c31305044e00f896481e30f0c3858fbf098a08cc63240c986e20ec2063c2c3068e0f4200fc01f0a1e27b200fc1d313e214644f9868f003e031c481807513d203241de913f0e1627342ef811300e603c2089d13f040a499c06c8ffb069a0acc059810f864231b2078c9cd13be034c15c80f113c20cdc13840f1869a2d02064c51913e6031c48189e703a627c403a8c2913d208144f281f90192277c64680f1065223744b940f18e2e0f44108879b13ea1ee48498112819301d482b868f003e0f0c38580c900ce388c27f81530cc214a427384d08193007c3cf40c780de074c4f884ad051627941638717018e277c30f80cb037205a41128329011a25ca063c1d313e20a2c4f28717058e14644f981f700de279c25680e510ae0a6c1fe89f50c26180c24082471ce227844b9814b02d20f4438e80c701921e5c3cd86f90c361ce43c38731061e058c18880f1021e00ac1054481810630fa1fec51913e6145433989ea851714644f981d300de03944f88207227a273404185df0516279c4f889f50c26180c645428b8eea12020e9c51913e61a3c00f914d120601bc1458499095e27a40e984a1213615e44f281dd03be388c1fe8067094e1cac3d986210945129e00f84c109470acc4ef41d3a29a240c00f870b158a0ef444489df13ca0ff40e944a1851612bc42a801f0d1e1c0c25081570b121654422860689431c0c3548543229a240c14584af13d203344f384990d1e007c25b86610a52))) (q (q (ReplayFast.packedGroup 6 0x7867c3808882bb07b45c0820925622c9404483bf07820ef40f08b8304a613cc5a7918302ba19cc1c841e1841202246848209167602240f68b8120020efc0f081e70782094c2799183037e19cc4724253841217040444209810e2d7c104824f172508265af80890b7a2e4c20f843708622e2c5928b8f1dba308c1fb9245171a2e5459e84cf172107b619484a0811302240f68ba5077e1c2404382250412025c1e182528413021c1df83c3041245ec129d16917262dfc1498b9a8413094c10482d884a72e4c0438225077a2f9c1e183bd025507b616c829d03da47045e88471230e2d94129866189ba1ff20f6c1ed16ca2d648b482f3173507b614e80a31726021c11283c3077a0e5c0f6856ba40a0a0a0f6c703077e1c240f68707077a4ac43fc83a924b6193c5f4429d9726021c1df83c322d22d1c5cd8b6b16fe0a7439a8a50831b063408944e981aa02cc8f78494898b107c75344b7991210dc7b642a789d235120c6c18d1b0a32840c98da881d303a448d41c1800241ac03d40bb812a120c05d81c108910646020912c831b0a9c0c8818d1a490a9e67e818f1e5509d664f8da71742044a12ec25d064d09462158d4c837709d4059411987aa131484786ea822f040423a8117248a3d5a08bc023020211b423a8edd248a3d9a080c1011a3e11a49228d228203008c76e8d0f0b7a45cc049c42117dd008e08c845908c2008c6839245096d008e08c8459030a12dc2b584531e82024c0058023007e363c16c85b305f60bcc17c8f171da23bcc32f91fd18f638241b683151cca21bc0dd409382321164229856b1e820b6425b81850b66045c6c7803105f60bcc17c8f171da23bcc049865f1cca06ec08080f908d6094408e41bb8cbe06ec10c91b323fa47541af8661054d1bbe26980088ad72dbc25b409381263ef225bc11908ba1184691845922aa3d220c2c1850232117422c8f491f0e38620c2c11908b2061425b8e028ac715ac2b1895c896f12dc08c46cf83c607740f48055062a408416f44b788b2118459d8d06830b04642308b6f0309069e72891dc830b3e1c65a41198c02046468c818508ea49147b041198232455479d846f1ec22f1c21681a718fd046608c8f5b01fe31fc8aa8bb48233126425b8453023211a45b78f608d8f453489144b7896e11b445744b7896e347a240c01b0901133e2d984ce8947128c08b40c783f2031a1c4c3bf07111b0e3838cac8aff07b42bf46bf89461e222c8c4a30b211ae61a780b28d6f0e8c86442bd87da0af22fbd14d0bed1a2e1218595042616244ce823c8cf327f4142444b8e0a112a0bfc3c102fd19a6382887482a317b40a8466391c20a122f5c1fd0bd5024607c80908cc336d44ec46598716266a326c2051e6519163538841110518ce066816d0876065c39f87b30f8611fc37a87d6852b2e5c14a461d82264b74484461b83e207cc0fa88f88bff0d5c59b835c8bef16dc8f345e9812643a216ec2dd07aa08dc17145d5986e3094675818d1ae1173e06c85f68b2f140c28085cf081516360fc83990e7a1e322c2cd77084e360a295c7190505149e07f81a68a3f03fc61644ff8906498a27ec03d216d133e230808b224e206c2f384610162153437744cda29a1cea001c7e10fca3e343af8003241d132e12380b28993120c8cc44b788c23d6a0d3c93f22d6015c02c81a680bf089404385d700be018c0d340f181e23e1c305917304fe15942bb84118c120d161128087105503c626484110ca6182c304914d002a12bc26580f1068a12dc2d385c4896f18242ea84b6868b102486c887c81e3453400a83450eea19cc0788cbc899710442f488b720c5104632584108993132413b84cb0c96288a265c225010e1824415865289931b5c304914d002a132440c864111891326304914d002a09f432088188987311c44d44c1838a082a25bd14d002a2062259c46f11cd129e1fb8ea0894707842bc81b710d5094e12380b304a512861e08707077a2d5224dc93f0927016c145448b8d16133a244c04325910d6e18d881f089a0d6c88f8fc482c7198c0b143b983e207d44c443b587720ed45314481901e408223bc12d1001013e02788c0889b1bfc3208cb08887130c2ad914888831b8c90c91bc828b418c9318ea0819f1b8c2be81df174e48648a6801512d6489c91480cf028910163fa84fe88030c4c10e43fd81fe2f121cbc1c91a190e0634b840c86fb205479c88e286d3184c1a1835900020ef431b889d0cb631448de4343877a00041a6887e867f0b1c7cf8364866f263c19f88ee861b295454982bf12510b2691282c8861315c42b78b02859322340df42b9a29a283c42e428b84fa02ca144c7050e12222c46440b1805a02c48bf4271805a009c5ef424da30a432c186421187661132105c289022507ae596827e83a702cc911827c82e31cec49f41699d1610ac748416386fa04720adc58d0b122b6c8ea4157850a096a030c0010c9e1dea028c225010e084c2644017a3c2056a004ca5b04721a3c0048061002e02fc84f911f040a40bc82b80ff01f2055c0b1805108161db44fb816907c1058e27f888902d21c2a0abc001246a2eba00bc15700c2002411c8a5b02c62bbc25a8575002e49140b88e2317ae0a7c60e87da82e31a3c0b18aef0aea1c2438081e30f8213fc00081711b5a03046d0830282e315d484985270c26) (ReplayFast.packedGroup 6 0x15bc68e89548f0741a405f4779a0da161221ec45908790ba62b88adf0ade2b844d3872305d106160c290ae8eab316c62a846d17c5094e71482528ea7361c20f8d8e8e8701ac75044bb98f212ec210841f18e112ee42d8f308813019420442ad83e6209a0e5c60b0c121b12063c2ad097628848a68aa70e2e263c06387990fde072c03a8a9889770ab41e28a59097620f41198743131e000428c8aa900a21a3c52d47438e8616f406c90e7040a47e23a1c4bb078a20f4000906b131e146455487431796133c3a9885f18b91d0e4c7851915522d9c3ff44db8e86136a25dc4bb23d63a8225dc75501b22f2c03b84bb21ce418a3aad0e70eaa223a3b8c00900d51d5619e898e8ea70e6c555474f824601aa3a1c2f514090ab652c8a7f131e08e4156820301b244fc059810507b20c841ed863d87b218f49598477891e1512156c20301b244fc059810507b2401c19083db0206453400380b70a8a1e7c1568ced000217dc1d18743052611da3a1cbf71ab234e45094103820600e401f81048ccf00047c8877a8a4f0c4c3334087810e149a367c0870d9d046604381188207021c08141ad810e06b239fc087172d0e060438380880b021c20241b5810e06d239ec08710e51036043840c8137021c04d4163810e058a148c08705211ce604388b28d83021c3604735810e302a390c08717d51c7604388cc8833021c20c42e7810e0b9a34ec0870d3906f604381bc870f021c1c3470b810e1c8233cc0870cf11c2604388b68897021c225446b810e11aa383c087167d015604380548353021c0d445eb810e17aa381c087156d06be04381ae8beb021c2fa40c1810e03022fcc0870bf11bd60438ac8823f021c08f4521810e1482379c08711a51b8604388da8da7021c4404697810e1a5a362c08711a91afe04386e08d7b021c43f4669810e21e232dc0870cd1023e043808e8c37021c4374585810e21622a2c08710cd133e04388508943021c43b448f810e3dca203c0870f050f8e0438fae80cb021c03243e1810e0f821e6c08707c50f0e04391cc8783021c8474229810e08a21dfc0870cb50ef60438f7a8723021c3a14361810e40f2193c0870ea50c360438f9c8617021c7cb42fd810e1c2a0f7c08703dd0ae64cb85db13290ac617582f91ac6356c20a8d5c83830bac17c8d62825f07dc8504129824240ea05cc0871115024603a82b080f70d4403d898a80d7024415c898b025e01ac1a8807b952a145c3ba8a8c80d701ac532898b029604bc09481c115260ae41948001012201ec53d8b7703f20f3406c879f0f2e0894119878701723ea40288a94825f04bc54a8a9700d6299415c813706ae29c417e89a502250bf603582b9025e0d5c54b83910cf904be0438a97025201ac53282b906520004048807b09220d4453d8b77131607043cf906b03f21fc411282330f2e1e1c35288510d820c2c35482d3225629c47e585448253021c0358a6505720ca4000809100f612448a6892902520894119830d14f607ec518904d106a262c3008a9702961c441cd915f0f2e1e543c387e706220c2c34286f305a6423c38586d314e2185c3628544825304a403d8001055e04bc8264129810e01ec00082af0922025c82686ff0be6182c34b8869070501ae000807b012208bc15981e906c20c9c16882af050e077c15c834b17ce2ddc4c58a7b03f20d3c54a8329012e2a5c1cd915f0f2e1e4c3c0878b149e0bf40358129025a08645388113166e0b6c1b6904b006e123a04bc2af1f7e025c8264361857202441a7869b07050ae6518898b0d4e1a3c2878a8e83830e2c7fd81c10716024403d8b7717ce0ae406c823104e608cc5e583bd194e496c8ec86bf22aa235a0e0c38b03820d8435e83bd82260e5e1cc8a7a86570cac4d143619f9a0d064c582c58a2a2a32161c33d159d07067db8b76825f17cc095c5b70c2902463da80910d3e0d7404380b300f60b147e280910d3e0d6450e812b1ff621c4190829518ce0702095d14d025601ea048ca95010e0b1450e82c3052a02cc03d80d91316044c1028871012204140338a8d0e9e427c0978698858702cc03d80d9229a07f492d800103822a4c05a82c314f6499c1ec86a512cd024650e8295058a02cc03d80d91eba08147e68871020a019c316906b01220d8434c898b003f04b400f42c597ba0b14186d00300f504ae8018bdc80f701ec095898b1c82280203dc07b229a305a03dc30d02560d04089807b1fea14fc54b8a951ff60e8453881371f9229921a0c07b025644fc1a08c69152e0e464c58a950e924b2c54843418256262c03d8a8d227e290217bc0fb20f90bd60c3812d068226d2095c85d229a04aa174c51515b90b660438b2685630d3c46e42a98906101a14ecdf718090a5612380b30527098c12390de84a7021c158867c8413360c104843717f5082614a82531aee13f40f6c1ed052608246c2829d1afa11b422984690b0a324c6bd8d8121ce159c82f429d9b0608246c280ff192611cc2308d771af63b7414ac41f1af10a4e8a68a931a9608246c286391b0507b60f68bfa84a710ac6c142099b0607b45fd8c23085635da0f6c4371b0507ae023903483cf021c14a41e185ea0ba417b8d2c83170a1413f8663105e15020aec0870552062a044c61b120a25a2043c089010e07840f54089a4020222043c3c3010e08941de839702b9)) (q (ReplayFast.packedGroup 6 0x3600d800d01022ce200dc42b0035003600d87b7001a0ff400d802f08562f02040c42d003700bc006801b22aa2ea200dc00d00360c1c04083fd1655020600d87e880a71bbc035402f88261f0c00dc5bd07ee003600d84130019006e01780530036003421587a70ef22f0200dc01b001a02042158b5a810300343f990230102003421e856f0ae211c40c78a0514121c8c50340818036022c006402f8036003401780810117138426e8b56810310f401780a7011610fc3d587d1001a10f43d785ad00362f4c25f8b5a805f02042ae855b0a86006c006843d0116116c035842b005e13845a8402f887a003422d806b00a600bc37d86f70ae610745798b01045a12bc57e408b8f820032040c43d001a022c029800d23da1bec2b9856f039e075c378806b15ee12bc2588b07129e10ac2168ff28037006c029800d0ade020427884eb2136029c07584af05d201ac08889b706122c1c7d1819306662b4a088c5710c921c8c0888b0481d7006c04084f1014e15cc2b880eb0e462bd2075c01b010213c405385730ade2bda053c00d087a116c2388bc28103006c006843d0102022e22d87c081030204842808a810315bc3ff401b80360204045d0230109006e040801b014e014c275808b01d6046a0c9d1ed0df6073c21582a481d715cc2b78193090603aa0c9cac10a01046e0068571160a0c248a48111a13615c456f806b23da1bec811923b1ea610ac4b7408b8102022c040801b014e014c2b9856f095e03ae3918af6803702042db85f1003613ac284914d002a022c5608ae681174534029843d0ae615c42579023037d006e2f885b701d619748139033011614cc00d869709f23682075c0530102044424280ea822317c42db826f0da61832075c5f100a616dc25784b1203a005405ec6d7038e0bf2040c05309e2330c05e8483095e020407586e30be24072040c43d001a11cc02987f109ae2ef40408bce817b13c46618111017a15cc9238a99153e145c4c6411180a60196297906d0aea01942c240eb8fb6003205ec00d0ae615c458683ef15e9029e006843d08e611c45ea408b89d619743664081882a0032029c7b7001b014c2de9173014e014c49d8f850b7a45cc045843d001a0fcc27684d3101602f40408fa301d610dc59a8b1f044e2ca2075cbd316b6089c5cf40bd80a616f41f984ed2045022e21e8053001a16f41f984ed204616f48b9808b014f0c1421b82b4811724ec2de83f309da134c8b9880b1f0a3e94040c57101022ce45e98b5b084247ec5e082a91791020621b841f163e2cbc1548556801b014c21e800d010245342de83f30ce63e0c00384ed0ae615c480886a70d1e103449d8363204626e45718af5161e254c0cf8a0a801b014c21e800d00a610f4040c6a50b7a0fcc33984ed22e6202c2bb893b0af2408c10281db03ba140c400853b22920f2c76e81d9117900362de83f30cda3e0c00684ed0102164c2bb8b670af2408c1028aef03b6111440040818b7a3e0c00685a70d4d014e5db80a7087a014c05e8bbb086e2cac2698bb3060e15c420f8ba900ba03ac5d6845f087e022c3d68b530ebe13ac01c8bb10102436c25e824722fe2d82075c5f109060aa43918446817b18040884053814e2ecc183843d086e107c5958ba9017a4ac45b0802d00a62eec0758bad08be1fdc0c3818f010a2d4a075c2d720ae3e9a029d2b116c20c1c5eb847500a6120c85c84ff206e2dcc2ca824f224e1d743e986cb174619fc34086db099d02f620f8ba9086e2cac0538307087a15cc5ce86a1017a1f343e78f8d0e3603ac5dd85ab23ae2eb485c84ff16e6170c12c87d90bc503ae1838bd700ba2ecc2db80eb0dca1b5c384801b15de103417e8381090613ec2f28bad235a2ec2075c30717ae03aa05ec307086e2cac20f8ba917ae044405e870901d5044621e80a70f8e2eca05ec4371656107c5d480a7017a10f2075c11b083102f65d983070ade02f436486e517462bbc0c984830ff2156205ed13523362d9c5bd40a7817a2eec3718613176e1e3405e8bbb087a0c1c1e680eb171201ac5db864b0dc6107c5d4803b048e08d48df86bd1762134c27890110f122d4c13c80a702222d843df920e81d70c1c5db841f175201742578584817b10f43eb8729229a18042b987e116562e2407580bd12551f8618387e70ef3120c02e87788faf10f42b987d70fd22cac40d8bad0fca475c2f387e090370c1c83684b5016601dc3e185851751014e5d687e500a51fa621b8bb68fc33e343f08bb716462e223ebc43d0fd21ca63f287d680a715cc8eb8f8d0fc21eb43af87290df6073c0eb86f10b66449c41080531f651fa63f48306900315bc2b88a11061202a44ad47ff95f614544db41bf94162bd4054895282f3157c0bc8201037d1fe622f8bac8fef10fc7d08b788feb11d403547c7977611d43eb46cb8ade064c3658558887b10f42de9173169210dc58d47a7885a2ce221ec7c71685107621e87a708391fce2158bd28fe315cc2b88af915e6120c9238afe8fd3120c3f3c7c317511f9623084731759022e04585730ade117c8f484be8fb710ac5ec47d98c722e223ebc06b17111f1e2158b488f87107c5db47c188562f2225fc56f08be12fa2abc56f16622cd422f85568f6f10ac15a47af88b610fc3d391448f1b10dc59547898ae61e248a68d1d0ab625423c4d14d0ae6) (ReplayFast.packedGroup 6 0x3840a3900b0e7104e692a811b0002193c02982c11a1a04445d381278c9e31342f98616823702cc60a410f80d63f3400440c9884635aa025c1cb11bd004612380b30526091c059825b1ff60f4c0088ecd0af100461238ffb07a600441d182690742087405980c908ee123c3808375021e090c7c88b990af20dc40f484e709da049c15080bf0095032635283a307420f4c1bb818305fa18b42b6857880233fec1e982470022032412390691ff60f4c08d81e5107e11dc5618ffe8237046c03181a90af1046e834854504861a2c2c98fff1732158416440c9848e3fec1e9801120d22b4410981a308ee123c36184a104863ffc5cc9121027208a2008c2130762004435282270cd619c42b4409d848e02cc0d282950426046c00080c90b9a2b4410e83f1013a0f640ed81df040649c40b388cb0bfa42ec11f83d502b61dba11fc295048e2b44000868d0d3a1dba04ecad100020f4c13288cb047e1284226859303ca0272132c5cd074609940b38269847e128414c88b884cb17f4446837508ed03260008691069a16a42ec91e1044e3ec4064411b834a189c329864f052a046c2c9834482370694313864f052a091c08d834d06d220d411f411b848e02cc08d8268834b09942e381a4847b09b414e41a59f6e091c05982931fd6091c25a8ffb07a60d3400080b318da03e413582fd064208f425081a50d2509ae37f844d103e001c31e4265848e081c7fd83db190a400c65b829483cf079c142421783f607dc4c441eb86523ec4356914d002a07ac10b859b065220a210bc1eb20d216dc7e6868083d70ca445041e79f0e12ea0ecd14d02c9071e872800c83433a7c3ee8e96831f17dc8354103844e217c26740eb810a07f40814081a48e19745ed405fa29a05c404081a1209a09948a6818f01d6392c02f90230bad06868a680bf1f9a1cec54d81a1213e12ea0dfcb6309be35320d0c4cd21e6063e040864e831b0634216842b191506367a6843718e5062e2c18cd48127213c0498d0e8313015c24b417fa29a06fc2954163926e248449886d1125505760e2818c804f009c83841219f4e00dc49f92c10f920c9a06dc4730ff9010e4ae84028043030c10b8ff10086162433886770b7e0d5c7ba835d01360c5c18a807700f2036c102802081b701e410b80db0b3a498c16d837d06e5035609683990411010e102804281373dd44fd40438186453432f809b00861b5c2fb81d9070e3024318408f80021302021c65f0186023c458846b062a1aec0f7837901aa4984802804281ab09ac05940438186197c047846b11620c540f78ff120d2044c1dc818319320c5c0bf805500860ca4168821724c23f0406a81210b42232422781a1038e37f433984e70a061712090c08f1162197c23586bb1932030c7f891e113f503560008162811f079402190690186197c0ae812120420c4c903808f01aa19cc1a78dfd052a218c10440d5902a030c7f8906902260ee406d80d503ca0ca4168818b031e14f2047c65f03ca030c0ae902105ca002c83481e9011d057606a81e90cbe026c06181e703121c0c4ab867e8087197c021809b8b9e036464c404381863fc432f8043013636e41ab82e70e7e1a940ae409b80860c5439f831702ba026a021c0c30d9e41a40f58043011d07ae83480c30cbe048418981eb1fe209e433986b9069e37f414a926103da286c81089e284f3197c820867e83b3085c2d080db02c506860898a7b073206820c7c65f0cfe139c283418b9ea60682092cd8d1b2211d464a40c38dce1b940c786e70db6062c339827923c2197c338821709f215a40ec8125102a122c06184d083b31b9c0c5867320d209e40428fa303b109e60c586710dce19cc32f82e300160fec7e38db90eda1ef40ecc01d1831062e0c5865f0dce1b940ec867f1612063e82b818e83b319dc11c418b8b8a1a6c11391051f462054373865f024a062c2688649091a19fc2de8c9683173e8c32f8125250a1b6c88283e10d36089c10b86e503b21f2c70486770b3e168493185851012001c111818b06b909be00e84da834301ac089898b14f604b43bf82fe831f197c0c781a105c9063e0c781a180163b520c7c1a10cbe16f410b826f0b4212d40c7426f8cbe0b8c7c385bd044e1c8418e917304f506860c7865f05c63b641b685bd1c121b9c36d821709f2478411382a7034205042578448831f197c17185bd0cbe085c32890690f063e1c1b681130b7a3e14137865f09b23b641d186e70db60e2c10b877b031e4784436919121c1063e2d08f6308aa29ec4948a93151612945d58eaf031e3542137c3a30f061b6c1c5865f042e0894320831d07aa089c7e785f50c3200042b485a108aa29ec4948a5515262a2c63b84a50b0109668a6801509f1093e14d84d50ad108d613e828500b62c72006c00d0e9908b60068750844f1b6c17e41d98ac60e9440a41d7851609ea0e7c9db0cb2318469541c79a9a353c22c8d58837f0174141419382ce0f3a08dd07b0b8d044644284d481d72cec13f40a786a20a12045c0a90225020604580811059022e04586a5078216dc8a680150cd613e436240818102192c26786d7011716dc35283c10c29020604580b3067210440458fe70c9616dc8a6873b0c2a17bc040408ba316453439d893f0c9609fc14283450bde133a040c2850dea0ce2017c34f102d006e55f85191331)))) (q (q (q (ReplayFast.packedGroup 6 0x296a08fd069022b390433e40778ace415a00cc019023e3fdc7cd80b3022a053403c807702be048c2b3800880ef02cc08a807900ee057e7e683f480ef01ac08f80191fee3e6c08a81871f6e02cc0a6824700ee057c3b2840f20c5057e0358e83198e3a2404e8dcb114e442208fc15b022b00640598079225a3edc08f83b30dfa02cc03c820500320454104815f0225045681a830d027a04540f280d90521057e00c8ff71f363edc08f83b30dfa05340598079025a262c060ced5110d006608f8fb7016647bc102807700f22b947fb80c10dfa0ecc089801903c607940be84070412046e0968109a29a26544c58e73131902861d986fd02be082200cc0c115ca3edc08f83b30dfa3fdc05991ef00f200642748763014204241048dfd0236057e105800120d6328a08dc7790ab6212c2c58446803300647fe8fb7023e03041d986fd15ca3fdc10280b300f207bc3238ed5109503065728ff7023e3edc05991ef040a01dc03c817520fa03ec370815f07563f34075811b02f203040508389202219f2060c77902c6030418f851c82c70eac3c2924082bf06f42b381c282b703fc83e411f9f6e41a40ad80b300f247bc03b83a9101e047c0618540823f297487380b300f247bc03b8fb720d2056c1d4880f0bd23fdc7cd8813029608140a6914d04461b9c14590d50e9e048c60d80fb023e09ba0adc0b300f241a40a58fb7029a42cc76a815b0af617a452e9069029a044c6fe820907ba0e5a0add205016601e4834814b02b6197c3378dfd02bd056e059807700f21204834814b02b6057c52e8dfc82bf08240f0808682b708147fe846a829b453419d9056829708147fe830c8067178454a40318f5226ac163887a805300d40144025806600c40124147941a02141044139938e01bc4af412780463db208dc1fd0d610446559835c8217057c0d840fd8dc615da07ac06b1ea63a3a002c629209a0014062404b8766021437e8dfd04110016314914d002a03d40258b87000a0d440934005809603d482686291fb60efc0ef8004809703d40648629229a0054025904d01fa1a9c1df80050d1e077c7f486fd0766212c4b5857881fb03d4826914d002a1bca07ad04d229a0054314804b174d03267e6904d0c5203168a6801500961b4c32940b1819603d480c90bc813b16cc0584097807a074a043c0c9010e49146b44087810e35d40628096810f021c04bc42d17f1021e04e8c91012e35bc04380c8813b11cc04e40e186f60a5a064cd4901923e1c0708c911ae235a4238806a819303846488d711a5e35246b98261019235a42388660819335240708c911ae203f40708c911a9235cc6b8806b08be03246b640fd8fea35d2064c0c517f2025c6b78edd019103860708d691ae2025c6b780fd1a9201ac22b8d6d099235ac062841717f103f66b880e11ad235d4237809c81c335c40708d6d242635d422e809c81c3025c6b78edd1ad6107c6b940979ae6126404b40c5984635a46b980c5084e35ba062d0dd1ae603148a68d4900d6014c6118d6904fa105402d8d6b217235b422d893f192103166a4806b184635a44de851f1922116c6b684ff082a35aa04ec06b1a91025e2188d6e80a7014c062809d0166096c1a68a1701c22864169897102960ca404b86370002081c7fd85790716150c07e8a25220e1e3c3c58787100e0c3c37686850d7e28ac509915881fb157c84983b081c3014c062809d0166096c4b880970c6e00044d2811303e204b41038ffb0af20e2c1d18a2b0e1e038451286a51f950386515854302da1abc5098366818b03140298ffb1f6e00041ac82950636089c33e80e109ce17442e240e1a136014a062c0c50cfa02cc0628a2b012e014c31b80fd10e2287c468806b0a4a038207ec971018a28ac04b8a290e26014c7fd838b0c6e24240fb8fcd0226426c2ad806b1426022c5fa8a2481c34b2c51240c580a628a4103889e812f014c7fd838b1f6e0ca41038097144e25c48a68909072a15f42bc84990a8601ac00481d51f9a044a04bc0530002027404b80c5157603841d183a1157a044c07e89950e922ad42888fcb0d562aba07ecfb700a503867fd8052818b014c04e80011f6e3fec1ac83a301c1025e04b8113018a014c0008fb1013a0d6483480e18686193a062c053012e044c04e92e71329025e04b80e1018903be054806a81c3014c04e8c470932081c80191610af208e42ad806b0aca058c15b8254818b265404b893300a601b47f5893324e2014c00080c51f220acc80f8fb71ff61e742e68a9d019a0382062c053018a038653a816b1ff60e2c24c893303e601ac05480ef0e5a1d049729156812f061c029809d229a080c05989951f6e025c0828fc501ae234414a806b06b601cc120857f137a03f204bc0b3229a014c7fd89950146401c04b81b5025a08f204bc0531ff60e2c8a6899503e229d40b583b70406061c000810b21aa03142a181c7029605345348aaf0d361afc1d840538166096c1ae80530166025c1028c6a812f014c059825b15da025c3819224812f02cc12d8001099e014c059825b03922bb41bf80970c360c641a9409780a602cc8a68f5d0ec1014e02992551a1a0444000864f0c12182c07088a304761a5404b40e181c20d543da40e180a6495408880010095014e02982c124aa046c68681110002193c09c86911546185c198823b01be) (ReplayFast.packedGroup 6 0x28940798915015212a4849857712f6076c0ef84af00de416c52284391f360334501872b0f6642f48078a5881e707d45128723036e23cc4be84a90152424c2bb81db03be12bc82d897908723e6c06683ff08fa1eec39980f3201e0aea0dbc6731cb906d60da89630a2a274a0dac673145214644b141b193aa1c8c4eb41ab949a1c8c52541a9835606dc2bc41a580220d4a0d1c38b223229e20cdcffb0ef5029602880a483230e7c125409d88c20272086c0510219010e273804282fb127c0be402b857a00aa01ac0c3243d009e01a802680a301445ba418f81ae0f9206cd14d01b106260598cae830b084c16e4017802e0bf20bec54b0c6505ee19e858c82eb124438f41518be605420b5c2b110c104ee51687ea8263014c61e40e581ca044a087cea10e6e20ea072c08501c9042e1cc8112818b16f47c1800722e640440358b67108224ec20680c5115504162b2909b06b9040e03584c081bb42048c8861280cb120c03240c9803202fa062cacf05860caa023d0b9097500fe01f8053008a00e4023827f018a01442758b71097503160818039008a014c14280c50bfe32f2062c039007e04ec08180470ce6084201fc0c5007e040c0298045007203244088be081930324062803f0206014c022803910222ac2064c039008a031401f8105020617fc28b810c818b0214834803f0206031406480a501ba3102062c0010ef60314030403f80a6011401c803f24c2014404281fd20d22e6433c867c820b014c02280390509040e01c804500a60a1402983511ff6166484d40ef8c5618bc30b402b908e32a40158d3081d718a4312862711e23d8a072c2f50411038e0358c3081c30dbc03540cf819e15da06cc6290c4e038a02ac0dd0d9208e428c80d900aa3edc7fd8feb21360ca406b838b1f9a12642a1893502261cbc0354055957634f45438055253503760878075822604b41cf80530d9239041d982092422021406e80e1229a40bc326905700ea184c251844900d613bc44340e1873e249c19e8f350f361d1c12589310e46143c49740dda4221da436483b3022603940379087221603bc5f240d98d9219ec2e340c780a2014c00083570a4608bc0e6869b01ba0abc17e85fb01c10296943899480a3015402980010f3e08cc83584910032014413980d710221c0c341405180aa41a4933801900a600043cf8233046241ac052818f050a01444d08f87041e10d4205848300d6064407640518032014c02a80010f3e08cc118805103ce014a028c80300a1015608480c700a6000405283570032031c02a800100a602945b4879f046608c47ae91d911da083a02ac0c700021e7c02980a5031e4534248810501d606ec5e58495057201544d08f0b0d8e01aa02ac05300021e7c118906b01b20294248820302060154197853681d703ac084c0d71f6d03ae0638bbf014603ac4cb8687000241ac14380530f3e08c411280d9014a12444d081090bd64a92084c9891332044c46383b91e6a1e5c3cd87930f0e1d1c3c5868906220dac4c881d1130e066c2a9854d131e110c4c94105818e265c4cc80eb000241ac14688d8818f014c89f80c70ee23f3432680750226231c08440c7818e014c000879f046641ac24886c10032014c0828c1d16760a12082c01903fa0774029913f01b20a143ef86fd230e042c0f641038616164424a8104818f0a6c28a80c681d7000402980a502d629ac89f8a6301d60cf44c240eb8032000402980a502d629ac835879f0466036424880eb020641a452e804a8207000402980a514da12443cf80d920d608cc0b58a6b01d644fc531898503f20e6c8af87970f02040c2e483008207000402980a5130a04b409881131f9a299a075c053227e298c8a68a69130a000413986c10d4a133c08180eb0d3a0144354824914da18e40bd416b8002014c05285191309058e1d784370309035e07f8b3b01fe4ac47c381630976080c07f92b11ff6041406b810709621b6c2c2416381fe4ac47c38ea100a600041a8866882bf01ac41d40ff81fe0d34008913f09ee25c402980b3190e044c096893b137503fe8a6801901fe091c468805304c60d6418984f7136103fe07f8fc524c23fec101909b02be0d2c13f83910dce050a0afd14d00a623444b884f7195503fe7fd914d1fd603fc0da815f00a62344655897082bf4afc0adc27f22aa019c25d414b85e62fda08fcf9b0bfa1c2a08ecffb1509046e10489af05f20bb46ed411580ba0622060c0c12402225a07dc035237103067588437187502861168773054502060e28bed022501e604289ab010d01de782842508623bca025cdfd010a021a00cc20500324ac403b8079010a012c04086b9205e03ec2bc866b0db2047437384cf0002073a040c0790471012e03c807701660454025407980ee05340598079010239047fd838b02962974050855b00ea40bc07f80c1022604247058f71088e04b41ee40c181660064040834b018240bc07d820500ea085408e80a100f201dc0a58ffb1c824ac403589b11c160cd2060c081016639042e240a1a1360206102904100ee081481780fb07c603fc00c8bcb029a02cc03c86fd0766020405084c118420304035408180ee40bc1d98113040a03ec1f186fd041212c42ad811a80ef056c834801901660bdc03b80eb02f2047c040834f0cf902067fb801906ae2e6435292630102)) (q (ReplayFast.packedGroup 6 0x594002812b1012189c0ab808d0d3622a40a94157a0ee055a095d14d002a055c2e9907700ce2ee431385f30a4204aa0abc00502fd054e1e0812a81bb126406e414d984604fe00281568237046c0f0808705f60bc46ec4095812a0562093c3df1b3d0086010902e82130c5445840f9835221aa062ca89067a2662032c065097502d6002825a8127141444340639c3632cc2398e008043006425880b501f20084062815b0212054c0a68f8704b6024c13d91051cd6018c12285890b260fcc202872309ca46240934063800e018c53b83f482130534010815b16ce031405a81090962006412d84bb00ce2024140821902c6268409f41539f0e0084258806703ad031601084b1003228c4062815282c3176c2ef8a2882a72d9c0c184ba827728a428c88228043006405a82050962008482b9245027612ea093c12708be11d46528c80824f12dc0938461086e31f207bc01302a6165a010c0f7003204242588357115a0084392809a81ef006407c80b5040a12c48a686a50af2058417e80f709ce230c92340f78c6a17e414f80f705b105868a682050af21a9436c818109ce14a46d682d882b708142bc924502b6006425d415b816a081425880190277498420440f9816a081400c8c1c816b056c0298019016a20ea05bc603027502d62588067052a0584002815b01f20814084914d034a41a405b80b51426191c0d7911b124a3a4a0d2c4b10032447c2058589094d060e80883bc82c3056c00c825a82b712c400c8b3b02b505660d4908682a30eb45ff4147803a2a32081c123020504560a38114827f04fc32b85f11b8e365c0a3d0570cae119c09f877d090628ba08ac13f08ce0ce485c820e820b163c6f640ff85f20bac6b240fd800a0a12040c1c51316020408981610ba900960128d30809f06ac7f2804e81ef424c5ed400980122a32078c08510f6021a05ecf550791001600282011f9a11042bc400581ee453400a80050c16182407f80f12102130c32580bc800b03fc00280f7020a192c1a886bc800b03dc08a80fd01ee03fc7c3883718463e542f7827f000e2c740028356822b03fc08a8f87106e308c1e0831b04fd045607b80fd974e347437e83b301f9041607b84c30b7203dc30a86230ca503f6425926318b903de2db861320aa18442f8861320d236848f380f7017e3fec07e84b502a229bc0b3877b096a0cec0a381152216130207ec0fd0c2503fe0ac80ff0e9603fc082818281ff060c33980ff00a6020c8408ea08307184c0acc0cf01fe16dc0d280bf030605620d2cfcd20d21b4a0acc0530c3a056466a4183852a060c0d0c1a506b1060e18d83c1068906067b5876c820f29bc35d86fc81ff0604059914d020e060c83d80ff0bee1264194860124a60a54025805312e2286c5658a14830702cc93089bd177e081438e4181a42602cc0bdc0531d41056621b842b17be45cc665415598c610dc7934147986610dc748403380662872099cb63037e3a6a08ec11d16da312208ec417085e3b5a07bc6e50c2a17b437286df0cf5039e07380f6820324f428788f681cf12cc0d040c78096426c7db834d1f9a07fc82483a12516031c8a68083072a03660298bf7185e0bcc86f8c0c818f031c1e140d7807e438a063c2df01b21cd2048cbf1221606b43b140518c72014203ac1011a4d012e4ca8cdb132a012c7e681548097044c0f8804b157a01d454284c702aa0244028820d0f361e441c7854d214e41d42308a9280eb012c55e81131f6e01d41a68abb0e922ad4965867c80eb3edc06380751575031e0258abd0226145c3a48aa701231c8c55a407586a20044513404b822607c4028804b0eea2974542919112660cf408583c9093201bc3cd817b0e6243ea025c113025a07c40288aa7010a01d4534832d0096031c0a38091150a0d5c1d483c902661a3c35d879b156a060417e87b90aba060c4098499090a186482b8439153a4194499409181ae0242063c38b0216047203ac1130d3601d41c5839314ea1aec17e82890aba010c7d14075810a044c0968075021202460288933017e06d46474075828e056434d8085154e044c0968051150a0ea419e86bb02660bf455a855d0306204c8a4807512662a4c05f81b518de327203ac20506c2112a028c00100a601d404880510696265454280e7155e1a6c0db810b03760bf406386bb0ef60ea452e814681cf26540488511157501467db80e70ef6014404882d481cf024455d807500a6303c6de409180a601d44ca834f0d22390400090ed0ef6024466d4075837641a40738ffb150a01d44ca810b0ce6051a03ac0e71ff60d5c03a40e7837641a4089807514d2014c0de8a851c820e8c4ca8abb14ea039c06b8932837b06ec83483c507521aec1e2807506ae000426741bb957a01544ca4075932a06dc7db8a8514d20ccc0258519157619cc03a8abc836f26548348055157906d60458a9283632a9c55586031519058e25d806502c506ae4758aad1e4a114478c40f387d606d407981ab13ba15240d889d6835706d407985550a9606ac52641b581e627444e98555149106ae0d581b192c6146c28781b0835703cc2aa89810a36143c0d540f3a0b2150c84d8543036a15442a580f3036e245405484a9146e291c4bd806f067a0cfa0dbc1b50a9628940db872312fa19cc2868a2881e728940798a370e4625d42878a3881e7) (ReplayFast.packedGroup 6 0x4ec571413f801a1c14373866b20d23d4c09f8ade829f002409a83990ce219ac00681b70e0a1b9c0be806115d604fe021813b8a06069c5f941299352025c4c5817d13590496834811281971b9c7fd400d8dce1b6426783d7001902863398c44801b41a4085800c80c30e4c56c817d15ad003633886d905fa072434791e10dc61b9c004866b0ce641a45378129050e17f4147922d00c2044c52983b5027a02245318a811506032c0a7816d001a02843e284b88237103442540098ce6002200ac0b5002903f605a85c6819f02d489440b9838a09d2040c805095a076a003c125000a02e48c392052316001c06886e5019e1b8c83485b7016a14e48f38509010215e47cc81df14de07c45c240b981a241a405c8769035204fa05cc007000a0344372811a800f034432f80050172481407e85bb04b6436c3718007001615e417281dd0cb600141e08c13030a0c9207ec0b90b76210c05c85bb016a166c30840b9817231ec00287b503ce03f2092c0051f6d02e6092831d016a02e2092c005011a2104145828104ae04ea031c56b04f9013605a904c805322fc0148063009a11cc17981248053337464e82f31965009e03581331519009601480270049025696a80be802b0054303402180420252105c02117f90246010809080c300840304205804232f2101c021188107f60108488806300840184139804204e2090c021024107c6010866683db008430e40898042022205dc021017503a601080e88233005408c4189804206220f5c0211895079e0108bf083cb008452f41e380420e720f0c0212591076e01087a883af00843bd41d3802a185a0e8c0210729073600a85b4839700848d841c9802a169a0e3c0150b49070e0108d3c837f00848a741bd802a168a0ddc0151df506de00a85a0836b00847d340bf804202fa0cdc02112110656010891682eb008448041598042243a0abc021125905460108936828f008447a413d8042249a08fc021126904760108940822b00844904107804224e2082c0211285040e01088fe8203008448a40ff80422562077c0211295032601089308157008448f409f8042258204bc02111f1024e0108946811f008425a40838042246203ec0211291016634c82f302390056010801480af1bf408386ea8073212417e402f843e03fc0824019803200e4900802e8073408c06440198032481402c80392136005c04180570032056c47e4059a40a006404b828b00b6442c099909b007200dc00b8083002a01644d08765066e08dc7d690b480b3006490280970e2a1d9202bccc1134100e600c8083048e481490080391d0a39fc26e805707fa25da02bc115074d00e60ab80378032481424d402f802e00647d38015005e00e48bb8cbb104a1712017c017005e15e40028019010600dc32782772136077c10082b30766066c260402f800a00640418017006e193c84d8fa70af2076c0ee81df00ae42cc01740578032020c13b82b320d2030c1ab825d013e241a01bd09b0e0a023c2bc902303ba0d5c7f780c3076500be86687070205005e00b86750cda00bc12c8058805f00dc0d7802e806f005c7e6867300ae00f400c80831c821bf490e8168805f016400b8fcd0ce619d402b803d000e00640418e4117e20054017871910822d9c3539011020231ec83b85a702a20a3c688402f80b2005c7e6867300ae00f401b8019010639045f88fa7000a09dc267802f0dfa0b845be806b0156024a02cc0170032005407784b4802f015c01e80390032020c00b8bd7059e09dc02c90631c82050409e84b480b30b3c00287010e0a3904562806120c5005e0d78057007a00dc01c80070032020c7208bf11f4e481402c807d0af2005c08f806b028e09f487e80050ed60f720a3cbcb0c8a2d9c231413da1fa1daa08fd2050032020c7d38bf100ae001c02c807d0af2005c01e8037023e200c353800506060d0208fc057007a418a00bc4870a5a005c8f084cf023e3e4411a407d80b2015c01e80370072001c00c80830aea01f40998a8d216a142438a407d840215d4035807d0906200c09180050d4d01f672080310281016600c84b480af00647d3807d00ba015c02c8575064e04f400286a5028e133c32785310e0e241a0a3c01900fa480402e815882831d4c209842b1b2904f600c807d240a124a02cc01920463e9c0ca90232402006403e805900ba388c02d80831c822fc47d3920504fa0014352813d0282130438a8147243a469a0a0c57903b6408c00a874f0e0e050432e91a70cea181c0ba8100828305048a48150835f02d432741ada402212a0d5c01909f906a600c910a834b0bcc1044183816a453400a81810c9e18943118819047106068a68015016a237a0bfd0e7021d047608e8ed11d96108c6214177816a452a04fc09f0a8105c60028b5c82cb05dc1f340dd816a03720b1cdd1083e375a0a3c4f5028d056e0a6815b1f0e453404b415b816a193c5eb81598002418a0a9c5bd0069053605a8654825709cc20040d1816a184a050c3bb0141033e7c3814c816b033c25780b5025645340028c23145e03447db81710dba07ac095906300d60014517914d11760f1c374884a81a3308c095906300d645343be8c230256001451780151f6e05c481186dd01a2022c350893502a620a20abc11500d502d6095800503ce02d20a9c94d1546248a095d14d000a))) (q (q (ReplayFast.packedGroup 6 0x1bc0fb850f1e7e2c543958c0f011a3f740078acc8103146400b4067807a1c540028a32802f01848348045020612b4060804720d201fc4d98015015e01848348045020612b44c5803d00fe26cc0fd80151396176c15286430c3e144c2868601133e26fc4e081670ace1c8c2bd80e6802b3f348348015002e26fc03780fe802f41a40404015811e005c03380150a2a3f3403f9069067a2ba2033c061002e019c1238fcd000a00847508061030e00f42e0909f181a2f7c2d98271013a093461c8c270af644bc0bc40178402005c2be408f80c241a40228103095a030400b90691f9a26fc030898b007a0fbc61a40678f6a3f340309069000a008403380818a2a266203fc06120d23edc002802100223f34834867c80fb00f438a4061a0d201847db899900a60d4455f8fcd0a2e2aaa030d06900c101de0b0804a80e715ec0c9400b801603c2033c00b0361014600580508097002c025406580160292030c00b040500c6005803080bf002c09c404f80160622026c00b03ad012600581c2808f002c047404580162722021c00b162d01060048c9a807f001418188fb0e2a1de4831400181f2461c00080850002001427984f1007e082c75084330e9e42e413f8052807f000410584f3097500067e68041255600fc83480011586094a01fc00b007e45d4834867d0d4a1e848c781cd00a614fc06b83850d52029410181bf2046150c895850b150101067c2918f03523a8201ec03b0b7a183c8aa803d19a611a4060845d199e3b740c5403d8c02008423a846d0cca3ad40608edd11250046005834d06a20044509403b800e0082019c00b23a500b6005820300aa0292010c021187e10dc75c40219d7200840d584c480433a7c2158eb8803b050443082f321de3b42005c02102ee033c17e86270c4618940058053005a007405a81d1187e30e45ef8c3d08c200cc0e9810e805b3474016403982b201cc04b402d80160764005863700723f8c01681ff035e03ac7b18295013225c40638a2903de0d6428892da805b053424c80cf007241a400580b51f36014c19484390c6e00b430c862901d60a540d180e9142a287c50d821703d602f423f4039801606bc0758f6324220a54089800b00a600740f6807f12e100b60058110803b0074010c00b016500760a6801d012a017c7fd800b06b9007612d800b809a06bc3128d1d01fa051407e8d1d001600740a88aa1007a266200ecd1d035e06f40bf400b9f0e00740108147001604f41a8802c8017002c016c519023d00863648d1d007605347c381eb003a0ca407e81af0c321264010893b042e00e40208989005a05cc1e884230c75010619481eb0072085c037850f016205cc5408da514f61c8c3778a7e807329f44c6806f007100f60a68d1d007607ac07e8499004204bc39587b3083e188201dc0fd029a347424c803b007a3e1c00e832914ae04544c180cd00de05cc7098a52807b03f40d786251a3a051201dc18314c1002e00581131f9a14540ab403982e60fa45508009153d00b63888998804300847c3802d007209fc0a6815f1e0206ba016c0390042053401680231dba03f441d402180721d0c0a68039005a02d4011803b004201946414021829a02540108041017612ea01dc02d0046053401c804704fd00e60bb802d035e34743128def01fa051401e90e722e619d40da8f630376008c1c1402d816a03f475c401d82b60a12001c01d002a00b473f80771bd23bcc0038ef5145e00ec13e90b900ce3bac23d800307fa03b2001c5e704c2000c591402da40a005200ed201002b00740168c11002a3e1c627402d84320fc400a8c4f005a45545f1402d98b216cc01c8c55005a449c3ab875d0eb63e3439387e3008a0054627803900863152022c60518a5010e76e85348073038c00a8c4f01ba316c24c84530eaa07f46294015802a00760038c5a802b005407c801c802b0fb400a401d87da00541f6801d0082038c22c81e118a500766088c4f010e007462b84e307e225fa00ecc4f01c611642328c5300ca315200ac60111d2038a006c3b302ca0eaa005c3c500160cf40c3810b03ea0f1400483b3001a03542bb84f3002e3172006c12d030e042c2a1855b001a05b405681990e8205443ca8365079203f4025400d957203240cf8a908017061c04280d507660026004800d21350026050800b0302010c00680090cd619c433983f30266014c02784bb050a09fc12786a50071002e3388f7f001a0024339800b0092011400e868f0029007600e8045009200340048227000204ca00ec0450092002c0068009000e0074375404380860b3c00680430cd619c412c824f001219cc8348085031e0184027813280c319cc873404f8a2a1d62021c67321ce010c26790690ce60214006800903ce00762c3801c808719c433983f90ce62d9c006800920d202140f38015a34e0072006c66b0ce20054021800d0db21b9c922808f038e0bf4347811b1096017462e4043801a1b6437380090ce641a402182fd010a0824040815502de06b2021c00d0dc61b9c33586710ce641a40db855d01ca0fcc027400d8cd619c40068259049e06dc30c8705001241a40658089024a0e6409a83930aba04a4285813f00c2041c03e8105012604741dd816d0876034c0218503029203bc24e90f480c3002409a83990ce219ac00681b70e0a1b9c030814f0086) (ReplayFast.packedGroup 6 0x240018219004a32e4133814a800b000c10c8285001a0014004821900020922002c001003e02540068025000a0024001821904fe004c5e6801b002e10a431f8127003242e44b64025801208644d8401f80020254002800d0036086400480131362108408b806a80370024600401780120e32006c00d1ff6000412382190006006c012800d078a16bc0028009003e12ec331829b059618e4432842d002d007e001841a8037003410c8003014e382c84d800d801a001400080090432073c00f80510035007e17781a48037002476482fb1ac90036006801b0006003400280510319006e0018ea0801b025400640198012000c02c40178012000c60340138012000c3b3400d9f0a002c00691ea8013002400182190056004c004c009002e000c10c801b05090026004802f00620d4a009c0310065002610c8003050a09fc00481cb2441002600980170432000c14280050b7a3e1400484ed098200640e2801f00c9004e00b821900060a1413f85270626197c2de80c302a6488434084cf002618b458e401b800e16f41a8834b0012487c8b384ed0d6d005e0148001002e006c00188a505f626ea004d0b100122d32019c1a10071005e00b800302f500c61898040802f0864014865f000609fc29387a524420c4c90a836d006200d42e58167013603dc00b40318432000c13f922100260c4c3d2865f099e069c58e81b3097500be001821900570fc401c40298006096c10c80030509005e1e980170186050c32f8e090006086413f834b0a4e0aac39e400380060864000828b00b606a2001d20100050066260815d00a202e2001c0030032006e0058ffb00590066001816900320bec6ab4019800605a417d8250800748040018019031e00dc04880330016006c00ec055004d006600180370122048400c8009005e00b401f401980062f2c01b8357059a001c10c85b10122132c01c802b04361d743d18033003a00c400c84d30ffa03ec06d80290dba1b9c0a18b7a8033001c69d801901c1007600e80df040900ce10c8348806310ac600402f8432001c2d884cb0056086c1a480090d721a7c5e581e7005e1ff42698b99006245e4021851500ba102c87e810c806310ac6d5402f90ca45e45e640039f6e024401b803b0432001c01780690062011431c80330856000a01dc21916660bac17c8d46806f02440f384cb0072030c63d803706960d3c33e80950186003201bc03703ce31ec8ef91fd06be030c0488007043200ac7db84cb007243ac1d9804d007a061c0238e53198e00ec115404780960be40628d3f191e180c115403183ce086442086a718f600c2022c219038214da020c2950073014c0cd8039002202cc4b8806f008100e64b8803903f2014c02280471f9a013c02b80490589015e01c839b009f003c023c04500a625c401c81f90016012c60f906f0f36013c4ee80471485013e01c897103f2014c0228c1f143a012602580f3095602da023c04b01e612ac359404592e201147e68515020101164b88039001602ac0f18175009607e4029906f0f361d1c0c8851501060404391850f0329010603b8c3c807b0134010403b807a346a01cc041007601c401c404387da0504902886118f60bcc2098ed68083012c01d85df016604c201dc03b12ea143c28a8a390e4628da01dca3b007628dc28a8974807705640258a3512ea07dc0058fcd147a273c0f2870f0c06495c5fa403182de05ac51740279316012c0138031131200444cb40318082051c163803a804f002c0208031004e051c089909913310106301800b133100c64c4909b0062002c3898147004e022c2ad8ffb022626644c9838b03e62fd2018c00b1332263c00580d10d3e051c013808b017e153c6928d3b1ff5009e00580d11332180c010800b1332051c15f806500a63fec29f89830faa0e844cb88d91309008e00580110cfa426c011855b0a86009c24c83290082012c38680a9073e0ab401892a9033a04b44c940278046156c2a18041073e126400880690152010c3a287b100be180c23c842f004d010e0549157033a05b409689c280470044005802300de272a011c55b0016008c03789c48047008c020c06f1315008e03480a9004604b400580450bb6009e0028ffb012a009a011c0a902da156c2a184990016065c3a287b10fde01bc02285db0fda267c216847900e6008a018c39f0d66180c40686d4804f01d451f4011840e3f6c1a8800500a6002c008802080170104003800b0012012483490b30dd6433486487770d6a04642de8ffb00ae009c2a380f4804f02fc429400b800e002c0188bcb20d201240428047012a47ac0218049009e009a018c0090016426c1ab80490186300a005c00900c2018c043838b0092010c24c90691f6e022403c803100160f2438b87970f321fec3f789ff1a2e176c37c86a280c7018c7db80091341018e560806301860c8a031c6910d3601241b9406180923112027c123090612ea00cc01904fd012602780090eea012428c8064809f00242b29069009e02fc0308fb702e201f403d4061817e1ab40338a30808f011c021c0410aed005e0f48108802b481444a400fa0d2018403f8015002e020404f804315e201bc256800f067e14540518b131616159c033400f8086027c256806f06520d1c1998a2915aa003c5888c5f159a187c0dc822500c5003e021809f095a)) (q (ReplayFast.packedGroup 3 0x5440a380550001000e0258011002a001402980b30072000c03689970bba0022002c005003a001a002c015000a002c00c8017001e2664089909b1fd6003454b854309320752003c015000e012c0088013000a00841a5860321362a545328027026e145c5388a8d0742156c0898749152100661948014802f0e2c00940159f6e0012009cffb0009004600880048013437c004400380a6000c110805301b2000c0958294800b0004005802c80030054004842b086e000400281ab000500360118fea800300040b140098002375a002c0011b9d000e6068001805200140008002800b001401c40038006097c13080128007) (ReplayFast.packedGroup 0 0xb0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26346 : (runProg 6 (evenMask 217) (s26346,get4 s26346 0) p26346).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h26 h36 h44 h76 h86 h88 h90 h100 h102 h108 h112 h116 h122 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s26346 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u112 (R u79 Z788 79) 112),Z5146,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u36 Z1771 36),Z6740,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2753,Z7253,Z2753,Z2753⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4266 u22 22) u86 86),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1020 u116 116),(R (R Z5367 u22 22) u86 86),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2002,Z6861,Z2002,Z2002⟩,⟨(R u122 (R Z3016 u90 90) 122),(R Z7503 u88 88),(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩⟩,⟨⟨Z394,Z4751,Z394,Z394⟩,⟨(R (R u26 Z1314 26) u58 58),(R Z5801 u102 102),(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨(R (R Z2237 u108 108) u111 111),Z6993,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u127 Z3254 127),Z7665,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4936 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1494,(R Z6354 u88 88),Z1494,Z1494⟩,⟨(R u49 Z2510 49),Z7124,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3992,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z914 u90 90),(R (R Z5201 u22 22) u86 86),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6767,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u63 Z2826 63),(R Z7304 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z244,(R (R Z4304 u22 22) u86 86),Z244,Z244⟩,⟨Z1142,(R (R Z5396 u22 22) u86 86),Z1142,Z1142⟩,⟨(R u36 Z2036 36),Z6899,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u44 Z3091 44),(R Z7532 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4784 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1389,Z5962,Z1389,Z1389⟩,⟨Z2317,Z7020,Z2317,Z2317⟩,⟨Z3352,Z7706,Z3352,Z3352⟩⟩,⟨⟨Z702,(R Z4980 u76 76),Z702,Z702⟩,⟨Z1529,Z6494,Z1529,Z1529⟩,⟨(R u113 Z2537 113),Z7156,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4088 u76 76) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z966,(R Z5283 u102 102),Z966,Z966⟩,⟨Z1894,Z6806,Z1894,Z1894⟩,⟨Z2881,Z7368,Z2881,Z2881⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4470,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1199,Z5457,Z1199,Z1199⟩,⟨Z2107,Z6930,Z2107,Z2107⟩,⟨(R u127 Z3164 127),Z7572,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4838,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1408 26),Z6062,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R Z2347 u111 111),Z7073,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3452,(R Z7751 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z720,(R Z5046 u76 76),Z720,Z720⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6591 u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2577 113),Z7193,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4164,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z983,(R (R Z5326 u22 22) u86 86),Z983,Z983⟩,⟨Z1934,Z6831,Z1934,Z1934⟩,⟨(R u113 Z2952 113),Z7436,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4676,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1283 u90 90),(R Z5720 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2151 44),Z6971,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3213,Z7628,Z3213,Z3213⟩⟩,⟨⟨(R u44 Z585 44),Z4903,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1452,Z6195,Z1452,Z1452⟩,⟨Z2381,Z7103,Z2381,Z2381⟩,⟨Z3498,(R Z7812 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5075 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6718,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u36 Z2667 36),Z7221,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5160 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1813 u100 100),Z6748,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2781,(R Z7262 u116 116),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4278 u22 22) u86 86) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1046 u22 22),(R (R Z5372 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2009,Z6879,Z2009,Z2009⟩,⟨(R u63 Z3037 63),(R Z7510 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4768 u22 22) u86 86),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1356,(R Z5814 u102 102),Z1356,Z1356⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6999,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 Z3261 127),Z7683,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z676,(R (R (R Z4941 u22 22) u76 76) u86 86),Z676,Z676⟩,⟨Z1499,(R Z6363 u88 88),Z1499,Z1499⟩,⟨(R u113 Z2525 113),Z7129,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4044,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z938,(R (R Z5206 u22 22) u86 86),Z938,Z938⟩,⟨(R u36 Z1831 36),Z6784,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u127 Z2841 127),(R (R Z7317 u88 88) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z262,(R (R Z4312 u22 22) u86 86),Z262,Z262⟩,⟨Z1171,(R (R Z5401 u22 22) u86 86),Z1171,Z1171⟩,⟨(R u36 Z2043 36),Z6907,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z3124,(R Z7539 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z459,(R (R (R Z4790 u22 22) u86 86) u102 102),Z459,Z459⟩,⟨Z1394,Z5983,Z1394,Z1394⟩,⟨Z2327,Z7037,Z2327,Z2327⟩,⟨Z3380,Z7716,Z3380,Z3380⟩⟩,⟨⟨Z707,(R Z5004 u76 76),Z707,Z707⟩,⟨(R (R Z1547 u86 86) u90 90),Z6535,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2541,Z7168,Z2541,Z2541⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4100 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z971,Z5297,Z971,Z971⟩,⟨(R Z1919 u102 102),(R Z6815 u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2885,(R Z7380 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u15 Z305 15),(R Z4596 u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1203 u22 22),Z5496,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2121,(R Z6948 u88 88),Z2121,Z2121⟩,⟨Z3177,Z7586,Z3177,Z3177⟩⟩,⟨⟨Z512,Z4854,Z512,Z512⟩,⟨Z1413,(R Z6091 u116 116),Z1413,Z1413⟩,⟨Z2356,(R Z7083 u88 88),Z2356,Z2356⟩,⟨Z3458,(R Z7763 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z726 15),(R Z5055 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1627,(R Z6619 u116 116),Z1627,Z1627⟩,⟨(R u49 Z2610 49),(R Z7202 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3739⟩⟩,⟨⟨⟨Z141,Z4186,Z141,Z141⟩,⟨Z987,(R (R Z5349 u22 22) u86 86),Z987,Z987⟩,⟨Z1938,Z6837,Z1938,Z1938⟩,⟨(R u113 Z2958 113),Z7454,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z359,Z4704,Z359,Z359⟩,⟨(R u26 Z1289 26),Z5737,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u122 Z2170 122),Z6975,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3223,Z7643,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z620 15),(R Z4910 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1470,(R Z6238 u88 88),Z1470,Z1470⟩,⟨(R u112 Z2390 112),Z7108,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3508,Z7828,Z3508,Z3508⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5080 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6722,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),Z7228,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5178,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1819 36),Z6752,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7275 u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4286 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z5385 u22 22) u86 86) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2024 u111 111),Z6889,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u127 Z3051 127),(R (R Z7519 u88 88) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4775 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1366,Z5837,Z1366,Z1366⟩,⟨(R u44 Z2252 44),Z7007,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3268 63),Z7690,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z690,(R (R (R Z4946 u22 22) u76 76) u86 86),Z690,Z690⟩,⟨Z1504,(R Z6386 u88 88),Z1504,Z1504⟩,⟨(R u113 Z2529 113),Z7135,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z949,Z5236,Z949,Z949⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z6794 u88 88),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u127 Z2850 127),(R Z7340 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z272 u22 22),Z4352,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1179 u88 88),(R (R Z5406 u22 22) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u112 Z2065 112),Z6911,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u63 Z3128 63),(R (R Z7549 u88 88) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4794 u22 22) u86 86),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1399,Z5999,Z1399,Z1399⟩,⟨Z2331,Z7043,Z2331,Z2331⟩,⟨Z3397,(R Z7738 u116 116),Z3397,Z3397⟩⟩,⟨⟨Z712,(R Z5010 u76 76),Z712,Z712⟩,⟨(R (R Z1551 u86 86) u90 90),Z6547,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2547 49),Z7176,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4120 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z975,(R (R Z5315 u22 22) u86 86),Z975,Z975⟩,⟨Z1925,Z6820,Z1925,Z1925⟩,⟨(R (R Z2909 u88 88) u128 128),(R Z7395 u116 116),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4616 u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1235,Z5606,Z1235,Z1235⟩,⟨Z2134,(R Z6952 u88 88),Z2134,Z2134⟩,⟨(R Z3200 u58 58),(R Z7594 u116 116),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z550 79),Z4876,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1438,(R Z6115 u88 88),Z1438,Z1438⟩,⟨Z2366,(R Z7088 u88 88),Z2366,Z2366⟩,⟨Z3464,Z7774,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z731 15),(R Z5064 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1631,(R Z6690 u116 116),Z1631,Z1631⟩,⟨(R u113 Z2635 113),(R Z7206 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3746⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4204,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z995,(R (R (R Z5354 u22 22) u86 86) u102 102),Z995,Z995⟩,⟨Z1942,(R Z6845 u116 116),Z1942,Z1942⟩,⟨(R u122 Z3002 122),(R Z7471 u116 116),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨Z376,(R Z4733 u76 76),Z376,Z376⟩,⟨(R u26 Z1294 26),Z5752,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u122 Z2181 122),Z6982,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u63 Z3235 63),Z7648,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4921 u22 22) u76 76) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1480,Z6254,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7114,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3536⟩,⟨⟨(R u15 Z759 15),(R (R Z5085 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1737,Z6729,Z1737,Z1737⟩,⟨(R u113 Z2732 113),Z7240,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,(R (R Z5196 u22 22) u86 86),Z864,Z864⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z6761 u116 116),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2806,(R Z7287 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4294 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1075,(R (R Z5390 u22 22) u86 86),Z1075,Z1075⟩,⟨Z2030,Z6893,Z2030,Z2030⟩,⟨(R u127 Z3062 127),(R Z7524 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4779,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1375,Z5954,Z1375,Z1375⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z7013 u116 116),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3319,Z7695,Z3319,Z3319⟩⟩,⟨⟨Z694,(R (R (R Z4951 u22 22) u76 76) u86 86),Z694,Z694⟩,⟨(R u26 Z1512 26),Z6414,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2533 113),Z7146,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4072 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z960,Z5262,Z960,Z960⟩,⟨Z1871,(R Z6798 u88 88),Z1871,Z1871⟩,⟨Z2872,(R Z7359 u116 116),Z2872,Z2872⟩⟩,⟨⟨(R Z294 u86 86),Z4448,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1189,(R (R Z5411 u22 22) u86 86),Z1189,Z1189⟩,⟨Z2084,Z6919,Z2084,Z2084⟩,⟨(R u127 Z3153 127),(R (R Z7564 u88 88) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z492,Z4802,Z492,Z492⟩,⟨Z1404,(R Z6019 u116 116),Z1404,Z1404⟩,⟨Z2341,(R Z7054 u88 88),Z2341,Z2341⟩,⟨Z3434,Z7744,Z3434,Z3434⟩⟩,⟨⟨Z716,(R Z5030 u76 76),Z716,Z716⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6562,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),Z7181,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4128 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z979,(R (R Z5320 u22 22) u86 86),Z979,Z979⟩,⟨Z1930,(R Z6826 u116 116),Z1930,Z1930⟩,⟨(R u122 (R u113 Z2940 113) 122),Z7413,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u79 Z334 79),Z4648,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1248,Z5658,Z1248,Z1248⟩,⟨(R u44 Z2140 44),Z6960,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u122 Z3209 122),Z7608,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u79 Z557 79),Z4888,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6158 u116 116),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2372 u48 48),(R Z7093 u88 88),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3489,(R Z7794 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z741 15),Z5070,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z6703 u116 116),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u36 Z2663 36),Z7215,(R u36 Z2663 36),(R u36 Z2663 36)⟩,Z3765⟩⟩,⟨⟨⟨Z179,(R (R Z4254 u22 22) u86 86),Z179,Z179⟩,⟨Z1010,(R (R Z5362 u22 22) u86 86),Z1010,Z1010⟩,⟨Z1950,(R Z6853 u116 116),Z1950,Z1950⟩,⟨(R u122 Z3012 122),(R Z7490 u88 88),(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨Z383,(R Z4740 u76 76),Z383,Z383⟩,⟨(R u26 Z1302 26),(R Z5796 u102 102),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u44 Z2191 44),Z6986,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3241 63),(R Z7657 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4929 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1490,(R Z6282 u116 116),Z1490,Z1490⟩,⟨(R (R u112 (R (R Z2503 u108 108) u111 111) 112) u128 128),Z7119,(R (R u112 (R (R Z2503 u108 108) u111 111) 112) u128 128),(R (R u112 (R (R Z2503 u108 108) u111 111) 112) u128 128)⟩,Z3547⟩,⟨⟨(R u15 Z764 15),Z5125,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1762 u100 100),Z6736,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2743 113),Z7248,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z792 79),Z5147,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1772 36),Z6744,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2767,(R Z7254 u116 116),Z2767,Z2767⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4268 u22 22) u86 86),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5368 u22 22) u86 86),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2004,(R Z6866 u116 116),Z2004,Z2004⟩,⟨(R u122 (R Z3017 u90 90) 122),(R Z7504 u88 88),(R u122 (R Z3017 u90 90) 122),(R u122 (R Z3017 u90 90) 122)⟩⟩,⟨⟨Z397,(R (R Z4752 u22 22) u86 86),Z397,Z397⟩,⟨Z1341,(R Z5802 u102 102),Z1341,Z1341⟩,⟨(R (R Z2238 u108 108) u111 111),Z6994,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u127 Z3256 127),Z7669,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1495,(R Z6358 u88 88),Z1495,Z1495⟩,⟨(R u49 Z2511 49),(R Z7125 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3572⟩⟩,⟨⟨⟨Z35,Z4000,Z35,Z35⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5202 u22 22) u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u36 Z1828 36),(R Z6776 u116 116),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2834 127),(R Z7308 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z247,(R (R Z4306 u22 22) u86 86),Z247,Z247⟩,⟨Z1153,(R (R Z5397 u22 22) u86 86),Z1153,Z1153⟩,⟨(R u36 Z2037 36),Z6901,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z3093 u58 58),(R Z7535 u88 88),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4786 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1390,Z5966,Z1390,Z1390⟩,⟨Z2318,(R Z7031 u116 116),Z2318,Z2318⟩,⟨Z3372,Z7708,Z3372,Z3372⟩⟩,⟨⟨Z703,(R (R Z4982 u76 76) u102 102),Z703,Z703⟩,⟨Z1530,Z6495,Z1530,Z1530⟩,⟨(R u113 Z2538 113),Z7159,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4092 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z967,(R Z5284 u102 102),Z967,Z967⟩,⟨Z1896,Z6808,Z1896,Z1896⟩,⟨Z2882,Z7373,Z2882,Z2882⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4548,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1200,Z5458,Z1200,Z1200⟩,⟨Z2110,Z6933,Z2110,Z2110⟩,⟨(R u127 Z3165 127),(R Z7575 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4851,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1409 26),Z6063,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2348,Z7076,Z2348,Z2348⟩,⟨Z3454,Z7752,Z3454,Z3454⟩⟩,⟨⟨Z721,(R Z5049 u76 76),Z721,Z721⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6615,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,Z7196,Z2594,Z2594⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4168,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z984,(R (R Z5341 u22 22) u86 86),Z984,Z984⟩,⟨Z1935,Z6832,Z1935,Z1935⟩,⟨(R u113 Z2953 113),Z7445,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z349,Z4684,Z349,Z349⟩,⟨(R Z1285 u90 90),Z5726,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2154,Z6972,Z2154,Z2154⟩,⟨(R u122 Z3220 122),(R Z7630 u116 116),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z586,(R Z4904 u76 76),Z586,Z586⟩,⟨Z1464,Z6198,Z1464,Z1464⟩,⟨Z2384,(R Z7104 u116 116),Z2384,Z2384⟩,⟨Z3500,Z7813,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5076 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6719,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2669,(R Z7224 u116 116),Z2669,Z2669⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5166,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1814 u100 100),Z6749,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2790,Z7263,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4280 u22 22) u86 86) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1048 u22 22),(R (R (R Z5382 u22 22) u86 86) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2010,(R Z6881 u116 116),Z2010,Z2010⟩,⟨(R u127 Z3045 127),(R Z7512 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4769,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1362,(R Z5816 u102 102),Z1362,Z1362⟩,⟨(R u44 Z2246 44),Z7001,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),(R Z7685 u116 116),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨Z682,(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),Z682,Z682⟩,⟨Z1500,(R Z6366 u88 88),Z1500,Z1500⟩,⟨(R u113 Z2526 113),Z7131,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4052 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z939,(R (R Z5207 u22 22) u86 86),Z939,Z939⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6786,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u127 Z2846 127),Z7321,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4336 u102 102),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1174,(R (R Z5402 u22 22) u86 86),Z1174,Z1174⟩,⟨Z2046,Z6908,Z2046,Z2046⟩,⟨(R u63 Z3125 63),(R Z7542 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z4791 u22 22) u86 86),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u26 Z1395 26),Z5991,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2328,(R Z7039 u88 88),Z2328,Z2328⟩,⟨Z3392,Z7728,Z3392,Z3392⟩⟩,⟨⟨Z708,(R Z5005 u76 76),Z708,Z708⟩,⟨(R (R Z1548 u86 86) u90 90),Z6538,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2542 49),(R Z7170 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3666⟩⟩,⟨⟨⟨Z87,(R Z4104 u76 76),Z87,Z87⟩,⟨Z972,Z5302,Z972,Z972⟩,⟨(R Z1920 u102 102),Z6816,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2888,Z7381,Z2888,Z2888⟩⟩,⟨⟨(R u15 Z308 15),(R Z4600 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1204 u22 22),Z5506,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2122,(R Z6949 u88 88),Z2122,Z2122⟩,⟨Z3197,Z7588,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z518 15),Z4856,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1425,Z6094,Z1425,Z1425⟩,⟨Z2357,(R Z7084 u88 88),Z2357,Z2357⟩,⟨Z3460,Z7764,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z727 15),(R Z5056 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1628,Z6622,Z1628,Z1628⟩,⟨(R u113 Z2632 113),(R Z7203 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4188,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z988,(R (R Z5350 u22 22) u86 86),Z988,Z988⟩,⟨Z1939,Z6839,Z1939,Z1939⟩,⟨(R u122 Z2992 122),(R Z7458 u116 116),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z365,Z4708,Z365,Z365⟩,⟨(R u26 Z1290 26),Z5738,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u122 Z2172 122),Z6978,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R Z3227 u128 128),Z7644,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4912 u76 76) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1471,Z6242,Z1471,Z1471⟩,⟨Z2393,Z7109,Z2393,Z2393⟩,⟨Z3517,(R Z7830 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5081 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6723,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),(R Z7235 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5190,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6753,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7276,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4288 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z5387 u22 22) u86 86) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2027 u111 111),Z6890,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u127 Z3056 127),(R Z7520 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4776,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1369,Z5852,Z1369,Z1369⟩,⟨(R u44 (R u36 Z2256 36) 44),Z7009,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u63 Z3269 63),Z7691,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z691,(R (R (R Z4947 u22 22) u76 76) u86 86),Z691,Z691⟩,⟨(R u26 Z1506 26),(R (R Z6390 u88 88) u116 116),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2530 113),Z7137,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4059 u22 22) u76 76) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z950,(R Z5238 u102 102),Z950,Z950⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z6795 u88 88),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u127 Z2852 127),Z7345,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z273 u22 22),Z4364,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1180 u88 88),(R (R Z5407 u22 22) u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u112 Z2076 112),Z6913,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u63 Z3140 63),(R Z7550 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u26 Z476 26),(R (R Z4796 u22 22) u86 86),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1400,Z6003,Z1400,Z1400⟩,⟨Z2338,Z7044,Z2338,Z2338⟩,⟨Z3399,Z7739,Z3399,Z3399⟩⟩,⟨⟨Z713,(R Z5011 u76 76),Z713,Z713⟩,⟨(R (R Z1552 u86 86) u90 90),Z6555,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2548 49),Z7177,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4124,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z976,(R (R Z5316 u22 22) u86 86),Z976,Z976⟩,⟨Z1927,Z6821,Z1927,Z1927⟩,⟨(R (R (R Z2910 u88 88) u116 116) u128 128),(R Z7399 u88 88),(R (R (R Z2910 u88 88) u116 116) u128 128),(R (R (R Z2910 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z320 15),Z4624,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1236 26),(R Z5620 u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2136,(R Z6955 u88 88),Z2136,Z2136⟩,⟨Z3201,Z7595,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z551 79),Z4877,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6131,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2367,(R Z7089 u88 88),Z2367,Z2367⟩,⟨Z3465,(R Z7779 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z732 15),Z5066,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1644,(R Z6691 u116 116),Z1644,Z1644⟩,⟨(R u113 Z2636 113),(R Z7207 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3747⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4232,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z998,(R (R Z5356 u22 22) u86 86),Z998,Z998⟩,⟨Z1943,Z6846,Z1943,Z1943⟩,⟨(R u122 Z3003 122),Z7472,(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨Z377,(R Z4734 u76 76),Z377,Z377⟩,⟨(R u26 Z1296 26),(R Z5789 u102 102),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u122 Z2182 122),Z6983,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u63 Z3237 63),(R Z7649 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4922 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1481,Z6255,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7115 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3540⟩,⟨⟨(R u15 Z760 15),(R (R Z5086 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6731,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2733 113),Z7241,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3976 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z887 u22 22),(R (R Z5197 u22 22) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u36 Z1824 36),Z6762,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u63 Z2811 63),Z7288,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4296 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1129,(R (R Z5391 u22 22) u86 86),Z1129,Z1129⟩,⟨(R u36 Z2031 36),Z6895,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u127 Z3063 127),(R Z7527 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4781,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1376,Z5955,Z1376,Z1376⟩,⟨Z2295,Z7014,Z2295,Z2295⟩,⟨Z3320,Z7697,Z3320,Z3320⟩⟩,⟨⟨Z695,(R Z4955 u76 76),Z695,Z695⟩,⟨(R u26 Z1513 26),(R Z6438 u116 116),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2534 113),(R Z7149 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4076 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z961,Z5263,Z961,Z961⟩,⟨Z1873,(R Z6799 u88 88),Z1873,Z1873⟩,⟨Z2875,Z7360,Z2875,Z2875⟩⟩,⟨⟨(R Z295 u102 102),Z4452,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1190,(R (R Z5415 u22 22) u86 86),Z1190,Z1190⟩,⟨Z2089,Z6921,Z2089,Z2089⟩,⟨(R u127 Z3154 127),Z7567,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z503,Z4806,Z503,Z503⟩,⟨(R u26 Z1405 26),Z6038,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R Z2343 u111 111),Z7055,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3436,(R Z7745 u116 116),Z3436,Z3436⟩⟩,⟨⟨Z717,(R Z5039 u76 76),Z717,Z717⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6563,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2574 113),(R Z7185 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4140,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z980,(R (R Z5322 u22 22) u86 86),Z980,Z980⟩,⟨Z1931,Z6827,Z1931,Z1931⟩,⟨(R u122 (R u113 Z2943 113) 122),Z7425,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u79 Z335 79),Z4652,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1273,Z5662,Z1273,Z1273⟩,⟨Z2141,Z6962,Z2141,Z2141⟩,⟨(R u122 Z3210 122),(R Z7609 u116 116),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R Z562 u76 76),Z4889,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1445 u76 76),(R Z6159 u116 116),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u112 Z2375 112),Z7097,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3491,(R Z7800 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z742 79),Z5071,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1657 u88 88) u128 128),Z6713,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u36 Z2664 36),Z7216,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3773⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4256 u22 22) u86 86),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1017 u88 88),(R (R (R Z5364 u22 22) u86 86) u102 102),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1977,Z6854,Z1977,Z1977⟩,⟨(R u122 (R Z3013 u90 90) 122),(R Z7491 u88 88),(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨Z386,(R Z4744 u76 76),Z386,Z386⟩,⟨(R u26 Z1305 26),(R Z5797 u102 102),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2229,Z6988,Z2229,Z2229⟩,⟨(R u63 Z3244 63),Z7658,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4930 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1491,Z6286,Z1491,Z1491⟩,⟨(R (R u112 (R Z2504 u111 111) 112) u128 128),Z7120,(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128)⟩,Z3551⟩,⟨⟨(R u15 Z766 15),Z5127,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1763 u102 102),Z6737,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2744 113),Z7249,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u112 (R u79 Z793 79) 112),(R Z5158 u102 102),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1808,(R Z6745 u116 116),Z1808,Z1808⟩,⟨(R Z2776 u22 22),Z7255,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4270 u22 22) u86 86),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1022 u88 88) u116 116),(R (R Z5370 u22 22) u86 86),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2006,Z6867,Z2006,Z2006⟩,⟨Z3018,(R Z7508 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z400 u88 88),Z4757,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1343,(R Z5804 u102 102),Z1343,Z1343⟩,⟨(R (R Z2240 u108 108) u111 111),Z6997,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u127 Z3257 127),(R Z7670 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z669,(R (R (R Z4939 u22 22) u76 76) u86 86),Z669,Z669⟩,⟨Z1496,(R Z6359 u88 88),Z1496,Z1496⟩,⟨(R u49 Z2514 49),Z7126,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4024,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R (R Z5203 u22 22) u86 86),Z917,Z917⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6777,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u127 Z2837 127),(R Z7309 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z256,(R (R Z4308 u22 22) u86 86),Z256,Z256⟩,⟨Z1154,(R (R Z5398 u22 22) u86 86),Z1154,Z1154⟩,⟨Z2040,(R Z6903 u88 88),Z2040,Z2040⟩,⟨(R u122 Z3101 122),(R (R Z7536 u88 88) u116 116),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4787 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1392,(R Z5974 u88 88),Z1392,Z1392⟩,⟨Z2319,Z7032,Z2319,Z2319⟩,⟨Z3375,Z7710,Z3375,Z3375⟩⟩,⟨⟨Z705,(R Z4989 u76 76),Z705,Z705⟩,⟨Z1536,(R Z6522 u116 116),Z1536,Z1536⟩,⟨(R u113 Z2539 113),Z7161,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4096 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z969,Z5285,Z969,Z969⟩,⟨Z1911,Z6809,Z1911,Z1911⟩,⟨Z2883,(R Z7374 u116 116),Z2883,Z2883⟩⟩,⟨⟨Z300,Z4550,Z300,Z300⟩,⟨Z1201,Z5462,Z1201,Z1201⟩,⟨Z2112,(R Z6943 u116 116),Z2112,Z2112⟩,⟨(R u127 Z3166 127),Z7576,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4852,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1410 26),Z6070,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2354,(R Z7079 u116 116),Z2354,Z2354⟩,⟨Z3455,Z7755,Z3455,Z3455⟩⟩,⟨⟨Z722,(R Z5050 u76 76),Z722,Z722⟩,⟨Z1606,(R Z6617 u116 116),Z1606,Z1606⟩,⟨(R u49 Z2597 49),(R Z7199 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4172,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z985,(R (R (R Z5343 u22 22) u86 86) u102 102),Z985,Z985⟩,⟨Z1936,Z6835,Z1936,Z1936⟩,⟨(R u113 Z2955 113),(R Z7450 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z353,Z4688,Z353,Z353⟩,⟨(R Z1286 u90 90),Z5735,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2167,Z6973,Z2167,Z2167⟩,⟨(R u122 Z3221 122),Z7639,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨Z618,(R (R (R Z4905 u22 22) u76 76) u86 86),Z618,Z618⟩,⟨Z1465,(R Z6222 u116 116),Z1465,Z1465⟩,⟨(R u112 Z2386 112),Z7105,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3501,(R Z7815 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5077 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6720,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,Z7225,Z2700,Z2700⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5175,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1815 u100 100),(R Z6750 u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2800 u102 102),(R Z7269 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4282 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1063,(R (R (R Z5383 u22 22) u86 86) u102 102),Z1063,Z1063⟩,⟨Z2015,Z6884,Z2015,Z2015⟩,⟨(R u127 Z3049 127),(R Z7514 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z405 u88 88),Z4771,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1363,Z5817,Z1363,Z1363⟩,⟨(R u44 (R u36 Z2250 36) 44),Z7002,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u63 Z3265 63),Z7688,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z688,(R (R (R Z4944 u22 22) u76 76) u86 86),Z688,Z688⟩,⟨(R u26 Z1501 26),(R Z6370 u88 88),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2527 113),Z7133,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4056 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z940,(R Z5213 u102 102),Z940,Z940⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z6790 u116 116),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u127 Z2847 127),Z7322,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z270 u22 22),Z4340,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1176 u88 88),(R (R Z5403 u22 22) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u36 Z2049 36),Z6909,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z3126 63),(R Z7544 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4792 u22 22) u86 86),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1397 26),Z5994,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2329,Z7040,Z2329,Z2329⟩,⟨Z3393,Z7733,Z3393,Z3393⟩⟩,⟨⟨Z709,(R Z5007 u76 76),Z709,Z709⟩,⟨(R Z1549 u90 90),Z6539,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2544 49),(R Z7174 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3670⟩⟩,⟨⟨⟨Z88,(R Z4112 u76 76),Z88,Z88⟩,⟨Z973,Z5306,Z973,Z973⟩,⟨(R Z1922 u102 102),Z6818,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2906 u116 116) u128 128),(R Z7385 u116 116),(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4604 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1205 u22 22),Z5508,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2125,(R Z6950 u88 88),Z2125,Z2125⟩,⟨(R Z3198 u58 58),Z7589,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u15 Z519 15),Z4857,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1427,Z6106,Z1427,Z1427⟩,⟨Z2358,(R Z7085 u88 88),Z2358,Z2358⟩,⟨Z3462,(R Z7766 u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5057 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1629,(R Z6643 u116 116),Z1629,Z1629⟩,⟨(R u113 Z2633 113),(R Z7204 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3742⟩⟩,⟨⟨⟨Z158,(R (R Z4190 u22 22) u86 86),Z158,Z158⟩,⟨Z989,(R (R Z5351 u22 22) u86 86),Z989,Z989⟩,⟨Z1940,Z6840,Z1940,Z1940⟩,⟨(R u122 Z2994 122),Z7459,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨Z369,Z4724,Z369,Z369⟩,⟨(R u26 Z1291 26),Z5740,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u122 Z2179 122),(R Z6979 u116 116),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u63 Z3233 63),Z7645,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4918 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1478,Z6246,Z1478,Z1478⟩,⟨(R Z2399 u102 102),Z7110,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3519,(R Z7849 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5082 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1712,Z6727,Z1712,Z1712⟩,⟨(R u113 Z2727 113),Z7236,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5193 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1821 36),Z6754,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7280 u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4290 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z5388 u22 22) u86 86) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2028 u111 111),Z6891,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u127 Z3057 127),(R Z7522 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4777,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,Z5862,Z1370,Z1370⟩,⟨(R u44 (R u36 Z2257 36) 44),Z7010,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u63 Z3271 63),Z7693,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z692,(R (R (R Z4949 u22 22) u76 76) u86 86),Z692,Z692⟩,⟨(R u26 Z1507 26),(R Z6394 u88 88),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2531 113),(R Z7142 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4060 u22 22) u76 76) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z951,(R Z5259 u102 102),Z951,Z951⟩,⟨(R u36 Z1837 36),(R Z6796 u88 88),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2855,(R Z7350 u116 116),Z2855,Z2855⟩⟩,⟨⟨Z275,Z4368,Z275,Z275⟩,⟨Z1187,(R (R Z5409 u22 22) u86 86),Z1187,Z1187⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6914 u116 116),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z3151 127),(R (R Z7561 u88 88) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4797 u22 22) u86 86),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1401,Z6015,Z1401,Z1401⟩,⟨Z2339,(R Z7050 u116 116),Z2339,Z2339⟩,⟨Z3418,Z7741,Z3418,Z3418⟩⟩,⟨⟨Z714,(R (R Z5022 u76 76) u102 102),Z714,Z714⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6558 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),Z7178,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4126 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z977,(R (R (R Z5318 u22 22) u86 86) u102 102),Z977,Z977⟩,⟨Z1928,Z6822,Z1928,Z1928⟩,⟨(R (R (R Z2911 u88 88) u116 116) u128 128),(R Z7400 u88 88),(R (R (R Z2911 u88 88) u116 116) u128 128),(R (R (R Z2911 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z328 79),Z4628,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1239 26),Z5652,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u44 Z2137 44),(R (R Z6956 u88 88) u116 116),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z3203 u58 58),Z7601,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 Z555 79),Z4878,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1442 u90 90),Z6134,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2368,(R Z7091 u88 88),Z2368,Z2368⟩,⟨Z3467,Z7780,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z735 15),Z5067,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1653 u88 88),Z6695,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2645 u116 116),(R Z7208 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3756⟩⟩,⟨⟨⟨Z162,Z4248,Z162,Z162⟩,⟨Z999,(R (R Z5360 u22 22) u86 86),Z999,Z999⟩,⟨Z1944,Z6848,Z1944,Z1944⟩,⟨(R u122 Z3005 122),(R Z7486 u116 116),(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨Z378,(R (R (R Z4735 u22 22) u76 76) u86 86),Z378,Z378⟩,⟨(R u26 Z1299 26),(R Z5790 u102 102),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2184 u108 108),Z6984,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3238 63),Z7650,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4926 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1482,Z6262,Z1482,Z1482⟩,⟨(R u112 Z2495 112),Z7116,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3545⟩,⟨⟨(R u15 Z761 15),(R (R Z5087 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6732,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2738 113),(R Z7245 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z3986 u22 22) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R (R Z5199 u22 22) u86 86) u102 102),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u36 Z1825 36),(R Z6765 u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u63 Z2814 63),(R Z7290 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4302 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1130,(R (R Z5394 u22 22) u86 86),Z1130,Z1130⟩,⟨Z2033,Z6897,Z2033,Z2033⟩,⟨Z3068,(R (R Z7528 u88 88) u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z446 65),Z4782,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,Z5958,Z1382,Z1382⟩,⟨Z2300,Z7018,Z2300,Z2300⟩,⟨Z3325,(R Z7702 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z696,(R Z4963 u76 76),Z696,Z696⟩,⟨Z1516,Z6455,Z1516,Z1516⟩,⟨(R u113 Z2535 113),Z7150,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4080 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z964,Z5267,Z964,Z964⟩,⟨Z1892,(R (R Z6803 u88 88) u116 116),Z1892,Z1892⟩,⟨Z2878,Z7363,Z2878,Z2878⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4464,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1191,(R (R Z5416 u22 22) u86 86),Z1191,Z1191⟩,⟨Z2104,Z6922,Z2104,Z2104⟩,⟨(R u127 Z3162 127),Z7568,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4807,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1406 26),(R Z6046 u88 88),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R Z2344 u111 111),(R Z7065 u116 116),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3437,Z7746,Z3437,Z3437⟩⟩,⟨⟨Z718,(R Z5040 u76 76),Z718,Z718⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6579,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z7186,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4146,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z981,(R (R Z5324 u22 22) u86 86),Z981,Z981⟩,⟨Z1932,Z6829,Z1932,Z1932⟩,⟨(R u122 (R u113 Z2946 113) 122),Z7427,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u79 Z340 79),Z4656,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1274,(R Z5718 u102 102),Z1274,Z1274⟩,⟨(R u44 Z2147 44),Z6967,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3211,Z7614,Z3211,Z3211⟩⟩,⟨⟨(R u44 Z580 44),Z4891,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1446 u76 76) u90 90),Z6170,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u112 Z2377 112),Z7098,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3495,Z7801,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z743 79),Z5072,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1659,Z6714,Z1659,Z1659⟩,⟨Z2665,Z7217,Z2665,Z2665⟩,Z3794⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4262 u22 22) u86 86),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z5365 u22 22) u86 86),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1999,Z6859,Z1999,Z1999⟩,⟨(R u122 (R Z3014 u90 90) 122),(R (R Z7498 u88 88) u116 116),(R u122 (R Z3014 u90 90) 122),(R u122 (R Z3014 u90 90) 122)⟩⟩,⟨⟨Z390,(R Z4748 u76 76),Z390,Z390⟩,⟨(R (R u26 Z1310 26) u58 58),(R Z5799 u102 102),(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨Z2230,Z6990,Z2230,Z2230⟩,⟨(R u63 Z3247 63),Z7663,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4931 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1492,Z6310,Z1492,Z1492⟩,⟨(R (R u112 (R (R Z2505 u108 108) u111 111) 112) u128 128),Z7121,(R (R u112 (R (R Z2505 u108 108) u111 111) 112) u128 128),(R (R u112 (R (R Z2505 u108 108) u111 111) 112) u128 128)⟩,Z3563⟩,⟨⟨(R u79 Z786 79),Z5137,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1765,Z6738,Z1765,Z1765⟩,⟨(R u113 Z2745 113),Z7250,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u112 (R u79 Z794 79) 112),(R Z5159 u102 102),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z1812 u100 100),Z6746,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2778 u22 22),Z7257,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z194,(R (R Z4272 u22 22) u86 86),Z194,Z194⟩,⟨Z1023,(R (R Z5371 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2007,(R Z6878 u116 116),Z2007,Z2007⟩,⟨(R u63 Z3025 63),(R (R Z7509 u88 88) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z402 u88 88),Z4761,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1355,(R Z5808 u102 102),Z1355,Z1355⟩,⟨(R Z2241 u111 111),(R Z6998 u116 116),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3259 127),Z7671,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z671,(R (R (R Z4940 u22 22) u76 76) u86 86),Z671,Z671⟩,⟨Z1497,(R Z6362 u88 88),Z1497,Z1497⟩,⟨(R u49 Z2524 49),Z7128,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4028,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z922,(R (R Z5205 u22 22) u86 86),Z922,Z922⟩,⟨(R u36 Z1830 36),(R Z6779 u88 88),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u127 Z2840 127),(R Z7310 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z260,(R (R Z4310 u22 22) u86 86),Z260,Z260⟩,⟨Z1168,(R (R Z5400 u22 22) u86 86),Z1168,Z1168⟩,⟨(R u36 Z2042 36),Z6906,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),(R Z7537 u88 88),(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z455,(R (R Z4788 u22 22) u86 86),Z455,Z455⟩,⟨Z1393,Z5978,Z1393,Z1393⟩,⟨Z2326,(R Z7034 u116 116),Z2326,Z2326⟩,⟨Z3378,(R Z7715 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z706,(R (R Z5003 u76 76) u102 102),Z706,Z706⟩,⟨Z1542,Z6534,Z1542,Z1542⟩,⟨(R u113 Z2540 113),(R Z7167 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4098 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z970,Z5295,Z970,Z970⟩,⟨(R Z1918 u102 102),Z6814,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2884,Z7375,Z2884,Z2884⟩⟩,⟨⟨(R u15 Z302 15),(R Z4592 u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1202,Z5491,Z1202,Z1202⟩,⟨Z2115,(R Z6947 u88 88),Z2115,Z2115⟩,⟨Z3175,(R Z7585 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4853,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1411,(R Z6090 u116 116),Z1411,Z1411⟩,⟨Z2355,(R Z7082 u88 88),Z2355,Z2355⟩,⟨Z3456,Z7757,Z3456,Z3456⟩⟩,⟨⟨Z723,(R Z5054 u76 76),Z723,Z723⟩,⟨Z1617,(R Z6618 u116 116),Z1617,Z1617⟩,⟨(R u49 Z2598 49),Z7200,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4184,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z986,(R (R Z5345 u22 22) u86 86),Z986,Z986⟩,⟨Z1937,(R Z6836 u116 116),Z1937,Z1937⟩,⟨(R u113 Z2956 113),Z7451,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z356,Z4692,Z356,Z356⟩,⟨Z1287,Z5736,Z1287,Z1287⟩,⟨(R u122 Z2168 122),Z6974,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 Z3222 122),Z7641,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4908 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1469,Z6234,Z1469,Z1469⟩,⟨(R u112 Z2387 112),Z7107,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3505,(R Z7827 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6721,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),Z7227,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5176,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1817,Z6751,Z1817,Z1817⟩,⟨(R Z2801 u86 86),Z7270,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4284 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1064,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1064,Z1064⟩,⟨Z2019,(R Z6887 u88 88),Z2019,Z2019⟩,⟨(R u127 Z3050 127),(R Z7518 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4773,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1364,Z5827,Z1364,Z1364⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z7006 u116 116),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u63 Z3266 63),Z7689,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z689,(R (R (R Z4945 u22 22) u76 76) u86 86),Z689,Z689⟩,⟨Z1503,(R Z6374 u88 88),Z1503,Z1503⟩,⟨(R u113 Z2528 113),(R Z7134 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4057 u22 22) u76 76) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z948,Z5219,Z948,Z948⟩,⟨(R u36 Z1834 36),(R Z6793 u88 88),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2849 127),(R Z7329 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z271 u22 22),Z4348,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1177 u88 88),(R (R Z5405 u22 22) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u112 Z2064 112),Z6910,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u63 Z3127 63),(R Z7548 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z472,(R (R Z4793 u22 22) u86 86),Z472,Z472⟩,⟨(R u26 Z1398 26),Z5995,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2330,Z7041,Z2330,Z2330⟩,⟨Z3395,Z7734,Z3395,Z3395⟩⟩,⟨⟨Z711,(R Z5009 u76 76),Z711,Z711⟩,⟨(R Z1550 u86 86),Z6543,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2545 49),Z7175,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4116 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z974,(R (R Z5314 u22 22) u86 86),Z974,Z974⟩,⟨Z1923,Z6819,Z1923,Z1923⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),(R Z7392 u116 116),(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4612 u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1206 u22 22),(R Z5599 u102 102),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨Z2133,(R Z6951 u88 88),Z2133,Z2133⟩,⟨(R Z3199 u58 58),Z7590,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4871 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1429,(R Z6114 u88 88),Z1429,Z1429⟩,⟨Z2365,(R Z7087 u88 88),Z2365,Z2365⟩,⟨Z3463,(R Z7773 u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z730 15),Z5062,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1630,(R Z6663 u116 116),Z1630,Z1630⟩,⟨(R u113 Z2634 113),(R Z7205 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3743⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4192 u22 22) u86 86),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z990,(R (R Z5352 u22 22) u86 86),Z990,Z990⟩,⟨Z1941,Z6841,Z1941,Z1941⟩,⟨(R u122 Z2997 122),(R Z7465 u116 116),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z375,Z4732,Z375,Z375⟩,⟨(R u26 Z1293 26),Z5750,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2180,Z6980,Z2180,Z2180⟩,⟨(R u63 Z3234 63),Z7646,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4919 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1479,Z6250,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7111,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3524⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z5083 u22 22) u86 86),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u36 Z1723 36),(R Z6728 u116 116),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2731 113),Z7238,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3884,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5195 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1822 36),Z6755,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7281,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4292 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1074 u86 86),(R (R (R Z5389 u22 22) u86 86) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2029 u111 111),Z6892,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3061 127),(R Z7523 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4778,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1371,Z5872,Z1371,Z1371⟩,⟨(R u44 Z2258 44),Z7012,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3273 63),(R Z7694 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z693,(R (R (R Z4950 u22 22) u76 76) u86 86),Z693,Z693⟩,⟨Z1510,Z6410,Z1510,Z1510⟩,⟨(R u113 Z2532 113),Z7145,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4064 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z952,Z5261,Z952,Z952⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z6797 u88 88),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2859,Z7354,Z2859,Z2859⟩⟩,⟨⟨Z284,Z4428,Z284,Z284⟩,⟨Z1188,(R (R Z5410 u22 22) u86 86),Z1188,Z1188⟩,⟨Z2083,Z6915,Z2083,Z2083⟩,⟨(R u127 Z3152 127),(R Z7562 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z481,(R (R Z4798 u22 22) u86 86),Z481,Z481⟩,⟨Z1402,(R Z6018 u116 116),Z1402,Z1402⟩,⟨Z2340,Z7051,Z2340,Z2340⟩,⟨Z3433,Z7742,Z3433,Z3433⟩⟩,⟨⟨Z715,(R (R Z5024 u76 76) u102 102),Z715,Z715⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6559 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z7180,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4127 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z978,(R (R Z5319 u22 22) u86 86),Z978,Z978⟩,⟨Z1929,Z6825,Z1929,Z1929⟩,⟨(R u49 Z2932 49),Z7412,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4644,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1242 26),Z5655,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u44 Z2138 44),(R Z6957 u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u122 Z3208 122),(R Z7602 u116 116),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u79 Z556 79),Z4886,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6155,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2370 u48 48),(R (R Z7092 u88 88) u116 116),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3488,(R Z7791 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z739 15),Z5068,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1655 u128 128),(R Z6702 u116 116),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u36 Z2657 36),(R (R Z7212 u88 88) u116 116),(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3763⟩⟩,⟨⟨⟨Z173,Z4250,Z173,Z173⟩,⟨Z1004,(R (R Z5361 u22 22) u86 86),Z1004,Z1004⟩,⟨Z1945,Z6849,Z1945,Z1945⟩,⟨(R u122 Z3008 122),(R Z7489 u88 88),(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨Z379,(R Z4736 u76 76),Z379,Z379⟩,⟨(R u26 Z1300 26),(R Z5791 u102 102),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2189,Z6985,Z2189,Z2189⟩,⟨(R u63 Z3239 63),Z7652,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4928 u76 76) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1483,Z6278,Z1483,Z1483⟩,⟨(R (R u112 (R (R Z2501 u108 108) u111 111) 112) u128 128),Z7118,(R (R u112 (R (R Z2501 u108 108) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u108 108) u111 111) 112) u128 128)⟩,Z3546⟩,⟨⟨(R u15 Z763 15),Z5116,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6734 u88 88),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2739 113),Z7246,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3988 u22 22) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z912 u86 86) u90 90),(R (R Z5200 u22 22) u86 86),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6766,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u63 Z2815 63),Z7299,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4303 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1141,(R (R Z5395 u22 22) u86 86),Z1141,Z1141⟩,⟨Z2034,(R Z6898 u116 116),Z2034,Z2034⟩,⟨Z3071,(R Z7529 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z447 65),Z4783,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1383,Z5959,Z1383,Z1383⟩,⟨Z2316,(R Z7019 u116 116),Z2316,Z2316⟩,⟨Z3327,Z7705,Z3327,Z3327⟩⟩,⟨⟨Z697,(R Z4965 u76 76),Z697,Z697⟩,⟨(R u26 Z1519 26),(R Z6483 u116 116),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2536 113),(R Z7155 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4086 u76 76) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z965,(R Z5282 u102 102),Z965,Z965⟩,⟨Z1893,(R Z6804 u88 88),Z1893,Z1893⟩,⟨Z2880,(R Z7367 u116 116),Z2880,Z2880⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4466,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1192,(R (R Z5417 u22 22) u86 86),Z1192,Z1192⟩,⟨Z2105,(R Z6929 u116 116),Z2105,Z2105⟩,⟨(R u127 Z3163 127),Z7569,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4811,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u26 Z1407 26),Z6059,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R Z2345 u111 111),(R Z7068 u88 88),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3451,Z7750,Z3451,Z3451⟩⟩,⟨⟨Z719,(R Z5041 u76 76),Z719,Z719⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6590 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u122 (R u113 Z2576 113) 122),Z7191,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4160,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z982,(R (R Z5325 u22 22) u86 86),Z982,Z982⟩,⟨Z1933,Z6830,Z1933,Z1933⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z7431 u116 116),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u79 Z343 79),Z4668,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1282 u90 90),(R Z5719 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2149 44),(R Z6968 u116 116),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3212,(R Z7615 u116 116),Z3212,Z3212⟩⟩,⟨⟨(R u44 Z581 44),Z4901,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1447,(R Z6178 u88 88),Z1447,Z1447⟩,⟨(R u112 Z2378 112),Z7101,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3496,Z7806,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5073 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6717 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2666 36),Z7218,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3800⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4264 u22 22) u86 86),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R Z5366 u22 22) u86 86),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2001,(R Z6860 u116 116),Z2001,Z2001⟩,⟨(R u122 (R Z3015 u90 90) 122),(R Z7502 u88 88),(R u122 (R Z3015 u90 90) 122),(R u122 (R Z3015 u90 90) 122)⟩⟩,⟨⟨Z392,(R Z4750 u76 76),Z392,Z392⟩,⟨(R (R u26 Z1311 26) u58 58),(R Z5800 u102 102),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨(R (R Z2236 u108 108) u111 111),Z6992,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u127 Z3253 127),(R Z7664 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4934 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1493,(R Z6338 u116 116),Z1493,Z1493⟩,⟨(R u49 Z2509 49),Z7122,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3564⟩,⟨⟨(R u79 Z787 79),Z5141,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1770 36),Z6739,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2750,Z7251,Z2750,Z2750⟩,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26346 ok26346)
