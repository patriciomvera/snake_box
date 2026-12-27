import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s23519 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11677319184) (lf 57349) (lf 57349)) (node (lf 103365704237196) (lf 136352327729216) (lf 103365704237196) (lf 103365704237196)) (lf 134705007206549) (lf 137455329968348)) (node (node (lf 774704907278172292) (lf 774711499716657192) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339772813353) (lf 134150351650836) (lf 31339772813353) (lf 31339772813353)) (lf 12987084341976316379168) (lf 3424567)) (node (node (lf 6107127827) (lf 9150548923247225389096) (lf 6107127827) (lf 6107127827)) (node (lf 12953518240) (lf 103365502009386) (lf 12953518240) (lf 12953518240)) (lf 1925227) (lf 3277173)) (node (node (lf 1581217) (lf 927837185985019950) (lf 1581217) (lf 1581217)) (node (lf 1071971074416656582) (lf 9003002015344788996178) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16846315699) (lf 963870386754863158))) (node (node (node (lf 1597587) (lf 136347495497744) (lf 1597587) (lf 1597587)) (node (lf 96218677297294) (lf 1008923970718318664) (lf 96218677297294) (lf 96218677297294)) (lf 135254360342726) (lf 8657969249)) (node (node (lf 5435957261) (lf 819747494782468136) (lf 5435957261) (lf 5435957261)) (node (lf 16711622825) (lf 108863060230186) (lf 16711622825) (lf 16711622825)) (lf 8929278100447367282850) (lf 3293509)) (node (node (lf 51131384569877) (lf 954857684640104492) (lf 51131384569877) (lf 51131384569877)) (node (lf 125357547602052) (lf 129754720993336) (lf 125357547602052) (lf 125357547602052)) (lf 13429734148749317144620) (lf 100066497314832)) (node (node (lf 127005338443943) (lf 1008911876090232884) (lf 127005338443943) (lf 127005338443943)) (lf 132506252353743) (lf 8121147447) (lf 1597512))) (node (node (node (lf 4765048839) (lf 94568469331996) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864371) (lf 136354475212896) (lf 64325255864371) (lf 64325255864371)) (lf 1794139) (lf 3326217)) (node (node (lf 46732801187861) (lf 7084387486198430908456) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126003273486450842) (lf 107764085456946) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 7047274535) (lf 3539279)) (node (node (lf 121508719763613) (lf 105564659515436) (lf 121508719763613) (lf 121508719763613)) (node (lf 7047028807) (lf 127556637229126) (lf 7047028807) (lf 7047028807)) (lf 16175194319) (lf 1008895937198424092)) (node (node (lf 127555698237606) (lf 963886874261880884) (lf 127555698237606) (lf 127555698237606)) (lf 8929206034056162730178) (lf 8121032761) (lf 963886881576763476))) (node (node (node (lf 11476770955) (lf 8265006121918684200988) (lf 11476770955) (lf 11476770955)) (node (lf 11437512781245968597014) (lf 107761535320076) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 53332555817045) (lf 3359007)) (node (node (lf 12282159239) (lf 1008898681950765096) (lf 12282159239) (lf 12282159239)) (node (lf 103916399599773) (lf 127556503011396) (lf 103916399599773) (lf 103916399599773)) (lf 66527500509225) (lf 3309923)) (node (node (lf 1319063) (lf 123156845821996) (lf 1319063) (lf 1319063)) (node (lf 129207314800843) (lf 7674728341350577111096) (lf 129207314800843) (lf 129207314800843)) (lf 1085498367919587536) (lf 11544059948)) (node (node (lf 129205167022219) (lf 864793387868880954) (lf 129205167022219) (lf 129205167022219)) (lf 6241820693) (lf 2056379) (lf 864783491727163408)))) (node (node (node (node (lf 1106053) (lf 116553870114832) (lf 1106053) (lf 1106053)) (node (lf 1062952877763674252) (lf 9150593972437638709312) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1098999269653364884) (lf 134156258083004)) (node (node (lf 774704907278172292) (lf 7895981175048344272936) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 66524279136297) (lf 114359142055956) (lf 66524279136297) (lf 66524279136297)) (lf 15101198496) (lf 3350935)) (node (node (lf 12550643867) (lf 9150666016837537234984) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 129753781469226) (lf 680003) (lf 680003)) (lf 16040960235) (lf 3187075)) (node (node (lf 319523) (lf 864791188308672564) (lf 319523) (lf 319523)) (lf 1071970524325265550) (lf 13724918087124272316500) (lf 864793393975787578))) (node (node (node (lf 172037) (lf 16107044880) (lf 172037) (lf 172037)) (node (lf 1071952929991475342) (lf 123159127523406) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1108003719927611542) (lf 3187075)) (node (node (lf 5570453523) (lf 11274715176) (lf 5570453523) (lf 5570453523)) (node (lf 67623924949035) (lf 1540156) (lf 67623924949035) (lf 67623924949035)) (lf 7852630117) (lf 3227975)) (node (node (lf 85837127663781805736280076) (lf 7084369473998944649260) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821732469624815622) (lf 111063291478076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906726061) (lf 113260637044752)) (node (node (lf 127005875364007) (lf 116553870278708) (lf 127005875364007) (lf 127005875364007)) (lf 131956429430990) (lf 16712130775) (lf 136352529055816))) (node (node (node (lf 13355901063) (lf 85766739230748) (lf 13355901063) (lf 13355901063)) (node (lf 33538930286613) (lf 9150593984532266614870) (lf 33538930286613) (lf 33538930286613)) (lf 12765696388745191374874) (lf 3375377)) (node (node (lf 117108525670547) (lf 864783492264230952) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738222026805) (lf 134152364916786) (lf 35738222026805) (lf 35738222026805)) (lf 16577798375) (lf 3359067)) (node (node (lf 121508719730829) (lf 9150449846254446313516) (lf 121508719730829) (lf 121508719730829)) (node (lf 7047028805) (lf 127557308317776) (lf 7047028805) (lf 7047028805)) (lf 16040911055) (lf 837761900606865448)) (node (node (lf 15570763945) (lf 1008923970718318644) (lf 15570763945) (lf 15570763945)) (lf 8929206034056095482002) (lf 136905641238713) (lf 1117010368419266646))) (node (node (node (lf 11476885643) (lf 1116978477548503068) (lf 11476885643) (lf 11476885643)) (node (lf 101717107859607) (lf 127552744914956) (lf 101717107859607) (lf 101717107859607)) (lf 1567303803656110108) (lf 3309863)) (node (node (lf 12416458901) (lf 116559507521576) (lf 12416458901) (lf 12416458901)) (node (lf 12953559197) (lf 134153707094086) (lf 12953559197) (lf 12953559197)) (lf 132506789404841) (lf 3178861)) (node (node (lf 1237135) (lf 8043735273822407524396) (lf 1237135) (lf 1237135)) (node (lf 1053955576127045770) (lf 7748515319844572790844) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 132506990739664) (lf 1080958479508570156)) (node (node (lf 8633913990596238000266) (lf 8265006138411358617658) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 64327672045637) (lf 16846250171) (lf 963862685005709328)))) (node (node (node (node (lf 1597573) (lf 1008906378532012048) (lf 1597573) (lf 1597573)) (node (lf 61026049810471) (lf 14630469704) (lf 61026049810471) (lf 61026049810471)) (lf 1761367) (lf 1720445434587955310)) (node (node (lf 5301739535) (lf 9150359772062875484200) (lf 5301739535) (lf 5301739535)) (node (lf 66524816023593) (lf 7748515297854340235284) (lf 66524816023593) (lf 66524816023593)) (lf 1892581) (lf 3473729)) (node (node (lf 12550627467) (lf 7822203208151649861676) (lf 12550627467) (lf 12550627467)) (node (lf 1728707) (lf 120958225186866) (lf 1728707) (lf 1728707)) (lf 16040943819) (lf 3383707)) (node (node (lf 1400995) (lf 102259413696564) (lf 1400995) (lf 1400995)) (lf 44535523123217) (lf 136905641320661) (lf 1080966176089964602))) (node (node (node (lf 4630683653) (lf 756690504137375772) (lf 4630683653) (lf 4630683653)) (node (lf 92487031301390908245950482) (lf 123159530176596) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 6510272585) (lf 3260675)) (node (node (lf 14161191059) (lf 981877083783725096) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648923) (lf 1704016) (lf 103916399648923) (lf 103916399648923)) (lf 16443580645) (lf 3162443)) (node (node (lf 103914386186381) (lf 9150404810258172526636) (lf 103914386186381) (lf 103914386186381)) (node (lf 963883583311200390) (lf 127555966140476) (lf 963883583311200390) (lf 963883583311200390)) (lf 15906676909) (lf 123156241842192)) (node (node (lf 8486322021408760414342) (lf 14227767348) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 63227757748243) (lf 16577781975) (lf 14228676692))) (node (node (node (lf 1188989885118201860) (lf 100066027552796) (lf 1188989885118201860) (lf 1188989885118201860)) (node (lf 93091568025198314593337364) (lf 97865930522636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 138003542139083) (lf 3178773)) (node (node (lf 954848892909928580) (lf 8043645199630836695080) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33539064504349) (lf 127555697705016) (lf 33539064504349) (lf 33539064504349)) (lf 16040911015) (lf 3318163)) (node (node (lf 8117414157133615939724) (lf 963864884029227052) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 663625) (lf 134154512400466) (lf 663625) (lf 663625)) (lf 1974385) (lf 954855490918711336)) (node (node (lf 102816082665643) (lf 9150449851752004452406) (lf 102816082665643) (lf 102816082665643)) (lf 7852433491) (lf 136905708339384) (lf 1117015865977405536))) (node (node (node (lf 1155085) (lf 123155772080156) (lf 1155085) (lf 1155085)) (node (lf 135801968320663) (lf 1212436) (lf 135801968320663) (lf 135801968320663)) (lf 121510733455517) (lf 3359023)) (node (node (lf 12349259924) (lf 136350717116456) (lf 12349259924) (lf 12349259924)) (node (lf 1441187618913452064) (lf 129757942218856) (lf 1441187618913452064) (lf 1441187618913452064)) (lf 136904835899561) (lf 3342701)) (node (node (lf 4362346525) (lf 9150548925446248644652) (lf 4362346525) (lf 4362346525)) (node (lf 12322920481182758518798) (lf 9003056046445689634876) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 7718199347) (lf 1335348)) (node (node (lf 59927477723179) (lf 12885491776) (lf 59927477723179) (lf 59927477723179)) (lf 121510330785989) (lf 16846332093) (lf 837764092583575568)))) (node (node (node (node (lf 1204363) (lf 1008911876090232848) (lf 1204363) (lf 1204363)) (node (lf 96218744414351) (lf 963886874261880904) (lf 96218744414351) (lf 96218744414351)) (lf 135804116164807) (lf 16779231470)) (node (node (lf 11745222791) (lf 7600842277067709333544) (lf 11745222791) (lf 11745222791)) (node (lf 16711622839) (lf 101166210285606) (lf 16711622839) (lf 16711622839)) (lf 1925351) (lf 3178821)) (node (node (lf 1286173) (lf 864785690750517292) (lf 1286173) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 111063023042616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15772246187) (lf 89620666875920)) (node (node (lf 56628540203047) (lf 1080966172666970164) (lf 56628540203047) (lf 56628540203047)) (lf 62128917192777) (lf 136905641205973) (lf 981890282822516800))) (node (node (node (lf 107762072780933) (lf 774704901304713244) (lf 107762072780933) (lf 107762072780933)) (node (lf 1089973376620322978) (lf 123159664394326) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 8120967253) (lf 3350935)) (node (node (lf 14161240211) (lf 819747495990444072) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 1933420) (lf 102816351084699) (lf 102816351084699)) (lf 16443547845) (lf 3293515)) (node (node (lf 103914654638229) (lf 7822257251347178405932) (lf 103914654638229) (lf 103914654638229)) (node (lf 4899528773) (lf 120959433146436) (lf 4899528773) (lf 4899528773)) (lf 7584210991) (lf 837759151358033948)) (node (node (lf 7046766631) (lf 16643981364) (lf 7046766631) (lf 7046766631)) (lf 133605092925651) (lf 2039929) (lf 16107462768))) (node (node (node (lf 2885902347) (lf 8264979100320919928860) (lf 2885902347) (lf 2885902347)) (node (lf 30239992635415) (lf 114358605185036) (lf 30239992635415) (lf 30239992635415)) (lf 1126020867820241050) (lf 3391773)) (node (node (lf 1237127) (lf 11274879016) (lf 1237127) (lf 1237127)) (node (lf 35738221912093) (lf 129754989428796) (lf 35738221912093) (lf 35738221912093)) (lf 1908841) (lf 3490145)) (node (node (lf 270351) (lf 1116987273641525292) (lf 270351) (lf 270351)) (node (lf 58829979639883) (lf 6936804531906789441586) (lf 58829979639883) (lf 58829979639883)) (lf 132507192107241) (lf 94568939159596)) (node (node (lf 129205167038635) (lf 1116992771199664182) (lf 129205167038635) (lf 129205167038635)) (lf 46734814781461) (lf 8255135803) (lf 1008892084880637968))) (node (node (node (lf 9887652990688889487364) (lf 774711498374479912) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1107986675685179542) (lf 108861583835156) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 15101304989) (lf 3522863)) (node (node (lf 1946378259) (lf 9150539916047970631720) (lf 1946378259) (lf 1946378259)) (node (lf 1441222253865271328) (lf 101166210285606) (lf 1441222253865271328) (lf 1441222253865271328)) (lf 1080992019110461608) (lf 3482023)) (node (node (lf 6510092321) (lf 11677368366) (lf 6510092321) (lf 6510092321)) (node (lf 131405666967751) (lf 8117513256112264724548) (lf 131405666967751) (lf 131405666967751)) (lf 16443662515) (lf 864791194952532022)) (node (node (lf 103915460059277) (lf 1080969471201968192) (lf 103915460059277) (lf 103915460059277)) (lf 117112149942421) (lf 16443613405) (lf 927836086473162768))))) (node (node (node (node (node (lf 90119) (lf 4832264208) (lf 90119) (lf 90119)) (node (lf 129754989961386) (lf 7896161332227578953792) (lf 129754989961386) (lf 129754989961386)) (lf 134704470204565) (lf 137455329968316)) (node (node (lf 85771370446980) (lf 94569274638376) (lf 85771370446980) (lf 85771370446980)) (node (lf 66524279136309) (lf 101165002326036) (lf 66524279136309) (lf 66524279136309)) (lf 123709890896033) (lf 3473719)) (node (node (lf 6107389979) (lf 8855419032465845207080) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 114360618450986) (lf 565315) (lf 565315)) (lf 7315742795) (lf 3309941)) (node (node (lf 1843361) (lf 954858784151896110) (lf 1843361) (lf 1843361)) (lf 936862535504150670) (lf 16309182643) (lf 1008906383028650038))) (node (node (node (lf 7158066364012550996100) (lf 13825064976) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130853629149350) (lf 1117010363385823304) (lf 130853629149350) (lf 130853629149350)) (lf 118211594469526) (lf 8657969217)) (node (node (lf 10035389081661512728588) (lf 837761893560385576) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1116998273120780456) (lf 114360618450986) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 7315726437) (lf 3342661)) (node (node (lf 51131384569869) (lf 963864884029063212) (lf 51131384569869) (lf 51131384569869)) (node (lf 1026937276495052932) (lf 134152767569976) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1639370194860933164) (lf 102265520603152)) (node (node (lf 100616656707719) (lf 1080969471201902644) (lf 100616656707719) (lf 100616656707719)) (lf 15034097870) (lf 7986667575) (lf 116561319460936))) (node (node (node (lf 11208351879) (lf 95667980976156) (lf 11208351879) (lf 11208351879)) (node (lf 33538661834773) (lf 8265105231896812109908) (lf 33538661834773) (lf 33538661834773)) (lf 51133398278219) (lf 3244301)) (node (node (lf 83418980840616371454885892) (lf 837761894499958824) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126003273486385306) (lf 108863597101106) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 7986798631) (lf 3162451)) (node (node (lf 103914386137229) (lf 7822284272944942678060) (lf 103914386137229) (lf 103914386137229)) (node (lf 598087) (lf 114362765934666) (lf 598087) (lf 598087)) (lf 16175194287) (lf 1008913529384468508)) (node (node (lf 15570641062) (lf 981901273039798324) (lf 15570641062) (lf 15570641062)) (lf 8043744303020015894674) (lf 136905775554793) (lf 1008922877850550356))) (node (node (node (lf 13624254603) (lf 8855301932278463594524) (lf 13624254603) (lf 13624254603)) (node (lf 101717107957927) (lf 108861046964236) (lf 101717107957927) (lf 101717107957927)) (lf 53332555816989) (lf 3473695)) (node (node (lf 14429642887) (lf 1080956277062434856) (lf 14429642887) (lf 14429642887)) (node (lf 12685107373) (lf 129755526299716) (lf 12685107373) (lf 12685107373)) (lf 108807456308923179341512744) (lf 3342691)) (node (node (lf 1319055) (lf 131952938975276) (lf 1319055) (lf 1319055)) (node (lf 129206509461643) (lf 8560172056890246201400) (lf 129206509461643) (lf 129206509461643)) (lf 132507124990184) (lf 927836092177694764)) (node (node (lf 6862972516324592599178) (lf 105565599039546) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 7852433477) (lf 16846315739) (lf 92363808899088)))) (node (node (node (node (lf 1138821) (lf 123151745187856) (lf 1138821) (lf 1138821)) (node (lf 129754989961356) (lf 13825065032) (lf 129754989961356) (lf 129754989961356)) (lf 1098995421161226388) (lf 1056891)) (node (node (lf 94568470126724) (lf 8043555127638289121320) (lf 94568470126724) (lf 94568470126724)) (node (lf 35737953542185) (lf 120956211920916) (lf 35737953542185) (lf 35737953542185)) (lf 942183) (lf 3375425)) (node (node (lf 14698127515) (lf 783720896652492844) (lf 14698127515) (lf 14698127515)) (node (lf 1614019) (lf 101167015591986) (lf 1614019) (lf 1614019)) (lf 16846266603) (lf 3219847)) (node (node (lf 352291) (lf 100060390408244) (lf 352291) (lf 352291)) (lf 1712209) (lf 112434528969722038816768052) (lf 12483584058))) (node (node (node (lf 565253) (lf 16643981328) (lf 565253) (lf 565253)) (node (lf 1466419) (lf 131955220676686) (lf 1466419) (lf 1466419)) (lf 6510272597) (lf 3195139)) (node (node (lf 10134659219) (lf 927833887449972776) (lf 10134659219) (lf 10134659219)) (node (lf 11585104750433446281242) (lf 1605700) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 7315693637) (lf 3260743)) (node (node (lf 86322065875085) (lf 819749695013699628) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023109831) (lf 114361826410556) (lf 127008023109831) (lf 127008023109831)) (lf 16175177957) (lf 116559171977232)) (node (node (lf 6715398561535624495238) (lf 117653516124212) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 16107962577) (lf 16712130743) (lf 13825761358))) (node (node (node (lf 13356032135) (lf 10469408796) (lf 13356032135) (lf 13356032135)) (node (lf 64325524332597) (lf 81373255860236) (lf 64325524332597) (lf 64325524332597)) (lf 121510733439179) (lf 3457297)) (node (node (lf 10537312389) (lf 105564391079976) (lf 10537312389) (lf 10537312389)) (node (lf 35738222026797) (lf 103366441533496) (lf 35738222026797) (lf 35738222026797)) (lf 15638257863) (lf 3391835)) (node (node (lf 6936696433977169445004) (lf 11543314476) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 598085) (lf 129756331606096) (lf 598085) (lf 598085)) (lf 16040911023) (lf 864783498371137576)) (node (node (lf 1400875) (lf 1080987063388209204) (lf 1400875) (lf 1400875)) (lf 1744981) (lf 136905708437736) (lf 1008926174237950042))) (node (node (node (lf 13624369291) (lf 113260167282716) (lf 13624369291) (lf 13624369291)) (node (lf 135802102669479) (lf 129751768203276) (lf 135802102669479) (lf 135802102669479)) (lf 15101305051) (lf 3326247)) (node (node (lf 101165808402580) (lf 117659019165736) (lf 101165808402580) (lf 101165808402580)) (node (lf 12684992669) (lf 115462680232016) (lf 12684992669) (lf 12684992669)) (lf 136904835915945) (lf 3195245)) (node (node (lf 87971266216078) (lf 8265096202707324796972) (lf 87971266216078) (lf 87971266216078)) (node (lf 1053962173196812426) (lf 8560172059089269456956) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 7852679219) (lf 11678277678)) (node (node (lf 8633913991695749628042) (lf 8855301948771138011194) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 51132995510293) (lf 16846119099) (lf 1008898681950502928)))) (node (node (node (node (lf 1138823) (lf 1080963973643681808) (lf 1138823) (lf 1138823)) (node (lf 1360147563759878182) (lf 15033172040) (lf 1360147563759878182) (lf 1360147563759878182)) (lf 5839151175) (lf 2056439)) (node (node (lf 5301985295) (lf 783718697629237288) (lf 5301985295) (lf 5301985295)) (node (lf 12953526455) (lf 8117450179329202356244) (lf 12953526455) (lf 12953526455)) (lf 1925349) (lf 3506497)) (node (node (lf 14698111115) (lf 8264925065921484406828) (lf 14698111115) (lf 14698111115)) (node (lf 11953940565910847266882) (lf 103366441533496) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 16040943787) (lf 3506559)) (node (node (lf 1466531) (lf 12482723892) (lf 1466531) (lf 1466531)) (lf 62128917192783) (lf 16443662549) (lf 1116994973108994106))) (node (node (node (lf 10000375941) (lf 92369446043676) (lf 10000375941) (lf 10000375941)) (node (lf 92487031319405306755432466) (lf 131955623329876) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 8120967255) (lf 3285391)) (node (node (lf 12013723795) (lf 1008898681950601256) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393267) (lf 1720402) (lf 138001394393267) (lf 138001394393267)) (lf 15638241477) (lf 3195211)) (node (node (lf 121506572230797) (lf 7084387488397454164012) (lf 121506572230797) (lf 121506572230797)) (node (lf 1035941177349128326) (lf 134153036005436) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1080994218402152620) (lf 131952334995472)) (node (node (lf 8486322024707295297670) (lf 14362001460) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 102158438002440724053245970) (lf 16577781943) (lf 14362894422))) (node (node (node (lf 1188989886728814596) (lf 7084387479601361141788) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 11363716799950966136852) (lf 103363488743436) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 120410684874907) (lf 3293461)) (node (node (lf 1237015) (lf 8265006128515753967656) (lf 1237015) (lf 1237015)) (node (lf 33539064438813) (lf 129754720993336) (lf 33539064438813) (lf 33539064438813)) (lf 16577781959) (lf 3375457)) (node (node (lf 8117414155484147122316) (lf 981879282807144492) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7047094345) (lf 134155183489116) (lf 7047094345) (lf 7047094345)) (lf 62129722695761) (lf 1008898686447255592)) (node (node (lf 96218878664843) (lf 12214403126) (lf 96218878664843) (lf 96218878664843)) (lf 5704933397) (lf 136905574121656) (lf 837755296490422288))) (node (node (node (lf 15944059559947) (lf 131951865233436) (lf 15944059559947) (lf 15944059559947)) (node (lf 828762948696850582) (lf 97866467393556) (lf 828762948696850582) (lf 828762948696850582)) (lf 14832853149) (lf 3408175)) (node (node (lf 12349341846) (lf 7896161319033439420456) (lf 12349341846) (lf 12349341846)) (node (lf 1441222253865304120) (lf 134155988795496) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 136905372803241) (lf 3285391)) (node (node (lf 6509830173) (lf 9150593961442522431532) (lf 6509830173) (lf 6509830173)) (node (lf 114912858300615) (lf 7674737355146901635140) (lf 114912858300615) (lf 114912858300615)) (lf 16577896691) (lf 123156241842228)) (node (node (lf 59926403964941) (lf 954868679756546112) (lf 59926403964941) (lf 59926403964941)) (lf 134705007206611) (lf 16846266589) (lf 864785690750451728)))) (node (node (node (node (lf 1335435) (lf 589840) (lf 1335435) (lf 1335435)) (node (lf 131403384971431) (lf 981901273039798344) (lf 131403384971431) (lf 131403384971431)) (lf 118211661586583) (lf 8658034801)) (node (node (lf 13892706439) (lf 7822203205952626606120) (lf 13892706439) (lf 13892706439)) (node (lf 12953526441) (lf 1392682) (lf 12953526441) (lf 12953526441)) (lf 1990887) (lf 3195205)) (node (node (lf 51129237069837) (lf 94562832252972) (lf 51129237069837) (lf 51129237069837)) (node (lf 11953940565910645915652) (lf 114361557975096) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 9224444023324234301610) (lf 92369915805712)) (node (node (lf 88859811120682653817520134) (lf 105557948629044) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 53331750363153) (lf 16443547861) (lf 1008911880586788928))) (node (node (node (lf 1105927) (lf 6862963500321660567580) (lf 1105927) (lf 1105927)) (node (lf 1089971177395601554) (lf 136353804124246) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 8120868937) (lf 3211529)) (node (node (lf 14161436819) (lf 7822239234749645635624) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109995) (lf 1998964) (lf 138001260109995) (lf 138001260109995)) (lf 1099008067021611204) (lf 3342667)) (node (node (lf 121506840682645) (lf 8043618180232095678508) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729259987013) (lf 127556503011396) (lf 57729259987013) (lf 57729259987013)) (lf 7449731119) (lf 10940022812)) (node (node (lf 7046897705) (lf 954876376337989684) (lf 7046897705) (lf 7046897705)) (lf 118211795902611) (lf 8121131113) (lf 16644333688))) (node (node (node (lf 5033517067) (lf 8855274910680699322396) (lf 5033517067) (lf 5033517067)) (node (lf 65424633258023) (lf 93467883945996) (lf 65424633258023) (lf 65424633258023)) (lf 1126020867820175514) (lf 3473693)) (node (node (lf 1499287) (lf 927833887450136616) (lf 1499287) (lf 1499287)) (node (lf 33538661785629) (lf 134153036005436) (lf 33538661785629) (lf 33538661785629)) (lf 66528037642313) (lf 3514795)) (node (node (lf 221199) (lf 113261241024556) (lf 221199) (lf 221199)) (node (lf 50033081278475) (lf 8560136028093227171896) (lf 50033081278475) (lf 50033081278475)) (lf 132507192107217) (lf 819749701120606252)) (node (node (lf 129204227498123) (lf 116560447045686) (lf 129204227498123) (lf 129204227498123)) (lf 64327135158293) (lf 2056435) (lf 774711497837576208))) (node (node (node (lf 9887652997285959254020) (lf 6715389554328785485864) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1107986125593821334) (lf 114359142055956) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 14832803997) (lf 3162419)) (node (node (lf 3959660571) (lf 8043744278822639026216) (lf 3959660571) (lf 3959660571)) (node (lf 106115490054304) (lf 103365233573926) (lf 106115490054304) (lf 106115490054304)) (lf 1117020816129425576) (lf 3506545)) (node (node (lf 1319069) (lf 954858784151732270) (lf 1319069) (lf 1319069)) (node (lf 114912858267791) (lf 9002956971651933814852) (lf 114912858267791) (lf 114912858267791)) (lf 16577880275) (lf 100066497462326)) (node (node (lf 130304812884139) (lf 1116998268757803072) (lf 130304812884139) (lf 130304812884139)) (lf 134704470319253) (lf 16443613373) (lf 954857684640038928))))) (node (node (node (node (node (lf 155659) (lf 426000) (lf 155659) (lf 155659)) (node (lf 129753983303820) (lf 9150539929242110165056) (lf 129753983303820) (lf 129753983303820)) (lf 1098999269653364932) (lf 137455329837244)) (node (node (lf 94567463469188) (lf 7600833269868454576168) (lf 94567463469188) (lf 94567463469188)) (node (lf 35737953558569) (lf 103364025614356) (lf 35737953558569) (lf 35737953558569)) (lf 15101296848) (lf 3359035)) (node (node (lf 10537361555) (lf 8855446054063609479208) (lf 10537361555) (lf 10537361555)) (node (lf 581699) (lf 120957688315946) (lf 581699) (lf 581699)) (lf 7315742763) (lf 3252619)) (node (node (lf 15101075617) (lf 1008901980485648430) (lf 15101075617) (lf 15101075617)) (lf 1071971074416656526) (lf 9224480056519836713138) (lf 1080963977066709046))) (node (node (node (lf 1089541) (lf 14227767312) (lf 1089541) (lf 1089541)) (node (lf 130853629149326) (lf 1117015860944044104) (lf 130853629149326) (lf 130853629149326)) (lf 135254360342678) (lf 8657838145)) (node (node (lf 3422724115) (lf 864783491727261736) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487979) (lf 1458226) (lf 33539064487979) (lf 33539064487979)) (lf 7852597349) (lf 3162439)) (node (node (lf 85835946946058649289785356) (lf 981879282806980652) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630279) (lf 107764756545596) (lf 1630279) (lf 1630279)) (lf 16175177963) (lf 105564055535632)) (node (node (lf 127005875314855) (lf 589876) (lf 127005875314855) (lf 127005875314855)) (lf 16107839694) (lf 16712130803) (lf 117660831105096))) (node (node (node (lf 13355835527) (lf 837755296490618908) (lf 13355835527) (lf 13355835527)) (node (lf 64325524299827) (lf 9150548947436481200212) (lf 64325524299827) (lf 64325524299827)) (lf 67626206978123) (lf 3293453)) (node (node (lf 10537312403) (lf 8264979106917989695528) (lf 10537312403) (lf 10537312403)) (node (lf 1126002723126591642) (lf 114361155321906) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 6912794663) (lf 3277139)) (node (node (lf 121506572181645) (lf 8043645201829859950636) (lf 121506572181645) (lf 121506572181645)) (node (lf 7047028807) (lf 115462680232016) (lf 7047028807) (lf 7047028807)) (lf 16040943823) (lf 774711505823563816)) (node (node (lf 127555698237606) (lf 1008922871206674484) (lf 127555698237606) (lf 127555698237606)) (lf 8929188018558074372242) (lf 136905775554745) (lf 1117009268907638868))) (node (node (node (lf 11476787339) (lf 10469572636) (lf 11476787339) (lf 11476787339)) (node (lf 101717107957911) (lf 114358605185036) (lf 101717107957911) (lf 101717107957911)) (lf 51133398294557) (lf 3490079)) (node (node (lf 14429905047) (lf 1116985074618269736) (lf 14429905047) (lf 14429905047)) (node (lf 12685107357) (lf 134153572876356) (lf 12685107357) (lf 12685107357)) (lf 108807751456828358694338600) (lf 3211625)) (node (node (lf 1269911) (lf 7822347323339725979692) (lf 1269911) (lf 1269911)) (node (lf 1053962173398212802) (lf 8560226100085774745656) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 132507124990160) (lf 981879287706239020)) (node (node (lf 8633913991695816810658) (lf 7822284280641524072506) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 5704818709) (lf 16846315707) (lf 11274616848)))) (node (node (node (node (lf 1204357) (lf 131948911951888) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 14227767368) (lf 1433647) (lf 1433647)) (lf 9003002017000365523092) (lf 1056879)) (node (node (lf 1171471) (lf 8264916056523206393896) (lf 1171471) (lf 1171471)) (node (lf 66524816023605) (lf 127553281785876) (lf 66524816023605) (lf 66524816023605)) (lf 942187) (lf 3408193)) (node (node (lf 12550627475) (lf 7084333445201925619756) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 103366038880306) (lf 1630403) (lf 1630403)) (lf 15906726091) (lf 3416479)) (node (node (lf 417827) (lf 954863182198259764) (lf 417827) (lf 417827)) (lf 53331750412361) (lf 13724904574675183108148) (lf 927843788759089210))) (node (node (node (lf 1409392645) (lf 6346436651858344083484) (lf 1409392645) (lf 1409392645)) (node (lf 32439284441139) (lf 117661971955796) (lf 32439284441139) (lf 32439284441139)) (lf 5839167561) (lf 3219847)) (node (node (lf 10403094675) (lf 954855485616848936) (lf 10403094675) (lf 10403094675)) (node (lf 11585104750433446215706) (lf 1622086) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 7852564549) (lf 3293511)) (node (node (lf 103914386186389) (lf 7822239236948668891180) (lf 103914386186389) (lf 103914386186389)) (node (lf 118211393151111) (lf 115461338054716) (lf 118211393151111) (lf 118211393151111)) (lf 132507057823917) (lf 117658683621392)) (node (node (lf 8486322024707362447522) (lf 123151745351732) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1728595) (lf 16577880279) (lf 14227767331))) (node (node (node (lf 4899086343) (lf 1008892084880834588) (lf 4899086343) (lf 4899086343)) (node (lf 64325255864341) (lf 81373255860236) (lf 64325255864341) (lf 64325255864341)) (lf 138003542139091) (lf 3490065)) (node (node (lf 14295474325) (lf 7822284270745919422504) (lf 14295474325) (lf 14295474325)) (node (lf 35738222026781) (lf 107764488110136) (lf 35738222026781) (lf 35738222026781)) (lf 15638257831) (lf 3178845)) (node (node (lf 8117288054694580748428) (lf 927836086473392172) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7047028805) (lf 134154378182736) (lf 7047028805) (lf 7047028805)) (lf 16040714415) (lf 92369916067880)) (node (node (lf 32438747504683) (lf 864791188845625398) (lf 32438747504683) (lf 32438747504683)) (lf 6241820755) (lf 1121531563521933496) (lf 1008926176385433690))) (node (node (node (lf 13624500363) (lf 116558702215196) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669463) (lf 134149814779916) (lf 135802102669463) (lf 135802102669463)) (lf 123709890977949) (lf 3162411)) (node (node (lf 10738647188) (lf 123156577386536) (lf 10738647188) (lf 10738647188)) (node (lf 864795044787617948) (lf 127557308317776) (lf 864795044787617948) (lf 864795044787617948)) (lf 136905372803301) (lf 3244397)) (node (node (lf 1318945) (lf 9150539918246993887276) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 9002893916859104002108) (lf 1695823) (lf 1695823)) (lf 7986896947) (lf 102265520603188)) (node (node (lf 1417261) (lf 12482838586) (lf 1417261) (lf 1417261)) (lf 64327672045589) (lf 16846332141) (lf 1116985074618007568)))) (node (node (node (node (lf 1204359) (lf 105557948629008) (lf 1204359) (lf 1204359)) (node (lf 1360147563759878158) (lf 16107044936) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 7986667591) (lf 2056431)) (node (node (lf 11745222795) (lf 7084333443002902364200) (lf 11745222795) (lf 11745222795)) (node (lf 12416639145) (lf 8117513229723985657876) (lf 12416639145) (lf 12416639145)) (lf 1990885) (lf 3522881)) (node (node (lf 14698373275) (lf 819749693805723692) (lf 14698373275) (lf 14698373275)) (node (lf 11953868501719538221060) (lf 107764488110136) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16846250187) (lf 3539327)) (node (node (lf 1368103) (lf 954865381221548084) (lf 1368103) (lf 1368103)) (lf 53331750412305) (lf 16712114405) (lf 927847087293972544))) (node (node (node (lf 13221601413) (lf 7895963154052764991516) (lf 13221601413) (lf 13221601413)) (node (lf 133603213631667) (lf 136353669906516) (lf 133603213631667) (lf 133603213631667)) (lf 8120885321) (lf 3318163)) (node (node (lf 14161207443) (lf 1080956277062271016) (lf 14161207443) (lf 14161207443)) (node (lf 103916399583387) (lf 1802332) (lf 103916399583387) (lf 103916399583387)) (lf 16443613413) (lf 3244363)) (node (node (lf 121508719730843) (lf 837764093523214380) (lf 121508719730843) (lf 121508719730843)) (node (lf 1035945575395639430) (lf 114362363281476) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1957999) (lf 774708756574732316)) (node (node (lf 1384489) (lf 15033172020) (lf 1384489) (lf 1384489)) (lf 102158438020455122562727954) (lf 16577650871) (lf 15033720928))) (node (node (node (lf 2885787659) (lf 837755297430192156) (lf 2885787659) (lf 2885787659)) (node (lf 1499191) (lf 107761535320076) (lf 1499191) (lf 1499191)) (lf 138003407855771) (lf 3326229)) (node (node (lf 5838921751) (lf 8855301938875533361192) (lf 5838921751) (lf 5838921751)) (node (lf 35738221977645) (lf 134152767569976) (lf 35738221977645) (lf 35738221977645)) (lf 16577781927) (lf 3408225)) (node (node (lf 8117414157133615890572) (lf 1008900880974020652) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 860233) (lf 129757942218856) (lf 860233) (lf 860233)) (lf 13577380161132323242064) (lf 1080956280485314600)) (node (node (lf 129204361732267) (lf 954863182198407222) (lf 129204361732267) (lf 129204361732267)) (lf 51132995625029) (lf 2056315) (lf 864776894657298448))) (node (node (node (lf 15944059559941) (lf 136349911810076) (lf 15944059559941) (lf 15944059559941)) (node (lf 1107986675685277862) (lf 103364025614356) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 15101305045) (lf 3457327)) (node (node (lf 12349341844) (lf 8265096200508301541416) (lf 12349341844) (lf 12349341844)) (node (lf 11806492703664571351072) (lf 134156257230956) (lf 11806492703664571351072) (lf 11806492703664571351072)) (lf 1117024664621465828) (lf 3375473)) (node (node (lf 4362346513) (lf 9150666019036560490540) (lf 4362346513) (lf 4362346513)) (node (lf 131405666967755) (lf 8560181070686570725444) (lf 131405666967755) (lf 131405666967755)) (lf 16846332147) (lf 131952334995508)) (node (node (lf 59927477723149) (lf 963875879145504832) (lf 59927477723149) (lf 59927477723149)) (lf 121510330785941) (lf 16846266557) (lf 94562832187408)))) (node (node (node (node (lf 1597579) (lf 116553870278672) (lf 1597579) (lf 1597579)) (node (lf 131403384971407) (lf 1008922871206674504) (lf 131403384971407) (lf 131403384971407)) (lf 135804116164759) (lf 8658034785)) (node (node (lf 13892968591) (lf 8043564134837543878696) (lf 13892968591) (lf 13892968591)) (node (lf 136902151184553) (lf 103365502009386) (lf 136902151184553) (lf 136902151184553)) (lf 1892515) (lf 3227973)) (node (node (lf 33537050976269) (lf 11543150636) (lf 33537050976269) (lf 33537050976269)) (node (lf 125358554259650) (lf 120958627840056) (lf 125358554259650) (lf 125358554259650)) (lf 1941613) (lf 94568939094032)) (node (node (lf 100617059377319) (lf 12885426228) (lf 100617059377319) (lf 100617059377319)) (lf 62127843385361) (lf 1117027414004498644) (lf 1080969474624847936))) (node (node (node (lf 319495) (lf 7084324429206577840156) (lf 319495) (lf 319495)) (node (lf 1089973376418857106) (lf 136354072559706) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 8120967241) (lf 3227913)) (node (node (lf 1220629) (lf 8264961092519480180776) (lf 1220629) (lf 1220629)) (node (lf 138001260109979) (lf 101167015591986) (lf 138001260109979) (lf 138001260109979)) (lf 1892455) (lf 3359055)) (node (node (lf 103914654638221) (lf 8264979109117012951084) (lf 103914654638221) (lf 103914654638221)) (node (lf 4899528773) (lf 129755526299716) (lf 4899528773) (lf 4899528773)) (lf 16175194347) (lf 927831143905607708)) (node (node (lf 128105521160359) (lf 1008919572671742004) (lf 128105521160359) (lf 128105521160359)) (lf 133605361361107) (lf 66528306077753) (lf 1008919577168183374))) (node (node (node (lf 9597722763) (lf 864776895194464284) (lf 9597722763) (lf 9597722763)) (node (lf 65424633159703) (lf 101164465455116) (lf 65424633159703) (lf 65424633159703)) (lf 1126020317460381850) (lf 3490077)) (node (node (lf 1761431) (lf 954855485617012776) (lf 1761431) (lf 1761431)) (node (lf 106115557187757) (lf 108864805060676) (lf 106115557187757) (lf 106115557187757)) (lf 66528037642281) (lf 3539297)) (node (node (lf 1288047087359016974) (lf 116559775957036) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 12175328513094792527882) (lf 8707709980683172020280) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 132507192074449) (lf 837764099630121004)) (node (node (lf 102816082649227) (lf 123157516910646) (lf 102816082649227) (lf 102816082649227)) (lf 6241820741) (lf 2056427) (lf 92362466721808))) (node (node (node (lf 95118293049483) (lf 6862963506918730334248) (lf 95118293049483) (lf 95118293049483)) (node (lf 1515577) (lf 115458653700116) (lf 1515577) (lf 1515577)) (lf 1008927827197329564) (lf 3391797)) (node (node (lf 6107144219) (lf 8265105207707556298792) (lf 6107144219) (lf 6107144219)) (node (lf 12953551032) (lf 108862791794726) (lf 12953551032) (lf 12953551032)) (lf 1117024664621465768) (lf 3539313)) (node (node (lf 12953329821) (lf 8264979110216524578862) (lf 12953329821) (lf 12953329821)) (node (lf 131405666967695) (lf 9003002007648207601732) (lf 131405666967695) (lf 131405666967695)) (lf 16577880243) (lf 12215148598)) (node (node (lf 130303739125901) (lf 116561118134336) (lf 130303739125901) (lf 130303739125901)) (lf 134705007206597) (lf 16443482301) (lf 981879282806915088))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 113254932578320) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877763674252) (lf 9150548936441364922432) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 990909030104334484) (lf 137454792966332)) (node (node (lf 94568470126730) (lf 7822194198753371848744) (lf 94568470126730) (lf 94568470126730)) (node (lf 66524816023607) (lf 107762072190996) (lf 66524816023607) (lf 66524816023607)) (lf 15101296800) (lf 3391803)) (node (node (lf 10537361547) (lf 9150593959243499175976) (lf 10537361547) (lf 10537361547)) (node (lf 614467) (lf 127554758180906) (lf 614467) (lf 614467)) (lf 7181262891) (lf 3449251)) (node (node (lf 1335331) (lf 116559910174766) (lf 1335331) (lf 1335331)) (lf 1071971074416623758) (lf 2007157) (lf 1116992774085738550))) (node (node (node (lf 106501) (lf 15033171984) (lf 106501) (lf 106501)) (node (lf 130853629116558) (lf 116562057658446) (lf 130853629116558) (lf 130853629116558)) (lf 135254360244374) (lf 3162371)) (node (node (lf 5570207763) (lf 92363808997416) (lf 5570207763) (lf 5570207763)) (node (lf 32439015923739) (lf 1507384) (lf 32439015923739) (lf 32439015923739)) (lf 7047258181) (lf 3211591)) (node (node (lf 85837127663781805736280084) (lf 1008900880973856812) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47834058006599) (lf 108864268189756) (lf 47834058006599) (lf 47834058006599)) (lf 132507057873069) (lf 1335312)) (node (node (lf 100617059360903) (lf 113254932742196) (lf 100617059360903) (lf 100617059360903)) (lf 131956429430990) (lf 16712130791) (lf 123158389325896))) (node (node (node (lf 11208417415) (lf 864776894657495068) (lf 11208417415) (lf 11208417415)) (node (lf 64324987412501) (lf 9150593983432754987092) (lf 64324987412501) (lf 64324987412501)) (lf 51133398212635) (lf 3326221)) (node (node (lf 14295408787) (lf 8855274917277769089064) (lf 14295408787) (lf 14295408787)) (node (lf 1548349) (lf 127555295051826) (lf 1548349) (lf 1548349)) (lf 16040927463) (lf 3211609)) (node (node (lf 121508719730837) (lf 8265006130714777223212) (lf 121508719730837) (lf 121508719730837)) (node (lf 5436416069) (lf 120960238452816) (lf 5436416069) (lf 5436416069)) (lf 16040943791) (lf 819747502097350696)) (node (node (lf 127555698237606) (lf 1080980466318344244) (lf 127555698237606) (lf 127555698237606)) (lf 8929206032956583854226) (lf 136905775456441) (lf 1008923977362178134))) (node (node (node (lf 13624270987) (lf 954848888547246108) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669491) (lf 120955675049996) (lf 135802102669491) (lf 135802102669491)) (lf 53332555767837) (lf 3211559)) (node (node (lf 12416376981) (lf 113260972589096) (lf 12416376981) (lf 12416376981)) (node (lf 12953559213) (lf 129755660517446) (lf 12953559213) (lf 12953559213)) (lf 136905372803303) (lf 3309929)) (node (node (lf 1269903) (lf 7896161321232462676012) (lf 1269903) (lf 1269903)) (node (lf 981897982089117834) (lf 8707908139066776682552) (lf 981897982089117834) (lf 981897982089117834)) (lf 132507124957392) (lf 1008900885470511148)) (node (node (lf 8633859947400709554314) (lf 8043645209526441345082) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 7852433429) (lf 16846250203) (lf 954855485616750608)))) (node (node (node (node (lf 1335429) (lf 100060390408208) (lf 1335429) (lf 1335429)) (node (lf 25841409253391) (lf 14362001480) (lf 25841409253391) (lf 25841409253391)) (lf 1098999269653250196) (lf 1007727)) (node (node (lf 3154255887) (lf 8855211866882985787432) (lf 3154255887) (lf 3154255887)) (node (lf 66524279119913) (lf 134150351650836) (lf 66524279119913) (lf 66524279119913)) (lf 106994141370981130044981282) (lf 3440961)) (node (node (lf 14698111123) (lf 783720897994670124) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 114361155321906) (lf 1663171) (lf 1663171)) (lf 15906726059) (lf 3359103)) (node (node (lf 1368227) (lf 864793387331960884) (lf 1368227) (lf 1368227)) (lf 62127843434569) (lf 16712114419) (lf 1008908582051905594))) (node (node (node (lf 4630618117) (lf 756690502795198492) (lf 4630618117) (lf 4630618117)) (node (lf 63225878454323) (lf 119860995244116) (lf 63225878454323) (lf 63225878454323)) (lf 8120885333) (lf 3227907)) (node (node (lf 12013707411) (lf 963862685005807656) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648939) (lf 1654858) (lf 103916399648939) (lf 103916399648939)) (lf 15906709733) (lf 3342663)) (node (node (lf 121506572230805) (lf 8264961094718503436332) (lf 121506572230805) (lf 121506572230805)) (node (lf 1035945575865442498) (lf 120958896275516) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16175177901) (lf 119857706909712)) (node (node (lf 8486285992611741450374) (lf 131948912115764) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 50033618231379) (lf 16577880247) (lf 14227767363))) (node (node (node (lf 4899282961) (lf 1080949679992504348) (lf 4899282961) (lf 4899282961)) (node (lf 64325524299797) (lf 1146892) (lf 64325524299797) (lf 64325524299797)) (lf 121510733439131) (lf 3522833)) (node (node (lf 14295408773) (lf 7896071247040891846696) (lf 14295408773) (lf 14295408773)) (node (lf 33539064504365) (lf 114361557975096) (lf 33539064504365) (lf 33539064504365)) (lf 16040911047) (lf 3277149)) (node (node (lf 8117414157133615939732) (lf 954857684640268332) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7047094345) (lf 120960372670546) (lf 7047094345) (lf 7047094345)) (lf 8855513644349823500462) (lf 11275624488)) (node (node (lf 90068884532266470469812234) (lf 7822284278442500816950) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 5704933445) (lf 136905708437688) (lf 1080987066810892384))) (node (node (node (lf 7453250302387237781643) (lf 117658213859356) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135801968418983) (lf 8117513225325939146764) (lf 135801968418983) (lf 135801968418983)) (lf 14832853205) (lf 3457325)) (node (node (lf 101165808402580) (lf 131952670539816) (lf 101165808402580) (lf 101165808402580)) (node (lf 1581121) (lf 134154378182736) (lf 1581121) (lf 1581121)) (lf 132506789388457) (lf 3309933)) (node (node (lf 2214830097) (lf 8265105209906579554348) (lf 2214830097) (lf 2214830097)) (node (lf 12322920481182758551566) (lf 9002956967253887303740) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 8255332403) (lf 105564055535668)) (node (node (lf 33538124898317) (lf 116560715481146) (lf 33538124898317) (lf 33538124898317)) (lf 64327135043605) (lf 16846332125) (lf 94561490010128)))) (node (node (node (node (lf 1335431) (lf 12885426192) (lf 1335431) (lf 1335431)) (node (lf 1360147563759845390) (lf 16643981384) (lf 1360147563759845390) (lf 1360147563759845390)) (lf 5839052823) (lf 2023663)) (node (node (lf 13892706443) (lf 783718698971414568) (lf 13892706443) (lf 13892706443)) (node (lf 136901614297257) (lf 1359910) (lf 136901614297257) (lf 136901614297257)) (lf 1876131) (lf 3547567)) (node (node (lf 8043618171440365453450) (lf 837764092583641132) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940559313576148996) (lf 108863999754296) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16846250155) (lf 10939293712)) (node (node (lf 30239724216359) (lf 1008908577555300404) (lf 30239724216359) (lf 30239724216359)) (lf 62127843434513) (lf 16712114389) (lf 954868685058244672))) (node (node (node (lf 13221666949) (lf 9150341751067296202780) (lf 13221666949) (lf 13221666949)) (node (lf 837769598262853778) (lf 119861129461846) (lf 837769598262853778) (lf 837769598262853778)) (lf 6510256201) (lf 3326211)) (node (node (lf 12013756563) (lf 7084369471799921393704) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393259) (lf 1900648) (lf 138001394393259) (lf 138001394393259)) (lf 15906676933) (lf 3260747)) (node (node (lf 88521223348365) (lf 102266124582956) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466157489704943750) (lf 115461874925636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7584211023) (lf 89620667072540)) (node (node (lf 3825541159) (lf 16107044916) (lf 3825541159) (lf 3825541159)) (lf 120410953392339) (lf 9150697582724241866934) (lf 15033983072))) (node (node (node (lf 5033271307) (lf 102265050841116) (lf 5033271307) (lf 5033271307)) (node (lf 31339772796967) (lf 108861046964236) (lf 31339772796967) (lf 31339772796967)) (lf 1126020867820241098) (lf 3375389)) (node (node (lf 1237139) (lf 9150449844055423057960) (lf 1237139) (lf 1237139)) (node (lf 35738221977629) (lf 127555966140476) (lf 35738221977629) (lf 35738221977629)) (lf 15503777959) (lf 3473761)) (node (node (lf 270363) (lf 1080958476085690412) (lf 270363) (lf 270363)) (node (lf 1663051) (lf 134155988795496) (lf 1663051) (lf 1663051)) (lf 13577380161132323209296) (lf 1116985077504344104)) (node (node (lf 102815948431499) (lf 1008906378532159542) (lf 102815948431499) (lf 102815948431499)) (lf 51132995624981) (lf 8255332443) (lf 10469212176))) (node (node (node (lf 24740957921293) (lf 6420241649148895789096) (lf 24740957921293) (lf 24740957921293)) (node (lf 1107986675685277846) (lf 107762072190996) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 123709890928797) (lf 3506479)) (node (node (lf 1269787) (lf 8855392010868080934952) (lf 1269787) (lf 1269787)) (node (lf 1441222253865304096) (lf 97867675353126) (lf 1441222253865304096) (lf 1441222253865304096)) (lf 9150666052579048063144) (lf 3457393)) (node (node (lf 6509830161) (lf 95662343880750) (lf 6509830161) (lf 6509830161)) (node (lf 114912858300559) (lf 8560226106682844512324) (lf 114912858300559) (lf 114912858300559)) (lf 16443662547) (lf 837769597188259894)) (node (node (lf 1351139265865949196) (lf 1008911876090298432) (lf 1351139265865949196) (lf 1351139265865949196)) (lf 134704470319301) (lf 16846135485) (lf 11543085072)))) (node (node (node (node (lf 1335443) (lf 123151745351696) (lf 1335443) (lf 1335443)) (node (lf 131403384938639) (lf 1117009263874179144) (lf 131403384938639) (lf 131403384938639)) (lf 135804116066455) (lf 8658034753)) (node (node (lf 927837190347636870) (lf 8855220874082240544808) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 16711688377) (lf 107763548586026) (lf 16711688377) (lf 16711688377)) (lf 1990891) (lf 3260741)) (node (node (lf 51129237020685) (lf 927836086473228332) (lf 51129237020685) (lf 51129237020685)) (node (lf 116561454579844) (lf 127555697705016) (lf 116561454579844) (lf 116561454579844)) (lf 1639371844329750628) (lf 10939170832)) (node (node (lf 96218610196615) (lf 954868679756480564) (lf 96218610196615) (lf 96218610196615)) (lf 62128917192721) (lf 2023543) (lf 1335368))) (node (node (node (lf 581639) (lf 774704902646890524) (lf 581639) (lf 581639)) (node (lf 33538930286643) (lf 131956428636256) (lf 33538930286643) (lf 33538930286643)) (lf 1549304248956272724) (lf 3293449)) (node (node (lf 29139004465171) (lf 9150404808059149271080) (lf 29139004465171) (lf 29139004465171)) (node (lf 1126003273486450858) (lf 103366038880306) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 7047274567) (lf 3490127)) (node (node (lf 121506840682637) (lf 864785691287486508) (lf 121506840682637) (lf 121506840682637)) (node (lf 5436416071) (lf 134153572876356) (lf 5436416071) (lf 5436416071)) (lf 16175194343) (lf 981874339434151964)) (node (node (lf 12349415590) (lf 1080977167783411764) (lf 12349415590) (lf 12349415590)) (lf 133605361377491) (lf 8121131065) (lf 1080977171206242382))) (node (node (node (lf 10403029131) (lf 105563585773596) (lf 10403029131) (lf 10403029131)) (node (lf 11437512781245968695318) (lf 103363488743436) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 1810525) (lf 3522845)) (node (node (lf 14429642899) (lf 963862685005971496) (lf 14429642899) (lf 14429642899)) (node (lf 12953559227) (lf 115461874925636) (lf 12953559227) (lf 12953559227)) (lf 62129453998121) (lf 3162467)) (node (node (lf 1319067) (lf 119858310889516) (lf 1319067) (lf 1319067)) (node (lf 12175328519691862294538) (lf 9002857885863061717048) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 132507057856721) (lf 864785697394393132)) (node (node (lf 129205167055019) (lf 8855446061760190873654) (lf 129205167055019) (lf 129205167055019)) (lf 7852499029) (lf 2056411) (lf 837761893560287248))) (node (node (node (lf 95118293049477) (lf 7084324435803647606824) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737953558581) (lf 127553281785876) (lf 35737953558581) (lf 35737953558581)) (lf 1843297) (lf 3424565)) (node (node (lf 3959644179) (lf 8855401018067335692328) (lf 3959644179) (lf 3959644179)) (node (lf 12953551008) (lf 101166478721066) (lf 12953551008) (lf 12953551008)) (lf 1117024664621449384) (lf 3178869)) (node (node (lf 15100813469) (lf 11677532206) (lf 15100813469) (lf 15100813469)) (node (lf 131405532717255) (lf 8560226107782356140102) (lf 131405532717255) (lf 131405532717255)) (lf 16846315731) (lf 954863187500105782)) (node (node (lf 130304812884109) (lf 123158187999296) (lf 130304812884109) (lf 130304812884109)) (lf 121510330671253) (lf 15906611389) (lf 1008900880973791248))))))
set_option maxRecDepth 524288 in
private def p23519 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fde1878bf688ef05fc23b4bdb860a2f6a190c30b06412f161858bc493cf11cc4f341e38322078a0f3c19103cd07960c881e499370c3c5c5431f86160c7a191c30b06450c76185831c86cf0c3c1b34365861e0d9245fc193117d0f0618883c08363063c0d841ad831e06b20d9c18f036507a60c881e8927b019449e4237832608da11dc19304750f2618883c887870c441e141ab831e06aa19ac30d066908e60c98238847b064c11e41eb832207aa19bc30d066d0cce1868332865f0c341974331861a0cc21b4c30f06d10dae187836a878f0c441e34ad5861e2b5263ac30d18e931c614c8c70987b064461e4c1d82fa30725efc19317bd326601a8baa977b063c5de46b9806e1ae264bc5430acd194605282310ca2030a64ac1ab036213441124c9381620342648c0dd01d91a063838680991f010c0b54bb3976608c2646c5430ac5322e06d82a301e132260bd80ec990f04240a546a18b160c643508702990b05f417f4c8383020bfa640c04318e606ba63fc4d5099a173263ec4b7064531ee0c180f298f3149429584a098ef186410f816a98eb012c26b833698e7026404a802286330c0c18c4c718b5631be06d827694cf11d4243411d95162cbc08e8a6698db0f441f383e3152131ae2ef84730c090f1618883c48dbb12bc27d465f82e61b7409386970cbd0ebe08185d9075e1122634c5e1057d319e21c842f11f9319626684fa98c714fc29e84a084e7036c1394c618c2618021e2c5830789317e083807d02953176297860296a32cfc54783d916a1316e0c180ee878b02ec1e24c5997c631342504c57861e14642504c5582be05940754c538306121a5e9cbd318a305ec0b2814e989f02c41e34c4d89aa134430c4231831a08c2625c1f5149d312618880b10789311e2f082c0988b0c441e24c4380a61b9e373863f8da218fa5d4c0db04f11b8e0c784cd035919c65d486708adb023c10b44c3898615b412d848f033618e43714c418bc20b0a61fc10902a130f628c806d03d130ee23c83aa94d7296c52f81f114d530e61118c378a96151c250431586060c5261ac81b10ca01dc4a54c338c261742618c0dd084930be0178c2a985b057c0b280ec985712ac18d46a18da21a82614c15f02ca03ca329c6d10ca5309e0c980d9016606c424d823a8cab1a8c3448654928f135c4a34c258182049a611c4af099a257a610c18505fd307e29c808f0429307617482fe983718841cf8480971f01f45c780430045306618184ab062d194633d8650982f257c30c4c158b8e1862609c1d303aa0daa33dc7090cf530460c2848881eb2b8c2548ae481e303c40b080f480a300ac18b80510c7718ec34d4c0f80560c5a606c06306cd302e1cf8393104530263458c078e2219c232cc70d0cb1301606e80f29807188429b83710aae2ea435e495f8bba176c250408b9082118c4af4087810e002c04541af831e06ba4a3c18f128d3006258859709ed2ffe0ad80a297fb177c239860697f714e42ab4bf98a72065c10b4bb1813a2ec25fbc06306d52fd62f183bd08b12fce0bc8bed17e3120434986d98db61b625f7c28517db05e417c4beb806602ac0114be981b6060414980f297cf176408182aa97cb17a45f1c53d0c3111de23b848697c317ac30c4321806e0c825efc583017608ea0aac5730942169c2ce415382a6057c0aa46df891e1b7c2914bdd848e0fbc05280c297b7131402083288c771c2c31d4bd98a8615925ebc5e10c311b7e37487090dbd2f561f6858c97a705ec0774bd1810204ac09b816a979f0ad40b546ed862e148c34ec69d0e0a1bb25e6c5b501ca09da358c6b10e121a6200ec01d00160c825e5c5590c312f262da80e508492f1e2e18618978b00d41904bc38a8215925e0c543044d2efe2ef8458976b0c3c5da4bbd899a06f4134804703612eee0748bb981ce05aa5dbc5030a452ed628c806d06d102b62f482be815702b4055816a976719ec38486fe976315341c24baf828a050c3044b9d8a9a0e225c7c12b026e01f40b580ab031e020c011812b026e2e3a335c193173918e631c866a8d5b1b443564bad8c22155c3878ba98e221bd2352c7090d6118a631486a48d730c2c35c466d8e1219b2353c6a70d651b962828ba88d8b1854301463381ba05aa316c6330d89162631686e4891713942458588975712cc5d246a78c5a1a9a5d4c6e90a452e9e35887090dd1199e3858666974b0c2c19046b98972100c19146358c6a1ae25d1c6d70c971be43254ba181be038c0114b9f81b2035c01149e78bbe042c22c49d18aca12bc2b34947809606c245fc0af047522de45b828d04fe0a2c45f48b7916e274414088d6916f0a0c14788b6928b293c55c81f3153524f60c7821903c524ee4a282d5059224ec49e8461127125165cf89e7059e2514230894693cf27a423089e6973f250c4f2c2cf13c92e76057857904752e6e0b0816502a12e560bd80db01e52b56083810b06d52af60b1816702a108fe11f8ad5172a2b6a11fcabd049608fc5644b99954e092c55d4b9584822afa56acacb157b2b541228abc96bb2d6c2a98b5c97272e4c5ca8b9794260e7c40d4b9587320e3c5144b93947e20a41cd8a149723010c5c7c04702d52e3614a80db01e12e2e01a8322971300cc0684b87879e0f7454a4a4b8052009c5254b8583ea07c452d4b8383e22a6a17ac17905e9) (q (ReplayFast.packedGroup 6 0x6ca6d5c1eb040536a603081ea9b4f146403681ea9b4b1afc351864100a518fe31f80529b4712641b4458b894a091c2c546ab8c5a1aaa6d0c09302b9162e2b5858a9b3f135c02581b29b3b14345fb4d9b89660c826ccc0130105345668a81269b2f12cc64f4d9586e62ed26c9c44b17ed364602d850706bd162e2dd83e70b15363e25c83fd171536362598b8a9b1715e411c4d8980aa01ea6c3c2a101e536162bb8d83896216726c0c145171135fe03081e29afb0d1425f803f060935ee2658334876715c405483b29af322b4142899e9aef15dc6274d758a7215526b9c3a1091135c63118ccd82ea33326b7c191031e088a6b6c4f30ac533ee2c08cfa9a4f008c6398d269ad712e45e24d69844a089c0ea81a1094133fe0498cfe8c77185c2b14315807a00ac029863b0629116608a85eb08b1359e2cb85ce8cdf19bc17c4d658b6609ea6b1c3a50911344e0bb83951a2535862d180d504c10a7614e830097d72e8421340b980c206445f540b5817202d40b54d5f82a230fc08381e89abb002400980889ab704240b54d2183ce15146904d598a9a02741c3425f81aa097a6abc2cb19870734661423f9a6e08fa6aac2ad1aa20bda655c1cd059617640818cab1aa70ab46a8c6870d19353e0308d4d8a1e079a684c2e51a11352e0bc8caa90570e2c65d8a4110560e6c50b4d498212311a6a3c4030b3935160ba8c1f0c46301c34582f89a8701dc5274d2b81fa11946124d0b8bb234aa27fc6631a1513f627e849109fd2ffe0b7864d0cba2ffa5d1cba301451a5e2a680f9013a089c34b819f03420cd41c44d418132069c1134d3b818e033c01146618cc2028a087cd3b021e08da69fc03d033534be2a68d2e9a772f7c69d82389a7b03340a74d3b8b02116269cc22d17cd0aae11682aa9a6f02bc11b4d3581ca109a699cc73044d34c61168b0c9a5f02741134d2b839a307c69582ac84bf168c12f4d2d976230f407c4cd38a6e192432686bd0df6334a695c6870ce534a601980809a4f074c112448f86e20dbc25f848f06bd309e0e880f9813a309a03cc0790c8e1a8a05fc0bf01f134962c4869a9a4700d463e4d218a320e1268fc4d3066934765cf80f29a37124c24f859c9a3317740f446d582f60542365c6cb0da9345e17b81291a2b19743494d138122028a688c52f17b1343e08281070045343606e84268cc3192c3304d0b8dea1552684c109188118d629c808f0d821af432786790dea18d236bc539011e1b4c36b8c070c961bcc31acc1f0c6a028a683c6130c0d1bc632386f09a0b1af41b74d03839a2c02680c5ad0c3133fe29d836e99fb17941608cfb8afa186267cc53b042918d60f98554891f18d42474cf7805e01ea67ac08f0a722f52679c08f014533c630a82c299df143c0f24ced819603140114c5598aa0532675c14701e111e60e682ac82ff05fc23c8486995305e46544ce980ee3382673c035063d339611082270a8e07a2671c185090d338604781cd0146307c66fcc070c913376235848699b7024c1b84cc58302331207cc0f9024d336629684a099af0e7c6544ca38a6e328a66ac09119a70dc41a2855699a3023c6664ccf8066020a666c2f70cde028a664c5391991332e0e88224999332bc663cc950aa9331614d83008caf1b2432b4cc3820617641564cc182c605a40764bff97fe04a265fc4cd035d32f625b831c997705fc2444cb98216116a65bc4d7066932d62fd840e996704542f5845a9963185c2134caf82e232b631182f68cdf193434941f785ee07dc33786909957189417b4ca98c4a2fc417b4ca781b60a8a652c0db01dd328e048836e99431bcc2ab4c958d2a1bf2640c17f090d31b62408c598db21bea615c5430449309e2a68224984714ec10b4b5198da2d42609c4b306392f465e885568cb7192c32d4c0f819a03b2601c1b9156d2fbe25784f697c706041804bdd82ba19925eac0a30aaa2f4632786fc8d4312b43504b8f8a8215825aacaab095a2aea583ca6916aa07cc58347158a86088a389c0bb0b0608f2388c009002a0342387c18f18b11c360198b8e8e1700cc5e846ed86061bb2245c4a509151c260c78c9489870624261405186060142383c18f19011c162548bd48e030e4c60146f98bba2f8a37bc0db184d1b6e0c78c228da30c0c61546bf8606303a34bc30f18250ca63128bee839f00c45ee418b8316073a182c3050651066e0c4819a86bb0c1c1ae4233831a08ca18bc303062d0c4e181831286370c0c18d43b386120eca34ac6970d2919e634b86788c9f1a5c327415d8db6057232ec6db0cb91a2636d86be8c9b1b6c32640078d12001a323c6890c8d190634486408c8b1b4432246f38df21bda33ac6f90ce919be37c866e8cff1c1c33f46cb8e1a1b2a343c70d0d0d19f6386867c8cc71c4433146378e2218da364c7110d911af638886bc8d0b1c4434246e18de61c02367c6f30d9d1ad638286b48c871c1432146c78e161b1a313c7090c4d1b0e38486c28c231c5430846658e261842331c70f0c21123e370848e82bb19940ae46618cc6057231bc66102b9001e31b80068c6318c4003462f8c5e001a315c62b000d189e3138006993f00dc1ff832286bf0c1c1af43b586120ed25c3c3e5170d31f61858c7c993b06141804b8b86162e2a62bc19118ad313e1888c4e983705dc60d4bed8c4a2fb2606c30f1819) (ReplayFast.packedGroup 6 0x86c10e8e749d833ab47428bce856302dc15882369d7f01141994ebd8a26079a12fc22d04bd3aee483843112013876034816a940b185c6868e1d090d280e4fd842d140927d650389f50876280a70ec4cf1c393ae662681b29d6f08f413d4eb586220c2c2024eb39d22102a758c19103261e6473087889d5f034c13d4ead8a260792672c01301323392755c46b19c53aa616b8d2a9d4f065c6b04e57899e395a752c4c709f129e629f85410c2e3a1c06e8e93084e318c00b8332867f39f419f8a789cf3060c29f85410c2e34342438e1d9cf2387274fc18f037d16161df858497eb126c24f854e907711bc5fa4839907620e416689168e1f185430b8c630e1e06440c98e9e90770b5c164883a81c309dc13a80e1035d3a8e08881e69d3f3a7c13d4ea187721092612c0fb05a2309274fc16505893a762c986009d37144c7014e998e262f22708c4c709e915262848532853b15247084185830a0a72745ce8b12a22564217894e9d2f3a4c2504e95884a108407183329d270c4418684209d23064c188858309413a3e14688789d1b3a344b9843112e13a3621e843512dd3a2e7458435085a25b2745c967087625c2270c4db09c2223a744c5770b393a1e1dc8c309c3b185c19783331862324400a8e1d07ea04bc06847d582e61f5273dc4271cf61082742c06503cd3a0e4a58961071a256a740c473197139fe1c8895a9c93006400a809e9c67039413d4a7f88fe38ca1a2ca7f068a29e2579ce4919c9197e32f8480958f18744844a7f94fe2b1c5794e7d95de29ec1238ac4958f091c5634e7b81be0f1a73cc00906652fc63128bf105e939de34082609ceb393c0b54e73816e05aa738c115021a0f1a13cc0e504f139be40689bf872226fa736c1491c19397605b8e5c9cd702d41e34e69866602641104e679cbe012c2a68e1e9cb726fc406839513952ba602381b0958712c472d4a7995d229e41238ac29ccb018c0424e638e2609ea730c1150589397e02581ae9c9302547244e478c2a391a727c1671c9e088272ec2b10479392e30b85d09263392c498827f1291396e2e784fc8d5b0a6c14f84fc8cd319a43568bda9cb300cc0764add86860d2c56e4e5786f2012c1994e558d1e1a046b04e53874a39460c184889c9f0ad40348ce49c9b0ad40f44e4b85060a344944e4980c20882723c4750c0139162a683a69c8705240434e41816a0f2271fc6170b950dd61ba8bb4831b015c0c64e3d816608ea692cd25062d38ee00981e699ab086c0f2470d831e1c32316c39d19a906360c6862c9a4f35bc6934d69986e35a2669c38f19a51bb625586ec96eb05d45ba4db58a7236d2664c623199133460ba8cd086370f8c18d4e21898e388271cc0b71c292e8e0bb8ba28253118c094458b848e162a71bc4ab176d38d60ba8cf299af05dc66b4b7f81c22dfa617c18318090c0e1818c2e85eb189417a4d4f83fa353a6bbc3fb1aed37ee2538dfa9c67239c1ca88ec863712b418d4e3188960daa717cce503c538b605580d09a6b16d469a4e2b898e132430c4e2980c201741124e278032003409f8082981f05ec6074e2580920cc2711c16502c20532710c509095e128270fc4cf0665387630b80e3084e386e022816a9453386c41383911451386e1cd838d104528fe51f839b073220a251fc827073a28fa5bfc1a304f12dde0dd8ab696eb0bc4604856c96e72dcc5bf834516e92dce5bf8b7516fe0d4c5b94b7596ea2dda5bfc347069a0cf45bf4b7586a60cfc5ba4e19989a385e5c881b09c2b33ec11e484d85920b344264251845a0942709c51900da11cc1b54cd58a6e1a4c34886890de63352708c54509412e8e047839f1746306a5f9c62517e50dc604883970a6e0dc2707c06103d1383630a86009af314dc6f4412981fa04a2093c173024d04a60b98128846315ac1184bb388260eca4c6c8f3086623d2246cd7913190ed622183b50919162e052856b1766162a705c2e50c09382605780d0971712e45c54e07828634a26d9c24d1b6538160fe80610109380e03081e6945f050c5c443d587aa28ba700c4b7178937fe11d82c49bfb00640684dfb869a1afa6fcc50f03d118b61838df9015218b263ec03718f937e622182329bef15e46fac0af0479374e131866a8c6315e46e9462d8c5a18c2317c62f0d6a0d726f9c47b10e137c60a486029bdf15e411e4cf9855e0bb262cc09319f1190e62c84808c7b190c31e4ded8c4614dc0ba83971bd7328417c4de98c420e7c60d8c5998b2155a6f3c62305e5328665086909bcb02c41e14de38a1a0d926f0c1ff010d0c060c0829f060132de0258cb69a4b34942714ddf89f213ec2a08c149b7f13346e7448d80ae36fa1dac48d0769377626583329bb7177c22b4a2f888628ba381c50f0a65194e32987030b19376628683689baf14641b54dd585d6082a6e9c2af04793746172823c86bb015c281835c9b9f098c0d846678cce18aa6e6c2630475372e06e84229b93124c24883730666004c1b440898032022268bc019010915c60b88d16846702a42b883b4800b00141194dc7802602126e2c00d0032020a6e1c019046d370624f82389b7f110c1af46e78dce138a6dec07b0de22eda6ddc577188936e610582010a1e07aa6dbc6411b5d36d66ba86710ad936ce2de89b89b6315dc05883fb188936be01f80529b5b08e411b849b002a))) (q (ReplayFast.packedGroup 6 0x2747bc43af88ca34ac32b83ae8b3316a421045918b321644250454b8a9618627d6cc630acd3eae265832e9f5303746444fa7853e0bf27d2c57718613e8e25c831c9f43060c6b94f9f877e16b474a4f9d871639427cdc16708b93e662ef845c8bc7178c2f384a09f2f15041c24f95806e0c8a7c9c4c90b5a12827c8c03500c6020a7c7c32108113e3624c85329f170ffc7044f8987ea313a07fc5a9186101663368059031603fc313435f8a060d7a7c3c62109013e161cf839713792fc60bc8bf09dbb3b74509839514153e0e7568da707093e062c7859505393dfe2d5861899b3149c66c4f098a863c226ebc06d1bad3de60258f789efb13b427384a09a2f003468b4f7b972206ca7bcc4d706653dde2d884269eeb0adc68c4f738a862f047b0cf6104453dc624c849309f53dbe67d82389edb0b9c6104f6b802602540d88bc09ed307e40434f678afe15ec30c4f658b5a18642bf84289ec702541124f61812a07a2193ca0d144e0c9c5164ebf9bba132c75f804b17813d7e26681b09ebb0a7c43a4f5b977a03b22bac5750ae618627acc1bd18c93d5e2f082c49847024c6114f558a76065c2b64f53895e13d27a8c5a70b4a1282766c5291d99398e2da8e629e9f0a645d44f4d88ea12127a5c5a90b953d261d085410acd2fee2cb85ca97f3137430d808f17f619c45fc4f478b1e172a20dc41b00920cd27a2c5a9084d3d0e25681cf0ad6194a59fcb5307ba2cfa7a0c32f1d263cfe26986189e7b38ac27a4f2f9e5e13f279dc4cd037d3ce6616814c9e6f32dc113854d1d2537b606580c518e605ac0838cec929b24fc4ac895711021fd46f6894c8453063c1144e6f9cde3cd4401838f100d3cd61ce8397134d39be73789ae9e6705d47864f3182ea0bda777c61b1ddd19be33780a29e5f06fc26684f493cb27947978921059224e2797c2d5059626524f2c94313ca267a796c49b1d7d0fa61f48b3916a60fbc5454ded89ba37b2795c3971ae13ca619a804507093c9e01b831e9e4b14541b24f2388f61822790c2e719053c7e30a85629e3b185478a85629d333a645e64e6381ca34d45e48e5f1cc53c6e30985ca9e33184c2f785ca9aab18542b2421589da139c4af415981b609ea0abc2cb039a188c29c8157042a05640ad8d5482af19cc60386870d160ab40ab8cac9e2f316467f86890ced3c5627484ef12bd331e3118cc705e53c2627985668c8718840b986429e07047c0918a8496af0c345ab4cab82f232aa77ac51d1de93a862d68ea099b714ec66d4cd58a26335218dc02b06353a062ef8e809d0f16b474342798b6a09e272fc4d71cbd35261728d4894472c7c58a833b162d28867818a21144a10ac5114ebb9e1227664ec828905222732733c4d11ccd2d965b28eba93b3276414289fa9c3f0de470f4eff8ab23bfa5abc4cf09410c4e34e831295b316fc2e08b5694a7294c56c4a219e0610e45104f13898e12cc27c4f03943a287c2198a18970b3c0c1f183e5151d2446496819712212a7e52a81f3153d294e5c28a52953b14441b24a53953a294a2a7c4c70a9d239e257853287d7239c47743e987d62a3c1f48a8687d70fb41f58b3e9e2313440d64c6d8c4231b42aa4f099192239414388b895473c247764a5994b207cc5514a9d83e607d454e48cb91962fcc47648e791da0e4c4734f0f9192220416c88309e1b3c246564f0b963e0d3458a4f09992a19d2783c3d307c22e0254ac3e707be0f4454a4ad1896e152254cca9903722b42578c4ab094e2bc2782c4d1035d3c0e59f83e7150d300e6018a96811300340444f0186a20d2c59a4eff898e3bf625784f8944310bc5104efb9df62d241a68b349df70d4c1a38b3a9d772394470843311bd2d9675d8435087a23f25b0cb61069a2d9277cc8e511ba10e44704667814e199a77bc03f007a2bf2770c5831dc13bd625580f4867b2c5419e8b1697072e0c5544ef386aa0d2c59d4b8397062ae2584c1ef170a2c22650c623194232ba778c0b507853bbe26d8556824f03f423181269ddb188c17c45bd94d216f453646758c461552130c2d905e1084e13086750425049632e81249dd732546564ea398d23a8c6234ee98176102a76bc1830c2e3b5a773c2eb17f93a5e7438e9680df05940b4806f173d27ae28981eb13d601940b54ee588de18021c6c807071a200a3e9c23700321f4a65cc1910401066e020819a8fa708dc00a8ee48d070b5c16487d288db11b465c46758cea1a0a766c5310941323e7668c8f03653b9604f8e729dc7036c63d4ee181760f1a76fc46b0c013b76514881a9db7036c7664ed99b320cca76bcd0d06f2122276ac0b108093b4e3898df7080d3b46007801b010536660048d989d9f371411e4e9d8c2a3a724f0c2d113c139ce0598e7293d701a476549a3899e0cda431c5790475213e42789a313d60b444314ecd808e3b125b5c35506962daa765c51303d5286e231846714353b262588e109d27133c197467d8cfa1a325f5ce9317d53ace2bc8eb29d8f064410247a98f523b1c76484330f491ea63d487d09d9310f47634a03851a27624fac9f5140610d421789f28f531f2421887a89d8f1f1c21a87a69413081c16081ea940f28242188a06933313440e1485b8b363832427c85b109e0b344cc485b85ae0b2442d4ec58c2a3ae2761c51106d1017e02f805d02d529fe53f87e49ceb) (q (ReplayFast.packedGroup 6 0x5e465c820300e240fa81ec01f001e0c440684eaf81820c443954c099a96302410b4a5b8c421dd239bca5b0e6d1e4e0c9818f0c4a352c349868b02ba3abc331473783260644634873715511dde0c9819118d21e2a338c5390c42307c338830c84eb1ddc13a87928ceb1a4437986930c9a08a40c88675207a38d25acc2c916b115b63458c070d26023c0ba856d04ba05725acc27f16b109d60c9818f052e09d2824c19316193abe2cf8eae9a7b042c0bd8d3ca07f14743e1503d8a3a01c4104500b8326063c8054bdd80e240f25e8c2d50ed91cde39b8bd10eba0b6c39c4bd1859e0b4439a47378eb21db416987368e930a2c16487488f0303747a2476b831e300a399c6210a6e2f4468942298e661dac114903f208e0e9a12dc4270f010966154825904b62f72823c18f03221c52399c76b031e064438a8732a0873d5c17647bf8b3e09ea399c76b0452411c55890430e660e543df5047a07e1f3c5589043a07e1dac114904720861cc2823d03f0ed608a41cf83970f79411666b8ca920870e4c394504187921022316c1750c4618b2114c09d0a9a08a281fc76b031e34bc0c887150442358e0b18d62a07b14747634ed18a5e3b44763503b832606441718c68a07306440c54a918326064416f8c688fd7045454847e98fda1fa421987ea9c07145c7015037828a40d60318cce98cf156c2ba498d98ce2632819c4a7156d40c64e2839f101140be7eb8a8aa0430e7c3fb4fc5935a2fcc4cd4eb59e4e03b2753c5df189d3966601874e9bd7300c46c4da59cb2020a67ac0110bca17a47be4c259d8e3f125bdc02b0dd92de61f183d116f104861ef83dd079a2dea08ec12102392dbe28a836a952705cc0b8816f10312a460c981910bd60b12537c17102de1c9252dced119711f463118dea8c5b18b477647cd895a0c623e3c1770f870e7c67a47c183f23dd23d4c46718491e9e27985cc8f4701dc0e68a5a8f431854302474380563692358c07714dd11962f082e318b90c3e3098604861b0e7c2aa430b8a82158a010c47b0819004618687a70f521ac43d08c530f861e8c3a1802100220c3c3e6846506151e9e3d387c08f8b0a0475347a98f423ad23d3c7a90623060c533430b81a21e8418583110f4b2e1c54983d316f11e8e3e387a119021e943d08c810f4e1e8464087c70f451f063d087c10f8a2a442178c530fa12a4662987c28f8f1e841858311205d1f063d087c118a61f1a3e4c3cd1521071615084f303891f1621584330f891f063e084390f911ede1f18b368f670a8407847b18c46155a3d0c7b70f661e8421684750f612db65b783cf16d91e9e810842b0f4d1e8e3e184310f451ece18687b28f4b1f0481087a49e63345479847b7861a1edc358c7b308621e82346c5ab0b9d196632c868d05e115c603b857084eb16ac13a435d8d620d72817c0cd080d40b620585fd080d3ede2d58fb6a057184c2e744c581b60a6463d419b898a066a814c5cd204f184c3014ddb8a3a251232dc26b036104a632d812885f705244a2417d82fa0ba417d430f861e0c446ed502585ce082a75ac5971d69408e2d585d0861b0c341888dcaa0430c4421b843b085a1f4407f87c69b5702746d5501f8a820e0280ecd1319be31625cec09d173935466a88be6a037124424d84e71f6531fe2d5827518fe038280cc57f0781405e14c8ca4a02b251c6974e8f90fe3a3c448501382f6356a77ccef92026241c21d88f4a02710f421b88f8a023177c5fd83c6959328fc46c4a8195922a041228a729593090c1278ac8a01f17cc30c500d9ece0f1a805c29304e5197e0b984630cbd402628b82b703d5401e284850b0c312bc62f685f3081d0eee05d8bc881bf0eec06f8ff095c715dc1e34ae195e22b8c2518ae0a00b163c2ca84a0a00705ec6f680eea00334bc5da4901887210ac4804fff8a2e0b027fec44b08153fde2878ff68c4f127c3134d25894e13046924ffb841601841014ff98c2e159a0c5c52f04050016152800503153fde6fc81e500ca089a7fac5a90ba13fce5a683e316693fc62d484248d9703f43654fef82e6118c24049898a1e07f47074289851226227f6cd730742058c1c2850d17852c2606d8ae894d70b1c5848a6a9897312c55c4e338b6a38ca313c1d518710ec601f83090c52189c1d88d7c88a31454228836a9fd713b47a84fe99bae03e41b34fe780ce0ddc1b34fe58936125427a4fe383621b8c02182249b930ffc7934da39b920dcc5d280090016368c1994fe189722e927efc44b078d3d3e2d58f4e9f0f119c5f94f8385360bf2657c2cd195d1b2e0b984631f0e1b2c22441e383c6025c7c14fdd80ae048c03d4fdb8936125427d4b59845a2d6217fc2e705fd3f661fe8b0b89720c8a57fcaff16160a945894fd787c20f7c5474f2b81223caa6a9c2cd195e03ec6a94fd585b6297a7e9c2e705f93f461238aba9f9f0274735cf671cd53f360f18e1d80ca3872674c16f19d13f2e22683c09f9314341b54fc789d613c42504fc583223f0e4a287609f8302c421244f78932124c27b4fbf893a125c27b4fbd8932124c27a4229832208a27ddcd351cbe09e27dcc5430c313ede27982970ba13ed625984cb09f53ece6318562953f2a7c5714fb19d9a180a781c285032e2be235fc5050a4504867818a4d0242297a03cc0790d7d3ebe2098d7c9a57060c07646579cbe) (ReplayFast.packedGroup 6 0x14e40c582c703220bac0cd8f331ae214740388fc2845f04a4003818b04521c64394873105d20b94175819b0e461c740e681571e2e17542ec835708da1cba094c007025215b439487310e460ab438e8717023208a429c818b058e064c0c382e714de1c9438f903d1942188c66482f71d5e128c349868b0d12301c67f8cdb18b2141c25f86df045e29ca156c0fb0452062c16381cd18b219cc60386870d160ab465785d90e4a3aac397456d800e04a42b6816f0452023c30580a30c92301c60f82290ec207343c5460b80ee1d822b6c18b05ce001c08c84790f361dbc81e8a7101820c443cb44798452023c29c818b058e11e229dcfbf0ed511e67998bdd1ae104a681d8229000e040408c853903160b1c00d800f010204a416f875f1e6614746124129800e040403b801b0232003c0408a4e820304640c582c70452006c0c8800f05c60b7c040871d0e4a376c66440078202001c81d878a800f11e408080071d8e15b43da873b02ee062c1638229025214ec03b8cf30c961a446a587890bc23ac2094c18b058e118c0948ca90ebd15b60808a910f1514ee3ae87eb0ec904a60bb818b058e08a403b812919e511e608080071d8e062c38c87310e461fac397846305be062c1638ca90e49040608080071da21ee2080c101000e3b1c0c582c704521c6439487310e3a05cc07d81cd1e2e31641ab86770ce61b643448da10d0e336c23c860b0baa1764240872f08be119c20b84570e560edc3964101800e3b1c11481010f7a1d9c3a081cd02de01dc62c8cdf19e5040600d8007001e0204080822903221cf43d1876282031d8411481cd203a01dc39d400783160ba43dc8ec703160b1c11480070e521cc43928d4b0d261a2467f835700f7062c11482e505d63a04391871d19561cba003c18b0452066c00387bd05ca0bac3c78767039a3c5c62c83570ce63a043438d570f95001e3d5822903160b1c3128cd11a961a4c013868b180e1a2465481190a7633fc66d8c591846015c00384451b6e01ea003c343007e0c1c0c582c71a961a54345862502ee08a404781870c2210545ed86af0d52001c35a8d910202118431b87930ada034c607877e8337062c16382290f2a0b9417587890ebe073478b8c5906ae19cc740868719861e6203dc02700e208a40c7819119fe336c62c8c2300b6364435d86390c8e066c03d8c031562157c4a24db799fe336c62c8f55068636446db86ba9d8f1ee40bf801b001e3b1c79f800f003602046124f3f83163c762ff8c529d8f14bc0418ec69e2b1efc0764f07935626b421589a89c37012470d43bd8b260ef42024eed80ee3332772cc7302993416036851903cd1836051860d1a0a192276ecd9d06d614543034adb82f6329255fcadb048e2afa69ec09b004511c62388d3c9daf01fc03e87b09d9b397c5d88f789b0b0fec6c24ec1806a0212759c49d092e13ea754c4ed19ea178c08b4e758bbe180a710c4a10df213d26f6c2eb02a519a6334819a9ad313340c784b1178e15d428b84a09a77133c79f40118022400a699c0112009349e0088ecc9a3b004480d4d0f802234ca685c0111fd5189e00886269a0700447e3459180221642676c0111f61178e00885e299b300447c94cb980223eca647c0111f5931e60088f1c98e700446874c6380223c5210ac011042930e60088f50986f00446f64c1780223e025eac0111ef92f460088cd89743004468e406f802201ba14ec01105391c3e008870e973f00447104b798022349a580c0111ad1296e0088cec9453004469d40b9802202e2502c011186d1c1e008870692bf004463c47cf8022318a3e3c01118711c36008870c8db7004436d47c38022305a0aac01102a91f06008895e8f7f00445cf47b180222e82011c0110045128600884a08f532ed47f48a9d1ec51e767e88aa48a3f125428f479182e61ea23bbc3df16f11dd629c87b08ee7126c7cf476d8bbe3b923b4ca291db90a9e73a82a68553060c154457f8afe3f2a3acc1751dd91d262d28f468e6f01843e04675802208341148c728a3f126c75942a99dae2812153c5131d8109d61f38f0684b31344647421182e23aa20dbca97036e2a9a107c4ab0a3d062e114819104ea1ddc681820f0322062c3b0420f8e6e307410741038206342a107c1910cea080c28e82010e4e1cdc107817702ea412a107c18f04ea2bec0c88b01209201c439b820f04221884311904a84231cdc3ce862502fe1f3a107c229041e1ddc1548211054e09d439b82590e921e743c28cd10f260e2c65d87ce8e931cdc11487c317aa0e2c65d87b48ceb09d482486750eee08a40c9818f03221c743b4875f011e14e40ba8623195a2c0457d868b054e0aa431b82590cc6034c3df875a8ceb1ddc13a82290322340a13ac2750e9219d416582c920721d6233ac6750e9209d481c875f059e1dba3a4c6750326064463482750f1240e45e8875c84eb1cdc60e82748ceb307439b42758e6e05fc3e382290ee61d243e38193032231a411487230f221db43c781750a720b541cf875d0cea3bb4146827f04e91d263e38193032231a411487750e461e443b6878f02ea14e416a8749073e1d7433a8eec8eeb1f1c114877383220b2c16487730e3e1d643ba8a5b207d1f1e39b8193032231a411487890e4a1dbc3ce82cf0ebe32e410180710a3a05fc3cd86210f8d412e0bf879aa07f)))) (q (q (ReplayFast.packedGroup 6 0xf8c003831a8cc705fc043466197ea2e7a324c5590c91197e72585668cb3017c0424655989a1282327c5d10ba612d461c4649831613a42578cfd0941191e639816a8c8b1f04300463f849a2aea31cc931122a246414389b88c6f34342b646358c2e1592308c11702d5182e3d884228bb316a474a435986b226e21dac59107690e361c6880a8baf33ec11d459f97523d3c26484fa802f005400b801309ce3aa222ac4550c3116362f1845a8b13177c08b45839c5613ea29dc53b123515be67a861886b30d6421e8435139107ce52b8ae703e62a822b6ce8d12b2254421989548aab173c2d2823a8a77249c21889228a4715047524507883e347a282c3f71f4513fe06d816a89cb0a8477144c3957e29d2254ccd917d50d861b085e71f360e2224bc1dd022233c4112448f843205aa245c2af0e25113e20c844d089e186470d8e1e89030dcc63a44798176160c6e64079805601e20e7c3ef039e19543e6446d9c5a04ac0b5446988023602224c21b1d95111e534834d14c1111645b88a113720a1c452425784ae23e2108c17105ae1964108441782f6315220acf671c810ed661c85ce8763386c199435f9a0a32ca1adc49b092a13e21acc9ad086626aa1a8c431148901460508050868303f432f4305887210bc4e442f7938a10cc4e042ad886626e2139c49b0b3909760de8dbe84b700640f442178686085a12bc901120d091e35286c30769085e20982170d560eca117c4cd09f1085e2098bda80f3028403c41c5848e3d0a0cdc4351485022e0458960830f127c24a853282e700246e3415d89e60722094c3c70aee176c302411b863e0c740048491066504062a68fce80f7397c69a40058ad612a4282858d0dfe19b433d800480b3025c04d8a28800f1a7c34d86e10b12122a000c771031e00040038eb31cb1001e000819318e2046c003874f0452065c027877a800f08a438d81970e410006003818f038a1eec00380010f3e10f41a8807b1561006e2d485ce800f001c00d80590a761c6a02cc18f0386006c24b849d09e9006e0038229032631c4390811b0036065c55382a10e35001e0c9818f000e040402c878704e60a5429d875680b30574003818b058e08a40c9818f00b209cc13e82951f7e1dac3a5875502ea0bc429c86910e9a1bcc1ce8eee80b30574003805902510576080900b0ef9040608082290236065c00d8aa705361d3a00dc11b0326006a080c2550452046c0cb810082530a8c45b8aa68203046c02c874d02020e743aa405980b2001e00382a11d3d006e12b8aa4800f0c0408d819318e208a4080838b1ca2001c0cb801b0f090406114808f03160b1c09481970ef21e140ba81010a7211e46a28aa31ae207cc3ad41298452023c0c582c70e961d540ba81010a7211e46a28aa31ae207cc3a2411b831e2a5a080c28b04fe1d1a03dc3a10f69016e1d5838680b3125c0c7849d09ea070a00dc39f0f05001e3aa871b073e1d4a000c72700021eac1c8879e8003062c1638229000e14e4094807b011e01040008f331ae2352c604868b0d22301c3798c1f0eea009c01e850503e6006a020c177011e188429c86c10d7a18d433c864f0dea307c10b80a31aea155c01e80270a0a006e25183550372148c31f86ee8003001c03d811b025205dc11486210a72328c1b8801b02ba00046368445088e0402000c22902e60d641ad8307030e000460d8ba31af21b4c013803f094612fc36485230dbe1ba42eb805907621122000c22902e6118c2228447008205dc114808f064a188411485390326063c0008557175a1bec37a859f082a368460380d300b6085a000c4d9094612fc1a0876b176e1ba437786eb0c5219142c48d8909ca0004219830482e70d6c3108539183e407433b8c070db21bd47f78d750aae009c2518dbc82bb04a403d8177000e188423f85510452064436b8481088a111c020807102020e9c52c4101864a08a429c8193031e36d42aa84ff0df6167c20a8da101a6016e12e827b04b501060bb8229011e188429c8d130e6619843248cd309b2105c60386630ed6085c12e8668803701ec003811b06e2328c09481770452023c3108539020219dc37d8c1f042e35d42ab84c109b2128c00d8d9101021adc35986d70d9e16241a084810ed611a421c84e4803708a404785390cee085c1b88041183e328c02d86210df635d42ab84a3060e006c040c6bf174e364200dc119045214e431086fb0aae128c26c85050cee085c0c9801b030e003c0f681f30102123c528876b0ade130c332411b831608a43ca82e705d20b7c3b1873d19d21e32080c1770452023c0c5864d014604043ca82e705d21d8c03b873c820305dc047864d0146188436c848119460dc402b83430202105c215815d023611a436686a506be36443384101811e14e408086f5180e307c10b8d910d4e2f6a080c5391aea155c1af86a71af901ee00381290c42062c114872900f61c9417482e705be1c6438e87230e3e05cc07d81cd18b219dc36c865d0d1236847f7879119b6034c20b872f0e560c9439683b7084501ee39481290452001c29c818b058e41146a581791e1a1a4c34586910d12301c3798cff18b21dd41ab84a300f61c6408084630e4636440e686a50dc904a6114822f000e04a40c582c703360ba417382df0e821cd439c81031d561cfa0cdc22f02521cec114808f000e) (q (ReplayFast.packedGroup 6 0x29c41f38aba984b258c8108960967f34144a249f393e623721efcb3f07c60f7c59c4b539fae40bc1f38b52983f1ad40f74c1b895e13e424c88e695b32b6458f85bb1645302e14e838698132814113402d94c200b45434bfb805e293a5eecd4116f12f6e03680228e8312d43a041cf966a2c3c5a681cf15112f3e0e78aa4976f28d447484dd14652eb62488f8c974f06a425042338d8608ca2d9c5af0b662f4431d434782c2052a003c34d000d01e61a3807880a30d1c0284ba3868636ba5bbc2d91dd91cce06d8eb6800b0914002439387261cca5afc5db16bd20e60bd8c36857f20e416a82be8e37086438d46618ab219820e7c031039d01061cf8040877b11bc1de4b019ade343a313c4930c4d1f1e29e8fec87df411c63c41c587de071228fc49f0a3d15160008b00892f00043e343618a8a0d8204ac095092d1aee1cb8ca283f707ec35d4b7188960fc4249836b003212541e34b638a56149400084a096c305bc7984b5f8c264042186c621061915c616c8570875f0b441d74b5b82f63ce253fca7f11d92cf65e681a91d211d3e000874e95fb366410249f3930627cc78189d48bcb179427d40178aba005c30c41eb840a1e6c0f54af593d227c2573c013035d1e6e10282af041516362ac84cd0f35117622e83f10b19280e171871320591ace359827f14052b5e52089b5051a27fa55fcf670849291e17181ea93d310f4500419b8336291a4d0c019022237fa327c5270c9d1ed63da89f0932f03743dd48598c761742426c859109a268416889e8909b213416b899690b3218442688589547182473a847c954310ec5204a919d96004c7624a758f621092521ca4318611d3e3e7874e84b309640e14a73831608542e48c5c94df11fc5108351886e10f41a84a6b927e2564146891a94b3318c30c495f8a56257c3e08d0094af178c3e78618834b063c0d245b18b621862529cc3917f529462a18f10948b15b431b8a438c2616c250ecc390e5617b430c4949851e0a444a44a1b80d60d9a4e8cb91035d27361598e14908f211c71f492f925e065c48949c997ca2f524b9c5751b0522de45b89c912aa10ec4b949c9886e10e44ac429185160a444dc49ab8e92165c5fd86130b4e257c301498d8bc2180a4b8c6150c0d25be56581bb15ad0bce30f82f28e5f184c3974931926225c44b9842f12dd25c64c6842b12e124c64b6893112d514862bc87ce862712ac1898520920310cc7dd888890b7216c4804923989a06b2156c927055a248a4c6c439126310cc4b349019d3a1f3a45bc94f12da10f44b548a19a761c8a423c5911f4501ee03d8e32908b033463e45618c2a1582169c31b0db90b2e1698846857f0b2c16c8844821b0b0c08685d7057d1d463b587508fd73fe42e547cd881e28823e5c46314251ef65bb8aa68f4723643d1897e8f73283c3dc8a168f773d947bb84a08f7310cc50947b592fe236478189d2851322dc14447ab831634cc30143378092037419b435396c20d4c1a38b628f47065c4e940ef8f7e008c05580ee8f3f145c0f2479b89421b5c67d80e08f33145c30c47979c7e158a3cac8a7119209fc45c477d8ac614f43be479391be237421588e08f23004c0d544459c663de469a4289888a26e414882888f1f284c65489f08f1b29ac529478b899216da3c4cf6b03c906960d2878683df2aa452781ef15351e1e292852b0f821c5a3c2cc4b15511e0e29e8d328eff13cc15081c88efb14fc6998e3e8ef728444bf8a1313e232ac4f647798a56323a3b8cf7703651dbe2fa8eb8897f129c2518b3c897b12f426084bf06662bf23b3c03114e11d8613b87610c2e27423b2ca3117e627f23b1c05f1c0d1d8636b82768ebf1b5c637475d82d22ef4113475b99c62d923abc4ed09ce171c3e1406980d239323aac32101e11d4e20c86188e9f146c25047478e8e06fa2f4c06903d117966328d64895b12b477a8af4858b0b142f285e88e97018c1c44747899a3dea3a2c5751ece102a3a0d0070a651cfe25785f51e791cf610d81be8e73185c2e743bb87762f3239ac4cb1eed1cc630c86e997ca1ba2397c51b19b11ca630987288e5b2f3c7e6472b9872172a392c7250c3117062e08ab6856f145c15b47298a361b5a2f5c5eb1cc11c9e0a180f08e4b34ec19a85ad12bd0ade15b81e48e47386c19a409f8032027a12bc98d04ad1c865c881aa8e3f31347bd471d8bee186238dc1631d0a12647bd47198a4a14ac2fa87178dae186237ac613056609da377c223044a010c3754229808606c2106c543041a08a461c86188dd731340d846e98bca12822d8cd010b621282372c16902c603ca2f4c5e9094116162f185848dc302d462246df9a760cca36cc2ed0bae3d5a36bc5b30b5e1282369c5150c311b3e2e286188d9b3fdc11146c98a1e128235fc21b06351af6605880a8d770ad435bc0691bf11ad62fa86188d67273414189fa831b00f40c646a598c6181a283c0490a0d194e35285c10b7e2dc2061c65301851abe2ed84a08d57287450d88668d5330e42e646a79c9635b2352cb5f0b762d6a32dc4d50cb51a7e67d826f200e128234dcf9908f91a1e0b38163029d19e630985cc8cef04fc099816a8173018405c8d288ce740c44e3466d81f20e9a05cc0610e1604dc02380b88cd305ec31946558a56319c2f686548ccb086c26684f5063730e43e140078b76) (ReplayFast.packedGroup 6 0x241c3f688f911ae20dc484846705b2335a2dfc6e50e1603c22abc5570a82016c2b145078a0e0e222abc05b0c7617445f1853b0aae3de43f4455797523a7a27bc40307fe18021c9c66912a9048e06e8d351eee06c202dc4f71836016a050c4af0a1e30e42e785ed1c5634ca02dc4f70142136429d8c2900b60c041c980f90b7e2514446888f0fb621fc43b839f02ee14e43ba8de90df61bf422f864d0d2a38d465682c702461b54416439381420c0402d84f709b214ec2df894507d6223444787db110a21fc1c9862102ee14dc0488d79004e155c38086fb0dfa1a2434a86bb195a2e8c31e8fdc8b7f016c078853b010e050c5c188828727223c3ed83931109016e37280a109ee16fc29d88db0922124c5ed883500b60cd479b8e3a91b7028427b81910a7620d446d8d050a3234bc2a684cd0635236e29d80a109ee1b9441a8bdb09f2132c1c4483587d61e0e1d38ab0868323fc41a834111f51b760c88dc68db31b6447e842d11e91b66218843711e516fe27b80a101ba16a439a84f90962173a27bc0a101e21b9429d8c2909da139c38789010dba157c2ac878309ee00042ac85bf0602157c27381ef15621da41c383351d5e00540bd86d88f0700cc7328e01070a3c043f188db11c20e5455846dd81e2028427684e70e1e14ec36e87829203000463885ab0b9e37dc2bc89c88f07139c3c18901128a13da3c1c0010f061ce2480cc990002139c2768087019a050c0a28dc717060f7c443470f800203c406e85a91fe2006c2bb8a571aed1b7629d80a10dba2364476843111d51b7600080dd1fe2006c720857717a913de446888908622202050c70f09ee1b74372853b185602847dd8b6481432f8c387855f01e214ec4808955010e02824aac0cd04ad2406000870f0ab21d8606e873512bd1c3e27e86dd0dca14ec615870f0ec22514446890111211d863878b95010d1b7629d87610dba132426587e99a1a2d923b0c0f10dca1c2c29d870f16ca2e545f1853b179a3aac44140a18512297458d80a10fd11c3e5f18e9e8e17064401980610f7e1c2a350c43311110a0e47288b90506229a2c6c8af137210cc459453b8f7a1d840db818f099a2c2407981630a7612bc77f84f90b7e30ac72d8ca10b1916fe2878eb28a7706dc26687610a762f6c27c84b1205616fc7bf8e5a8b7f1d8407881b7099a14ec27c84b1205612cc5ed8301161203cc0bd81630b7202e42df8f7f036e133427c84b30ec20c040ca89471bb62b744aa45bf836e3aac5538abb0b7e251c350453b81e206dc2668b0901e6058c0c7876109da14ec61581ad18e216ac2e78df70af21c3c2b7453b8ec214ec6ae8ec70ec203c40db84cd161203cc0b184ed031e159475b8d690096173c2d28c5707120e8a6aec0f1036e133458480f302f6058c6ae84ed031e0c047558c710dc6150c754453b81e206dc2668b0901e605ec0b18d5d0ec21e1429d8ec78aba150472ace83156114ee0c78d692056006c2e78f7f1a161b8c0ef823f0a75255649f8955125625441428e5506513ade7af8cd318e240ac67a8df69d6713b42738d0b1b8e173a758c45f17e53abe2658722868318841a04bdb8e7212c475247618ec21ef24ecc29113f60a3c4cd476181e213f40db84cd18ca2c2436e84b1096603cc0b1817b030235743b0855d13b216fc2b68bcd0b6a2f247dd86190e260aec61545bf836e2a9c7558abb179a16fc65b86a195ba2a9412086a093b306dc2668b0901e6060474f476181e213f40db84cd161203cc0b1817b1aba060436e8eb31ee218d44ec8761015e3aac2b688b70c6e3eec0678ecd00962f6c6154d5d9aba02e46158cbe93b306dc2668b0901e6060463284b31e02276455349498522252448c4eab8f0a34041764ea985da077c18d4e9f85122a9a5cccb9915510bde17b89b89a8f15d46a34e9d870e3a3604d8cbe9cd738ac2504e618b520cd272dc4cd1fc539660068ba49c9b0d2c55546a195762aac1f18bfb0d4215ac5524b67894e12ac5b34e418a26145c5e34e3195d2109a703c3fb08b137fe5c88cbe9bb7251c5748f449b8f170c3e146438732190a6dfc4b91b7b0ff418e40e39f7606ac72f81ad01c63dda6dbc4cb09f136be1208aa49b4339cc11e4d918bae2f7c0578408970f0a741c047c9920e0e7c3f647a5970e1e941f087c898cf250c5f9896a96d314a46334a8187c60f445b444c39502130a6c4c5ed0e2d0d1e0b283469aeb050409a816a800b2cac5a68b0f160600145a54d6f827a04c40b54d659a3e2b644dc47298c2e1ca2674cce914e1255e2f08e2a89bb22044ac84dd12ad355e718849f1fbd115622a8e6a9a8339cc4314d1f8c7e2a9a687c51106d52ece5568ab317662a92680c945055e1e1267fcc171c7d2b0e30b8ac31d491b4e7fe840e8a2314443694cf38fba22d41cf88b299e317ec0f74b3f87862d42526c8f511ee0e7c3f3403183da2cfa016c02d006200bc526463f8c7e29c2674c24f15751af672d8f850d792b161228ac499bf17c478d4cd39efe1baa668c749140a2872661c0af1dd132c63cd823c995f145c28986ce99471e6c6f744f789ee239a650c5ab200d31e64db8805073e26d23cec79d14e131d63a085ca8f7732c43dd4c6d82c60e22633c5311439315680a8d5883c7078c4a24ba783aa2e9a625c0f9187a2e7261bc4510711081e036820687cf))) (q (q (ReplayFast.packedGroup 6 0xcd222ec83300ee1f92063c4f3018d0ede02e874a8333066436843b5837e031a189c7991c1d083e2f082ec83331a7410740e38bfe32d2063c0c71e3e18ec0cc8c2901c6060c7dc81e081c7031c31d85d10332323407187bd16c90666063863b0ba22f8c5d482890dca2f04063863b17523c2c54c8551112e22e458a8af9163e06645b3802b007a310c27142918b26166c25040e180be020a063c31309ce13b4000805b01c213dc0638c9d05220c4c27683b50b3e06dc3ca86fb085a23aa1dac31309ce13b438742918522031c189805b182632642768ba5040a00dc00684e700020ed424f87c70a32145c1db8475090e057c22e8e4120810ede2d485d907ee173a148c31309ce13b4000805b05220386070855d1b8e1aea148c3130002016c148855d076e189c75943b7818e327418984ed076e167c3da4313818e016c36a84b300023f6c63287cf063a2f145d283130016081410590090b051b5636a80c7193a30a4372818309fe0a2236ac0c705220e8436a849109ee1b64372818317822c2407946d9993a30bc61486e503060cbc27f8dff0db11b5606382911fb63dc42ae8c9d000213ec63284cb09ee1b54372859f17821b660db833d11ca237c21789f28dab132c26487351cf610842d88161089a121a27bc311018d0c4e113816314cd0a4672880c6851f1cd42508cd9157d09067b383c0818f016c07886e50482133406384ed120203840d6855d18561b7435d40c78482133458480f302f62f8c37280f100b6031c3888cbf0362150c665828f092a37d45e68aa71df20a444fa428f985607542a18001062633ec3af40c780b603c406780c717c62a9c144828f0a862f72189c001174e30aa120c0f109ee13b419084f7062606dc5f180f112021e540008d1d09da1c3c36a80c7076a127c11d8597048222cc21888ae84830d2c560824115c91b5636c8792862706dc00084f71a3a13b4387855100b607b436a83cb076a14041db83128dab0edc3c944f781e206dc00086e10daa12cc7da84f70aba3dc44cb8b6489ef18d46aa8d0d09ee095a370c6e517822f8c14746d5836e3be41e583b715f20c5618a8aaa8a43343451040e189da000468e8bd90c6a159437180e10a42173a35dc0012056173c7bf8d0b035a075472d46a19a6a38c2331c5431601194e4ec88c9114e0a34472428f85123eec1ac8b65051e0a2c50389d88c7b12cc7ca43059e523eaa17bc9b9060a0bda189cad306262b321c9c4b7064105f635c8ad880b7016c1c9817d08fb174c35c80f080b70e4c02d847c8a770d2c4a544df89be25d223ecef30f7a2202215c4b30ea90ede1a58b14824f05bc1d740a198ae33f461e405b82fa016c05085d10ba60edc09384b70cc6000461c850f19e1049e1db805b02fa02842e985d1096a049c77987bd0e9a30e42878f1d03dd028602d817d076e00043318c53014217fc0f7441d897236f467143b782fa016c1c985d301e2314c09285fd0f090e4e02d80f118a6365c02d86e51852060c27f80f301b23d7c0db8c2f1d5e2b7446c42f590da01dc412417d80b632740be41e1989a27420efc41d0dc105f661486e5030613fc74f41278cc6016a092c145010d016e61480f10a76016c0928be3024e07840be818b0ba612d46198e4b143a3dfc287866b1882077a0f0c5fb0ba505f602d81270ba604942fd805b024e174c0788c3317c61b9429d8c2902fa2e5433480cd0cd60b044758aa913ca2a9c21586fc82fb049402d81270ba612d4725800103c22872093c53b02fa224444686d502fa14ec23e8393058e20b44488be310fe223409280f1017a21e4176828d0bfe0bd4349865d024e222c22c83b70d4111f629d817d11221b940788c290cd20334444842f110d0e4e0be853b11222f8c43f882d10f20b5c1468aca82fb04941c985fb0bfe05f402d853b01e231f456c83df11f10e4e372853b01e230a41c9817d17c6016c29d86530c7a194c000817d024a14ec07882570a56149435d86150a821f3c302877308f91aee2d88a430bb63a9a329c00102fa049429d85ed096a078412b85bf81ba16c43dd86171f4a2d5a0bec12502fa17ec02d853b0aaf2b64478417d81e203345f1805b0a7605f40c580f1019a2f8c09285ed096a164c553828903c2128436b8c4d17510786287808703dd05f65cc89b9105e229416c8652824b1b9429d80f1185204945ca8669019a05f40f04341911a2224215888683c32a9c37d86fd085623aa0efc87f10f621e45ac887c82fb05f4092c125060203c402d85d31866392c2ab86e50a7630a400085bf058e165c17685d11efe16542fe85a9187219ac6d88f57177e077c0f086bb017a2a9c37d83410dfb22f4469827f11650d0621583408df722ec466827f11591aee1c58d2107d516fe09283010aae016c2e98c331c9614ec2df888d111e20b443f87db073e3dfc2cb887910f6221c13f8f868b7f2e0c2df87848b830784514412597c61aec163855700b614ec0788125111a2244447882d10fe1f6c56c8cd70bfa119c23182ed110e381c445412597c6155c07886bb058e016c372853b017a30a4553828909fe05b42e0890711ae20dc48487ed0f9218946a58b7700ee1a4c0ad81248d77016c29d80f10df62e0c35d46fb80b614ec07885bf0f0a1aee446889115b21aec36ac439110d1aee350840107f6341c618463d95b2) (ReplayFast.packedGroup 6 0x80607c8200879b3cdc04c809d06610ae607c83a48403125c7bc84911cd1007e28f817f003e080427e85c90a3e19b400f851f095e080411782b909f23bfc45e84c91c56403c2f08485079a0e9234bc5df1c5508061508201003e147c34b866d862237145c485848403007c0de851f04020ae62ff8f6d090a0e2c1d28d2f0571080628f8e51003e08040e581bd0a3e3db413e83a51a5e19b23a8ccd91a191bde11b85810585110e5948b2f08862cb218ac315152d1a5e25786958bda3cf2308ced5081d11e61d58ab0879b34bc1008db908f20f3228fc3ab090f21345584479a002369a226c6950eb10f360328388844319d41104039892e397a00fcf21003e00e415dc5f918a50ae6163851d05d623d201cc0391e3a007a122ca8116d900e601c83cc813f1c44716809f01a107f67b3844c807300e40c5801f030609144d281fd0572130c37b80ec8573039c019851f01c107f64d2831103fa130c23c8b511419091601c801f03060aec4d28201048a090c13182b90e410aee00f80390402269414a8183057607f61888183090e05fc2f987110ea100e601c86971bd500e600f803903fa1f8a01cc18b003e080410c81d103a6060c01c818301ce02ac0bf8cdd0c2100e601c8f148d2f070c00f85290a62068441b846b0d2e1f8e07c8e528d2f062c0d087c1043616c434b8e528f772d445ef879c8f6b03e46b182248d7f03e46eb8b9c8cdb206c50a89f11a8a25fa2c2cb85141906a60c881a10d7d007e00f81cb04fa06a433687b50b0a300a122caa9154a091455d47b59192238c3f18d45112d19b60d481c30b0b065428e881b142628544f8884d12fe18946da41a98352007c28781910a6233420d4c66d1bd606a433683ab0a62007c2c2874597262ac22c2c191176231546eb83bd174d06a600f83cd043619b41d58531003e074c287819104320a8c6c4826b174e06a413187451bb2375c1c385851e6d1d1676686839a6a1aca336c531003e074c0c881c3033e068410d8d270cda28a43a2466d8322070c10d850f038606843e085b11441148644d88cd11ee35143f342bb8986090c15c82bb0e3d025603e807f0129090e1318dac83ff090c552409582f6296c78a401f803e02541e681ff0316147e03f807d02f63c54062870c824726444cd82cd109102561e6801f0f7602540ff8d991b8a0eac09182950366126c6e68c690d062ac2091c3ab0a5214c40c58e5f1e0a048c0d58b691b12098c63486830f69025600f87bb0a5214c40ff818b19a219b424b8d991b8a23cc0d082951a4e02545c48cc1044a185c290409581f22e4c6e2818b1d0e0a443da82370a3e025466747b58f6a0d62479c1230f711f3665b8bc91b3d1eee00f81ff15511dae66780e901ce017a3a8c1c30e9b0a5475c46df8dae0562350c3830702026c782449781f23de424b8f2d0441134623d8dec852f06cc14b81ae879b300c0e188d882c7059c0b1814a87730f3459b401f8a5214c410085fb0bea17fc17583b909a2007c0e1818f189a1cac69386a11b3e3ae402387110f761f32350c1c3031e1cac0cf80f90cda23cc36f857b0a41007e15185cb0e921cac2d4800f003e1d4462280d116a1134614a82010bf617d44aa83b905c617fc294853101b60eac00088f30dae1c5c389827b189a399c3508a20877308042ff85f50bf614a4298840509a21d340e1818f189a1cac69383b90f711d36151872b0ed61d32268c201052a17ec2fa89550a5214c417185ff080a1c4c00086d70e2e05642688e970f71255671f8f7e9293099413382bd0c31242672f81ab1e22010c1c449018cd62f7c20348ff865634d247ec0971a7921564ce885f05a2278a427c2c910a9213651f8b9714291a0e63c884d109e0e7c341881691f70e1c04b8fc891f327c416b886491eb28544f88865199225fa479c4850c9e28820acc159054523ae21d842d1491226629c8537113123866268d2691bf14e466348db8b66109246bc77701d922f62578db68eef04ec097816a8ea7260c40e8a1f17f22752226cf89089a1d4c3bb48bb9c562fba21cc439137122be0bf83aa906f062c298882f8f82181215ec16b057a3682416c5df2031209e11b8f6f047239cc1be8bf48fdb00546e747779ece3122090c1210eed1f1e0bd87c68fd303fc5e482a28ce7267c4e2867317e51dde3bb8b7d079e2e023e4c8bf0476035c07647c782a630fc6fa419b833628823dacac515dd193e61885b38c26185c2d845af9ce608ea0cdc351033516264a48e8e876b04dc32c41ad835a31342f081ad03561c846268013002a1622063c0c70b6616bc000864f07691dce3da85688b671a74063c5af0002139c2d980c70ab2149c5e88d0b0aea173a063c0c70b5d16ce2d784f300b516be2d78773038e2f8c2d98aa68f6b0c2c1d1479993e2285c14689a48f27004c6fc45b3851200042d98ba88ee716bc34e474b904e01dc4384735886a26ca396ca41086a28e22d7c5af0abe0ed2387c18319491c063e086028dfb386c0b583b1012e008a2d7cbe3037e1b6474f8001175216bc2648bd10c691b8636b8ba88db306fc02d46b3941a285c2178a0e850f1acc4dc898b050e266a36ace850e591aee02f8d288d4b02bc70a469d838e016a1c2cfab066a004c04d8fc90709189e00086a48bb3318c300459f8f9e159227bc5a71cc1138e1c28b870136)) (q (ReplayFast.packedGroup 6 0x355430140c98a5e0bac10580c916ce11ec2a082eb02662b9462e413381922d9c09f813300fa150429782eb031617842ee84511b5605ac1c48ed71d5d2da6412839b14612d9e2a0852f1dce0bac0c586090c0e37b425887c11322132c3438388819314bc77382eb03162df42588b6d12e2181c31382150f82132c5b3820b00fe26441c48b69019223f25b3cb6d16cd2df62978b7985d618240a2820a96db05142978dd496d312c413984fa96cf0bac297860909622d9c1908aee96cf0bac0c5852f0c0e05fc1d18d070c1212c43e084cb042a343478087b896af2ba40794b4598ca031a5a0c58f19712cf610a8f1e966f000400680151a2e3b92406c80d1a2e08f2406c80d02a508be259822e868b252c1a2891c932b12642498d1b0c8901a670780688cf3180433c85dd0bb6340a034c069029925ee3ce80f9124220244bd89c3138e040c4ca4b339aee313c2ed86008cf319e430047418c2e1e843a08970965b3dd410e861893e72f5478d49838756180c1d18541000214942af898318ba021c302846f0b6224fc38b89f30c06281c2b6450782d2141a53bca77010e12bc25b8ef3165330d4527445b884e108c309845b20192b7e1e58c45024129de29588ae8ce305ec5ad8a8d1abd07360e686709393174c6b24949929216ba3f6c49509221fb46e643d387a60f944e443d395be0f4c53b4b27896217b4292855908b315d4735410f97be11640874b2580021d5a591c3511452330258fcd2f1d7d008623d8021029e0b943894b0d95622f0c3b44b0387422f0a57dc0e7068d2be62af88e68cb706f432d4aef978a2d6a563c1951a5d241e30c8bd70f8206847b940c38ad60294061462187422e3a30dc61b0c422b1a30dc9050c36241a12dc9451a02096c11b47759dd61dd2576c775192a352a27cc4fd0a6213e426486190bda173a575c55d15cb2f1c4b94ad9895e0c6c7a946d580d2039c074848f0da9288630c82671edd23ae279835118263e847d58add0d650d460cd8a2106a223aa05cc21901712b4e0c887bf03d2079c33a90128e4b143c0c885410b622b3c6a68e8500261c941c44acf879a2e721e4cf670b620f224abc4a112ae383a566ca1510360e5c5054acb8a5e007a3c8c6bf0f220daa562c8af010d2b065c8865a950f145c0f34a5788ea1822376c61904d63ae2333c6ed15710c261848666907b380c6a786028bd712dc00f435f856e0a9c30c42cf86be17aa165c35514ad0afe15f82cf107a0b2a1eac9e507a90d361a68a868da71b4c6eb44a392822fc44b040818946020255fc41909a615ec2db4a9983163c52546c12d17712a0e654899c897712ec395485d9d0a3ffc7e646b78f0a1adc0f743359a760cd2427c7490f91048e091885d05ae213a540c18b09761c024e7cfe51b0523e66868930891b375c4714281891a0a2c14089ce8e8f23e44d244ad8e8e07221eacb2d165e2c941ea8b2881eb12b407a4a4180d60da24f0c28b050224a2139c49104e520be0c5882e927f0f3435f477b8ef6252a42ec9e110b90d361a68a8c907f072402d42db85b620fc16b893e89c32b746bd8ef285b70b5416d885c89bf07cc19c8a9e89bb290426e84e109bd1f2e3c788650f96284241ec93305a220f2167c2cf059529f68098da094f72ae42518ab694af0d0c5a045e79e36180222bc459187a07a42f3845694931e6c6e081ea8def1bdc3e44a4382e21f42520c89109c222020f8c79d06b100165a58b2b160607c400247318e621a92497c8a5195222ca229c92f11190d9e2298366947f40cc5554a0792ea07ba3fcc4b50ff124264848e9093eb267c5f989c493e7330c2eb49e3975a061c2a485b70d6927662dd8ab6876b021c01983b493ab2aac4ea8aba845330ac11482228ff3061c2ce4093811e024c3fc49d5979e29c24e6cc53074d00460b48010939714bc45e48e18a863c122a5cd331872152a370c5ed0a5212d43af86e10af223824e4c3cf14f926fe0bd8f14936714a418d41bb959e06ec57649ab8a4a1952124c5b31d2d08fe11f824887072e741c149978002302238dc1670e35127624e8d1c843b144c10e46c983221b22169ceff05a519960c786648e5f185c3974655831e195234fc1930d3d11b6019846c9323018c76e498f831633b213ccb3d04f1262e30a89cc9307062c4d547798ef215a2429cc7302a10b3e16d82bf059e214a4bac50f1d4633ba20fc41f02d502de11d8239016e3102165c2bf131e0b2c48c407780ee247246dd0011a09087610e8e848fab37d445f80db20250f461a38c88849f05dc3ea424d8f62236a124c249049d07f61fa81fc84970f4455d424984962a3c1248b328497092c1268a84849f2c4c591824f15052556739823689a312dc19084d0815b142c056810d1213099c80348f78342070a47ac21b197d23ce0c183aa91c7251c5ce8908917b202c188851e8d432ec472f86a0900f201c79a89be901b39740a64807900e0e3c406438387020e0c0218ec49137060c64843db94f62bac1ed8aee901732f400f47e380b20e1a3dbc19f16f1085e5938afb165a085c586460b8162182a36fc6df05450ace13382b30c310f665448b4507b22cd23acc759101a0e6c4e54759873a0e6440543d187a21eda00fc01f15ba1f8c26587591ea51f8e779801e8eb30a8445e466d8402367a308c1bd045d125e20286110791) (ReplayFast.packedGroup 6 0x15640d6445d94fe2ac20d6c52f1906331460e8de1035a293c0fdc45d110506b66628c8317d206046018a510bea30740d681fb1c31187653b87028c0b239c0e445bd9f2a03c2174cf2112960ba46428865010e30d47ea89a48b7702642b342e985ce206c1748865010e350c4a544d3884a108c269833288e311c430e861f13ed11c6512862513f5112e4fb839f13f1104e1058a4704090f2660183458386220205acd930896127c7f383c71c4e02d211fc1871a2e374404341a1982a016a071c4131431011e6cc8043008e19da010c0e30a5602640e1852f0342156c0d285250caa2e94006800b00120c8401085d7047e028418883a2847f14bc6a6876f1b3e07bc1a241a1838607245d280090ace325c14a8ec481c7038c23d8475004214bc04c81a10ace150477d8769186a29920d0c0e30bfe14ac23d84750be617e44c140e381c608fc13e852b0a4a02640ca81a10a6a156c29f85431df61814163881b12fe2dd41a9ccc513e10686010852b0a4a02642b38655034211c45b141a18a5e026462684d5034217846778c1f1de6252a11fc0210a561494297809900020f241a9855b198a16ec30987c10bea17b42f0890719de070460f81a509ae08fc31c8a23123516ee1a9855b0a56149404c8001038231345b1829108e33d9c182435381323bec1a943c9800230e42cb87a686a700841a9852b0a5e0264000815d191e164c50b85bd186a30743cc435381320d4c29780990ace2c6c52e8541079230d2203cc5914150f260bf8768839f2adc2dd8aba81c702640e140218a5e021c23d852b0a4a026400080e30ab614fc2a082910c0a050c098813d02fe046470087691df600840e740e38a5e021c23d8d170a5614940008e010db62bc4071840708e20f2236dc52f019a021a1c6c38d07220e6c4de460580020a44302469f82a6210234acc2b0e122db40d946499b3e1dc231bcb2f16220a9458243b987ba0ee2255c34b09561d0a2f4cc830fd10b0e61482c28adf1ca463745559a0e25c43e1446f896a2c9c34a441b9d9212c42bb87ce8297383c2f4814a812b000404a43e587ca0f74545441582f630b40a742e1950626d206bc17b05c203b423782e1000203c42e380d70ade157465d80010ade157420d8ab081af0b843d980f108de171c06b80dd01b205a42aa817b202e04641ad823b0f3a1a7c5f084150db618dc32446db88de0b842aa87b302f6405c06b835b04761e7423b86af98f211e234fcf1309c22752324c8ad1352013c40446378796304c5a8455588de0b842e480f08a170194596446f82f60b8480b884f1a910b8606280cb08de0a6407390130cea34241708e85093e22fc6a442e185c211bc68481d91a920a640bd80010f9219ac24a872a85c311bc07390131a12019406580c50cea0424000850b05c207642aa81450c6e026467a81eb141118de45e820a8aab11bc07390130196031433a8d090a160b84000817b021223f46298c3f1c0a155467a857b97261e0a2aacc5305320b0460a87c917ea1574586450b80ca08745438c1488df2e5406280011a9219ac11d8739093612542be87c2883f19ac2aa43cd879a356220dc0010ed221345e18cf517950cee58381f306762a7a204c41f0c310e1667d894885a7392c50e42cd8b2e11ec204420193ce22c20eec85503ba215c164884a83bb0b3416b8992822b05a41da8cc08143149429580010ab6241c2d983cd01f234bc49f8acf1896068408a80a116c617fc2bd8bbe813314bc1698201037a157c2ac841b0a1e3fdc04c8485091217fc0af86488133106c25782d309d21564364857519f63d9c1c2809912ea17fc237409985a6106c0008201037a15647fb838509e607745e080991645106e169841b1c0208040de8715070a18dc27484f30abe156425780010a16021c5e58f01197616dc7b38cfb13ce352460e877a88370e14169863709d213cc2ac84af0002106c2858bcb0b6e3d9c2ba846f860a23aa20dc38505a613cc2af85ff03de101620d83bd862215b21c2c55900021d82182cf8f080908062af8e5105a613a42af8559070a0804182869e840312bc16983850c6e13cc2af8201203e1da46628755137d080600084af05a613a42858bcb0b66143c10081be870b12bc1698559000213a428684a11ece15d4237855f0a1616c41c283bd11d50e161c288fb1bc511be2868321174a32f4005840908de0daa31bc0010ab20b4c2748786884316cc21046058c0a142e28586ae85a714bc169441b9ca20d42169c55f095e106c13b85f3090a1b6c2f085591fee000416984cb042a184c2ef86371b3a1a7e80f84508c6f307c31b441ba00e3dc42e3805a84ef12bc0008bcb1c56342c27d42018402156425784cb00721f3465b866d037a106c20c869f04ed2db627481c8968b2d1427e45cd8b56173235dc14301d2039c35d46fb99d22aa20fdc1fb0ddd1bc602b8e370de233da268c4d105d61bec25c8ba31baa363c5be8b6c974f28147654ba38d721bee17586fb04152e5e36285628df70bac37d4a9980fa01fc54c4b89831613ac2788700970f026c52d44d189a232f2064c0c9170305fc28f49bf96363c0414344f98a6213e237dc07f0c1205140c5807d137d13e65658ea509f10a0614086fa88b317bc22c44d19c0213425becc51181d2db603f8322819305fc0648b67874611463b48ab08267))))) (q (q (q (ReplayFast.packedGroup 6 0x1da45c7884c87b70f2c18e8493063e002c2b086f51f4612541b5800d078e0f440bf817b07b60e8c0d6871d0a0e3ad2032c0cb018a352468487d500ca2b4a2b0c6f516b50f0e2b0860086fb05ec0628b3684833bc4120837d074a150c7788e4907851eee0bd800118be3c52337c1750cdd1eae42e80d3093e1f223cfcca71a551d8e60a8f708e8735bc10146f5819a3c9a35dcc8b191119c64fe87bb133918de2958525143911be2fd818b08dd063654b8ab3149e2abc0c68aa48a433ae40e1442588ae045a107c609041e180213ac275152a2a3a0b8c7170bad05be420817102de1fca1f0ce1d1ee9030e0618aa4868320244e3899f1e5626ea148c0010c021be4148403f807e1d0a161cadd1351059643f8bf1111902262e581810002165c2ca858f0ba209f4150829f058618545028923180602240e58caf03ca3af406b800b003204440688863058217f455a8a7107c21482044c5d10542060416186150b2a163c0008a051246300c2cb863701ae268405b85fb0bfa314c0448f5702ca39c42128341128a1aec61640898002218c5ef800d011229d44a28340816f02dc63446378ba20a840c082c30c2a16542c78001140a248c6018c1718ea06046c5829f05420c4c2fe8c5310690c4e5c1887f10fa21e443d82c91a610b0e2e8829f0542163c2cb81810d9e17b42ef85e119be3c646c58c5305861e7c5c183131806221c446888b10fa118431b431398a606040d58947002a1e0462285cc858717443678f1918a6337c2ee85e10bbe17b414f82a10b1e16542cb81810586251c3c0882d06262e0c2e6cab50ec624ec554431383021c6c18981e90ce21a7c0058dfc85873d844cb4181853216ac2e882990b56060416185cf18e20a6415e42c39e9e13346388299000208d42f08f7f173e1b143d58e4105850af66fb80f0830306042d585fb0d6a32842e6855911cd060637a80db1e9e31c4157893d19aa060467c817b057a3dfa0c0cc71030238e427f46f5853216ac2e8830118e21f4c2bc86f505da08f46fa85fd0f991bd62d587d31e9e13346388579000212c425080db0532035c37a8be5010e165c7bf8c17128a3e8c1d28f0112951f4e14c868c8b9b0a642e647cd82f62cda374c6130dd11ede00580190f6d16b60b78171102d15160df819f039213bc2a1800101e21b94615854503a628a447585ad0f81191e0bd8646871f0e741c788228f6f1edc58047c7992e02645ec47c18a5e29642b1441d89d2026400086f908391a7e3c2811d0d3d1e9e29685270132000439547998a2617c45e38caf107d1dc62f083128ec72484493846708c221044f389248ec318042ef8b328ebb15041164497866e165c2ef85db092d1d6e0c787170c3230e4384c02d054513ae2e184eb200e34ca380c7c71c111b9e2a08d591d390b6e2598db685b30b6c48d899b05b2212236ec52f172d1b6e171898c85eb0bd44ae46d58b923b2232acb4916362d346d98a888ca3070c317cc0311050c1e2a18e44835b06b41d54057860e015c317463983860562313c3f71d1117ae2b586508aff0f2c2bf8b5088b334147e6879f1d5a141c30c441d83be13bc22c841c8b432dc41f88323001600346ab406780ce23f41b44583828a3714234433988f611cc77040e38672038a0c8c191174d077e04c862682c305840ef45078c2e141a1b3c21b152101ae03583668adb14b42f5424f82f2093a271c29d09c514260f68eaa815b142405644558972351a0afc15f08a912fe60f8944857b160415e44bd906e182220ec18b0e01077e0b481de880b12c436e435f9a66180219bc5970c010b762ef8ede845b159c04c8564842709fc40741ad8a820e8a07ac9ad134e0e5440140d39c3a079a03cc18b02f6214a028c2a10ba500b602881ad0ac600b42a0856900f2339c5e284b91c8e0e8a03cc05117d233140d6856314a200b4601853f0a82060407a80ed066e01e429e8301059608b445381ed04b61e7420e8b64805b06b402885630a7e060407a854101da0cdc06c80d300f22fa46628a510a6a32345f1827d0602320c2a88ef305ba07b460188b911ca225c2d0802d03963a6c1098ab714963494555402d83da158c2a08551005a390c3ad402d805a2c1c77b8053097e12f437342dd980608b617f888081eb01e40d68051198a06045f48c8306022f8c073856314a2323407a82dd13d6195410240f5980618ec646835f0ec625144488889086a0f2203cc1ad00a2158c73c8541074615a2028c0511e4224745f18c831e420b7c60e81ad198a0c040c08f7101ea0b7c60e855d00f207940f4875d1c3903d62b28bd91d5a01e6043894480a301442ae8c8305be2fa42c18d3717c63c8435d80e7183a06b4662830103023dc407a8f731f9a01e44a2863915560d2c4878881125624d40cbc197045a2bda07ac6d51cb501e61808cc500a2157464182df0b062f8c79086bb01ce30740d681811f9a251403c84c909f612cc5558a4f069630d203ccf2106021c742128ce30ad9014664182df0b062f8c79086bb01ce30740d68301030215945ec863513d625140288425080901466c28639149e2ac407a8aab0007014400180788b07331418086db0962320c2f885828db7320c16f8be9030206b436d855d1ede1e7236dcbd917861f4c3ce46558066050c0704639806e0fe464941ad8c72157c0d646398b76) (q (ReplayFast.packedGroup 6 0x30c05280d303023d6c0768cc1185a3ea4757810312aa1e72081c17f026a25146c68102826b05fc717800b00c2388c2dd810395ba3c1a069cc1d000202141728055018602940bd865505160a8c7b88fdb01b6040c25981350f3a034c36e8945029235bc1f486570585034e32a808505ca0a2c02a817b183a000406182a31ee213f47ed80db026a05647b98c6101a60bea09ac2671b4208f4285800d0cb22512081cfdb1ee2000463286d70e66003400c8f14818717d42578eff0ec630545108c650dbd029623d8055081e11ec2598aee80ab01540618135010a0b9432a817f02f6036c1f08fcd1c3a0a9c0818df91a5e158c41a40558186029409a8ab7010a29c455d825505ca292c0bc879d02ae2a5c3898a4f153606242608ab300aa00f41848d3e82f302141638c1d02fe22944598d4b0d161a140e6858b1549030e052813504aa0a2c04282e50caa04646018157018633544a28abb14e217fc5258ab507da17ac3de82631549030e09a8c03018609ac3de410385ca387410c8df91aea1802061c655010a0b941458135014a300c081815702321c7435a8a7b156a2aec53883ed1496030a081c26f1c2a186425f80191a31029609a828b010a0b9432a8c1d02fe04f40a48131020605e40528cfb101905e65c88f05043e13fa052c0a502fe307432a808505ca0a2c09a813d0292040c098800102f217d44c487190d6a078456080f917260e9c0dd417982fe0a2c0428149026a195460e82e5027a040c0ab8b5300e20b1c30085630bbe1cdc0bc897b068105e64e4840f04d2017c76040a5851604d432a817f183a0214172813d0292040c0ab807104aa0b1c45288b302f218946a5868b0d0a07345528a71156a2aec052856b046219ec37f870503ed073617288a3058e08ac3898be70401055e3ce82631a3d040e03882c71806073470686010ac617542ef87370446089c3ce8d1f0c7e08ac1c2808d02ae1f8446088d511a2040c44a415782ae240c48288c71956227a0abcde70d161a140ab88c50fbe0e7c6b8415782ae2f9c44e4227914a228c45a8157112507366018071058e000428e81cd114a22cc3ee88a3056205e43668719112633cc67088b4839b1e7468f871304ca09d402f8ec1081a3bcc46e4135810a0b1c32a8c1d02fe073430b8615026a14741138071027a04c470c8c030562347c151865f01110ac629a88a511661f746a586930d2219343798d13061a22ac2a088b4844f04d404285ff039a18541728119156a089c3758a4b002a2aec55b8a71046e12941f6879d0185089e145808505ca195460e817f180605ec0a6810b0562393c15b4135839a18541458085058e195460e817f1c1a117c0a08149026a3864601822707162b245e18a7e844f300c497879d128a144c12d41cd851602141728655000230740bf8f6f0b1a073437785f70bbe177435e8c03044e088c15bc79d114a22cc45188b11956224a113c613056e142c11346bd8516021417286550d7a25140bd80688d7b195404282e50f3a05fc09e81311c1e1c8407c86bd0f051bbe0bf8655010a0b941458c1d00023dbc2c681cd0c02186422f8141026a1bbc26a8e168ddf0b1c6018ac90f3a24ba0e6cf6f0a3a17d435a879d0362300c36688b30fba22d445181cd112506c649184d503621e4c377458d8ac61ad4292852b0f3a16cc61c82a30f7a16321edcb3d1efd0b3659e8cd285171dc43ce808505ca1c4c4f383db010a0b9438986bb0caa307414582cd12850a2e0bf8c1d0caa021416382e504561c4c4f387f10d761dc40ba828b0d161a14166880e85170bc46a5828b11191fc63f987ff0fe21ff46a88d4a87b72d4413a814907b51aee60e86ba901f0b9449c82c704561c4c5f389e712d11dc632a891c84ef246443c8589050a060448a4085810a195437d891c810b09dc13e8655010a30740bd8771082a345c239847b1a463294144828100362cfa13bc655010a05ec13b8771868e07bc643850f0dbb38740f442778caa021437d8c1d02fe345c20a845f08e611ec691827718f2061c4fa83c716a109de04284150be619540b986fb183a1494295865f154e000415188a904ee1c5c4708c02810b0f4436e860908e61b1479186551c52345c04280350ee2180c80685db0bc208f42618b5112411dc681386c517061dc430146dd8caa0f4437d891d107a2e0a32ac65505d6032436e88ae8cab195406682eb01921b74268817f109a3bec7f98a0c8cab05ec17586550c12203c0b1834711ad203e175817b1531195617580c90dba1344000817f159614a4298884d07561aa432a45bb88f60c7a19cc33916a115c6558817f10990d962ad83648ab32da450643658a1a000429585ff0bf616ec2a085590f9e0d947618a411076002c1918efb06460f7c506415b96ee056c2b8433189a60cc23eac0e701d211b2395c65f0b2a00045a0465f81321cac3ea865e8e571cac404c5c5200e172425a80010b1e1f3c50e47d58e561f542cb8d228fab156c39587d50bda1b3a3eac72b1356031a395c0010f4e1f4c2af8a770a4a1caa3e9c0990fd51f360b98eb88f9312c42ba84a088df012400a8033025604dc37e418b8bf611bc0c58b9e88df11bc2f68bc68e0337dc2bc8e0905ca1c02253c0c113490c661a484a7063100be0178c188deb09f402d450799820e1a1edc3cb02fe304c65e83db0716) (ReplayFast.packedGroup 6 0x440b88179093e04ec48e81e503dd04ee08180a1025e04ec0088005028201520bcc145028e37d40bc8785123905e6684850f00c905c648e8a070f09050611a84ac82731b14813817082070014050847b0206304c4e441039a3e2e144d840a18142001407840a1820602843048139025a015400280110282025c27f84ac8283015400280110142182463081790002296a050c0110142001402a8103028204b409c85f50336070438f81a50d6a15c453b8548834b2e44000827102d6025c52d419b828217d408180a1000205fc2578e2b0e7e152435a8ad90b52169428683ab09c505e609c812d02bb2dfc25641418f42040c0028055028205740e484af099620ba0aec38707022af40198e6482830284457410382fe15ec050c00100aa028404c85d88143015400281c88023001402a817f01421954008815d0206105c06280cb0cc6067c0a08078820719540088055000a040c09fc099039100460008055000a028409f80110cf218240bf80f1028305ec09680cd018a032c33a8633028218f40e4414187be066a09fc0a1027d00460a08011000a01542a386048023001402a80010d9a08940cf80108283001402a850f0c0904fe2f08e0a814302843e380a1022a2ec40bf874482532d0c5958b35169629940fa86f0822b11cc70980f90f51029600280a48143001402a80a1014b03240e440a1814a01540bf8c3b074602841f78602814b33ac002c17f027e0bac1728129014a00146968744800b04540028b5b025230ea052c129027e0b9408a8179000a01540bf829502f602945ad847b104e1e747d482f6814b04a409f82eb014a0b9408a817f156230940f18b92814b04fc08a8005014904a609f82e502f2001402a817f025200842fa852b0a4a02640a086b50ab62ac40e7882a8283000430b85b314421e7417b4129827e0b9417582c7022a09f402a8c1d02fe04a4630863b0c6a117c0a081bd07160e8c6978459128a128a094c13f05ca0bac08a800504fa01540008c1d02fe069470685410a86117c23d8ead128a3a0c48e8c670f3a04a41218c130385069638e85d90ac505c620e8b96827f045400283d0827b058c1a3817b11ad04a619c83e8822b0454172812905d6015468b8295046d04a609e805d022a0bac76080050f3a04a40bf811913aa1d6423c413d822a04f41728129000a01540bf829512aa1e74357411582e204a40028c1d02fe1824791845f08e604fc08a8061034a19dc13e800101ba1efc778803516a21bec33941a582d20014644411582e218240bc800502fe080c5c181150cee1bec06e82ac82e304a445e800502fe05c437d8ac502e731e4558417182f204a445e800502fe04642fa813d02e618640b884b71d82017c13680dd13c505ce09488bd15a204a445e800502fe04640b8cac5047e21345878b4d1512071459a412982f2001402a8001183a05fc081852f0a56149401080991a2e348c0b9812905ca17d40b8855b0a860d9477d8e810ef505c62d8817103e104a608180550042348c2978d17183a0c3c3d08c6b132204a45eb8b5107a905ce08180550a5e05cc04c85250a5600040bf84730be62fdc0d2822d0b621c5c1d18acf0a4106962a0855b08a1040e02a8001020617646318df082072e5c7368562814b17fc5ad4005814a2de4052805502fe040c30486c5204e06940dd841d000906ee0d280a50206182402a817f172e0016097813b00020a5406280cb01ce1ddc33a88fd0f560e9c5c986f71fe600120d2c0a502061824097813b00aa00046cb8c9f038612445c8829501ce20e47bd4103814a01540008147034a176409c800102fe040a0d2c17f014a051c706856302720004081c0c501962a3447e857a814b0294081417985420152061c0cb0c8d02961c98acb02d201540bf83b51702026405281ad0746028404d81c3034a1bb43b785f3157902962b380858a82114202ac0a500aa211432a8055010a030c000817f02f2025c5c341799d060e8c29d8b3482af162413b818113c221fc13f887a810b015404280a50207195460e817b019a039c54687771ab6040c4f28aa8820731f41ef40d38256042435b40c3810a029432a8055000230740bf80c30c2e185406982e5027204b40818169043a04d406280cb019a23f411086610b96300c1518e6304ad04d663b81e08207015409c8a8c81a7030c32a80550f4204940f7821d01ce1dda061c055014a19540bf817b0196039c06180d3020614cc287865903dd040e53b848681a7030c02a80cd018a02940008c1d02fe14ac292809918d6287480682a317920d42061c17b014a01540008c1d05ca04b435a86a515822e04295852518721b7a052c65500aa2ebc04280a505ca04e40618945151a031406580e70cea3f32061c055019a0154052814718c204e416380850caa000460e817f0186221c4b589431a961a2c6038685101e2a3406280cb01ce19d447e898712ca308c0ca827b1221030e02a8085014a051c32a812d02720b9460e817f01860a8c27f80c5019619d47318930818731843b081210c7a172a052c0a50d8a015430185e10d49029602a8609025e04ec8138f230caa2ebc3c28085183a05fc05282a302b213fc06280cb0e0e135c47c40a58c12195402a8baf0f0a00040bf8603167a309461d8ab0810b195402d405581e2195402a828b010a0b940008c1d02f6))) (q (ReplayFast.packedGroup 6 0x140bf82a31a36036c7078067011a059c0348ac10c26185c5728563180629343f388cd0c363332034c16704e605644e8821f01422aa2033c6771ade045202fc04102f6034c0818011000a30740bf806f00be404c0b5810b020a2b8c0338def00d20b1c05082a7128a055c0838aa7018a24e44b4894312d62fb434586851a7224b414c896d086630c44b341198efa0222062c005008201bc0bd805f02d604148098def00d217f40858ae30189041e00880d302f60014020806f00be05ac0338105202637bc03480a1054e25142fe810b15c62484062c5610f4901a6069801100d1019e002804100de05ec02f901301a600442b98da100ce01a63c2807f1239019e00285fd008201bc0bd805f2026034c0088067128a01a4040c7991a35019e0028103183a004406986130c2e2b942b18157154e2adc2e284dc80bf059c0b185fd029901060bd80d3020600440028001018a032c033804108be17f42f7812f0eee36043c2867511fa078402f861715ca18ba02fc17f00223a0c0818c1d02ae186410e8d09123a24dc4a082c909450106008810300ce032c062817b01a6001460e817f00be1c046a48041010205440858d770f0a1732040cd49017a034c0818011000a161c0008c1d02fe0b1c2f880a1025a04d429a82a702d6088413d894511fa055c04081071232243449981971251041e08387ff08a62dd4489410797da1a2c60381070fde242c48f8f551229041e5f6868f0cfe094a040c15710f2223443f887b10fa2fb433e82508083032c002805f0e023524008810300ce03140bd80d3000230740bf86130c2e341c5728563058e04b40b5808d0cea23f40f08fcd180625141f587db110e223443f888f10ee22140ab816515da118444c804111be3514040836e80bf0044081806701a6050c683805e80cf039c02d405f8256050c06580c502f6034c0818011000a000460e805f08da296c33a8b91020e342406b8d1b00cd041e6bf8def04f60c4c0db8c030b920562069c011000a30742fc85fb02f6034c0838119024a00cc0738658824b348c0bd8c510d0e053c809810b020a37bc5718d9d0f4a01fc4f28443138504660bd8005096a17ec2fc8103000205fc06685930b2e31443438a7d023201fc454851f180626ac64741078206004402d40d382f600142fd85f90206004460e817f02a6054461f80cd0216041c0698df71bf2055c0928aff163a2c4c49d8916824b35dc2fd85e9126217142e48809011104662f68b271175045655a8ab3170629c45548a9b154a0f5c15289388207040c00280550bf217ec25a8153173604542b9817b019a361c2ce4115800a0454008817f023215dc2c78593186224c208cc00500aa17b430c9007096a00042508b9f1331045600280550bf617e4008810302a62e6c55e80d302f605aa081c00500aa000408182a109d60722081c00500aa17ec2fc801102060a5406d83b517a5040e00280550bf617e4008810317a604fc06687f88207040c0028055096a17b40088001022a04640e18b271e7904662f687cc822b342400280550bf617e40088001022a067c08c868718561d04112411981ce20e208acaf319ca05a441c86868207001402a84b5002200046a789890a1e35242bc86c912ae23da050c5f10c3101be1a385fd1c4501965c983a707b101560bd806500de04c4050810300aa04642a1811482330154081806f01420194098817b02fe046408a83070e89046614a854d04b1045614a825880ab040c05080050daa0014032806f0286040c7d484c70c2e17c402a829111d5040e0bd806500de04c400280a10aea17c430c80a502d6050c66040a585420a5406e878b0b6e13540e140a180ca1c9c03740798ece2aaa037c01100aa01940bd800112e2341c037812b00f2028438584ff044a12b2050c12b019603140bd805d0cea057452d4079800a01540328d0700de032c06280cd002205ec000817f0542039c3ea8d1b00be019c52d8b83008a23e2037c0550829019602a8b5b00220314065806501ce001406682a11a36019c4a2817f116d019e0bd8e1d15a5019603280050be20334033861700dd019e032812d000a17c40658055019a1c040bd800118de18640e484ad0962150c2a38a050a963f92032c0cb00aa05ec000807900262e8202ac00508f617bc02a80a100ce0194037cae50391019623d8011000a185c037818118de346c2bc80651bed01be09780cb000a19ac6a48617000a17bc0bd8011000206fc2568cd5022a01bc63b4067814204bc06580050d72031402a85fd02fe004423d87850bde05ec0008119052a0a8457d8d1b02d6019c33a88fd0e3e3a0c0e1812912e62bac2a740a180aa00142fe813c80ab004409280f10022049468b80050bfa11ec0bd817f052a0a8468d88631a92052c5c1805501d901fe55481ff14e1015606e893080230044175820b00fe0bac3dd801100aa05ec06482eb000a00040bf80cd018a032c68d80a11d0235dc6ea846900fa1c340958d0714b61efc60181c31c3610a412b40a182f6019c56a816b0f7e01f41034055800a163c00880c90002165465c817f075600142c78011019200042ca8cb90ae1004606484d100022b2c294853105a614bc0bf884d01920eac2688acb1636001400086e1183a3bec143400580aa029400880a10206051c0028b98802302840818145028e) (q (ReplayFast.packedGroup 6 0x26c1908423198a296c51480b115ba116c509874708be02ea011c4ef013213a400080310066018c3d8802309522fac24f8635206a399406983a2804700c4031800100661ec404c804506e60cb431a8fc100450116018800109d20ccc23790348063010427784f3013213a400080e3163e00c40728205116e0924022801306c63772022c4e9000202640208a29065a01140df8bbb00d63a54075c3a30c69039627784e9000201b462b85190c9e0efc1b540e389de000407185190ea1038e27980990002251410288b71b9636141fa85d8814b0a545d5800d0bae002c6168da301ae038c24f8519014a16dc10282c5181e108c17685a10d3d038e2d987c903e1035e30c85e31a1d034e62b83770e8503160028086817311d43b4408585663852030ccfb196100fe555803f15590106062804109e613bc7ac8099005a0184102894514d62a9a030c02d010a031402084f309de3d6404c80b9154e1e144758061050d03361f18aba817302e4042c4f309de3d6455380cd018a010427984ef1eb202640008c290dca00b41438a6b034613fc1028a290306075c0ed875f0d4a157404240cd818a010427984ef1eb2026400081ed154e1e144a2802d019a142414382ed0ebe068c2e040c589de0c8472640b989e613bc7ac86e51852010404c84e911d630bc33488b7041608142a280610e2206ca030cbc909162f3202ec6b907fe1762020c0411b32010466784f309de3d6402e80610d2a02e4030806309de0264000872909e63d6427487310add02e62ae854100fb39442284041806613cc2778f59013213a40008143026e04ac5c8804101721c3403e8ed7040602c41dd824d03aa1922020c145190213cc02040b9825604dc0198001018a02e41dd80e50df902e633680b91b3d031609b812b1722000469a80c50a863dea062c0331a6a06cc714860b004502ee3c78ca913d102361c680f480f301e45558199157101fe2fd85f100fe16540468f7f017603140348204818b02340c0807e817715e4157863100320642046c07f0b2a17f42f885fb066e15e411d800d0646362c171801517be38f47f8833505be0abc087866b000a0b1c62980690f4a023454f84df03e6038c355881d0d62219a046c841125a253c3fd89691242250c4b5827f08c60e6c5f8407f811a15e42fe85fb0176167403f8900817702346c582e3055e17f45ef866b0bf612c42cd84b900d21e9462988b7153e2c1c1a48a0c811b0234050826704de02ec258869d011a028413382e3057902ee2fd807f0bf617f42bc859d1da6031405d80691a020ef2046c0bb0bfa17ec2f88579032601a403f80d301ae1f3c79e859d053a03147698f41055e0b7c0468d011de6253206bc5fb00fe01a400285791cba17f4258859b078a2efc06b8ef313da206c5078865134a28440938a0c81a717ec03f80bb01a612c42cd8ef30d65035e1718d011d15034e2fd807f00d217f42f8857903261f3c79e859d018a3b4c16f8d011de629ac14a8aa6818b0b8c6fb8a02817716d40508d3517921c4c2fe8579017603141e38cb306fe17ec7bc859d0972064c171841b00d234046018ef3068903165e4871305c615e469a85b50142064c20d85fb0b360a747bc80691a021942046c1570676194a03fc4b90af201fc72c823c810302042bc807f047a003411c8df70be238ac25c8323171a3002040c57900fe37dc25c85f103261f3c51080f080ff01fc0068fe080ff02042bc84b90326023414e807f0bfa2732046c57904760b8c05082b304de1b62040c579047612e42f881930f9e3dfc159845501e101fe2bc823b097215e40c9859f000a0b8c03482af128a210425c86b90af20b7c72e85fd0be20b1c0c980811efe1c5c4ca8627177e3d34612807e81030a744a087f712c6256c1cb8f2b168e047c544407f81162d1a034c00500d20b8c043402b955600ac33340698af200147674067989a06ba032c08f0cdd017e1bc832e808303341a8401180021f3a002c0050022165c06681030d75004602f8011000a01940208d091a2e37ba020c05f008205ec008800500c2019c68d8e0f0bc2042468b886309fe329410e82670c31019e0028579002216540c080d703223dba032c05f002200046a4806500ce383c24c84930a261f0a033c0671a92017c02080d3020600440028c1d02fe01a40a48b8b00e30f94555406980fe2e0c0ab8917124e2bfc046843880cb019c6a4805f0082034c0818011000a30740bf86130c2e2b942b180691a0e01fc5fe845f1b1e345c63c8ae300ca01c45c1815712322fcc49340719afe0eac6964069800a352402f801100d2020470740698c2e184c02f80d3000a000403480710972326c28d815480e3017c0a480050ae6019c020817b0f4a0584075406980be04c40a480050ae6019c020817b0206004460e808d15820a8c2ce8e3309721e941be8dba80cf352402f804102f6034c0818011000a30740bf80670aee01c4034808d0546360c06d80c50be204c408285b504d6300c12b4105826a0562062c07f17062482046c5c50b921cac0444071800a15dc0088001187a383c74084990926144c68d83c100df16a43e14069820630740348281154d01a60208ada80cf3074020817b0206019c5538ca50501019e0698011000a000403385c50b920462033c011183a35244f2805f00e201040bd80d30206) (ReplayFast.packedGroup 6 0x20a2097c3cb16162d4a096c00500f103ee07d82aa8257397c7888386825312c406e4127914e232445c8b5911850496025825c824307b4062411f87960fa4627812081c300cc070411987263bea08ac4af01b9044e1278a9310c1044639c89b2821f062c2c78fe481eb03d47a9410b812a32fa084cd7b0679041e5de8aa6820b05d4048860d1999040e24c849301b9040671580dc80df01bc21540f59e7613f206fc20b0d3d030e4db899d0eea25e2037c4b3174a003c00480c30996387c6bd806f01b9030e06184b3174a003c18e8c9901be14142e480dd0932131c26484210142082c3c283bc81bf12cc18e8ba50016003c06180f501be037434b831109662e9400580dd09320dac061800f19320e8c5ce841303ce251452240df982a037c3b68b6e81eb030c259831d1c8e06b206fc7570756299c63683a48187157c21580c31f7a037a061c4b3174a003c0618b9f0abe002c64c85c7182a401c35a87c30bc2177c57c84cb074a1afc6dc40c389660c742af80c31fca16940c389cb0b9d03ae2088db081cb0dec19840e3823e01e206fc8bd11cd037627d802309e9020e01a8087010638047fd40d7996e06fa04ac02300b603c404c8bd9008a150c00086e5178230ac66584cd1612074c07981830746133458480f302f6060c06a8f7101ae28a43b6804b034e025206bc71106a23a647af40d589621ae45a24045814e150c0008757014e02642a1800107b6029c27684e70046150c0008229080a40ac10681d50089029e2a18001014d034e69a8bc9089e3b8403d81010889030e2c9818a808b13b427381a104521ba428b8044814f18dc3be40978b8a02842c78595140902563c888e2811717bc30c4081804615a203cc06b10ca01e4053406b810209f4061847f10ea0a8414c829f10662144425885f06520254347886f0d0235843e2808b00d5020643a80810602217a035c06b10e621ac29b80c30fae0e7c0bb80d50b460a1419487d10d1e06e473b406b80d62f8c7ae806a81172b1c421408190ca030c43a8431011621ba035c08110d61504061887510ca10c4035886e8103217c43a8081012e3edc428827f1095025e04087d701860e541b6885f08fe21d45f686930d1221941d183431e12025a061c87500a221c205dc29f1fa6016a028c051010320cc3eb804f10c901466298081004621940288dbf1de5020604082a1030a217c0458e510306337449f83a481030614040885e814f10f4438408b800216a407f808b0b9e17442bb86f917a902960118ef2812f336c421407990ca10ec03c408b812a022c04040958fae219404a82a1009e20ca04ac87110ca16a421b8d6710d9022e3c083250fae21cc0c1808b10d60dc460286c104fa1132045cc53030603fc3c080dd0a9a07f4076408190ca39441c588730fae05d44218539009e20cc15084e510a2212c13f80810fa213647fa408190ca21bc2168079862221b2035c86501fe16a439d8fa110e2186421b886d01be08545af40658046070a02ec4b1164e167a02bc5990aee39ea01cc0390cbe008c35382a10073197c01c85631c96197c01c85630a7a18ec24e8c8d0002015c6cc82971806172c2c88ce71de6236202bc0390cbe05fc3b940398aba3264000805d00721574000865f059a011c6408d988073157427684e7007200041d183b700ca015406b85a500ae342a032c55d1932000402ec757018d015e02a85110a2a0ddc62b85ab044a248a02ac389173a3a32024c61f0cdd00e6024805700aa008c2ae80390ed6015402484e7026e04ac75783b106f618ca02ac04900aa197c2e585d10b061dac640877280ab00042d3805480af000464c8bc50d7212442e5805589ee11bc6cc40498cbe1274024805508ee0e8476c40558cbe00040d687731ada32643ab8039818e00e4025861319a501260248dc5002a025468b40498002012402a84e709da15746bd84f70c32178c8068c3080ab012432f8e1f0ac501260248c891b3101163c481e8807313b401180c70b9e35a401c4041930a019440f40298fc6141a011c02309de00a401ec3110639008e011803d0306037407684ef1ca21574000828f093e314c0bf8fa1062211ac627871109a500f6011831111d5008e279802300631ee43968431087a28ea011c03109d213bc00082490a020f2c01180990aa201e2018c023198a13bc04c84f300020d445c680f104fa318c0188b850c0219c42ac8eb1146100c668d85be8053304c1e5802301e206f454b803d198a29c401484ef09e602642748001006229e42b28c990082176455a81df07ee0204052818c8083326452781bd152e06245388ab907e22acc1d180a5014e0db402b8aae806313bc2798ba50f7200241a18d7b1559008e04c81b50002010401188eb152e2ae401e84ab00ba2aaa011c041013200040118031008a004c6ee80971f2e0e2c66280dd018606fc13e876b01d22eec70e81110226251410281dd0116128a022c031008213bc279809900020114618864f0c2e18d41c583a3065a28a44b98cc5000206fc13e89950272117c16380bb0eca2a843c740458132015427484f309de00c40358419016201040228ddd0a8206fc07480d306f6057c31940d381322f0a035c41901ba00047508e2080630374018809901d6109a022c00901a100c601184ef09e600042a0901f07120e2c0b38169012e)))) (q (q (ReplayFast.packedGroup 6 0x28c2087c10f0efe0392087ca35021e10f4518410f81ca33144fe8a350c3e008c0bf8119021e04447a489b11cf23a4c14683271de6034458b410f80f227f441280e50046043a08cc0e5104a008c08c410f92ba2ddc048810e82330e44087cf49144d03964748a0d009e2092070c39908f10346030856900020e8c03085630a7a14fc4238c8d030600b46298dc901da3b6c032879e818315a403085690a5a1d542b380c71cce2dcc3de88d880c314bc010c09900420014295802d1562159c2a087690622121418e85ff1df601da010c005004200b4000855b0abe038403b806107460c44087407785b22aa2030c55f0ab6149429580d1057e1784030875b11b60472010c005000f008465e852f010e008c00380e5069a111c03b82f5018201e2072c52f010e2ca2068c3551661001e29780d10232156c002802d00020b640038aa901c3058438c8708800f034408c8393013203a400280e701c206d403289ab186a2984534800714d903461c9815081631c4471680d10162039208cc099023203a400280e701c214bc594412b8356010c09541719cbe251c65b82791791059e39787290f15030e0a480790b5a030a0b0c52b0a4a30e435a41458046397c0a2412583ba2aa2081c05d00461c2404c812101b6060c0bf8ffb1b4a082a02ec12114e6008c7ed805d02060e8a02ec52f000201740994103800a0484297820b1ff6020c667820314e6040c0b384910962119425e8aa30da636a42058b9d1a5e0494261802d02c1059e08181011eb217846978da88243008c04c812102cb220c4a5804f0fed0486090878482c70aa40fe407780ee01e20b0c47507ea0fcc0008163013214ac292802114a62724151816106b1058e23a8b0d08f611d41f9845f0716058c0ee82e082c70e2c4c682c705c105865e4852b02c2150c29f890900f505865e48d3508321e1c5eb88ff0e2611120afce0d0ac5057622f8c5282af051c02d415595922ac20a8c0991de5053616b82d5108103ee16880fa80a305fc028414b8a5e202a0a2c0230dcd017e267805e828707b412d411d8a561c92056c50f0159046e4cd8803135a335c4d7407780ee201208bc0f9091a34ba088c52f0ac5043e779811b0595032e1aa8774810b032c558806f0109032e1c58e510716032c067c7690a821b941c340cb807a032c7da80848197008c042c03d01e205f40e487bd11e100f6215847c801f12dc01e800f1b7e12dc1908bc5019d003e06583ab096e2e940068321063a032c037838b0ab6003c16582e913e2284c078827d17e6269422f879d0df602146c8400f896e032c0378ba50012003c08784f70b95043e018855b07460cac4af40cf800a17ec08e80788197032c25b80cf063a0264728803100023a1c3bc40cb956212dc08787d30195043e2cb8cbc819f2ac425b80cb909a3d3418e40618bc21c5c086403f800a0bb2019c3b9169e0f3c59c402b90220e6440940258426205200fc02b00660034030801f019600940da8fdb196213f438480370012033c074803f15ba1a0a01fc2051af6377403d8e33179216d42a0809d02be0512012c0cb0056007c01b802516aa018400480cf007e37740878d2f037a13f45818ef8821f032c019802b003e040c0058412807f2b7401f40cb803e009455d80cf006e3bcc55583e313b2287a035c6f9082500ae03080371595007e0128061006e00ac3d3801e805700dc726800f006e0094019820500160184105802b03aa12ec26c804505c6409400281cb0b7209f406585350a9a285403589f10262290a065c5b9182a175450a806b13e2354c4f6402b840a07b4209850102a23bcc015402580c200dc0198025001a002c06580cf01d2043c1398d1b02522b2c2098f21147e3bcc1058205194617f40e885f118a6052c55a861706a216d415181b5038600fc10c841908120ee408b84410299043e03080370066003c0058acb040a32bc209809704150186019810f040a01840a381c9037e133406781430e7a044420289ce822300cc08782050286075403081bf033a1cf40e484cd028e082c332849509e204446298c2f0b6e1c72088c111029201840a386ae8287044403081c9037e13340878033001600240d98c710206104a088c061037e00cc087800d00161e6c11b8cb1033a050a06acc79133626bc3ba897680c303543de8009036e00cc087820511ea0034030811081ab055406a8aa705062fa432940d5806e0354779415581aa00dc779800d0066043c06a800f154e05546388cb10af2127c24a86a882ab0c043ca40d58066043c10280370012035447a80c7158504460048037021613f46388f5e8217042c06340d58066043c01b800d0012055406a811082ab0814105806102aa229c0a485c3014105562708add0036132c202411189fa3f6c0638cb11ebe05245e688a71af62b72087c10f006e054c04c84f8821f054c0df84cd095e051c797800f021e04420a9c0371de61ef40e488d882a3144c28b8c14829f2c8458a8b190a062dea0a6ca3f15560c5c34c8aa504662aca0a5c0a1089218e20a4caa71b5e2aea084c1091445051e01181c8828b09a42474143893e07aa0a0c1d5035104fe2d584f10f8504f65278aaf15560d74181413b938a26a421889c082733c6c19b402797f6009c52a41378a8614fc2a08ae71d8504d661083aa82632b341c78a2b0722) (q (ReplayFast.packedGroup 6 0x2360ba808d0cde028c30f864b10d21a4413040e18fea2564046804881bb003c011877281ab008c067c00f0c75032e00785628193003c3b940c1801e15a2056c65304fa051a04cc27d1dc60a1a048c00f0101023e007808b80463232007c00701160e2c00780cf1f3a022e003852f00b62ac42af808a811b023c0488980801f02640078007107d003e04c808b0a4e14b4003800e8117001c0e4400f82e2003c063403d8c2a08b2015c02b07360e744ef4037805206da00ac01501d202b200ac03d002a003400386b90bce366c00ac00d18a60eac01e82a1002a31c40068c53006e2ac40b9857b15921e740958029180500de01e82a1002a31c462a80c2802b005401b80051c12022c00a800d08060fe42e984b30609022e0068015053222fc2c080070002126c24f835e802b00340008cc1202e005407880070b5e126c24a8644802b405c6a0400d8116032466080c10116023414c800d0e9216ba006c00d11e63944006808b011a030415082990e923c6411d80150dd6300c0aa400d819600347ec808d0182001c3cb40cb8116023406082990bae150406840c9806e00147c5408b8182032404580cb000e02342b1408b8b8a022a065c0cb1b920eac3ce80c10542023478d88a9053237240c18c2d1c32300a065cdc91ca205cc4268e7c819302346df8e3e813f0014074809e811b03041508299000e00a4259806f1ca2326464f80c90a463c4c29e854301962ac43ce808c8197050c72a8a49040a075c6e140c981823054064806f000e3552064c0c10966327c660806f054200041ad82db1816030e0988ab0818303046cb80f08183174c1fe84b90b7902fe00380f4817309946a040578b52015a05bc2b5084902b635c80371756174a041cc030aad01d6003820b024101ae041820a808f03c4014c4b10b92006400080dd139e384426583110af60eac01440198b92006403f8102803312c401680230b920a8c06d85e48027133406e80c9092612bc00c81bd008e32fc0098d990825011e03a8047003206f405b806b01f209ac257854317b21c7462983a280eb0064023826b037a02dc17382c7096612bc24a80c904361c7403a800917b218041c585df023e039418887ca80eb00640de806b853213f2023c0b7003206f43f682e7096612bc24a80c905463d7c4a387810b8e0054023821b0e3a2b7c629849702761c443ce4047803206f47af84af01922bf200cc019154d00766cc810a803302dc17380ad095e006400e804709da01ac728801b079a15ea023c653092a008c2788287008e37d40a489a4808f1c3c68f8172803302e40238075033a12bc05b84950926104c00c8cb100460e2c17382c7019213640614075816e0b9c03a868d008f02dc17384cd008e0a2457484ed11e603ca023c4f1016e0b9c1438023095e02e410280ad06ce063c02386e501e2067c3db801f11e603ba05cc0b705ce0b1c05684af092a136405c80bf0046067402380db171a3b8c0798df502da052406a40bf816e0b9c0fc807500720ae4035407580ea194a05cc0b705ce02e4011807509da3aea05cc0b703f213340648d99074a03e40d940b7815a03247908124815b12bc36d406b892a13342788cbf0dc631fc00a823d0bc20b8c4c740478012011c0de84fd05321b8a023c01d00de011c6cf8adc808f002403580ad09fa007403781a3008e2b7465b8e1f17ae3a62023c5b5008d02b627885cf0b561b8a035c4cd003a01bc004861101ba006c023ccb715b900762668009031e3c04259822f01ba2e2464c82e3040a05046d38321008e04fc00e8448808f367c1c18dad067e201c5584009816e008c03a80b9004602dc03a84cd013202b40048d11197e004c371800109da19142d5804700d502b600080ad025214f405d4009804602dc03a8009017331942598f008013008c05b84cd00ea000427682150c8a06842a18f051e022ac400483230a8202e205dc001042a2f1a05bc0b7000e01d400085650a7a14fc0568e0d17863c0460980b9156102de04c80750002159431a853d0a7e02b42e78d55020212cc06340ad9a6604a203ac06f1c9901ce2af855d0002008c1ed80450eae1b8c03780c680c3126c24f849506363f6a010cc170141001e0028021000e018424383ab00c33944030856d14ed018645e853302fe018461080ad057e2aa2030c9cb0bf60184299850d0bfe05fc0c382ed19660c4465e811f0099018614d80218042060c244802102fe0c440a5808700c2061c60d8001074a01d462980bb053231d430e8cff0bfe17cc05b80730362300a03ac07500c2008462985ff026901d60108311029601843fc817f197a306c03a8ef307be17fc03b4075810e2edc17a8a6880e707ec52f8a6906aa3c3a010c06107562ac44268021109a0264426838b018101465c49028809b28340878a3301c204444fe8623104a0e740bf8079009a25740ae815a809b03840878111009a05fc03c8a33146a136c4fe882502ea0e7431180e500a209f414a82f90c5a1f444d889db0d16289c30785390d0a261c07d8c2713dd0146070804d146a10d46178a2c809b26c407280e109ca276c629845f021e394c02885b9022227f4412817514660e74311847f0f5a1ebc13f82d705f2013434786930d0219745ff80bf00e601d431586c7087e35840ca8d2f0196261a088ccc501c903860878a3301c2) (ReplayFast.packedGroup 6 0xe2416e8e2d1bae007c045401d8e962582008c001003a001c81380111712172a00ec0110002006c02840118002006c30185db0bba019c0088a570a3d0046000801b0c061b142f085db20563c6c7d38e75000a0044388863d0d4a313c14c80ff1ebe35ec2708123048a085a008cc13170a0132000c5970b2a02bc00080110106007430380690bbe132c02b882d006618f46c680de803b004405985c3004200742bd4011802200040578083005617c406f803500e100ae00080830c0e0074059802b0b8a00842bd402b802203c200ec00118a500460598001015e165c6298015005600442e28089003a181c2ef8b33006500762cb85c500d6008400f809e8023165c00080b3002a02bc2c78ff5189200ca000c58f0b2a000400e80110bde17e42fe80af0b1e16542cb8005074a018c02d86cf178e36fc30c85a916d630a47d380651efe1ecc3728711117e31242c1833505820d841c48dd70f1a2694104816f12a2254c49a83af1081016e2f7801d074a018c5e38dbf0bfa00445b586cf1efe163c2ca8fa701e225bc02d88bf016a049a00ec0110bde17e42fe845f00c23dfc3678bc71f4e00347288b6b02362854558801d16b901862c7859500c2030a008c58f0b2a020400880610262023a040c5fd0bde1b3c17e85ef0d9e03c42f786cf1efe17f4040800d18520b042f78bc7000a3bcc09140b59efe186408681d900c902ce2c785950003004405d8000815f165c02640ad8b2e11fc0158ca908be04e2000c00f0001028e007830a812f003c3814091801e3232043c00f1e3d0206057841e806b00d4097407f8afe0fa2021ca93049e01fc089401b8056021c00780bf010602040038149010e001c041801b001e173c2d38efd01ae06fc25780650a1a169436485ab0e7240ac3da8eb900860e24737808f874a2ac2045cc29000a410a043c083000e174c0e487bd0aad020e15d802a81030204043823b0afa126c43180070b9e045404581c70105022e0158081010e08ec24d80070afa218c2e78115030607245ab4087815e02cc0038c5b005502060038ee30057003c28f4025801e00242b1401d803a0094015839904fe206200ec39d003901fe0ba87d880f7154403b80190e1101b601686ac8003000465c402180020082035c001012d01a6000855480cf00044f9405980020162032c0011871018e0008c1680c3000414e405d800228a200bc00f10b20114007849d00de008c06389d102161b8c2d58016807301b422b8dd6803b2854225839f04fe275a00cc0411429004e06280670032004c1738fd31842017200cc06700ca00646c78023000a0072009c0650026019c23a8d8d000a3664004802300c20e2c01c80770e12042a030c067000a0194009800908ea36346e28061145e1612030c00f0265004e03380c5000a003c030806b0266017401c8013018d01860028d9900ce008c03285f71ed201842a187150c32326432d810a80c303140028f6900ca17dc6cc8dc508ca019c004802303da117c0078cbf00c61db4034806109da12cc03f86530ed6053a030c065000a019c00480c508ca17dc6cc8023197e3da4031800f0eda01a4715874f00c201ec0404061804600042a080608103008c06381b700de117203dc0650bee019c715802300f501a67158dc50046117c7c89037181a031c03f8dde80c736640118cbf1c56371422f800f1b02363403f8063093e14f411e874f0aca02d41c580c716a209f43ce89f480c736346cc8023197e38ac034806306d2377c063407f8046003c24a84ed047a194c5b3879d17860e2c7e240699b8a3604715800f0e9e01a4616869a80f7377c5b340699ece15045b3406781820314064806509060bfc0078039000a3664034847519ce37146468f1f00ce031c6c0879e80d30194064847519ce3bcc0204065801e01944b8856300f601a400780650c12181c00084b1042a35ac5a2407b801e019430489710032158a034c00f00ca25c4011856280cb01940a3806880cb01a403d85f1000a3664007808b0e9a019203dc0690046003c0af40698002003c04780051b8a366404382e700fe01a43008c61167a262c0ac4069800a3664043807f05ce023c0078069003201ec040408f801e00146cc8f69010e01fc06380351f22023c3008c991e3d023e000800f161612e42cb885b0b2632e40b380a080ff003c04785f100fe019a047c001001e180478f8b3d0025020631d815880ff323400c809480f7003c01c872b078501de01689f100632ac4018807b0532010403b83110306034c62940318062284a03dc031156201ec1d08a1280f7036c63d8b6680632ac4040808f17e6117c1778041001e000401880050122150c706885b12e201fc03d8a6e812311fc5eb86190246177c3e5403188fe16d4018408f85de0104558827d0ca601cc8114081801e0004039877c80ef0c443594041811e001403b808101220e2c3bf835305de02b416380a30d16301c011800f008208140e580dd0c420236203897e80830b1c3bf835305de02b400782ed186a0234238804117e6117c107807f059e1f2a046c35305de30d43bf80ad0046003c31080e1011a206a040c0871b32003c011863b000201940a382951d8a1f0203bc023001e01dc78f820b010231742b186070a82160c5b3806509063b6c07640a385e60bc40ba882080ef0d4c177800500ed))) (q (q (ReplayFast.packedGroup 6 0xc6238ef30012006400b8a848033048c7c18018801300241e98752800b013403c86b30042001410887351371001651b842f1479000e0b480b8800307b4062801500020c44026801d07cd00060f680010f0a07bc25a8096800300040018a71000a17f455a80e3149d000600d80f117c617f40008c53156a00145538945157207b456b86b900f220fc5b384671b0a0db401c813c8033230c41882d1114d005e03c84a7009900260048a14802700247f2400f80120e92003c2cb0791000e35c8003149e00a40038aab15723bcc01786990c522adc556801301d635f2001c029000e2b840078ab900322ac400b8a6900062cea00cc029000a006407380e91de6003c058801f1295006601484031de600a400380231572006455840238806009401380231ba600a41fd840107962ad455b8a4f15662aac552831901521a6412386c3155e0ecc2088480804b00a420183cb18060c52011c00708060f2c0138ab915561b4434c8629155a00a41fd8ab700273ebc559400f800a001c3c280230c2e171422a85fd15562ad41ee804d000e00a455b80230c2e171422a87850bfa039c4a280e91c3a2aac6fd86a30c821a643618ab507ba009c1aa800f03da0fec02e803b1766014c0098c028047039c0748022802717142fe826b0e36004c55f80ab016d008e00381ed128a1e1415380a0802f002400b401980122adc00bc553069e285200ac0090a3d004e38d8bba801f34046fb40098012033c04386190a82005c068801480130054037803d0966040400a84b3174a002c00c8009001e004c037803d156201140d0875d1d7a2514015894a802b001400c800902ca004c03c8aab0696350c40d4009825a00b4009800f04160b1c10281cb0042005c13e85ad05e21a2c6038023002a2d9c004801d0622150c022889b004a1aca00ac5410eba032c012838b00e601ea004c021002e0064046801500121c2406880308047072c40d8009004a02442a08022806303041c58ef30061005e020803f006e006400b8b6711c606b4042804300aa00d2021c019008600dc0488e5e808700dc0258019010a042a00bc01701e1010601f8019006e1a8403e403f8086010401f8019012a01240a286e31cbe0e2c0378add00ed012602080430856031a01ac38b0069010e051803e808300fc0518043008201bc01f837307162b7403d4043807e150459240418eba00fe5da803f0026003c1028156807f00145da802d00823c9454e8a1b0196003c0098205003201d460a803f20860acc3844041801e010401482dd16cd01060168019001e2ed4009820500820d5c060838b008606040658a5118061f9444281fb10fe21e40a68104808703041c5802d0032003c5da8013040a09f402080cb0a8604dc60187e510ee07ec43f88f101260122020c013001e251402081ed0f8e3412020c0410026003c4a2404180820dd40f680cb00de39340028c34808307b400c86f503da3654682838b002629745318045068601ea01acef300ed00ae73f87f68047200462c88228033008c0e180c10aa200641658e5700490076015801d006a05fc03c8017017a0c446298e51074a3c9c026845f15ba0dec5dd80f7008210ec4dc404184fa010401085ad05ae3454178404180da3bca015c017003a00d405e8a151036285c015829b0526338c60888d913a60e2c1d28bf912fe11ac08b402b82fe060c015815d008100ae03c80fd19ba284200ec035002e039c0c184c51ca2314c00682a1074a00ac07b816b013602741bd80590356013456e88d9003a300a015c17f002e0a7c629845f006a02f40158041804201e450a881b0e8e188c5b04035802e039c629803500823d140b18ff08083005c01a82a1098a05fc03c802d0b5a008413e8041141e274c3a382f10d1e1a046b080450f45010600b802b006b005c728838b18a63724016807b15ba00d415481fd0fd203546184035802e39446298dc9071601ec56e81831ae6017c7d580ca802f00d4020818302fe005c7284035808200b4617818318a603cc7718d731b920364712803501320294144404183061b94617817f062233747938e2d1bca054c0208001139d0106125804c806b031c0848107008202440d54021806a01340218021102d010e500843b13e100d61888034806f0214063403593e2205c00a8af513fd008600a89f0803b00dc0668aaa802b008400380110002005418881831ca2314c16e85f7001a0074120802b00672d44026402b8002004462985f7003a003418880050e22138200ecf4b0552305200ac12d002a008415080330002008400385df0c02117c00e827d005500ce00a801d00420a840008033009e23442318431119e3d2c07f84d900120eb447786430c1e1b2a019c01500420a8402788d2803b0e6c4ff40158a3e00540028043004209f41508011058e0bc4349868f0d020a64003800100121fac2e58f4b07163184056845f1be62ffc51c88ed13ba0b8400e825f0f8a0b8c053897c802b008413e82a1000e000400a80090fd6172c630845f071600ae02788ca802b0134000803300560054780403380020ea40158015002200041ef8add1de617dc1bc8c1480572e140068b52804300042e98009003640ac300802108ea147a010c001003640ac300800d0b9e16942d585d300121ce4002801101e21b9438888bf1e0213dc1d583a50906) (ReplayFast.packedGroup 3 0xc2fe846b09060c440008cc119223bc4019400198a6000c2fb8e51090601bc64880ed185a036406d80090e3e001c0028000800f0de44d1400598a63944188800d01e2000c1738483192211ac13e817f000900060008006801339442a6800e8007000c7288c5308d6120c0078c91127d000e62980031b7e39446298483000632446608c2d0036180c3628e5118a6120c188800f063a0c7c248800b0e4630da001ce5118a6006c24183110006011c3018c9100fe0132001c0111ca2314c2358483062233046488ef1000609cc01940039ca2314c24180ed19220c442358cc11de230b427f80f1003600441c5817f1502)) (q (ReplayFast.packedGroup 1 0x438e8e51090603c464880ed01b600142e380130f1500167288c530006000424185f7185a32444508cc101e20e142fe879d05962692000ce5118a6) (ReplayFast.packedGroup 0 0x5400e800318a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23519 : (runProg 6 (evenMask 217) (s23519,get4 s23519 0) p23519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h18 h24 h38 h68 h72 h76 h82 h88 h90 h100 h102 h108 h126 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6177 u18 18) u24 24) u82 82) u88 88)
  have u95 := (R (R (R (R Z6178 u18 18) u24 24) u82 82) u88 88)
  have u47 := (R (R (R (R Z6179 u18 18) u24 24) u82 82) u88 88)
  have u111 := (R (R (R (R Z6180 u18 18) u24 24) u82 82) u88 88)
  have u4 := (R (R (R (R (R Z6750 u18 18) u24 24) u68 68) u82 82) u88 88)
  have u44 := (R (R (R (R (R Z7210 u18 18) u24 24) u82 82) u88 88) u108 108)
  have good : Claims4 f s23519 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4804 u38 38) u72 72) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z5723 u38 38) u102 102),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,Z2181,(R (R u126 Z3224 126) u128 128)⟩,⟨⟨(R Z294 u72 72),(R Z5198 u100 100),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1396,(R (R Z7052 u18 18) u82 82),Z1396,Z1396⟩,(R Z2478 u47 47),Z3575⟩,⟨⟨(R u15 Z631 15),Z5301,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R (R Z1657 u88 88) u95 95) u128 128),(R (R Z7400 u24 24) u88 88),(R (R (R Z1657 u88 88) u95 95) u128 128),(R (R (R Z1657 u88 88) u95 95) u128 128)⟩,Z2700,Z3847⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5465 u100 100),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z2024 u111 111),Z7839,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u113 Z2956 113),Z4446⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4866 u72 72) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5775 u100 100),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,(R (R Z2236 u108 108) u111 111),(R u63 Z3272 63)⟩,⟨⟨(R u4 Z366 4),(R Z5222 u90 90),(R u4 Z366 4),(R u4 Z366 4)⟩,⟨(R u76 Z1440 76),(R (R Z7193 u18 18) u82 82),(R u76 Z1440 76),(R u76 Z1440 76)⟩,(R u113 Z2540 113),Z3639⟩,⟨⟨Z690,(R Z5333 u90 90),Z690,Z690⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z7510 u24 24) u88 88),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R Z2776 u38 38),(R Z3998 u72 72)⟩,⟨⟨Z950,(R Z5538 u90 90),Z950,Z950⟩,Z2064,(R u63 Z3025 63),(R (R (R Z4556 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5079 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1292,(R (R Z5812 u38 38) u102 102),Z1292,Z1292⟩,Z2295,Z3359⟩,⟨⟨Z478,Z5247,Z478,Z478⟩,⟨(R Z1496 u95 95),(R (R Z7217 u18 18) u82 82),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u49 Z2598 49),Z3688⟩,⟨⟨Z713,(R (R Z5364 u38 38) u102 102),Z713,Z713⟩,⟨(R u44 Z1826 44),(R (R Z7536 u24 24) u88 88),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u127 Z2840 127),Z4174⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R Z5566 u90 90),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,Z2130,(R u44 Z3091 44),Z4652⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5144,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1366 u31 31),(R (R Z6949 u24 24) u88 88),(R Z1366 u31 31),(R Z1366 u31 31)⟩,Z2349,Z3460⟩,⟨⟨(R u79 Z555 79),(R Z5273 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1534,(R (R Z7254 u18 18) u82 82),Z1534,Z1534⟩,Z2667,Z3773⟩,⟨⟨(R u79 Z743 79),(R (R Z5386 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1911,Z7645,Z1911,Z1911⟩,(R Z2906 u128 128),(R (R Z4278 u38 38) u102 102)⟩,⟨⟨Z1069,(R Z5653 u100 100),Z1069,Z1069⟩,(R u44 Z2149 44),(R u127 (R u126 Z3154 126) 127),(R Z4773 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4819 u72 72) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1127 u82 82),Z5748,(R Z1127 u82 82),(R Z1127 u82 82)⟩,(R Z2185 u108 108),(R (R u126 Z3229 126) u128 128)⟩,⟨⟨(R Z298 u102 102),Z5202,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1403,(R (R Z7088 u24 24) u88 88),Z1403,Z1403⟩,(R (R (R Z2505 u108 108) u111 111) u128 128),Z3613⟩,⟨⟨(R u79 Z647 79),Z5310,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7409 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2727 113),Z3866⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5510 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R Z2029 u111 111),(R Z2986 u62 62),Z4470⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4873 u38 38) u72 72) u102 102),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1181 u95 95),(R (R Z5792 u38 38) u102 102),(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R Z2241 u111 111),Z3318⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5226 u38 38) u90 90) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1465,(R (R (R (R Z7204 u18 18) u24 24) u82 82) u88 88),Z1465,Z1465⟩,(R u49 Z2546 49),Z3645⟩,⟨⟨Z695,Z5341,Z695,Z695⟩,⟨Z1789,(R (R Z7514 u24 24) u88 88),Z1789,Z1789⟩,(R u126 Z2788 126),(R Z4018 u72 72)⟩,⟨⟨Z961,(R (R Z5544 u90 90) u100 100),Z961,Z961⟩,(R (R Z2081 u72 72) u100 100),(R u127 Z3050 127),(R Z4584 u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5105 u90 90) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1300,Z5858,Z1300,Z1300⟩,(R Z2318 u47 47),Z3392⟩,⟨⟨Z492,(R Z5258 u100 100),Z492,Z492⟩,⟨Z1501,(R (R Z7226 u18 18) u82 82),Z1501,Z1501⟩,(R u113 Z2622 113),Z3733⟩,⟨⟨Z717,Z5371,Z717,Z717⟩,⟨(R u44 Z1832 44),(R (R Z7549 u24 24) u88 88),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u127 Z2849 127),Z4206⟩,⟨⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R Z5573 u90 90),(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,Z2135,Z3112,Z4688⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5155 u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1375,(R (R Z6956 u24 24) u88 88),Z1375,Z1375⟩,(R (R Z2373 u38 38) u62 62),Z3505⟩,⟨⟨(R u76 Z603 76),(R (R Z5278 u38 38) u102 102),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u126 Z1542 126),(R (R Z7264 u18 18) u82 82),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2680,Z3810⟩,⟨⟨(R u79 Z751 79),Z5398,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1920 u102 102),Z7691,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R Z2911 u88 88) u128 128),Z4302⟩,⟨⟨Z1074,Z5659,Z1074,Z1074⟩,Z2153,(R u127 Z3165 127),(R Z4778 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4834 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1142,(R (R (R Z5756 u38 38) u100 100) u102 102),Z1142,Z1142⟩,Z2189,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨(R u15 Z309 15),Z5206,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1412,Z7131,Z1412,Z1412⟩,(R u113 Z2525 113),Z3617⟩,⟨⟨(R u79 Z658 79),Z5320,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7497 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2738 113),Z3881⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5522 u90 90) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2037,Z2994,Z4502⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5063 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1259,(R (R Z5798 u38 38) u102 102),Z1259,Z1259⟩,(R u44 Z2247 44),Z3323⟩,⟨⟨(R u65 Z441 65),(R Z5230 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1479,(R (R (R (R Z7208 u18 18) u24 24) u82 82) u88 88),Z1479,Z1479⟩,(R u113 Z2569 113),Z3661⟩,⟨⟨Z705,Z5350,Z705,Z705⟩,⟨(R Z1813 u100 100),(R (R Z7519 u24 24) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u126 Z2797 126),(R Z4034 u72 72)⟩,⟨⟨Z967,(R (R (R Z5552 u38 38) u90 90) u102 102),Z967,Z967⟩,Z2099,(R u127 Z3061 127),(R (R Z4596 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u12 12),(R (R Z5118 u38 38) u102 102),(R (R u4 Z163 4) u12 12),(R (R u4 Z163 4) u12 12)⟩,⟨Z1311,(R (R Z6904 u18 18) u82 82),Z1311,Z1311⟩,Z2329,Z3412⟩,⟨⟨(R Z510 u90 90),Z5263,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1506,(R (R Z7235 u18 18) u82 82),Z1506,Z1506⟩,(R u113 Z2633 113),Z3756⟩,⟨⟨Z721,(R Z5376 u100 100),Z721,Z721⟩,⟨(R u44 (R u4 Z1836 4) 44),(R (R Z7556 u24 24) u88 88),(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,Z2859,Z4226⟩,⟨⟨Z1051,Z5606,Z1051,Z1051⟩,(R u44 Z2139 44),(R (R Z3122 u108 108) u128 128),Z4716⟩⟩,⟨⟨⟨Z247,(R (R Z5161 u38 38) u102 102),Z247,Z247⟩,⟨Z1387,(R (R (R (R Z7039 u18 18) u24 24) u82 82) u88 88),Z1387,Z1387⟩,Z2381,Z3536⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R Z5283 u38 38) u102 102),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R (R Z1627 u24 24) u31 31),(R (R Z7290 u18 18) u82 82),(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,Z2688,Z3817⟩,⟨⟨(R u15 Z761 15),Z5406,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2002 u47 47),Z7731,(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u49 Z2932 49),(R (R (R Z4386 u38 38) u90 90) u102 102)⟩,⟨⟨Z1085,(R (R (R Z5708 u38 38) u100 100) u102 102),Z1085,Z1085⟩,Z2167,(R u126 Z3210 126),(R Z4787 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4855 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1167,(R Z5768 u100 100),Z1167,Z1167⟩,Z2229,(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128)⟩,⟨⟨(R u79 Z343 79),Z5214,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u76 Z1430 76),(R (R Z7176 u18 18) u82 82),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u113 Z2530 113),Z3632⟩,⟨⟨Z671,(R Z5329 u90 90),Z671,Z671⟩,⟨Z1736,(R (R Z7504 u24 24) u88 88),Z1736,Z1736⟩,(R u113 Z2745 113),(R Z3978 u72 72)⟩,⟨⟨Z935,(R Z5529 u90 90),Z935,Z935⟩,Z2047,Z3005,Z4534⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z5074 u90 90),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1283 u90 90),(R (R Z5803 u38 38) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u44 Z2254 44),Z3328⟩,⟨⟨(R u65 Z450 65),(R Z5237 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1490,(R (R (R (R Z7213 u18 18) u24 24) u82 82) u88 88),Z1490,Z1490⟩,(R u113 Z2575 113),Z3668⟩,⟨⟨Z709,Z5356,Z709,Z709⟩,⟨(R u44 Z1820 44),(R (R Z7527 u24 24) u88 88),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u63 Z2815 63),Z4142⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5557 u38 38) u90 90) u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2112,Z3071,(R (R Z4610 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z5134,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1355,(R (R Z6910 u18 18) u82 82),Z1355,Z1355⟩,(R Z2344 u111 111),Z3452⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z5268 u38 38) u100 100) u102 102),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1514,(R (R Z7246 u18 18) u82 82),Z1514,Z1514⟩,Z2647,Z3762⟩,⟨⟨(R u15 Z728 15),(R Z5380 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1885,Z7567,Z1885,Z1885⟩,Z2886,(R Z4258 u90 90)⟩,⟨⟨Z1058,(R Z5615 u100 100),Z1058,Z1058⟩,Z2145,(R u63 Z3140 63),(R Z4764 u72 72)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5194 u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1392 u95 95),(R (R Z7044 u18 18) u82 82),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u126 Z2390 126),Z3543⟩,⟨⟨(R u15 Z619 15),Z5296,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1631 u24 24) u31 31),(R (R Z7308 u24 24) u88 88),(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,(R Z2696 u100 100),Z3830⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5422 u38 38) u90 90) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2009,Z7755,Z2009,Z2009⟩,(R u113 Z2947 113),Z4426⟩,⟨⟨Z1110,(R Z5714 u100 100),Z1110,Z1110⟩,Z2171,(R u126 Z3220 126),(R Z4791 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4816 u72 72) u90 90) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5732,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,Z2182,(R (R u126 Z3225 126) u128 128)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z5199 u38 38) u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1398,(R (R Z7083 u24 24) u88 88),Z1398,Z1398⟩,Z2495,Z3577⟩,⟨⟨(R u15 Z634 15),Z5304,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7404 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2706 49),Z3848⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5466 u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,(R Z2025 u111 111),(R u113 Z2958 113),Z4454⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4868 u38 38) u72 72) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5777 u100 100),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,(R (R Z2237 u108 108) u111 111),(R u63 Z3273 63)⟩,⟨⟨(R Z377 u24 24),(R Z5223 u90 90),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1442 u90 90),(R (R Z7195 u18 18) u82 82),(R Z1442 u90 90),(R Z1442 u90 90)⟩,(R u49 Z2542 49),Z3641⟩,⟨⟨Z691,(R Z5334 u90 90),Z691,Z691⟩,⟨(R Z1763 u102 102),(R (R Z7511 u24 24) u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R (R Z2778 u38 38) u62 62),(R Z4002 u72 72)⟩,⟨⟨Z951,(R Z5539 u90 90),Z951,Z951⟩,(R (R (R Z2078 u72 72) u100 100) u102 102),(R u63 Z3037 63),(R Z4564 u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5093 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1294,Z5839,Z1294,Z1294⟩,Z2300,Z3375⟩,⟨⟨Z484,(R Z5248 u100 100),Z484,Z484⟩,⟨(R Z1497 u95 95),(R (R Z7218 u18 18) u82 82),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u49 Z2609 49),Z3697⟩,⟨⟨Z714,Z5366,Z714,Z714⟩,⟨(R u44 (R u4 Z1827 4) 44),(R (R Z7539 u24 24) u88 88),(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,(R u127 Z2841 127),Z4176⟩,⟨⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z5567 u90 90),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,Z2131,Z3099,Z4660⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5145,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1369,(R (R Z6950 u24 24) u88 88),Z1369,Z1369⟩,Z2352,Z3464⟩,⟨⟨(R u79 Z556 79),(R Z5274 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u126 Z1535 126),(R (R Z7255 u18 18) u82 82),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2670,Z3774⟩,⟨⟨(R u79 Z744 79),(R (R Z5387 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1913,Z7649,Z1913,Z1913⟩,(R (R Z2907 u88 88) u128 128),Z4282⟩,⟨⟨Z1070,(R (R Z5654 u38 38) u102 102),Z1070,Z1070⟩,(R u44 Z2150 44),(R u127 Z3162 127),(R (R Z4774 u72 72) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4822 u72 72) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R (R Z5753 u38 38) u100 100) u102 102),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,(R Z2186 u108 108),(R u63 Z3232 63)⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z5203,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1405,(R (R Z7091 u24 24) u88 88),Z1405,Z1405⟩,(R u49 Z2515 49),Z3614⟩,⟨⟨(R u79 Z648 79),(R Z5313 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7489 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2731 113),Z3868⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5511 u90 90) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2030,Z2989,(R (R Z4478 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4874 u38 38) u72 72) u102 102),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1235,(R (R Z5793 u38 38) u102 102),Z1235,Z1235⟩,(R u44 Z2243 44),Z3319⟩,⟨⟨(R u65 Z434 65),(R Z5227 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1470 u31 31),(R (R (R (R Z7205 u18 18) u24 24) u82 82) u88 88),(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u49 Z2547 49),Z3647⟩,⟨⟨Z702,(R Z5342 u100 100),Z702,Z702⟩,⟨Z1808,(R (R Z7515 u24 24) u88 88),Z1808,Z1808⟩,(R u126 Z2790 126),(R Z4022 u72 72)⟩,⟨⟨Z964,(R (R Z5545 u90 90) u100 100),Z964,Z964⟩,(R (R (R Z2082 u72 72) u100 100) u102 102),(R u127 Z3051 127),(R (R Z4590 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1301,(R (R Z6884 u18 18) u82 82),Z1301,Z1301⟩,Z2326,Z3395⟩,⟨⟨(R u76 Z496 76),(R (R Z5259 u38 38) u102 102),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1502,(R (R Z7227 u18 18) u82 82),Z1502,Z1502⟩,(R u113 Z2623 113),Z3735⟩,⟨⟨Z718,(R (R (R Z5373 u38 38) u100 100) u102 102),Z718,Z718⟩,⟨(R u44 (R u4 Z1833 4) 44),(R (R Z7550 u24 24) u88 88),(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,(R u127 Z2850 127),Z4210⟩,⟨⟨Z1023,(R Z5581 u90 90),Z1023,Z1023⟩,Z2136,(R (R Z3118 u108 108) u128 128),Z4694⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5157 u38 38) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1376,(R (R Z6957 u24 24) u88 88),Z1376,Z1376⟩,(R u126 Z2377 126),Z3506⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R (R Z5279 u38 38) u102 102),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨(R u126 Z1546 126),(R (R Z7272 u18 18) u82 82),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2682,Z3811⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5399,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R Z1922 u102 102),Z7694,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u49 Z2921 49),(R (R Z4334 u38 38) u102 102)⟩,⟨⟨Z1075,Z5660,Z1075,Z1075⟩,Z2154,(R u127 Z3166 127),(R Z4780 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4835 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1151 u24 24) u31 31),(R (R (R Z5757 u38 38) u100 100) u102 102),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,(R u44 Z2191 44),(R u127 Z3253 127)⟩,⟨⟨(R u15 Z320 15),(R Z5208 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u76 Z1426 76),Z7133,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u113 Z2526 113),Z3618⟩,⟨⟨(R u79 Z659 79),Z5323,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1733 u38 38),(R (R Z7501 u24 24) u88 88),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u113 Z2739 113),Z3885⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5523 u38 38) u90 90) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2038,(R u126 Z2997 126),Z4506⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5064 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1260,(R (R Z5799 u38 38) u102 102),Z1260,Z1260⟩,(R u44 Z2248 44),Z3324⟩,⟨⟨(R u65 Z446 65),(R Z5231 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1480,(R (R (R (R Z7209 u18 18) u24 24) u82 82) u88 88),Z1480,Z1480⟩,(R u113 Z2570 113),Z3663⟩,⟨⟨Z706,Z5352,Z706,Z706⟩,⟨(R Z1814 u100 100),(R (R Z7521 u24 24) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2802 u102 102),(R Z4038 u72 72)⟩,⟨⟨Z969,(R (R (R Z5553 u38 38) u90 90) u102 102),Z969,Z969⟩,Z2107,(R u127 Z3062 127),(R (R Z4600 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R u4 Z165 4) u12 12),Z5127,(R (R u4 Z165 4) u12 12),(R (R u4 Z165 4) u12 12)⟩,⟨(R Z1314 u18 18),(R (R Z6906 u18 18) u82 82),(R Z1314 u18 18),(R Z1314 u18 18)⟩,Z2339,Z3418⟩,⟨⟨Z512,Z5264,Z512,Z512⟩,⟨Z1508,(R (R Z7236 u18 18) u82 82),Z1508,Z1508⟩,(R u113 Z2634 113),Z3758⟩,⟨⟨Z722,(R Z5377 u100 100),Z722,Z722⟩,⟨(R u4 Z1837 4),(R (R Z7563 u24 24) u88 88),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2871,Z4238⟩,⟨⟨Z1052,(R (R (R Z5608 u38 38) u100 100) u102 102),Z1052,Z1052⟩,(R u44 Z2140 44),(R (R Z3123 u108 108) u128 128),(R Z4756 u72 72)⟩⟩,⟨⟨⟨Z249,(R (R Z5162 u38 38) u102 102),Z249,Z249⟩,⟨(R Z1388 u95 95),(R (R Z7040 u18 18) u82 82),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u126 Z2384 126),Z3538⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z5292,(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨(R (R Z1628 u24 24) u31 31),(R (R Z7291 u18 18) u82 82),(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,Z2691,Z3823⟩,⟨⟨(R u15 Z762 15),Z5413,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2004,Z7734,Z2004,Z2004⟩,(R u113 Z2940 113),(R Z4406 u90 90)⟩,⟨⟨Z1086,(R Z5710 u100 100),Z1086,Z1086⟩,Z2168,(R u126 Z3211 126),(R Z4788 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z4859 u38 38) u72 72) u100 100) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1168,(R Z5769 u100 100),Z1168,Z1168⟩,Z2230,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z344 79),Z5215,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u76 Z1437 76),(R (R (R (R Z7188 u18 18) u24 24) u82 82) u88 88),(R u76 Z1437 76),(R u76 Z1437 76)⟩,(R u113 Z2531 113),Z3633⟩,⟨⟨Z680,(R (R Z5330 u90 90) u100 100),Z680,Z680⟩,⟨(R Z1737 u38 38),(R (R Z7505 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2750,(R Z3982 u72 72)⟩,⟨⟨Z941,(R (R Z5532 u90 90) u100 100),Z941,Z941⟩,Z2048,(R u126 Z3008 126),Z4538⟩⟩,⟨⟨⟨Z88,Z5076,Z88,Z88⟩,⟨(R Z1285 u90 90),(R (R Z5805 u38 38) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u44 Z2256 44),Z3352⟩,⟨⟨(R u65 Z452 65),Z5240,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1491,(R (R (R (R Z7214 u18 18) u24 24) u82 82) u88 88),Z1491,Z1491⟩,(R Z2593 u82 82),Z3670⟩,⟨⟨Z710,Z5358,Z710,Z710⟩,⟨Z1821,(R (R Z7528 u24 24) u88 88),Z1821,Z1821⟩,(R u63 Z2826 63),(R (R Z4154 u38 38) u102 102)⟩,⟨⟨(R u4 Z990 4),(R Z5559 u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2113,(R u44 Z3085 44),(R (R Z4614 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5135,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1356,(R (R Z6932 u24 24) u88 88),Z1356,Z1356⟩,(R Z2345 u111 111),Z3455⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5269 u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1517,(R (R Z7247 u18 18) u82 82),Z1517,Z1517⟩,Z2664,Z3763⟩,⟨⟨(R u15 Z732 15),(R (R Z5382 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1886,Z7640,Z1886,Z1886⟩,Z2888,Z4262⟩,⟨⟨Z1059,(R (R Z5618 u38 38) u102 102),Z1059,Z1059⟩,Z2146,(R u127 (R u126 Z3151 126) 127),(R Z4768 u72 72)⟩⟩,⟨⟨⟨(R Z272 u38 38),Z5195,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1393 u95 95),(R (R Z7046 u18 18) u82 82),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u126 Z2393 126),Z3553⟩,⟨⟨(R u15 Z621 15),Z5298,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1653 u88 88) u95 95),(R (R Z7309 u24 24) u88 88),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,(R Z2697 u100 100),Z3831⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5424 u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2010,Z7758,Z2010,Z2010⟩,(R u113 Z2952 113),(R Z4430 u100 100)⟩,⟨⟨Z1111,(R Z5715 u100 100),Z1111,Z1111⟩,Z2172,(R u126 Z3221 126),(R Z4792 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R (R Z4817 u38 38) u72 72) u90 90) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5736,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,(R Z2183 u108 108),(R (R u126 Z3226 126) u128 128)⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z5200,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1399,(R (R Z7084 u24 24) u88 88),Z1399,Z1399⟩,(R (R (R Z2501 u108 108) u111 111) u128 128),Z3589⟩,⟨⟨(R u79 Z645 79),Z5307,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7407 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2707 49),Z3854⟩,⟨⟨(R u79 Z794 79),(R Z5469 u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,(R Z2027 u111 111),Z2961,Z4458⟩⟩,⟨⟨⟨Z35,(R (R (R Z4869 u38 38) u72 72) u102 102),Z35,Z35⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5784 u100 100),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,(R (R Z2238 u108 108) u111 111),(R u63 Z3274 63)⟩,⟨⟨(R u1 Z414 1),(R Z5224 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1452,(R (R (R (R Z7202 u18 18) u24 24) u82 82) u88 88),Z1452,Z1452⟩,(R u49 Z2543 49),Z3642⟩,⟨⟨Z692,(R Z5335 u90 90),Z692,Z692⟩,⟨Z1765,(R (R Z7512 u24 24) u88 88),Z1765,Z1765⟩,(R u126 Z2781 126),(R Z4006 u72 72)⟩,⟨⟨Z952,(R (R (R (R Z5542 u38 38) u90 90) u100 100) u102 102),Z952,Z952⟩,(R (R (R Z2079 u72 72) u100 100) u102 102),(R u127 Z3045 127),(R Z4568 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5103 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1295,Z5841,Z1295,Z1295⟩,Z2303,Z3378⟩,⟨⟨(R u76 Z486 76),Z5254,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1499 u95 95),(R (R Z7220 u18 18) u82 82),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u49 Z2610 49),Z3703⟩,⟨⟨Z715,Z5368,Z715,Z715⟩,⟨(R u4 Z1828 4),(R (R Z7546 u24 24) u88 88),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u127 Z2846 127),Z4190⟩,⟨⟨(R (R Z1020 u68 68) u82 82),(R Z5568 u90 90),(R (R Z1020 u68 68) u82 82),(R (R Z1020 u68 68) u82 82)⟩,Z2133,Z3101,Z4668⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z5148 u38 38) u100 100) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1370,(R (R Z6952 u24 24) u88 88),Z1370,Z1370⟩,Z2355,Z3465⟩,⟨⟨(R u79 Z557 79),(R Z5275 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u126 Z1536 126),(R (R Z7256 u18 18) u82 82),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2671,Z3794⟩,⟨⟨(R u79 Z747 79),Z5390,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1918 u102 102),Z7670,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R (R Z2909 u88 88) u128 128),Z4294⟩,⟨⟨Z1071,Z5656,Z1071,Z1071⟩,(R u44 Z2151 44),(R u127 Z3163 127),(R (R (R Z4775 u38 38) u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4823 u72 72) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,(R (R (R Z5754 u38 38) u100 100) u102 102),Z1129,Z1129⟩,Z2187,(R u63 Z3234 63)⟩,⟨⟨Z300,Z5204,Z300,Z300⟩,⟨Z1407,(R (R Z7092 u24 24) u88 88),Z1407,Z1407⟩,(R u49 Z2518 49),Z3615⟩,⟨⟨(R u79 Z656 79),Z5316,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7490 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2732 113),Z3875⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5514 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2035,(R Z2990 u62 62),Z4482⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5057,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1236,(R (R Z5796 u38 38) u102 102),Z1236,Z1236⟩,(R u44 Z2244 44),Z3320⟩,⟨⟨(R u65 Z437 65),(R Z5228 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1471 u31 31),(R (R (R (R Z7206 u18 18) u24 24) u82 82) u88 88),(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u49 Z2549 49),Z3649⟩,⟨⟨Z703,Z5345,Z703,Z703⟩,⟨Z1809,(R (R Z7516 u24 24) u88 88),Z1809,Z1809⟩,Z2792,(R Z4026 u72 72)⟩,⟨⟨Z965,(R (R Z5547 u90 90) u100 100),Z965,Z965⟩,Z2083,(R u127 Z3056 127),(R (R Z4593 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z5111 u90 90),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1304,(R (R Z6887 u24 24) u88 88),Z1304,Z1304⟩,Z2327,Z3397⟩,⟨⟨(R u76 Z498 76),Z5261,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1503,(R (R Z7228 u18 18) u82 82),Z1503,Z1503⟩,(R u113 Z2624 113),Z3742⟩,⟨⟨Z719,(R Z5374 u100 100),Z719,Z719⟩,⟨(R u4 Z1834 4),(R (R Z7551 u24 24) u88 88),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u127 Z2852 127),(R Z4214 u100 100)⟩,⟨⟨Z1025,(R Z5598 u100 100),Z1025,Z1025⟩,(R u44 Z2137 44),(R Z3119 u128 128),Z4696⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5158 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1377,(R (R Z6958 u24 24) u88 88),Z1377,Z1377⟩,Z2378,Z3517⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R Z5281 u38 38) u102 102),(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨(R Z1547 u90 90),(R (R Z7275 u18 18) u82 82),(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2684,Z3813⟩,⟨⟨Z758,Z5401,Z758,Z758⟩,⟨Z1977,Z7696,Z1977,Z1977⟩,(R u49 Z2927 49),(R Z4374 u90 90)⟩,⟨⟨Z1076,(R (R (R Z5663 u38 38) u100 100) u102 102),Z1076,Z1076⟩,Z2155,(R u126 Z3208 126),(R Z4782 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4849 u72 72) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R (R Z5758 u38 38) u100 100) u102 102),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,(R u44 Z2197 44),(R u127 Z3254 127)⟩,⟨⟨(R u79 Z340 79),Z5211,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u76 Z1428 76),Z7159,(R u76 Z1428 76),(R u76 Z1428 76)⟩,(R u113 Z2527 113),Z3619⟩,⟨⟨(R u79 Z660 79),(R Z5327 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1734 u38 38),(R (R Z7502 u24 24) u88 88),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u113 Z2743 113),Z3886⟩,⟨⟨Z917,(R Z5525 u90 90),Z917,Z917⟩,Z2039,(R u126 Z3002 126),Z4522⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5067,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1274,(R (R Z5800 u38 38) u102 102),Z1274,Z1274⟩,(R u44 Z2250 44),Z3326⟩,⟨⟨(R u65 Z447 65),(R Z5232 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1481,(R (R (R (R Z7211 u18 18) u24 24) u82 82) u88 88),Z1481,Z1481⟩,(R u113 Z2572 113),Z3665⟩,⟨⟨Z707,(R Z5353 u100 100),Z707,Z707⟩,⟨(R Z1815 u100 100),(R (R Z7524 u24 24) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2806,Z4126⟩,⟨⟨Z970,(R (R (R Z5555 u38 38) u90 90) u102 102),Z970,Z970⟩,Z2108,(R u127 Z3063 127),(R (R Z4606 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5128 u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1341,(R (R Z6907 u18 18) u82 82),Z1341,Z1341⟩,Z2340,Z3420⟩,⟨⟨(R u15 Z531 15),Z5265,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1511,(R (R Z7237 u18 18) u82 82),Z1511,Z1511⟩,(R u113 Z2635 113),Z3759⟩,⟨⟨Z723,(R Z5378 u100 100),Z723,Z723⟩,⟨(R u44 (R u4 Z1838 4) 44),(R (R Z7564 u24 24) u88 88),(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,(R Z2883 u24 24),Z4242⟩,⟨⟨Z1053,(R Z5610 u100 100),Z1053,Z1053⟩,Z2141,Z3124,(R Z4757 u72 72)⟩⟩,⟨⟨⟨Z258,(R (R Z5163 u38 38) u102 102),Z258,Z258⟩,⟨(R Z1389 u95 95),(R (R Z7042 u18 18) u82 82),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u126 Z2386 126),Z3540⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z5294,(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨(R Z1629 u31 31),(R (R Z7292 u18 18) u82 82),(R Z1629 u31 31),(R Z1629 u31 31)⟩,(R Z2694 u100 100),Z3826⟩,⟨⟨(R u15 Z766 15),Z5415,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2006,Z7738,Z2006,Z2006⟩,(R u113 Z2943 113),(R Z4410 u90 90)⟩,⟨⟨Z1096,(R Z5711 u100 100),Z1096,Z1096⟩,Z2169,(R u126 Z3212 126),(R (R Z4789 u72 72) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4861 u72 72) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1171,(R Z5770 u100 100),Z1171,Z1171⟩,Z2231,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z346 79),Z5217,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1438,(R (R Z7191 u18 18) u82 82),Z1438,Z1438⟩,(R u113 Z2533 113),Z3635⟩,⟨⟨Z688,(R (R (R Z5331 u38 38) u90 90) u102 102),Z688,Z688⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z7508 u24 24) u88 88),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,Z2753,(R Z3986 u72 72)⟩,⟨⟨Z948,(R (R (R Z5533 u38 38) u90 90) u102 102),Z948,Z948⟩,Z2049,(R Z3015 u90 90),Z4542⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5077,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1286 u90 90),(R (R Z5809 u38 38) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u44 Z2259 44),Z3353⟩,⟨⟨Z459,Z5243,Z459,Z459⟩,⟨Z1492,(R (R Z7215 u18 18) u82 82),Z1492,Z1492⟩,Z2594,Z3680⟩,⟨⟨Z711,Z5359,Z711,Z711⟩,⟨(R u4 Z1822 4),(R (R Z7529 u24 24) u88 88),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u127 Z2834 127),Z4158⟩,⟨⟨Z1005,(R Z5562 u90 90),Z1005,Z1005⟩,Z2115,Z3086,Z4634⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5138 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1361,(R (R Z6947 u24 24) u88 88),Z1361,Z1361⟩,(R Z2347 u111 111),Z3456⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5270 u100 100),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1528,(R (R Z7248 u18 18) u82 82),Z1528,Z1528⟩,Z2665,Z3764⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R (R Z5383 u38 38) u102 102),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R Z1894 u38 38),Z7641,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2891,Z4266⟩,⟨⟨Z1063,(R (R Z5621 u38 38) u102 102),Z1063,Z1063⟩,(R u44 Z2147 44),(R u127 (R u126 Z3152 126) 127),(R (R Z4770 u72 72) u90 90)⟩⟩,⟨⟨⟨Z281,Z5196,Z281,Z281⟩,⟨Z1394,(R (R Z7047 u18 18) u82 82),Z1394,Z1394⟩,(R Z2396 u102 102),Z3564⟩,⟨⟨(R u15 Z622 15),Z5299,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1654 u88 88) u95 95) u128 128),(R (R Z7311 u24 24) u88 88),(R (R (R Z1654 u88 88) u95 95) u128 128),(R (R (R Z1654 u88 88) u95 95) u128 128)⟩,(R Z2698 u100 100),Z3832⟩,⟨⟨(R u79 Z787 79),Z5450,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2013,Z7765,Z2013,Z2013⟩,(R u113 Z2953 113),(R (R Z4434 u38 38) u102 102)⟩,⟨⟨Z1112,(R (R Z5718 u38 38) u102 102),Z1112,Z1112⟩,Z2179,(R u126 Z3222 126),(R Z4794 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4818 u72 72) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1126 u88 88),Z5741,(R Z1126 u88 88),(R Z1126 u88 88)⟩,(R Z2184 u108 108),(R (R u126 Z3227 126) u128 128)⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z5201,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1401,(R (R Z7085 u24 24) u88 88),Z1401,Z1401⟩,(R (R (R Z2503 u108 108) u111 111) u128 128),Z3591⟩,⟨⟨(R u79 Z646 79),Z5308,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7408 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2719 49),Z3861⟩,⟨⟨Z811,(R (R Z5474 u38 38) u102 102),Z811,Z811⟩,(R Z2028 u111 111),Z2965,Z4462⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4872 u38 38) u72 72) u102 102),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5789 u38 38) u102 102),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,(R (R Z2240 u108 108) u111 111),Z3317⟩,⟨⟨(R u1 Z415 1),(R (R Z5225 u90 90) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1464,(R (R (R (R Z7203 u18 18) u24 24) u82 82) u88 88),Z1464,Z1464⟩,(R u49 Z2544 49),Z3644⟩,⟨⟨Z694,(R Z5336 u90 90),Z694,Z694⟩,⟨Z1770,(R (R Z7513 u24 24) u88 88),Z1770,Z1770⟩,Z2783,(R (R (R Z4014 u38 38) u72 72) u102 102)⟩,⟨⟨Z960,(R (R Z5543 u90 90) u100 100),Z960,Z960⟩,(R (R Z2080 u72 72) u102 102),(R u127 Z3049 127),(R Z4576 u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5104 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1298,Z5848,Z1298,Z1298⟩,Z2304,Z3380⟩,⟨⟨(R u76 Z489 76),Z5255,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1500,(R (R Z7224 u18 18) u82 82),Z1500,Z1500⟩,(R u113 Z2621 113),Z3726⟩,⟨⟨Z716,Z5369,Z716,Z716⟩,⟨(R u4 Z1831 4),(R (R Z7548 u24 24) u88 88),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u127 Z2847 127),Z4202⟩,⟨⟨(R (R Z1021 u68 68) u88 88),(R Z5569 u90 90),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,Z2134,Z3106,Z4680⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5150 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1371,(R (R Z6955 u24 24) u88 88),Z1371,Z1371⟩,Z2361,Z3500⟩,⟨⟨(R u76 Z594 76),(R (R Z5277 u38 38) u102 102),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u126 Z1541 126),(R (R Z7263 u18 18) u82 82),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2678,Z3799⟩,⟨⟨(R u79 Z748 79),Z5397,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1919 u102 102),Z7685,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R Z2910 u88 88) u128 128),Z4298⟩,⟨⟨Z1072,Z5658,Z1072,Z1072⟩,(R u44 Z2152 44),(R u127 Z3164 127),(R Z4777 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4828 u72 72) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1141,(R (R (R Z5755 u38 38) u100 100) u102 102),Z1141,Z1141⟩,(R Z2188 u108 108),(R u63 Z3238 63)⟩,⟨⟨(R u15 Z308 15),Z5205,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1409,(R (R Z7094 u24 24) u88 88),Z1409,Z1409⟩,(R u49 Z2524 49),Z3616⟩,⟨⟨(R u79 Z657 79),(R Z5317 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7494 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2733 113),Z3880⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5521 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2036,(R u126 Z2992 126),Z4498⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5059 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1242,(R (R Z5797 u38 38) u102 102),Z1242,Z1242⟩,(R u44 Z2245 44),Z3321⟩,⟨⟨(R u65 Z440 65),(R Z5229 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1478,(R (R (R (R Z7207 u18 18) u24 24) u82 82) u88 88),Z1478,Z1478⟩,(R u113 Z2568 113),Z3651⟩,⟨⟨Z704,Z5348,Z704,Z704⟩,⟨(R Z1812 u100 100),(R (R Z7518 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u126 Z2794 126),(R Z4030 u72 72)⟩,⟨⟨Z966,(R (R Z5548 u90 90) u100 100),Z966,Z966⟩,Z2084,(R u127 Z3057 127),(R (R Z4595 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u4 Z160 4),(R Z5112 u90 90),(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1307,(R (R (R (R Z6903 u18 18) u24 24) u82 82) u88 88),Z1307,Z1307⟩,Z2328,Z3399⟩,⟨⟨(R u76 Z500 76),Z5262,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1505,(R (R Z7231 u18 18) u82 82),Z1505,Z1505⟩,(R u113 Z2632 113),Z3746⟩,⟨⟨Z720,(R Z5375 u100 100),Z720,Z720⟩,⟨(R u44 Z1835 44),(R (R Z7553 u24 24) u88 88),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2855,(R (R Z4218 u38 38) u102 102)⟩,⟨⟨Z1048,Z5601,Z1048,Z1048⟩,(R u44 Z2138 44),(R (R Z3120 u108 108) u128 128),Z4710⟩⟩,⟨⟨⟨Z244,(R (R Z5159 u38 38) u102 102),Z244,Z244⟩,⟨Z1382,Z7023,Z1382,Z1382⟩,(R u126 Z2380 126),Z3531⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z5282 u38 38) u102 102),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1606,(R (R Z7277 u18 18) u82 82),Z1606,Z1606⟩,Z2686,Z3816⟩,⟨⟨(R u15 Z760 15),Z5404,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2001 u47 47),Z7722,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u49 Z2930 49),(R Z4378 u90 90)⟩,⟨⟨Z1084,(R (R Z5673 u38 38) u102 102),Z1084,Z1084⟩,Z2156,(R u126 Z3209 126),(R (R Z4785 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4850 u38 38) u72 72) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R (R Z5759 u38 38) u100 100) u102 102),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,(R u44 Z2198 44),(R u127 Z3257 127)⟩,⟨⟨(R u79 Z341 79),(R Z5212 u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1429,(R (R (R (R Z7174 u18 18) u24 24) u82 82) u88 88),Z1429,Z1429⟩,(R u113 Z2529 113),Z3620⟩,⟨⟨Z669,(R Z5328 u90 90),Z669,Z669⟩,⟨(R Z1735 u38 38),(R (R Z7503 u24 24) u88 88),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u113 Z2744 113),(R Z3895 u72 72)⟩,⟨⟨Z922,(R Z5528 u90 90),Z922,Z922⟩,Z2040,(R u126 Z3003 126),Z4526⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5071,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1282 u90 90),(R (R Z5802 u38 38) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u44 Z2253 44),Z3327⟩,⟨⟨(R u65 Z449 65),Z5236,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1482,(R (R (R (R Z7212 u18 18) u24 24) u82 82) u88 88),Z1482,Z1482⟩,(R u113 Z2573 113),Z3666⟩,⟨⟨Z708,(R (R Z5354 u38 38) u102 102),Z708,Z708⟩,⟨Z1817,(R (R Z7525 u24 24) u88 88),Z1817,Z1817⟩,(R u63 Z2814 63),(R Z4134 u90 90)⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5556 u38 38) u90 90) u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2110,Z3068,(R (R Z4608 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5129 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1343,(R (R Z6908 u18 18) u82 82),Z1343,Z1343⟩,(R Z2342 u111 111),Z3451⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5266,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1512,(R (R Z7245 u18 18) u82 82),Z1512,Z1512⟩,(R u113 Z2636 113),Z3761⟩,⟨⟨(R u15 Z726 15),(R Z5379 u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1871,(R (R Z7565 u24 24) u88 88),Z1871,Z1871⟩,(R Z2884 u24 24),Z4246⟩,⟨⟨Z1057,(R Z5613 u100 100),Z1057,Z1057⟩,Z2143,(R u63 Z3136 63),(R (R (R Z4759 u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨Z261,Z5193,Z261,Z261⟩,⟨(R Z1390 u95 95),(R (R Z7043 u18 18) u82 82),(R Z1390 u95 95),(R Z1390 u95 95)⟩,Z2387,Z3542⟩,⟨⟨Z618,Z5295,Z618,Z618⟩,⟨(R (R Z1630 u24 24) u31 31),(R (R Z7307 u24 24) u88 88),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,Z2695,Z3829⟩,⟨⟨(R u15 Z767 15),(R (R Z5421 u90 90) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2007,Z7751,Z2007,Z2007⟩,(R u113 Z2946 113),Z4422⟩,⟨⟨(R (R Z1102 u18 18) u24 24),(R Z5713 u100 100),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,Z2170,(R u126 Z3213 126),(R (R (R Z4790 u38 38) u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4864 u72 72) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1174,(R Z5772 u100 100),Z1174,Z1174⟩,Z2235,(R u63 Z3271 63)⟩,⟨⟨(R Z349 u72 72),Z5219,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u76 Z1439 76),(R (R Z7192 u18 18) u82 82),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u113 Z2534 113),Z3637⟩,⟨⟨Z689,(R Z5332 u90 90),Z689,Z689⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z7509 u24 24) u88 88),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R (R Z2774 u38 38) u62 62),(R (R Z3994 u72 72) u90 90)⟩,⟨⟨Z949,(R Z5535 u90 90),Z949,Z949⟩,Z2050,Z3018,(R (R (R Z4554 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5078 u100 100),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1289,(R (R Z5811 u38 38) u102 102),Z1289,Z1289⟩,(R u44 (R Z2265 u12 12) 44),Z3357⟩,⟨⟨Z465,Z5245,Z465,Z465⟩,⟨(R Z1495 u95 95),(R (R Z7216 u18 18) u82 82),(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u49 Z2597 49),Z3686⟩,⟨⟨Z712,(R Z5363 u100 100),Z712,Z712⟩,⟨(R u4 Z1825 4),(R (R Z7530 u24 24) u88 88),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u127 Z2837 127),Z4170⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z5563 u90 90),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,Z2121,(R u44 Z3087 44),Z4638⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5139 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1364 u31 31),(R (R Z6948 u24 24) u88 88),(R Z1364 u31 31),(R Z1364 u31 31)⟩,Z2348,Z3458⟩,⟨⟨(R u79 Z551 79),(R Z5271 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u126 Z1530 126),(R (R Z7251 u18 18) u82 82),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2666,Z3765⟩,⟨⟨(R u79 Z742 79),(R (R Z5385 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1896 u38 38),Z7642,(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z2897,Z4270⟩,⟨⟨Z1064,Z5647,Z1064,Z1064⟩,(R u44 Z2148 44),(R u127 (R u126 Z3153 126) 127),(R Z4772 u72 72)⟩⟩,⟨⟨⟨Z290,Z5197,Z290,Z290⟩,⟨Z1395,(R (R Z7050 u18 18) u82 82),Z1395,Z1395⟩,Z2454,Z3566⟩,⟨⟨(R u15 Z630 15),Z5300,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R (R Z1656 u88 88) u95 95) u128 128),(R (R Z7399 u24 24) u88 88),(R (R (R Z1656 u88 88) u95 95) u128 128),(R (R (R Z1656 u88 88) u95 95) u128 128)⟩,(R Z2699 u100 100),Z3842⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5464 u38 38) u100 100) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2015,Z7779,Z2015,Z2015⟩,(R u113 Z2955 113),Z4442⟩,⟨⟨Z1122,(R (R Z5721 u38 38) u102 102),Z1122,Z1122⟩,Z2180,(R u126 Z3223 126),(R Z4795 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23519 ok23519)
