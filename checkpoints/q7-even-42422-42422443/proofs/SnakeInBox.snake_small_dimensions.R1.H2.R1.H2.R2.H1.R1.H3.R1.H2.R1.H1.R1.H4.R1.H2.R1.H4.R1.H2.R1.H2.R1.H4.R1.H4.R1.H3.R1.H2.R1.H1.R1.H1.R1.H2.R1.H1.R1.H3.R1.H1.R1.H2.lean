import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s9059 : Store4 := (node (node (node (node (node (lf 1161938600137375748) (lf 15772246187) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1220629) (lf 3490139) (lf 1220629) (lf 1220629)) (node (lf 1342130966160039946) (lf 882810541465698342) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 7047012361) (lf 891820483057057840) (lf 7047012361) (lf 7047012361))) (node (node (lf 13221798021) (lf 16040911055) (lf 13221798021) (lf 13221798021)) (node (lf 103914386186381) (lf 105562780467216) (lf 103914386186381) (lf 103914386186381)) (node (lf 62126769446959) (lf 630578717843881992) (lf 62126769446959) (lf 62126769446959)) (node (lf 100949364644900102929465358) (lf 1062960569982451786) (lf 100949364644900102929465358) (lf 100949364644900102929465358))) (node (node (lf 11476787339) (lf 2056383) (lf 11476787339) (lf 11476787339)) (node (lf 4362346513) (lf 113260972589096) (lf 4362346513) (lf 4362346513)) (node (lf 12886393000) (lf 6125057699778824273932) (lf 12886393000) (lf 12886393000)) (lf 1720518)) (node (node (lf 13892722831) (lf 3162407) (lf 13892722831) (lf 13892722831)) (node (lf 1035923583082487942) (lf 131954281152576) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 516143) (lf 747687701318516772) (lf 516143) (lf 516143)) (lf 876645))) (node (node (node (lf 1138823) (lf 1941738) (lf 1138823) (lf 1138823)) (node (lf 1499287) (lf 3482023) (lf 1499287) (lf 1499287)) (node (lf 128655344099466) (lf 107764957872176) (lf 128655344099466) (lf 128655344099466)) (node (lf 1663051) (lf 1062957271447273520) (lf 1663051) (lf 1663051))) (node (node (lf 13355786375) (lf 111225898279995991998988336) (lf 13355786375) (lf 13355786375)) (node (lf 86441664369572614215221262) (lf 95667980976156) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 62125695639569) (lf 738665112659066888) (lf 62125695639569) (lf 62125695639569)) (lf 1071970524325265550)) (node (node (lf 1946296333) (lf 1056833) (lf 1946296333) (lf 1946296333)) (node (lf 1581217) (lf 1425454) (lf 1581217) (lf 1581217)) (node (lf 138001394393243) (lf 909804095509233676) (lf 138001394393243) (lf 138001394393243)) (lf 138003542139083)) (node (node (lf 82209907429036952849072136) (lf 3195179) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 26940786663461) (lf 860285394489851912) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564847) (lf 90166933192740) (lf 1564847) (lf 1564847)) (lf 6778560549))) (node (node (node (lf 9463472261) (lf 7584210991) (lf 9463472261) (lf 9463472261)) (node (lf 14698127515) (lf 3187075) (lf 14698127515) (lf 14698127515)) (node (lf 91277957943850287122137102) (lf 891820491177246788) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128657491845258) (lf 129749620686896) (lf 128657491845258) (lf 128657491845258))) (node (node (lf 139273) (lf 16175169744) (lf 139273) (lf 139273)) (node (lf 1564833) (lf 113260167282716) (lf 1564833) (lf 1564833)) (node (lf 102266796662930) (lf 909801896485978120) (lf 102266796662930) (lf 102266796662930)) (lf 7583965201)) (node (node (lf 85771571798148) (lf 3375377) (lf 85771571798148) (lf 85771571798148)) (node (lf 1376421) (lf 119858445107246) (lf 1376421) (lf 1376421)) (node (lf 1548349) (lf 7453367388276404027404) (lf 1548349) (lf 1548349)) (lf 1810651)) (node (node (lf 114908697043081) (lf 3375425) (lf 114908697043081) (lf 114908697043081)) (node (lf 57727649128487) (lf 882810539720867852) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953559201) (lf 1062939679261524004) (lf 12953559201) (lf 12953559201)) (lf 130857387475110))) (node (node (node (lf 11074117765) (lf 16175194319) (lf 11074117765) (lf 11074117765)) (node (lf 33537050976269) (lf 85771570872336) (lf 33537050976269) (lf 33537050976269)) (node (lf 35737416622121) (lf 108864469794886) (lf 35737416622121) (lf 35737416622121)) (node (lf 7315628101) (lf 8707773033276978577468) (lf 7315628101) (lf 7315628101))) (node (node (lf 92368641532038) (lf 1711438235333132380) (lf 92368641532038) (lf 92368641532038)) (node (lf 1564823) (lf 105563585773596) (lf 1564823) (lf 1564823)) (node (lf 855784546461073558) (lf 882780300735184904) (lf 855784546461073558) (lf 855784546461073558)) (lf 131955422773392)) (node (node (lf 5301739535) (lf 3359007) (lf 5301739535) (lf 5301739535)) (node (lf 10847144907794660253702) (lf 1785946) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12685099164) (lf 846758100785922068) (lf 12685099164) (lf 12685099164)) (lf 1802448)) (node (node (lf 936836693155233928) (lf 3522881) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 57727112224777) (lf 891817739512496148) (lf 57727112224777) (lf 57727112224777)) (node (lf 126457663250566) (lf 909818391173873702) (lf 126457663250566) (lf 126457663250566)) (lf 15906726059)))) (node (node (node (node (lf 1106053) (lf 925805) (lf 1106053) (lf 1106053)) (node (lf 1243008891726479364) (lf 3318163) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 102266259726474) (lf 105014501376038) (lf 102266259726474) (lf 102266259726474)) (node (lf 860229) (lf 909834881834975280) (lf 860229) (lf 860229))) (node (node (lf 2617368583) (lf 16040911023) (lf 2617368583) (lf 2617368583)) (node (lf 6936696433977169445004) (lf 113259361976336) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 62125695688721) (lf 6936642379230459625480) (lf 62125695688721) (lf 62125695688721)) (lf 100949364644900102929432590)) (node (node (lf 11476885643) (lf 1958079) (lf 11476885643) (lf 11476885643)) (node (lf 1319069) (lf 119858042454056) (lf 1319069) (lf 1319069)) (node (lf 33539064487979) (lf 738667311682322444) (lf 33539064487979) (lf 33539064487979)) (lf 1720470)) (node (node (lf 13892968591) (lf 3211559) (lf 13892968591) (lf 13892968591)) (node (lf 1035927981128999046) (lf 860264503768612872) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1581247) (lf 7231871364596804927524) (lf 1581247) (lf 1581247)) (lf 876647))) (node (node (node (lf 1204363) (lf 1966317) (lf 1204363) (lf 1204363)) (node (lf 172041) (lf 3539313) (lf 172041) (lf 172041)) (node (lf 1053944579064422538) (lf 12818645040) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 6107553867) (lf 108858631045168) (lf 6107553867) (lf 6107553867))) (node (node (lf 11208351879) (lf 111225898279995991730552880) (lf 11208351879) (lf 11208351879)) (node (lf 1319067) (lf 1277980) (lf 1319067) (lf 1319067)) (node (lf 62126769446929) (lf 747672308155727880) (lf 62126769446929) (lf 62126769446929)) (lf 1712209)) (node (node (lf 9887580933094851559428) (lf 8657969217) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1351717) (lf 102266258800686) (lf 1351717) (lf 1351717)) (node (lf 138001260109995) (lf 990868890009862156) (lf 138001260109995) (lf 138001260109995)) (lf 138003407790235)) (node (node (lf 82209907429036952849055752) (lf 3359023) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 22542605918217) (lf 891817738707189768) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581121) (lf 1062939679261065252) (lf 1581121) (lf 1581121)) (lf 16040911047))) (node (node (node (lf 10000343173) (lf 7449731119) (lf 10000343173) (lf 10000343173)) (node (lf 14698373275) (lf 3219847) (lf 14698373275) (lf 14698373275)) (node (lf 1071961176664260774) (lf 909834889686761540) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7315480645) (lf 7305793462074738245692) (lf 7315480645) (lf 7315480645))) (node (node (lf 335881) (lf 1007707) (lf 335881) (lf 335881)) (node (lf 1269903) (lf 119857237147676) (lf 1269903) (lf 1269903)) (node (lf 11437512784544503578646) (lf 74773770403848) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 16174948559)) (node (node (lf 1140973579) (lf 3490065) (lf 1140973579) (lf 1140973579)) (node (lf 1351812) (lf 131953073193006) (lf 1351812) (lf 1351812)) (node (lf 4362575931) (lf 909804097522712588) (lf 4362575931) (lf 4362575931)) (lf 1810589)) (node (node (lf 114909770817677) (lf 3440961) (lf 114909770817677) (lf 114909770817677)) (node (lf 57727112241161) (lf 891817738975625228) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115624304800) (lf 91266444820518) (lf 106115624304800) (lf 106115624304800)) (lf 7584161833))) (node (node (node (lf 13221601413) (lf 16175194287) (lf 13221601413) (lf 13221601413)) (node (lf 51129237020685) (lf 92368640737296) (lf 51129237020685) (lf 51129237020685)) (node (lf 26941189333009) (lf 111057654333503) (lf 26941189333009) (lf 26941189333009)) (node (lf 6241689613) (lf 8707854098070271393852) (lf 6241689613) (lf 6241689613))) (node (node (lf 92368641532036) (lf 14020102023849020457020) (lf 92368641532036) (lf 92368641532036)) (node (lf 855771900466610318) (lf 95668786282536) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1581239) (lf 891787499989942280) (lf 1581239) (lf 1581239)) (lf 1794259)) (node (node (lf 5301985295) (lf 3178789) (lf 5301985295) (lf 5301985295)) (node (lf 127005875364007) (lf 1966192) (lf 127005875364007) (lf 127005875364007)) (node (lf 12886450332) (lf 8707709960891962720276) (lf 12886450332) (lf 12886450332)) (lf 1802400)) (node (node (lf 3422724115) (lf 3547567) (lf 3422724115) (lf 3422724115)) (node (lf 57727649128457) (lf 105013293416468) (lf 57727649128457) (lf 57727649128457)) (node (lf 581701) (lf 8707773021182350671910) (lf 581701) (lf 581701)) (lf 16040943787)))) (node (node (node (node (lf 1138821) (lf 16108069098) (lf 1138821) (lf 1138821)) (node (lf 85771907383428) (lf 3514795) (lf 85771907383428) (lf 85771907383428)) (node (lf 128655344124075) (lf 882810541734133802) (lf 128655344124075) (lf 128655344124075)) (node (lf 565257) (lf 990899676335603760) (lf 565257) (lf 565257))) (node (node (lf 2617434119) (lf 16040714415) (lf 2617434119) (lf 2617434119)) (node (lf 270351) (lf 131951059927056) (lf 270351) (lf 270351)) (node (lf 35737416572945) (lf 6125057697579801018376) (lf 35737416572945) (lf 35737416572945)) (lf 114912858300615)) (node (node (lf 13624369291) (lf 16779165886) (lf 13624369291) (lf 13624369291)) (node (lf 12953329809) (lf 131952670539816) (lf 12953329809) (lf 12953329809)) (node (lf 103916399583387) (lf 747674510937079820) (lf 103916399583387) (lf 103916399583387)) (lf 1622166)) (node (node (lf 1187857) (lf 3375401) (lf 1187857) (lf 1187857)) (node (lf 1035927981531652230) (lf 860268901815189512) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1564859) (lf 7453232293481722200100) (lf 1564859) (lf 1564859)) (lf 1925351))) (node (node (node (lf 1089541) (lf 7584211047) (lf 1089541) (lf 1089541)) (node (lf 1261025489326342152) (lf 3252619) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 1433647) (lf 105015306682418) (lf 1433647) (lf 1433647)) (node (lf 128657491869899) (lf 1062960569982206000) (lf 128657491869899) (lf 128657491869899))) (node (node (lf 11208417415) (lf 16175186156) (lf 11208417415) (lf 11208417415)) (node (lf 1319063) (lf 100066027552796) (lf 1319063) (lf 1319063)) (node (lf 11215908654132681310224) (lf 747672311913824264) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 7583965263)) (node (node (lf 85771571798154) (lf 3195139) (lf 85771571798154) (lf 85771571798154)) (node (lf 160531382312964) (lf 105564793733166) (lf 160531382312964) (lf 160531382312964)) (node (lf 138001260044443) (lf 1062926485121531916) (lf 138001260044443) (lf 138001260044443)) (lf 761947)) (node (node (lf 114908697059469) (lf 3244337) (lf 114908697059469) (lf 114908697059469)) (node (lf 57727112241189) (lf 990896930509520904) (lf 57727112241189) (lf 57727112241189)) (node (lf 11806492703664705601568) (lf 882795693897973796) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16040911015))) (node (node (node (lf 11074084997) (lf 16175194347) (lf 11074084997) (lf 11074084997)) (node (lf 15944730714125) (lf 3506557) (lf 15944730714125) (lf 15944730714125)) (node (lf 1071961176664260750) (lf 107764958167108) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5033730061) (lf 882808888037507132) (lf 5033730061) (lf 5033730061))) (node (node (lf 92918464454789) (lf 16846119099) (lf 92918464454789) (lf 92918464454789)) (node (lf 1564827) (lf 131951865233436) (lf 1564827) (lf 1564827)) (node (lf 11437512784544503480342) (lf 1062924286098276360) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 14027448465)) (node (node (lf 1140973575) (lf 3293461) (lf 1140973575) (lf 1140973575)) (node (lf 1368103) (lf 1572928) (lf 1368103) (lf 1368103)) (node (lf 4362575901) (lf 8707854071681992327180) (lf 4362575901) (lf 4362575901)) (lf 778331)) (node (node (lf 720655664502898824) (lf 3473729) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 26940786647049) (lf 105012756545548) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613956) (lf 7453367402570055188518) (lf 1613956) (lf 1613956)) (lf 16040960235))) (node (node (node (lf 11074183301) (lf 16040943823) (lf 11074183301) (lf 11074183301)) (node (lf 51131384569877) (lf 95667175669776) (lf 51131384569877) (lf 51131384569877)) (node (lf 62125695688745) (lf 111057654505546) (lf 62125695688745) (lf 62125695688745)) (node (lf 7315431437) (lf 891820485338775620) (lf 7315431437) (lf 7315431437))) (node (node (lf 2885787659) (lf 974959) (lf 2885787659) (lf 2885787659)) (node (lf 270353) (lf 1376296) (lf 270353) (lf 270353)) (node (lf 1499305) (lf 1062924286098735112) (lf 1499305) (lf 1499305)) (lf 1810643)) (node (node (lf 9731956871) (lf 3227941) (lf 9731956871) (lf 9731956871)) (node (lf 819750800968704134) (lf 113262583201856) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 532543) (lf 909808495569223700) (lf 532543) (lf 532543)) (lf 1704096)) (node (node (lf 10134659219) (lf 3359055) (lf 10134659219) (lf 10134659219)) (node (lf 10920940892388331929608) (lf 860278799299035172) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 860231) (lf 7453367404769078444074) (lf 860231) (lf 860231)) (lf 16846250187)))) (node (node (node (node (lf 1204357) (lf 16108069098) (lf 1204357) (lf 1204357)) (node (lf 450583) (lf 3457393) (lf 450583) (lf 450583)) (node (lf 128654538793098) (lf 105014769811498) (lf 128654538793098) (lf 128654538793098)) (node (lf 860169) (lf 107759119401008) (lf 860169) (lf 860169))) (node (node (lf 10134560903) (lf 1974385) (lf 10134560903) (lf 10134560903)) (node (lf 221199) (lf 92369446043676) (lf 221199) (lf 221199)) (node (lf 62126769446953) (lf 738665108900970504) (lf 62126769446953) (lf 62126769446953)) (lf 131405666967751)) (node (node (lf 13624500363) (lf 1056881) (lf 13624500363) (lf 13624500363)) (node (lf 1319057) (lf 8855220874082240544808) (lf 1319057) (lf 1319057)) (node (lf 138001394393259) (lf 882782497342357516) (lf 138001394393259) (lf 138001394393259)) (lf 104576584825608357357895706)) (node (node (lf 82209907429028706310520840) (lf 3162411) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1384489) (lf 860277697908342792) (lf 1384489) (lf 1384489)) (node (lf 1564855) (lf 747687705076613156) (lf 1564855) (lf 1564855)) (lf 1917158))) (node (node (node (lf 1409392645) (lf 7584211023) (lf 1409392645) (lf 1409392645)) (node (lf 6107144219) (lf 3449251) (lf 6107144219) (lf 6107144219)) (node (lf 26941189349415) (lf 105015977771068) (lf 26941189349415) (lf 26941189349415)) (node (lf 128656686538890) (lf 1062970465587003440) (lf 128656686538890) (lf 128656686538890))) (node (node (lf 13356032135) (lf 16175186128) (lf 13356032135) (lf 13356032135)) (node (lf 1319055) (lf 105563585773596) (lf 1319055) (lf 1319055)) (node (lf 12483739827) (lf 882780298319101960) (lf 12483739827) (lf 12483739827)) (lf 5436465169)) (node (node (lf 85771370446980) (lf 3293453) (lf 85771370446980) (lf 85771370446980)) (node (lf 1315106069458231300) (lf 113261375242286) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 9224227824150620029082) (lf 8707709956493916209164) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 761885)) (node (node (lf 114908697059465) (lf 3424567) (lf 114908697059465) (lf 114908697059465)) (node (lf 26940786663433) (lf 860278797688422412) (lf 26940786663433) (lf 26940786663433)) (node (lf 11806492703664705503264) (lf 909817291662245924) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 15503777959))) (node (node (node (lf 13221568645) (lf 16175194343) (lf 13221568645) (lf 13221568645)) (node (lf 18143888187405) (lf 3383707) (lf 18143888187405) (lf 18143888187405)) (node (lf 1071961176664227982) (lf 1062957277017636932) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7315480589) (lf 891816087292264508) (lf 7315480589) (lf 7315480589))) (node (node (lf 92368171745412) (lf 138004414546106) (lf 92368171745412) (lf 92368171745412)) (node (lf 1237135) (lf 102265050841116) (lf 1237135) (lf 1237135)) (node (lf 12282290327) (lf 7305793433487435923464) (lf 12282290327) (lf 12282290327)) (lf 16174948497)) (node (node (lf 3154255887) (lf 3424537) (lf 3154255887) (lf 3154255887)) (node (lf 30239724216359) (lf 1687630) (lf 30239724216359) (lf 30239724216359)) (node (lf 12886450362) (lf 7231970434992514236436) (lf 12886450362) (lf 12886450362)) (lf 778319)) (node (node (lf 936836693155233932) (lf 3506497) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 57727649128485) (lf 860278798225293332) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630279) (lf 882796793409601574) (lf 1630279) (lf 1630279)) (lf 16846266603))) (node (node (node (lf 13221666949) (lf 16040943791) (lf 13221666949) (lf 13221666949)) (node (lf 51131384569869) (lf 1179664) (lf 51131384569869) (lf 51131384569869)) (node (lf 35737416622097) (lf 129755190755432) (lf 35737416622097) (lf 35737416622097)) (node (lf 7315628045) (lf 909834883848290372) (lf 7315628045) (lf 7315628045))) (node (node (lf 11476770955) (lf 2056431) (lf 11476770955) (lf 11476770955)) (node (lf 532513) (lf 105564391079976) (lf 532513) (lf 532513)) (node (lf 1581225) (lf 8707529812508821061644) (lf 1581225) (lf 1581225)) (lf 1810629)) (node (node (lf 11745239183) (lf 3309861) (lf 11745239183) (lf 11745239183)) (node (lf 1035927981531660455) (lf 119859653066816) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 516151) (lf 8707854076080038838292) (lf 516151) (lf 516151)) (lf 843877)) (node (node (lf 10403094675) (lf 3490127) (lf 10403094675) (lf 10403094675)) (node (lf 92919873962120) (lf 860290894061338662) (lf 92919873962120) (lf 92919873962120)) (node (lf 581641) (lf 909820590197129258) (lf 581641) (lf 581641)) (lf 16846250155)))))
set_option maxRecDepth 524288 in
private def p9059 : Prog := (q (ReplayFast.packedGroup 6 0x72011c183014500760c1837c802703a40db806501c200a41bc836f06360c7401b80050512004c1cf835d0116097c12e824f049a00741bf819d05060e8200ec03d021e007402582c7025a0094011809701320254041815081d30384074810101e3096401481a502f20794002818e801b003401b40e981c2096403880e901ee065407840f780520a22074c0f701d203ea07bc34501ee0d020a1c1f503ee0912082c08f01b101060fc804081e304141b180f106d9041607b80e906ed040608080f701d20de2080c36f01e20d9207dc0f10685033608781430595010606681050082045a06cc05f022d0296047822c80d707240ab406780ce029403540cf82d2086c12240cb842a08b2000c00101b1028e0518317019e032c17881650756065c18940cf8612033c0b482c881470c240b480a30592033e001810f0609007600e81e103be06fc080401d819e007412d81e304ce040200ec01d019d024e0498235029d02a607d81dc811707a40454047808e02a2017c02f039d012614f80490555073e0f78178834f05ec19d41a3828e0a1a0d0c1630436099412281f704110636060828100d105b6095816c82c306cc0ea415783fa0632053c0a7034103e610981a281c307bc07040f5834e042a075c1ed01bd024604880ea81db03b40b640f382ae0b02077c33501f20daa076c27902c1024607780f5012103ae075833301da0c9a075c0eb01e60d82075c0f901d60dca076c0f901da0caa0e3c1c7071605ec1c341c782fa060c1c0418183020ccc0c283868303061c0c1832e82db092c0ae4161849608a203bc07104b101860638061036a01da0a8c24b02d902de05680b6825301d402f8126811f085404782da82430b5c0c582d882330b740c582de81f702b40e1408f843e046407d821f027e023c0618120811f03140b98151027e076c0ee81d1036a04a404782d1023a0b0a094c2c1023a0b3a092c1f5040d0486153811d0551046e09082a882330b5409082c881f7089c10f8181027e048a008c011006d03d607b80e9065903be07d80ef01ea0d9a00fc01f02360a8408c829c82370a6c00fc01f024a046c16641278252049c170811905a50566063828c803b007412d4129824e0b12091c123058a0a9408d82d2823f0584162811f0549038601780e081230c9407883288013024c0488158800b0014004803680fb004c03e412382460474094829c837f09a406c41238536048c15d4145828a0422093c1bf0242049c15d41bf857e047416640b7816e01d20c0c181024604841504181859a04ac14e416182c20a84093829a82c304a409582be82af062c16140ab815602cc03a4153805205e208fc12505c103960d880e482230584088410b83d605e2072c20f00b209dc13a825304fe09b40e3806881a700fc08440cd83f20422010c02101a502a610081908003098c000408b81d2033a041c0a904e1007613080d88037079410440038006006c00e401f8576047c15f401b80360c54072817b0631006e072818302fa0c4200bc201008e042a003c1e5031d000e00e817501ca059c0b48003000e003400f80170042006c06e80e702a6020c175808b05f1020e04182fb03020b92041c16502ce04c40bf82e705d201ec066825f04aa020c04d81bf05d9054e17a82f303020b8a072c16702d207bc01780e4819705940b48102814705940b481ce803b007405140b182ca058c0ab40a382ca058c0ab80cb05fa006417782f702ca02c405a816305fe028c04c8152803b032c00e82fc81970c0c06581830601054e15c8153056d032e14780cb052603fa081c03f020504be0b28167025d0a4e00b8174851f059c0b18140851b06d40ee41b7818e06dc0ee422b80b608aa140c28102b90a2e1c8833d01ea0dc2144c017006d013e0018009009d0a0e0fc8106837706ec0e14225844a0a0a09cc0b702710a1e0ff81088507018c08b4085837602120ebc06303ad08ee0ca83888457084c0d0401d803a034a0e7c1f90209032606481da8347016c0d141c780b2068c0c0822a811f080c12381cf011e08cc0c5823b0506071a142c233038d0a0e13e82948503094c13b411580be045213cc279051509ee06381da84b3031c0ee425184b20942117c21b0229075e112811481e703cc1b441d5843208ba0b7c1690751044608e811082bb05740b7415f81820e9209ac15f026905b60ae816c838f07540e341a183ae068213cc27b04f109fe142827e84fb0a141404253850a094a127c283049d09b6144828681530a5c0544259852e09f2126c28d04d902a612c80a88003093400041a383ae068a061c0c3052500ee0b4803a822705a4089413982ce04e212bc28f04ad09be147826e84cb086c116407980f2099210ac217042a079a0a7c165029d0eb60f68244875708040238108822f05a408b43a98226087e111821f03cd095614182548033006406943a783ca08da1d1c1ef074509ae064817280a3031c028421181920772099c15f026501e614b826a80a3017c03c404d809a001402841118422035c088429383a6076a044c05f018a01d2042c089038501fe00d81748077086c08b40398076000c01c407d810a01fc03e80ba822b05a408a4291844a06a2133c29104cd098e149826284d3098c149826884c30a44130417382c605ca1d2c057023e01a21d1c02f01c500b6015802d0175) (q (ReplayFast.packedGroup 6 0xb740188014801b005c002816103560b3c00680590062005409f82cc8033014c0b08217002e0a4c012401780720292000c0010091004e000804680230004026400f80020a7a006c0010539001601c8230800309640008005018e076c0de800c800b00140018001006500160da800100320012006c0b70385002609d8009027e0af2002c0ff00fe00bc0154001800a04fc00d80c704b201bc0208071001a004c00d800d04b201c40ad8001018e01bc02080bb001e001401a8011002d006e0e9827a802f020403081b7007a00dc1cc81d10241004e0ad8001036e00f401b4011805205d404b400d836e082a005c00b00ba0992005c01b04c9001e02b806904a208aa001c00300160af2001c003000a001c06380ac800f000c075800700be034a003c08f0046000c00680eb029a001c02d81370281001e0018005036e01440934003823e007c047822d002203cc0f3800701b6035c01d80850005004608f808f045a007c00d822d012607e40f3400981ce001400980e704d605c400480050016068410580e701a200f4077828a8017039c01f8021003a04ec0088173015e031409181d70042039c1d1808f0016005a008c3a3011e05c400880e901be012c0f280b300890046008802d03ae002606f804b001202e2016c2010086051c016401d807e086400e822c807f018c05280e7000a004c10880e7037209ac0b8813b011e00140448023007e037402580a1009d018e073813b04160684060802080ab06dc061804c80a708b401cc039041100a60d2802900d6015201ec20305b500ae015803d02fe05f419c403d807a0e72016c02d00a5000e00180628017000c005405f800603e202ec00301c5016e001806c80ab000c03c40538006029a025c00300e500b6001802c8083000c03e40398006050a011c0030489008607380050027024407380d0801f0d6400783230526060c1ab400f830e0d62001c003051e004c00740038526000a009c0210007008c058830f02ca090c00180d5002601040b480388027000c0b281690026040c01cc12f06160c1c066830c8027004c0514037806e0d6c19f809f06bd00de01b809d01320d5201bc34f01360e6a019c07f030100960e38153030100760b18094801f022c07f4001804a0ad400e800105320564158800f02c604fc12282a703e600e40198036807304fc063805f04d604ec08b8005007e022201bc2a70552016c08e813b00960ab2007c0010532009415a815905620abc05f800f00ee00da007c15904f6003c01780e4801f007406c40018062009415a81b100ba0abc095824b00020aa402b818c8003009415a805d055e092c09580bd006206c4032810d0416080c01c80e7027a0ab4043818d02ba03b4029805504e609dc11e820d04ae09bc1298133011a04d4033807b001e000201cc03906690176012803100ca0ad409f82a7007207cc15a820b04060cf2012c1b7053200c402e81ab03660ac403a81b70532007412280cf02c602d415482af02ee009203ac241012a032a02ec1d9037a02a201bc20f035a01d200ec215056a00dc10e801d056100de0f382210562085415a801d803a09ec0648036803b074400e82b2806f0abc01b82988057060c0c281a6802f06a40158016809f0174027403f847e00fc08a407781c20aba031c077048901160d480450156018a075c1b701f9038608d82b48157072c0c8408982c602ac0448072815b06dc0944093845e02b4089404780ae016c15140078446001a015c047012603a2005c00b048900461d180110055011e0eb80470021035e0eb802f02dd022e06a80028057038406e80eb005606a2005c1ff0296002c0984077829607fc11b403d830e0cda013c033057900160028077007100360db8105024d001601c827b000a0034072400781b607c2002c005000e0a2401380f70389001e06b80fb007a022c00380e481af035c102812503ee03d2045c0f1068e022c1c240f181e206640cd834c81e30e3c0ce834a807b03c401e40fd811e045409340fb84b200e207cc1ff03f6091207ac28f048903ce0b38142800f0694003815281e303c411d834c81e3064c0cb834681d3075c1d58010802f011c049801681cb06f40e040e38286079a06bc1b70071030600d80de81770b540aa82aa8173035406f80030759010e0218144807704e401d40b581720712039c02d01b901b6039806d017502b601580e2814f0eb4071407980f205e204bc097072a05f41c9409782f6060c1cb409582860822005c00b0211022e0cf838880eb080c076404f809e01d2041c1d103b602b40dd407983d6091200ec1cd041e080c1238233003a0a5411c4063816a091201bc12b006d00fe01f81a28097035c088807901f900de060824b006d00f61a48383033a0e3201bc0e502d9009607c825102bd007613f827d035a062c0538284802b09240c6401180c60a42006c00d0052004400a805f0071004601c802f005200440304015844a042c08b400d801a00e2004c00902920e9a009c31f033a0bd2006c029001a005401b400d84b203a40068013036a03240e880f2802706dc093400d80520034078825900e2004c1a980f104b201c4014828903060d42009c0e9002600740db802502c6049a012c00504b200a407a824503fe041a00ec1b7005203841448025003a0aea012c375033a082c1bd401d821e) (ReplayFast.packedGroup 2 0x100120b52000c16b0072030c05d815b00060004008834e800700f400c80050006001c02a8039004e0cd419881970641001e0b0800500060624029821b05920b5c0078027017a06bc00340058016003c0b0800d000a005c0d5813f0026006c05e8031000e005404181188037)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9059 : (runProg 5 (evenMask 217) (s9059,get4 s9059 0) p9059).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  intro h22 h26 h36 h44 h76 h86 h88 h90 h100 h102 h108 h112 h116 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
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
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4257 u22 22) u26 26) u86 86) u90 90)
  have u81 := (R (R (R (R Z4258 u22 22) u26 26) u86 86) u90 90)
  have u33 := (R (R (R (R Z4259 u22 22) u26 26) u86 86) u90 90)
  have u97 := (R (R (R (R Z4260 u22 22) u26 26) u86 86) u90 90)
  have u12 := (R (R (R (R (R Z4938 u22 22) u26 26) u76 76) u86 86) u90 90)
  have u38 := (R (R (R (R (R Z5331 u22 22) u26 26) u86 86) u90 90) u102 102)
  have u43 := (R u44 (R u36 (R u12 Z2251 12) 36) 44)
  have u42 := (R u44 (R u36 (R u12 Z2257 12) 36) 44)
  have u60 := (R u44 (R u36 (R u12 Z2262 12) 36) 44)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u106 := (R (R (R (R (R Z5333 u22 22) u26 26) u42 42) u86 86) u90 90)
  have u107 := (R (R (R (R (R Z5334 u22 22) u26 26) u43 43) u86 86) u90 90)
  have u124 := (R (R (R (R (R Z5338 u22 22) u26 26) u60 60) u86 86) u90 90)
  have u123 := (R u127 (R u124 (R u107 Z3050 107) 124) 127)
  have u122 := (R (R u124 (R (R (R Z3118 u108 108) u116 116) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3122 u108 108) u116 116) u123 123) 124) u128 128)
  have u28 := (R u92 Z1394 92)
  have u58 := (R u122 Z2965 122)
  have u121 := (R u124 (R u122 (R u106 Z2994 106) 122) 124)
  have u126 := (R u124 (R u122 (R u106 Z3003 106) 122) 124)
  have u114 := (R u124 (R u122 (R u106 Z3005 106) 122) 124)
  have u62 := (R (R (R (R (R Z5339 u22 22) u26 26) u86 86) u90 90) u126 126)
  have good : Claims4 f s9059 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u113 Z2745 113),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z459,Z3739,Z459,Z459⟩,⟨(R (R Z1046 u17 17) u22 22),Z6254,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u36 Z1828 36),(R Z7522 u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩⟩,⟨⟨(R u65 Z71 65),(R u127 Z2849 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z705,(R (R Z4788 u22 22) u86 86),Z705,Z705⟩,⟨Z1191,(R Z6717 u88 88),Z1191,Z1191⟩,⟨Z2001,(R Z7815 u116 116),Z2001,Z2001⟩⟩,⟨⟨(R u65 Z232 65),(R u127 Z3256 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u15 Z766 15),(R (R Z5200 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u92 (R (R Z1441 u76 76) u90 90) 92),Z6901,(R u92 (R (R Z1441 u76 76) u90 90) 92),(R u92 (R (R Z1441 u76 76) u90 90) 92)⟩,(R (R (R (R u107 Z2236 107) u108 108) u111 111) u123 123)⟩,⟨⟨(R u79 Z335 79),Z3498,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z966 u81 81),(R (R Z5370 u22 22) u86 86),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7174 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2510 49)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z2804 u86 86) u102 102) u114 114) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u107 (R u79 Z557 79) 107),Z3830,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z6362 u88 88),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1871,(R Z7529 u88 88),Z1871,Z1871⟩⟩,⟨⟨(R u65 Z118 65),Z2883,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u15 Z741 15),(R (R Z5073 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1201,(R Z6761 u116 116),Z1201,Z1201⟩,(R Z2029 u111 111)⟩,⟨⟨(R u38 Z262 38),(R u63 (R u62 Z3268 62) 63),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u112 (R u79 Z794 79) 112),(R (R (R (R Z5313 u22 22) u26 26) u86 86) u90 90),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1483,(R Z6951 u88 88),Z1483,Z1483⟩,Z2329⟩,⟨⟨Z378,Z3519,Z378,Z378⟩,⟨Z971,Z5978,Z971,Z971⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7212 u88 88) u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u49 Z2551 49)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u63 Z2815 63),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z648 79),Z3866,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1154,Z6534,Z1154,Z1154⟩,⟨(R (R Z1922 u97 97) u102 102),(R (R Z7564 u88 88) u116 116),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R (R Z2911 u88 88) u116 116) u128 128),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨(R u79 Z745 79),(R (R Z5080 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1287 u81 81) u121 121),(R Z6798 u88 88),(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,(R u36 Z2049 36)⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3392,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R (R (R Z912 u81 81) u86 86) u90 90) u114 114),(R (R Z5322 u22 22) u86 86),(R (R (R (R Z912 u81 81) u86 86) u90 90) u114 114),(R (R (R (R Z912 u81 81) u86 86) u90 90) u114 114)⟩,⟨Z1500,Z6993,Z1500,Z1500⟩,(R u112 (R u106 Z2375 106) 112)⟩,⟨⟨Z392,Z3614,Z392,Z392⟩,⟨Z977,Z6062,Z977,Z977⟩,⟨(R u92 Z1644 92),(R Z7290 u116 116),(R u92 Z1644 92),(R u92 Z1644 92)⟩,(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 Z2840 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z688,(R (R Z4752 u22 22) u86 86),Z688,Z688⟩,⟨Z1187,(R Z6590 u116 116),Z1187,Z1187⟩,⟨(R u38 Z1941 38),Z7710,(R u38 Z1941 38),(R u38 Z1941 38)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u62 (R Z3198 u58 58) 62),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u79 Z752 79),(R (R Z5104 u26 26) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1393 u123 123),(R Z6845 u116 116),(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R (R Z2079 u100 100) u102 102)⟩,⟨⟨(R u15 Z309 15),Z3460,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z940 u17 17),(R (R (R (R Z5335 u22 22) u26 26) u86 86) u90 90),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R (R (R Z1551 u86 86) u90 90) u126 126),(R Z7125 u116 116),(R (R (R Z1551 u86 86) u90 90) u126 126),(R (R (R Z1551 u86 86) u90 90) u126 126)⟩,(R (R u112 (R (R Z2501 u108 108) u111 111) 112) u128 128)⟩,⟨⟨(R Z404 u88 88),Z3619,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z986,Z6134,Z986,Z986⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z7374 u116 116),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R u113 Z2733 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u62 (R u38 Z2767 38) 62),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z484 u26 26) u42 42),Z3756,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z6282 u116 116),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z7523 u88 88),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩⟩,⟨⟨(R u1 Z100 1),(R u127 Z2850 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z718,(R (R Z4791 u22 22) u86 86),Z718,Z718⟩,⟨Z1192,Z6737,Z1192,Z1192⟩,Z2002⟩,⟨⟨(R u65 Z237 65),(R u127 Z3261 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u112 (R u79 Z788 79) 112),(R (R Z5203 u22 22) u86 86),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1452,(R Z6914 u116 116),Z1452,Z1452⟩,(R (R (R (R u107 Z2238 107) u108 108) u111 111) u123 123)⟩,⟨⟨(R u79 Z346 79),Z3500,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z967 u81 81),Z5954,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7178,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u49 Z2514 49)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z2805 u86 86) u102 102) u114 114) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u44 (R u12 Z580 12) 44),Z3832,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R Z1075 u81 81),(R (R Z6390 u88 88) u116 116),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u38 Z1873 38),(R (R Z7536 u88 88) u116 116),(R u38 Z1873 38),(R u38 Z1873 38)⟩⟩,⟨⟨(R u65 Z126 65),Z2884,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u79 Z742 79),(R (R (R (R Z5074 u22 22) u26 26) u86 86) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1202,(R Z6765 u88 88),Z1202,Z1202⟩,Z2030⟩,⟨⟨(R Z268 u22 22),(R u63 Z3273 63),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z864,(R (R Z5315 u22 22) u86 86),Z864,Z864⟩,⟨Z1491,(R Z6955 u88 88),Z1491,Z1491⟩,Z2341⟩,⟨⟨Z379,Z3536,Z379,Z379⟩,⟨Z973,Z5994,Z973,Z973⟩,⟨Z1606,(R Z7213 u88 88),Z1606,Z1606⟩,(R u113 Z2632 113)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u63 Z2826 63),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z660 79),Z3868,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1177 u88 88),Z6538,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u38 Z1930 38),Z7688,(R u38 Z1930 38),(R u38 Z1930 38)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u63 (R u62 Z3127 62) 63),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨(R u79 Z748 79),(R (R Z5083 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1364 u28 28),(R (R Z6803 u88 88) u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u112 Z2064 112)⟩,⟨⟨(R u15 Z302 15),Z3397,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R (R (R Z915 u81 81) u86 86) u90 90) u114 114),(R (R Z5324 u22 22) u86 86),(R (R (R (R Z915 u81 81) u86 86) u90 90) u114 114),(R (R (R (R Z915 u81 81) u86 86) u90 90) u114 114)⟩,⟨(R u62 Z1504 62),(R Z7013 u116 116),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u112 (R u106 Z2387 106) 112)⟩,⟨⟨Z394,Z3616,Z394,Z394⟩,⟨Z980,Z6066,Z980,Z980⟩,⟨(R (R Z1656 u88 88) u128 128),(R (R Z7317 u88 88) u116 116),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,(R u36 Z2666 36)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 Z2841 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z689,(R (R Z4768 u22 22) u86 86),Z689,Z689⟩,⟨Z1188,(R Z6617 u116 116),Z1188,Z1188⟩,⟨(R u38 Z1942 38),Z7728,(R u38 Z1942 38),(R u38 Z1942 38)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R u62 Z3201 62),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R u79 Z757 79) u111 111),(R (R Z5193 u22 22) u86 86),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u124 (R u92 Z1427 92) 124),(R Z6853 u116 116),(R u124 (R u92 Z1427 92) 124),(R u124 (R u92 Z1427 92) 124)⟩,(R u107 (R u106 Z2110 106) 107)⟩,⟨⟨(R u15 Z320 15),Z3488,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z961,(R (R (R (R Z5337 u22 22) u26 26) u86 86) u90 90),Z961,Z961⟩,⟨(R (R (R Z1552 u86 86) u90 90) u126 126),Z7126,(R (R (R Z1552 u86 86) u90 90) u126 126),(R (R (R Z1552 u86 86) u90 90) u126 126)⟩,(R (R u112 (R (R Z2503 u108 108) u111 111) 112) u128 128)⟩,⟨⟨(R u1 Z414 1),Z3620,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z989,(R Z6158 u116 116),Z989,Z989⟩,⟨(R u44 (R u36 Z1820 36) 44),Z7375,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,(R u113 Z2739 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z2800 u102 102) u114 114) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z506 u76 76) u90 90),Z3763,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1071 u81 81) u86 86),Z6310,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z7527 u88 88),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩⟩,⟨⟨(R u1 Z102 1),(R u127 Z2852 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u15 Z728 15),(R (R Z4796 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1199,Z6748,Z1199,Z1199⟩,Z2004⟩,⟨⟨(R u65 Z238 65),(R (R u127 (R (R Z3263 u111 111) u123 123) 127) u128 128),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u79 Z792 79),(R (R Z5205 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1481,(R Z6929 u116 116),Z1481,Z1481⟩,(R (R (R (R u107 Z2240 107) u108 108) u111 111) u123 123)⟩,⟨⟨Z353,Z3508,Z353,Z353⟩,⟨(R Z969 u81 81),Z5958,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7180,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2530 113)⟩⟩,⟨⟨⟨Z35,(R u63 Z2811 63),Z35,Z35⟩,⟨(R (R u12 Z586 12) u28 28),Z3854,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,⟨Z1129,(R Z6438 u116 116),Z1129,Z1129⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z7544 u88 88),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z2907 u88 88) u116 116) u128 128),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u79 Z743 79),(R (R Z5075 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1203 u22 22),(R Z6776 u116 116),(R Z1203 u22 22),(R Z1203 u22 22)⟩,(R u38 Z2033 38)⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3319,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R (R Z885 u17 17) u22 22) u26 26),(R (R Z5316 u22 22) u86 86),(R (R (R Z885 u17 17) u22 22) u26 26),(R (R (R Z885 u17 17) u22 22) u26 26)⟩,⟨Z1493,(R Z6957 u88 88),Z1493,Z1493⟩,(R u62 (R u38 Z2356 38) 62)⟩,⟨⟨Z383,Z3547,Z383,Z383⟩,⟨Z974,Z6014,Z974,Z974⟩,⟨(R Z1629 u28 28),(R Z7254 u116 116),(R Z1629 u28 28),(R Z1629 u28 28)⟩,(R u113 Z2633 113)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z2834 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z676,Z3878,Z676,Z676⟩,⟨(R Z1179 u88 88),(R Z6558 u116 116),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u38 Z1931 38),(R Z7694 u116 116),(R u38 Z1931 38),(R u38 Z1931 38)⟩⟩,⟨⟨Z179,(R u127 Z3166 127),Z179,Z179⟩,⟨(R u79 Z749 79),(R (R Z5085 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1366 u28 28),(R Z6804 u88 88),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u112 Z2065 112)⟩,⟨⟨(R u15 Z305 15),Z3418,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z917,(R (R (R (R Z5329 u22 22) u26 26) u86 86) u90 90),Z917,Z917⟩,⟨(R u62 Z1516 62),Z7032,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u63 (R u15 Z2417 15) 63)⟩,⟨⟨(R Z400 u88 88),Z3617,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z982,(R Z6090 u116 116),Z982,Z982⟩,⟨(R (R (R (R Z1761 u97 97) u100 100) u102 102) u114 114),Z7354,(R (R (R (R Z1761 u97 97) u100 100) u102 102) u114 114),(R (R (R (R Z1761 u97 97) u100 100) u102 102) u114 114)⟩,(R u113 Z2727 113)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 Z2846 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z690,(R (R Z4784 u22 22) u86 86),Z690,Z690⟩,⟨Z1189,(R Z6619 u116 116),Z1189,Z1189⟩,⟨(R u38 Z1943 38),(R Z7738 u116 116),(R u38 Z1943 38),(R u38 Z1943 38)⟩⟩,⟨⟨(R u1 Z200 1),(R u63 Z3241 63),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u15 (R u12 Z763 12) 15),(R (R (R (R Z5194 u22 22) u26 26) u86 86) u90 90),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u124 (R u92 Z1429 92) 124),(R Z6881 u116 116),(R u124 (R u92 Z1429 92) 124),(R u124 (R u92 Z1429 92) 124)⟩,(R u122 (R u106 Z2168 106) 122)⟩,⟨⟨(R u79 Z331 79),Z3491,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z964 u81 81),(R (R Z5365 u22 22) u86 86),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7149 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R (R u112 (R (R Z2505 u108 108) u111 111) 112) u128 128)⟩,⟨⟨(R u65 Z434 65),Z3680,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z995 u28 28),Z6170,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z7445,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,(R u113 Z2743 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z2801 u86 86) u114 114) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 (R u12 Z518 12) 15),Z3829,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z6338 u116 116),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R (R Z7528 u88 88) u116 116),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩⟩,⟨⟨(R u65 Z116 65),Z2859,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u15 Z732 15),(R (R Z5057 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1200,(R Z6750 u88 88),Z1200,Z1200⟩,Z2009⟩,⟨⟨(R u65 Z239 65),(R u63 (R u62 Z3266 62) 63),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u112 (R u79 Z793 79) 112),Z5219,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1482,(R Z6949 u88 88),Z1482,Z1482⟩,Z2319⟩,⟨⟨Z376,Z3517,Z376,Z376⟩,⟨Z970,Z5962,Z970,Z970⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7185 u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R (R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114) u121 121)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u63 Z2814 63),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z622 15),Z3861,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1130,(R Z6522 u116 116),Z1130,Z1130⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z7562 u88 88),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z2910 u88 88) u116 116) u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u79 Z744 79),(R (R Z5077 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),(R Z6796 u88 88),(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z1283 u81 81) u90 90) u121 121)⟩,(R u38 Z2034 38)⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3378,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R Z887 u17 17) u22 22),(R (R Z5319 u22 22) u86 86),(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,⟨Z1496,Z6990,Z1496,Z1496⟩,(R u62 (R u38 Z2368 38) 62)⟩,⟨⟨Z386,Z3575,Z386,Z386⟩,⟨Z976,Z6038,Z976,Z976⟩,⟨(R Z1631 u28 28),(R Z7269 u116 116),(R Z1631 u28 28),(R Z1631 u28 28)⟩,(R u113 Z2636 113)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z2837 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z682,Z3881,Z682,Z682⟩,⟨(R Z1180 u88 88),Z6562,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u38 Z1934 38),(R Z7702 u116 116),(R u38 Z1934 38),(R u38 Z1934 38)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z3175 u121 121) u126 126),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u79 Z751 79),(R (R Z5103 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u92 Z1375 92),Z6839,(R u92 Z1375 92),(R u92 Z1375 92)⟩,(R u112 Z2076 112)⟩,⟨⟨(R u15 Z308 15),Z3434,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z922,(R (R (R (R Z5332 u22 22) u26 26) u86 86) u90 90),Z922,Z922⟩,⟨(R (R (R Z1548 u86 86) u90 90) u126 126),Z7118,(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R (R Z1548 u86 86) u90 90) u126 126)⟩,(R u63 (R u15 Z2421 15) 63)⟩,⟨⟨(R Z403 u88 88),Z3618,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z983,Z6106,Z983,Z983⟩,⟨Z1765,(R Z7359 u116 116),Z1765,Z1765⟩,(R u113 Z2731 113)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 Z2847 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z691,(R (R (R (R Z4785 u22 22) u26 26) u86 86) u90 90),Z691,Z691⟩,⟨Z1190,(R Z6702 u116 116),Z1190,Z1190⟩,⟨(R u38 Z1944 38),(R Z7745 u116 116),(R u38 Z1944 38),(R u38 Z1944 38)⟩⟩,⟨⟨(R u65 Z226 65),(R u127 Z3254 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u15 (R u12 Z764 12) 15),(R (R Z5197 u22 22) u86 86),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u124 (R u92 Z1438 92) 124),Z6899,(R u124 (R u92 Z1438 92) 124),(R u124 (R u92 Z1438 92) 124)⟩,(R u122 (R u106 Z2179 106) 122)⟩,⟨⟨(R u79 Z334 79),Z3495,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z965 u81 81),(R (R Z5368 u22 22) u86 86),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7168,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u49 Z2509 49)⟩,⟨⟨(R u65 Z437 65),Z3686,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z6250,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z7465 u116 116),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,(R u113 Z2744 113)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9059 ok9059)
