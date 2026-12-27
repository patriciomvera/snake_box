import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s19855 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 702640708586242064) (lf 57349) (lf 57349)) (node (lf 3691372583) (lf 14496292952) (lf 3691372583) (lf 3691372583)) (lf 8191327264458147414166) (lf 136905775325369)) (node (node (lf 5033271307) (lf 131951865233436) (lf 5033271307) (lf 5033271307)) (node (lf 29140480991253) (lf 120955406614536) (lf 29140480991253) (lf 29140480991253)) (lf 68725987057749) (lf 17249050849)) (node (node (lf 5570207763) (lf 138551887888456) (lf 5570207763) (lf 5570207763)) (node (lf 137451504222362) (lf 6567788577942053109796) (lf 137451504222362) (lf 137451504222362)) (lf 1089999768121016482) (lf 3473719)) (node (node (lf 51129237020685) (lf 1008923970718318676) (lf 51129237020685) (lf 51129237020685)) (node (lf 129207314784459) (lf 97864319991858) (lf 129207314784459) (lf 129207314784459)) (lf 7584211051) (lf 3162467))) (node (node (node (lf 1335443) (lf 136349106503696) (lf 1335443) (lf 1335443)) (node (lf 3825508361) (lf 6051162634893771505672) (lf 3825508361) (lf 3825508361)) (lf 66526963769429) (lf 16980598971)) (node (node (lf 9887580933094851559428) (lf 1008892084881096732) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101167217918116) (lf 6272631652368769122316) (lf 101167217918116) (lf 101167217918116)) (lf 121510733389981) (lf 3178765)) (node (node (lf 46732801155093) (lf 16912449620) (lf 46732801155093) (lf 46732801155093)) (node (lf 614467) (lf 8707691955289546227748) (lf 614467) (lf 614467)) (lf 16577781959) (lf 3424585)) (node (node (lf 990878240020267148) (lf 1004392886252634124) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 130305886871693) (lf 852028) (lf 130305886871693) (lf 130305886871693)) (lf 16175194349) (lf 3506545))) (node (node (node (lf 11074183301) (lf 688152) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 6125057697579801018376) (lf 1433647) (lf 1433647)) (lf 136354476007638) (lf 1153060609606910172)) (node (node (lf 1140973575) (lf 136351119769646) (lf 1140973575) (lf 1140973575)) (node (lf 828762948696850582) (lf 9396191244) (lf 828762948696850582) (lf 828762948696850582)) (lf 1827035) (lf 3473689)) (node (node (lf 12282159251) (lf 900818887158333492) (lf 12282159251) (lf 12282159251)) (node (lf 98531217821732469624815622) (lf 8707836070477622345764) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7181262891) (lf 3293523)) (node (node (lf 1826971) (lf 14966620196) (lf 1826971) (lf 1826971)) (node (lf 102158438020456222141603906) (lf 13556940874) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 68727329169461) (lf 3416479))) (node (node (node (lf 1140924423) (lf 123151745450008) (lf 1140924423) (lf 1140924423)) (node (lf 1974417) (lf 7969759126551875895304) (lf 1974417) (lf 1974417)) (lf 8191345281055680184474) (lf 2105567)) (node (node (lf 18143082815497) (lf 117659958689846) (lf 18143082815497) (lf 18143082815497)) (node (lf 136901614297269) (lf 101165002326036) (lf 136901614297269) (lf 136901614297269)) (lf 876645) (lf 3457321)) (node (node (lf 6107144219) (lf 9298167921729048674362) (lf 6107144219) (lf 6107144219)) (node (lf 12101532535098123534344) (lf 129753513033766) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 13429788193594314408012) (lf 3391835)) (node (node (lf 303139) (lf 122607492825138) (lf 303139) (lf 303139)) (node (lf 51132995624981) (lf 15838642284) (lf 51132995624981) (lf 51132995624981)) (lf 16577880279) (lf 12483584058)))) (node (node (node (node (lf 155659) (lf 1008885487810838544) (lf 155659) (lf 155659)) (node (lf 127005338427527) (lf 852031) (lf 127005338427527) (lf 127005338427527)) (lf 1777753) (lf 1153058410315055288)) (node (node (lf 11476770955) (lf 810733700471226396) (lf 11476770955) (lf 11476770955)) (node (lf 64325524332597) (lf 8117540244724680163336) (lf 64325524332597) (lf 64325524332597)) (lf 68725987057693) (lf 2105593)) (node (node (lf 12013707411) (lf 123158993305676) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860061) (lf 8117315080136474017828) (lf 68723570860061) (lf 68723570860061)) (lf 7047258149) (lf 3440955)) (node (node (lf 85837127663781805736280084) (lf 1135026961187029076) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1053962173263995018) (lf 11946229810) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 16175194319) (lf 3178857))) (node (node (node (lf 1409359877) (lf 981863889644453904) (lf 1409359877) (lf 1409359877)) (node (lf 1333122668064718856) (lf 7453115184498247565320) (lf 1333122668064718856) (lf 1333122668064718856)) (lf 66526426865689) (lf 16846119099)) (node (node (lf 112709673787531) (lf 9298140883638609985564) (lf 112709673787531) (lf 112709673787531)) (node (lf 1499191) (lf 738667311682322444) (lf 1499191) (lf 1499191)) (lf 139103322218653) (lf 3375377)) (node (node (lf 83418980840616371454885892) (lf 123159932829786) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15369576581) (lf 108862657576996) (lf 15369576581) (lf 15369576581)) (lf 7584161895) (lf 3260747)) (node (node (lf 221207) (lf 122604942688268) (lf 221207) (lf 221207)) (node (lf 130306960629901) (lf 118754235842620) (lf 130306960629901) (lf 130306960629901)) (lf 8255348851) (lf 3277173))) (node (node (node (lf 4765048839) (lf 16643981336) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852390) (lf 7969732104954111623176) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1794139) (lf 139105000063196)) (node (node (lf 9731956875) (lf 112162266251316) (lf 9731956875) (lf 9731956875)) (node (lf 1107986125593821334) (lf 6567779561946705330196) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 12987084341976450695256) (lf 3490077)) (node (node (lf 14429905047) (lf 8265060178308352278580) (lf 14429905047) (lf 14429905047)) (node (lf 127008023060679) (lf 90167738957860) (lf 127008023060679) (lf 127008023060679)) (lf 15906726059) (lf 3424597)) (node (node (lf 2214830105) (lf 1004418176765280294) (lf 2214830105) (lf 2214830105)) (node (lf 133605361377491) (lf 14093713490) (lf 133605361377491) (lf 133605361377491)) (lf 112434528969722038816768052) (lf 3441023))) (node (node (node (lf 4899086345) (lf 1117015860944044056) (lf 4899086345) (lf 4899086345)) (node (lf 92487031301390908245950482) (lf 101164197019656) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1810525) (lf 2023663)) (node (node (lf 1224996691971784716) (lf 138550679928886) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1531963) (lf 81370840268820) (lf 1531963) (lf 1531963)) (lf 942187) (lf 3309867)) (node (node (lf 12550643867) (lf 8265105225299742343240) (lf 12550643867) (lf 12550643867)) (node (lf 119310502125705) (lf 1062940778773151782) (lf 119310502125705) (lf 119310502125705)) (lf 132507057873101) (lf 3244381)) (node (node (lf 1351843) (lf 122609640030268) (lf 1351843) (lf 1351843)) (node (lf 64327672045589) (lf 1062968266563846232) (lf 64327672045589) (lf 64327672045589)) (lf 16577650871) (lf 1335380)))) (node (node (node (node (lf 1138821) (lf 8264843985735028801552) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 15839518828) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 48934106603545) (lf 2056315)) (node (node (lf 13624369291) (lf 900805693018800156) (lf 13624369291) (lf 13624369291)) (node (lf 33538661720085) (lf 990866691792273416) (lf 33538661720085) (lf 33538661720085)) (lf 105181121531399715726983244) (lf 3162371)) (node (node (lf 12013756563) (lf 123159127523406) (lf 12013756563) (lf 12013756563)) (node (lf 1423205656064065564) (lf 93469494558756) (lf 1423205656064065564) (lf 1423205656064065564)) (lf 1941733) (lf 3309885)) (node (node (lf 88521223348365) (lf 9150593984532266614870) (lf 88521223348365) (lf 88521223348365)) (node (lf 51132458688525) (lf 12348522552) (lf 51132458688525) (lf 51132458688525)) (lf 16040911055) (lf 3260781))) (node (node (node (lf 2483200005) (lf 1080949679992307736) (lf 2483200005) (lf 2483200005)) (node (lf 10994736874783047434250) (lf 8707493781512778776584) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 66526426767385) (lf 68727329366077)) (node (node (lf 702640716170477700) (lf 9150666010240467468316) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 93696104730989123407757334) (lf 7969741114352389636108) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1135030266232520860) (lf 3522833)) (node (node (lf 85771907383428) (lf 131956428636256) (lf 85771907383428) (lf 85771907383428)) (node (lf 125358017413252) (lf 7969903257133114802212) (lf 125358017413252) (lf 125358017413252)) (lf 7584161865) (lf 3408207)) (node (node (lf 516119) (lf 14966489108) (lf 516119) (lf 516119)) (node (lf 12322920488879339913230) (lf 13288407110) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16577880275) (lf 3375481))) (node (node (node (lf 13355786375) (lf 1008905279020367896) (lf 13355786375) (lf 13355786375)) (node (lf 11745452175) (lf 738665113464373256) (lf 11745452175) (lf 11745452175)) (lf 121510733439179) (lf 1056879)) (node (node (lf 11745222795) (lf 119858847760436) (lf 11745222795) (lf 11745222795)) (node (lf 3825655833) (lf 738671710534139924) (lf 3825655833) (lf 3825655833)) (lf 12987084341976450662432) (lf 3490079)) (node (node (lf 48932092846101) (lf 1008905279020630068) (lf 48932092846101) (lf 48932092846101)) (node (lf 1035941177416278150) (lf 101166210285606) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16846250155) (lf 3424599)) (node (node (lf 6509830169) (lf 122606687518758) (lf 6509830169) (lf 6509830169)) (node (lf 119861130453138) (lf 14496366680) (lf 119861130453138) (lf 119861130453138)) (lf 8121147507) (lf 1335320))) (node (node (node (lf 79174032212100) (lf 100066027552796) (lf 79174032212100) (lf 79174032212100)) (node (lf 8929061901273753084066) (lf 972852292208787464) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 53332555816989) (lf 8658067577)) (node (node (lf 9731956873) (lf 112163608428616) (lf 9731956873) (lf 9731956873)) (node (lf 94905178124558541550665754) (lf 115458653700116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1990885) (lf 3457327)) (node (node (lf 12550627467) (lf 1008918473160163404) (lf 12550627467) (lf 12550627467)) (node (lf 50033081294923) (lf 118758665027626) (lf 50033081294923) (lf 50033081294923)) (lf 139104396091597) (lf 3318163)) (node (node (lf 1351717) (lf 1004418178912763974) (lf 1351717) (lf 1351717)) (lf 48934106587207) (lf 66528306077785) (lf 15033720928)))) (node (node (node (node (lf 1204359) (lf 100065222246416) (lf 1204359) (lf 1204359)) (node (lf 7046750245) (lf 1004423677276291154) (lf 7046750245) (lf 7046750245)) (lf 66526426882121) (lf 8255135803)) (node (node (lf 42332338626571) (lf 8265069172313467502620) (lf 42332338626571) (lf 42332338626571)) (node (lf 101716973740181) (lf 6051198665889813790732) (lf 101716973740181) (lf 101716973740181)) (lf 123709890977997) (lf 3260675)) (node (node (lf 15944596496403) (lf 14630469716) (lf 15944596496403) (lf 15944596496403)) (node (lf 1515681) (lf 801730901410463780) (lf 1515681) (lf 1515681)) (lf 7047274567) (lf 3211591)) (node (node (lf 720662262378037388) (lf 1004393985495842824) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15906480331) (lf 972878681561825336) (lf 15906480331) (lf 15906480331)) (lf 1657386792662171752) (lf 3375473))) (node (node (node (lf 1122437) (lf 12482723864) (lf 1122437) (lf 1122437)) (node (lf 1053944579064422562) (lf 8117233999950018412552) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 136904298930391) (lf 114852675792889672658288700)) (node (node (lf 918820095354028164) (lf 113261375242286) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101717107859607) (lf 115458116829196) (lf 101717107859607) (lf 101717107859607)) (lf 778331) (lf 3326229)) (node (node (lf 98966516703364) (lf 138554572243056) (lf 98966516703364) (lf 98966516703364)) (node (lf 47834058006599) (lf 11006705700) (lf 47834058006599) (lf 47834058006599)) (lf 7449976939) (lf 3162451)) (node (node (lf 1319055) (lf 122606552842276) (lf 1319055) (lf 1319055)) (node (lf 1071978770998018190) (lf 118760812511306) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16309182643) (lf 3506553))) (node (node (node (lf 13355901063) (lf 1008916274136809496) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971431) (lf 91268592222216) (lf 131403384971431) (lf 131403384971431)) (lf 138003407855819) (lf 115457138689183988937637950)) (node (node (lf 13892968591) (lf 138550545711156) (lf 13892968591) (lf 13892968591)) (node (lf 8120639541) (lf 747678908983590932) (lf 8120639541) (lf 8120639541)) (lf 1013431976714764448) (lf 3260709)) (node (node (lf 84628054252196339615170568) (lf 8855401024664405458996) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 57730333745223) (lf 1062940778772791334) (lf 57730333745223) (lf 57730333745223)) (lf 68726792478797) (lf 3178841)) (node (node (lf 15100813469) (lf 122607492366386) (lf 15100813469) (lf 15100813469)) (node (lf 51133264076883) (lf 129757136912476) (lf 51133264076883) (lf 51133264076883)) (lf 16712130803) (lf 10469531676))) (node (node (node (lf 109960827576454) (lf 10469670940) (lf 109960827576454) (lf 109960827576454)) (node (lf 1482805) (lf 891787499989942280) (lf 1482805) (lf 1482805)) (lf 68725718605901) (lf 8658034785)) (node (node (lf 720655664502898824) (lf 119860189937736) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 138001260044443) (lf 129752305074196) (lf 138001260044443) (lf 138001260044443)) (lf 1892515) (lf 3277107)) (node (node (lf 1286173) (lf 1008919572671791182) (lf 1286173) (lf 1286173)) (node (lf 99740291233316286277107722) (lf 972870984980430890) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 1135039063399416012) (lf 3473761)) (node (node (lf 125355399856260) (lf 13556768842) (lf 125355399856260) (lf 125355399856260)) (lf 119311441748119) (lf 113643749955258445950812216) (lf 837769597188259894))))) (node (node (node (node (node (lf 90117) (lf 9663873040) (lf 90117) (lf 90117)) (node (lf 56628540137479) (lf 14967046232) (lf 56628540137479) (lf 56628540137479)) (lf 9076798002144061571222) (lf 141303956054201)) (node (node (lf 5033517067) (lf 136349911810076) (lf 5033517067) (lf 5033517067)) (node (lf 64324987412517) (lf 9127657480) (lf 64324987412517) (lf 64324987412517)) (lf 53332555767837) (lf 2105597)) (node (node (lf 5570453523) (lf 113263388508236) (lf 5570453523) (lf 5570453523)) (node (lf 1126002723126591642) (lf 747687702123823140) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1876069) (lf 3506487)) (node (node (lf 51131384569877) (lf 1117010363385823316) (lf 51131384569877) (lf 51131384569877)) (node (lf 1053962173398221003) (lf 115460666966066) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 7584211023) (lf 3195235))) (node (node (node (lf 729663413244969092) (lf 7379508356586416799760) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 7046897701) (lf 6124949611188743929864) (lf 7046897701) (lf 7046897701)) (lf 53332287332377) (lf 16846315739)) (node (node (lf 9887797105876965343236) (lf 1080949679992766492) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101167217918100) (lf 6567779557548658819084) (lf 101167217918100) (lf 101167217918100)) (lf 139103053766813) (lf 3244301)) (node (node (lf 46732801187861) (lf 123159664394326) (lf 46732801187861) (lf 46732801187861)) (node (lf 680003) (lf 11006345252) (lf 680003) (lf 680003)) (lf 16577781927) (lf 3162443)) (node (node (lf 990879889489035404) (lf 122604942229516) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15906611405) (lf 15838576700) (lf 15906611405) (lf 15906611405)) (lf 17248952557) (lf 3539313))) (node (node (node (lf 1220741) (lf 14362001432) (lf 1220741) (lf 1220741)) (node (lf 25841409253391) (lf 6567779555349635563528) (lf 25841409253391) (lf 25841409253391)) (lf 136354006221000) (lf 140754468946156)) (node (node (lf 3154255887) (lf 100067638165556) (lf 3154255887) (lf 3154255887)) (node (lf 1107986675685277862) (lf 8117540246923703418892) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1827031) (lf 3490073)) (node (node (lf 14429642899) (lf 8855337974269622157364) (lf 14429642899) (lf 14429642899)) (node (lf 98531217821735768159698950) (lf 972867687250853924) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16040960235) (lf 3342675)) (node (node (lf 1237135) (lf 122606553301028) (lf 1237135) (lf 1237135)) (node (lf 102158438002440724053245970) (lf 972888577166475338) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 112434676557187077582389332) (lf 3539325))) (node (node (node (lf 1677795335) (lf 136347495596056) (lf 1677795335) (lf 1677795335)) (node (lf 16107552912) (lf 97865662087176) (lf 16107552912) (lf 16107552912)) (lf 9224371956933029675162) (lf 2056439)) (node (node (lf 10035172900632860393480) (lf 123157516910646) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16711622839) (lf 9932603412) (lf 16711622839) (lf 16711622839)) (lf 942181) (lf 3522857)) (node (node (lf 6107389979) (lf 918844280784126024) (lf 6107389979) (lf 6107389979)) (node (lf 1477237858288345096) (lf 11141021734) (lf 1477237858288345096) (lf 1477237858288345096)) (lf 13429788191944845590604) (lf 3490139)) (node (node (lf 319523) (lf 12348809272) (lf 319523) (lf 319523)) (node (lf 64327135158293) (lf 990910672257384536) (lf 64327135158293) (lf 64327135158293)) (lf 16577880247) (lf 13691543628)))) (node (node (node (node (lf 286739) (lf 85771570872336) (lf 286739) (lf 286739)) (node (lf 819750800901554310) (lf 852063) (lf 819750800901554310) (lf 819750800901554310)) (lf 53332287348821) (lf 136905708208312)) (node (node (lf 13624254603) (lf 8264952078723155656732) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 972852293282758664) (lf 31339638464533) (lf 31339638464533)) (lf 68725718556749) (lf 17248952545)) (node (node (lf 14161191059) (lf 131955086458956) (lf 14161191059) (lf 14161191059)) (node (lf 68723570810909) (lf 8707610890496253411364) (lf 68723570810909) (lf 68723570810909)) (lf 7852630117) (lf 3506491)) (node (node (lf 86322065875085) (lf 1117015860944044116) (lf 86322065875085) (lf 86322065875085)) (node (lf 1053962173398212746) (lf 129754318340146) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16175194287) (lf 3211625))) (node (node (node (lf 2483101701) (lf 10469212184) (lf 2483101701) (lf 2483101701)) (node (lf 1333122668064702472) (lf 76974940848136) (lf 1333122668064702472) (lf 1333122668064702472)) (lf 66526963769417) (lf 9298289549712696230074)) (node (node (lf 112710479093899) (lf 8855446047466539712540) (lf 112710479093899) (lf 112710479093899)) (node (lf 30239992635415) (lf 8707601870102859120652) (lf 30239992635415) (lf 30239992635415)) (lf 139103053652125) (lf 3440913)) (node (node (lf 99516339626131) (lf 131956025983066) (lf 99516339626131) (lf 99516339626131)) (node (lf 15369609349) (lf 7969885242734605287460) (lf 15369609349) (lf 15369609349)) (lf 8121032807) (lf 3293515)) (node (node (lf 221199) (lf 1004392886789505044) (lf 221199) (lf 221199)) (node (lf 1062970472097464460) (lf 118755041148988) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7852679251) (lf 3309941))) (node (node (node (lf 9597689991) (lf 16912449560) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594852366) (lf 8117306057544056471560) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 51133398278219) (lf 140754468831452)) (node (node (lf 9731956871) (lf 113261777895476) (lf 9731956871) (lf 9731956871)) (node (lf 1515577) (lf 90169885884436) (lf 1515577) (lf 1515577)) (lf 12986944728738600517664) (lf 3522845)) (node (node (lf 963870385950048390) (lf 927840484922605620) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 118210990497927) (lf 1062939679798427684) (lf 118210990497927) (lf 118210990497927)) (lf 16040943819) (lf 3539285)) (node (node (lf 2214830097) (lf 1004421475300212774) (lf 2214830097) (lf 2214830097)) (node (lf 120410953375891) (lf 129756465823826) (lf 120410953375891) (lf 120410953375891)) (lf 112434676543674628493180980) (lf 3506559))) (node (node (node (lf 4899151881) (lf 1135043453861691416) (lf 4899151881) (lf 4899151881)) (node (lf 92487031319405306755432466) (lf 7969822176946659196936) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 53332555817045) (lf 2023647)) (node (node (lf 1224996691971784712) (lf 12482936890) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 33539064487979) (lf 81371645575188) (lf 33539064487979) (lf 33539064487979)) (lf 106994141370981130044981282) (lf 3326251)) (node (node (lf 14698127515) (lf 9150548940839411433544) (lf 14698127515) (lf 14698127515)) (node (lf 14564270217) (lf 91267250585638) (lf 14564270217) (lf 14564270217)) (lf 139104127639757) (lf 3277149)) (node (node (lf 1368227) (lf 14966227004) (lf 1368227) (lf 1368227)) (node (lf 102762974726248130400632852) (lf 118755041280088) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9150697582724241866934) (lf 688195)))) (node (node (node (node (lf 1204357) (lf 8855139796094808195088) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 950367) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 53332287348809) (lf 8389615707)) (node (node (lf 13624500363) (lf 918820091528314908) (lf 13624500363) (lf 13624500363)) (node (lf 64325524299813) (lf 1062924286098735112) (lf 64325524299813) (lf 64325524299813)) (lf 105180088500219139439820828) (lf 3187075)) (node (node (lf 14161240211) (lf 131955220676686) (lf 14161240211) (lf 14161240211)) (node (lf 516155) (lf 801730897652367396) (lf 516155) (lf 516155)) (lf 15906676901) (lf 3350935)) (node (node (lf 121506840682645) (lf 9298167939321234718810) (lf 121506840682645) (lf 121506840682645)) (node (lf 59928551710733) (lf 118759604551736) (lf 59928551710733) (lf 59928551710733)) (lf 16040714415) (lf 3309933))) (node (node (node (lf 9463472261) (lf 11677319192) (lf 9463472261) (lf 9463472261)) (node (lf 10994736881380117200906) (lf 6051198663690790535176) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 103972048137830297584173128) (lf 68727329235005)) (node (node (lf 7526974222789667537028) (lf 98967723868206) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101717107957927) (lf 747674510937079820) (lf 101717107957927) (lf 101717107957927)) (lf 1135028616763637916) (lf 3178773)) (node (node (lf 98966516703378) (lf 136354475212896) (lf 98966516703378) (lf 98966516703378)) (node (lf 15302459524) (lf 115459727441956) (lf 15302459524) (lf 15302459524)) (lf 8121032777) (lf 3440975)) (node (node (lf 86441664369572614215221262) (lf 122605479559188) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1071978770998051014) (lf 972886378143219782) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16577880243) (lf 3424633))) (node (node (node (lf 11208351879) (lf 1080962874132037656) (lf 11208351879) (lf 11208351879)) (node (lf 16040452267) (lf 6272640657369000624136) (lf 16040452267) (lf 16040452267)) (lf 121510733439131) (lf 1007735)) (node (node (lf 13892706443) (lf 123157382692916) (lf 13892706443) (lf 13892706443)) (node (lf 8120639543) (lf 747678906030800916) (lf 8120639543) (lf 8120639543)) (lf 141302345474265) (lf 3522847)) (node (node (lf 84626873552489231146975240) (lf 1080962874132299828) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1035945575462789254) (lf 11140562982) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 15772246187) (lf 3473751)) (node (node (lf 6509830161) (lf 11409285162) (lf 6509830161) (lf 6509830161)) (node (lf 133055269986450) (lf 129756868477016) (lf 133055269986450) (lf 133055269986450)) (lf 8121147479) (lf 102265520603160))) (node (node (node (lf 900799099506311300) (lf 109961632350236) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8929043885775664726162) (lf 990866690986704904) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 51133398294605) (lf 8658067569)) (node (node (lf 9731940489) (lf 113263120072776) (lf 9731940489) (lf 9731940489)) (node (lf 94905178124558541550600218) (lf 118757188632596) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1876131) (lf 3506479)) (node (node (lf 14698111115) (lf 9150548943038434689100) (lf 14698111115) (lf 14698111115)) (node (lf 99740291233317385855918146) (lf 120957688315946) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 139104127590605) (lf 3375457)) (node (node (lf 10773348927598900822020) (lf 1004421477447696454) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 103367511432038939215151126) (lf 66528306077753) (lf 16107462768)))) (node (node (node (node (lf 1335431) (lf 109960827043856) (lf 1335431) (lf 1335431)) (node (lf 3825524745) (lf 122609640308818) (lf 3825524745) (lf 3825524745)) (lf 48934106505241) (lf 16980599027)) (node (node (lf 42333143932939) (lf 8855364982673246896156) (lf 42333143932939) (lf 42333143932939)) (node (lf 99517816152213) (lf 81373255860236) (lf 99517816152213) (lf 99517816152213)) (lf 139103322218715) (lf 3285391)) (node (node (lf 15944596496389) (lf 15033172052) (lf 15944596496389) (lf 15944596496389)) (node (lf 2105529) (lf 828752495416639524) (lf 2105529) (lf 2105529)) (lf 7047274535) (lf 3227975)) (node (node (lf 8117288054694580748428) (lf 1004411577682149384) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13758980237) (lf 14093533244) (lf 13758980237) (lf 13758980237)) (lf 1657395039200723052) (lf 3441009))) (node (node (node (lf 10000375941) (lf 13422362648) (lf 10000375941) (lf 10000375941)) (node (lf 1053937981793255562) (lf 666607518621007880) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 136903762043081) (lf 114852675792889672121417788)) (node (node (lf 918820095555379332) (lf 11677630510) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 135802102669479) (lf 118756651761676) (lf 135802102669479) (lf 135802102669479)) (lf 778327) (lf 3375385)) (node (node (lf 3691192343) (lf 138555109113976) (lf 3691192343) (lf 3691192343)) (node (lf 98531217821735768226848834) (lf 129753378816036) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 8255283307) (lf 3195219)) (node (node (lf 1826977) (lf 1004411579561197604) (lf 1826977) (lf 1826977)) (node (lf 8781650092016033906830) (lf 120959835799626) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 68727597867093) (lf 3187075))) (node (node (node (lf 13356032135) (lf 1117002666804314136) (lf 13356032135) (lf 13356032135)) (node (lf 1071952929991475342) (lf 8117315064743311228936) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 138003407855771) (lf 2105595)) (node (node (lf 7600842263877932630150) (lf 109963377180726) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279119897) (lf 97866467393556) (lf 66524279119897) (lf 66524279119897)) (lf 9445746397716005191840) (lf 3309861)) (node (node (lf 84628054252200188107210760) (lf 8265123228703135580212) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 48933166964745) (lf 118758396592166) (lf 48933166964745) (lf 48933166964745)) (lf 68727060930637) (lf 3211609)) (node (node (lf 1319057) (lf 11946156082) (lf 1319057) (lf 1319057)) (node (lf 64327403610195) (lf 14764900444) (lf 64327403610195) (lf 64327403610195)) (lf 16712130791) (lf 11678277678))) (node (node (node (lf 109960827576452) (lf 117658213859356) (lf 109960827576452) (lf 109960827576452)) (node (lf 33538661834789) (lf 111059801817096) (lf 33538661834789) (lf 33538661834789)) (lf 51133398229021) (lf 8657969249)) (node (node (lf 1204243) (lf 123158724870216) (lf 1204243) (lf 1204243)) (node (lf 102816283967642) (lf 9933062164) (lf 102816283967642) (lf 102816283967642)) (lf 1990891) (lf 3326259)) (node (node (lf 15944730714125) (lf 1117005965339295822) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291233317385788735498) (lf 93466273841194) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1135037413930598604) (lf 3490145)) (node (node (lf 1026919682161262724) (lf 14966931530) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 119311441649815) (lf 113643491687329514818043960) (lf 1116992774085738550))))) (node (node (node (node (node (lf 155653) (lf 810727101253746704) (lf 155653) (lf 155653)) (node (lf 100617059360903) (lf 14764728412) (lf 100617059360903) (lf 100617059360903)) (lf 9076798002144061472918) (lf 140754200477912)) (node (node (lf 9597722763) (lf 138548935098396) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412501) (lf 129751499767816) (lf 64324987412501) (lf 64324987412501)) (lf 68725987057741) (lf 17249018097)) (node (node (lf 10134659219) (lf 13690896460) (lf 10134659219) (lf 10134659219)) (node (lf 33539064504349) (lf 91270471270436) (lf 33539064504349) (lf 33539064504349)) (lf 7315726437) (lf 3522871)) (node (node (lf 51131384569869) (lf 1008926169741606996) (lf 51131384569869) (lf 51131384569869)) (node (lf 981897982156300426) (lf 118759201898546) (lf 981897982156300426) (lf 981897982156300426)) (lf 7584210991) (lf 3260771))) (node (node (node (lf 1089541) (lf 810727103401459728) (lf 1089541) (lf 1089541)) (node (lf 7046733833) (lf 630578718649188360) (lf 7046733833) (lf 7046733833)) (lf 66526426865737) (lf 16846315707)) (node (node (lf 9887797112474035109892) (lf 1134992876326518812) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 99517749035156) (lf 6789140486433576091660) (lf 99517749035156) (lf 99517749035156)) (lf 139103322218701) (lf 3293453)) (node (node (lf 83417800140907063963435012) (lf 131955757547606) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15369609417) (lf 972867685371576356) (lf 15369609417) (lf 15369609417)) (lf 15503777959) (lf 3195211)) (node (node (lf 270359) (lf 9396019212) (lf 270359) (lf 270359)) (node (lf 14832738445) (lf 950332) (lf 14832738445) (lf 14832738445)) (lf 140753663541484) (lf 3178869))) (node (node (node (lf 1351813) (lf 15033171992) (lf 1351813) (lf 1351813)) (node (lf 61026049810471) (lf 738665109706276872) (lf 61026049810471) (lf 61026049810471)) (lf 1117015867454570696) (lf 140754468946140)) (node (node (lf 5301739535) (lf 102266661453876) (lf 5301739535) (lf 5301739535)) (node (lf 1107986675685277846) (lf 972854492306014220) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1827023) (lf 3522841)) (node (node (lf 12282159239) (lf 918833285667848244) (lf 12282159239) (lf 12282159239)) (node (lf 118211393167559) (lf 990882084955062308) (lf 118211393167559) (lf 118211393167559)) (lf 16846266603) (lf 3375445)) (node (node (lf 1826959) (lf 1004411579695415334) (lf 1826959) (lf 1826959)) (node (lf 102158438020455122562727954) (lf 118761349382226) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 112434676557187077582389300) (lf 3359103))) (node (node (node (lf 1677860873) (lf 1008923970718318616) (lf 1677860873) (lf 1677860873)) (node (lf 1466419) (lf 7969795155348894924808) (lf 1466419) (lf 1466419)) (lf 9224371956933029609626) (lf 2056431)) (node (node (lf 10035172900632860393480) (lf 131953610063926) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16711622837) (lf 945837291111677972) (lf 16711622837) (lf 16711622837)) (lf 876647) (lf 3162411)) (node (node (lf 10537361555) (lf 963880277192114248) (lf 10537361555) (lf 10537361555)) (node (lf 14564270279) (lf 972868785957175334) (lf 14564270279) (lf 14564270279)) (lf 13429788193594314358860) (lf 3539291)) (node (node (lf 352291) (lf 778300) (lf 352291) (lf 352291)) (node (lf 64327672078421) (lf 8707854113463434182744) (lf 64327672078421) (lf 64327672078421)) (lf 16577781975) (lf 13825761358)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6641530507245635469328) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 1826920) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 48934106603593) (lf 1153058410315055288)) (node (node (lf 11476787339) (lf 8855247889082935050268) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864357) (lf 8707836055084459556872) (lf 64325255864357) (lf 64325255864357)) (lf 51132995575837) (lf 2105585)) (node (node (lf 12013723795) (lf 136353133035596) (lf 12013723795) (lf 12013723795)) (node (lf 1423205656064114740) (lf 747687705881919524) (lf 1423205656064114740) (lf 1423205656064114740)) (lf 7315693605) (lf 3178813)) (node (node (lf 121506572230805) (lf 1135030259721961556) (lf 121506572230805) (lf 121506572230805)) (node (lf 1679437) (lf 11946328114) (lf 1679437) (lf 1679437)) (lf 16040943823) (lf 3178861))) (node (node (node (lf 1409392645) (lf 927827290380009496) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 8117197971152999383048) (lf 1400875) (lf 1400875)) (lf 53332287234073) (lf 2072701)) (node (node (lf 86321394720901) (lf 9150593952646429409308) (lf 86321394720901) (lf 86321394720901)) (node (lf 65424633258023) (lf 747674507984289804) (lf 65424633258023) (lf 65424633258023)) (lf 1135030266232520908) (lf 3457297)) (node (node (lf 99516339626117) (lf 136354072559706) (lf 99516339626117) (lf 99516339626117)) (node (lf 15302492360) (lf 891802893152731172) (lf 15302492360) (lf 15302492360)) (lf 66528037642313) (lf 3342667)) (node (node (lf 516123) (lf 122605479100436) (lf 516123) (lf 516123)) (node (lf 1695823) (lf 7785480252) (lf 1695823) (lf 1695823)) (lf 7852679219) (lf 3342709))) (node (node (node (lf 10134560903) (lf 900818886352863256) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594819598) (lf 738665112659066888) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 104576584825608357357961242) (lf 1056891)) (node (node (lf 11745239183) (lf 12080283700) (lf 11745239183) (lf 11745239183)) (node (lf 3825655861) (lf 7969732111551181389844) (lf 3825655861) (lf 3825655861)) (lf 106390194929471084095537184) (lf 3359007)) (node (node (lf 48929945346069) (lf 963869282075836468) (lf 48929945346069) (lf 48929945346069)) (node (lf 1035945575865450695) (lf 765703200144965670) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16040943787) (lf 3359063)) (node (node (lf 6509830173) (lf 1004423674323501094) (lf 6509830173) (lf 6509830173)) (node (lf 133605092909203) (lf 14093811794) (lf 133605092909203) (lf 133605092909203)) (lf 112434676557187076642734132) (lf 3539327))) (node (node (node (lf 110510650499207) (lf 95667980976156) (lf 110510650499207) (lf 110510650499207)) (node (lf 102816619602099) (lf 828737105206640648) (lf 102816619602099) (lf 102816619602099)) (lf 53332555817037) (lf 1958111)) (node (node (lf 1224996691971768328) (lf 131953878499386) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 67624059232299) (lf 111060607123476) (lf 67624059232299) (lf 67624059232299)) (lf 1892581) (lf 3359023)) (node (node (lf 12550627475) (lf 9150593976835685220424) (lf 12550627475) (lf 12550627475)) (node (lf 118760746303624) (lf 93465468174378) (lf 118760746303624) (lf 118760746303624)) (lf 139104396091621) (lf 3293533)) (node (node (lf 1400995) (lf 13288333382) (lf 1400995) (lf 1400995)) (node (lf 12544308438262711230484) (lf 129750157590632) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 2039929) (lf 14362632278)))) (node (node (node (node (lf 1335429) (lf 9150287701274697891856) (lf 1335429) (lf 1335429)) (node (lf 3825524773) (lf 1826932) (lf 3825524773) (lf 3825524773)) (lf 66526963769431) (lf 8389615675)) (node (node (lf 7453250302387237781643) (lf 8043699236229295472668) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325524299797) (lf 74774576168968) (lf 64325524299797) (lf 64325524299797)) (lf 105181121531399715726917660) (lf 3219847)) (node (node (lf 14161436819) (lf 136353267253326) (lf 14161436819) (lf 14161436819)) (node (lf 516151) (lf 97867541135396) (lf 516151) (lf 516151)) (lf 1876133) (lf 3547567)) (node (node (lf 121506840682637) (lf 9298276029010826690656) (lf 121506840682637) (lf 121506840682637)) (node (lf 59929625468941) (lf 12348883000) (lf 59929625468941) (lf 59929625468941)) (lf 8855513644349823500462) (lf 3342701))) (node (node (node (lf 10000343173) (lf 12080021528) (lf 10000343173) (lf 10000343173)) (node (lf 129205167022219) (lf 666607515668217864) (lf 129205167022219) (lf 129205167022219)) (lf 103972048106303450790821912) (lf 68726792364093)) (node (node (lf 918813498284261508) (lf 100067235512366) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101717107957911) (lf 9395732492) (lf 101717107957911) (lf 101717107957911)) (lf 1135030266232406172) (lf 3277077)) (node (node (lf 98966046916740) (lf 138553498501216) (lf 98966046916740) (lf 98966046916740)) (node (lf 15302492292) (lf 118758262374436) (lf 15302492292) (lf 15302492292)) (lf 108807751488355205487820872) (lf 3457359)) (node (node (lf 1319067) (lf 1004393987374891044) (lf 1319067) (lf 1319067)) (node (lf 999912930287337614) (lf 108859436630086) (lf 999912930287337614) (lf 999912930287337614)) (lf 16846315731) (lf 3449251))) (node (node (node (lf 13355835527) (lf 109956800512024) (lf 13355835527) (lf 13355835527)) (node (lf 11745419407) (lf 6567788562548890320904) (lf 11745419407) (lf 11745419407)) (lf 138003542139083) (lf 1007727)) (node (node (lf 11745222791) (lf 131953475846196) (lf 11745222791) (lf 11745222791)) (node (lf 66524279136281) (lf 91269397528596) (lf 66524279136281) (lf 66524279136281)) (lf 123709890961569) (lf 3178789)) (node (node (lf 84628054144109948558278664) (lf 1135006070466052148) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1035945575865442438) (lf 972868784883204134) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1941613) (lf 3490135)) (node (node (lf 10805813393) (lf 14966669354) (lf 10805813393) (lf 10805813393)) (node (lf 133055538421906) (lf 14496464984) (lf 133055538421906) (lf 133055538421906)) (lf 8121147447) (lf 136350381572120))) (node (node (node (lf 900799099506311300) (lf 112160655638556) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8929061900174174208146) (lf 74773770502152) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 68725718605909) (lf 8658067553)) (node (node (lf 10805715085) (lf 13422461000) (lf 10805715085) (lf 10805715085)) (node (lf 102816351084699) (lf 120956211920916) (lf 102816351084699) (lf 102816351084699)) (lf 1925351) (lf 3162419)) (node (node (lf 14698373275) (lf 8265123241897275113548) (lf 14698373275) (lf 14698373275)) (node (lf 99739700883462732043010058) (lf 11409358890) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1135039063399416036) (lf 3408225)) (node (node (lf 98967120789636) (lf 1004423676470984774) (lf 98967120789636) (lf 98967120789636)) (lf 103367511432038939215052822) (lf 66528305946681) (lf 16644333688)))) (node (node (node (node (lf 1204363) (lf 9664364560) (lf 1204363) (lf 1204363)) (node (lf 7046897703) (lf 122610042962008) (lf 7046897703) (lf 7046897703)) (lf 66526426882073) (lf 16980599019)) (node (node (lf 42332338626565) (lf 9150512887853136592924) (lf 42332338626565) (lf 42332338626565)) (node (lf 101716973625493) (lf 7969660049559096819724) (lf 101716973625493) (lf 101716973625493)) (lf 123709890977949) (lf 3293443)) (node (node (lf 29139004497941) (lf 16107044948) (lf 29139004497941) (lf 29139004497941)) (node (lf 17181376672) (lf 101166076067876) (lf 17181376672) (lf 17181376672)) (lf 6912794663) (lf 3260743)) (node (node (lf 990879889489084564) (lf 9127583752) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 130306960629963) (lf 14496235580) (lf 130306960629963) (lf 130306960629963)) (lf 1657395039200723048) (lf 3457393))) (node (node (node (lf 11074117765) (lf 13690830872) (lf 11074117765) (lf 11074117765)) (node (lf 1053944578863022218) (lf 8707529810309797806088) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 136904298930377) (lf 139105067180253)) (node (node (lf 1171471) (lf 123156980039726) (lf 1171471) (lf 1171471)) (node (lf 100617327796375) (lf 120955675049996) (lf 100617327796375) (lf 100617327796375)) (lf 778319) (lf 3408153)) (node (node (lf 5838675991) (lf 7379508373079091216430) (lf 5838675991) (lf 5838675991)) (node (lf 98530627489893313900199942) (lf 11006804004) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7315742795) (lf 3227987)) (node (node (lf 1269911) (lf 11006369828) (lf 1269911) (lf 1269911)) (node (lf 1728595) (lf 13556842570) (lf 1728595) (lf 1728595)) (lf 68727597867061) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 117653516222488) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433745) (lf 8707610875103090622472) (lf 1433745) (lf 1433745)) (lf 138003407790235) (lf 2105591)) (node (node (lf 1187857) (lf 113261912113206) (lf 1187857) (lf 1187857)) (node (lf 8120639513) (lf 801722104512135188) (lf 8120639513) (lf 8120639513)) (lf 1153045214564941984) (lf 3326245)) (node (node (lf 84628054252200188107194376) (lf 8855446060660679245876) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 57729259986953) (lf 120957419880486) (lf 57729259986953) (lf 57729259986953)) (lf 13429788193594314408036) (lf 3277145)) (node (node (lf 15100813457) (lf 14966734898) (lf 15100813457) (lf 15100813457)) (node (lf 48933972369429) (lf 15838576744) (lf 48933972369429) (lf 48933972369429)) (lf 16712130775) (lf 12080930868))) (node (node (node (lf 1138699) (lf 119857237147676) (lf 1138699) (lf 1138699)) (node (lf 33538661834773) (lf 909801898499457032) (lf 33538661834773) (lf 33538661834773)) (lf 68725718605853) (lf 17249050873)) (node (node (lf 1543675923) (lf 131954818023496) (lf 1543675923) (lf 1543675923)) (node (lf 137451504287914) (lf 8117540251321749930004) (lf 137451504287914) (lf 137451504287914)) (lf 1925283) (lf 3359031)) (node (node (lf 33537051025421) (lf 1135020364117213262) (lf 33537051025421) (lf 33537051025421)) (node (lf 120410416455883) (lf 11945869362) (lf 120410416455883) (lf 120410416455883)) (lf 1135039063399366860) (lf 3514795)) (node (node (lf 1026919682161262724) (lf 14093639762) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 118211661586583) (lf 113643749955258445145505848) (lf 1116994973108994106))))) (node (node (node (node (node (lf 155655) (lf 79170474541072) (lf 155655) (lf 155655)) (node (lf 127005875364007) (lf 14967079004) (lf 127005875364007) (lf 127005875364007)) (lf 9076798001593970114710) (lf 140754200477880)) (node (node (lf 10403029131) (lf 7600869292068403839004) (lf 10403029131) (lf 10403029131)) (node (lf 33538930286629) (lf 9127755784) (lf 33538930286629) (lf 33538930286629)) (lf 53332555702301) (lf 17249018081)) (node (node (lf 10403094675) (lf 119860458373196) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860085) (lf 7969741127546529169444) (lf 68723570860085) (lf 68723570860085)) (lf 7852597349) (lf 3359035)) (node (node (lf 85837127537679366701088780) (lf 1117012562409111636) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1053955576194228362) (lf 120958225186866) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 7449731119) (lf 3342691))) (node (node (node (lf 872488965) (lf 900799095949033488) (lf 872488965) (lf 872488965)) (node (lf 7046897673) (lf 7305541231908302716936) (lf 7046897673) (lf 7046897673)) (lf 48933972287513) (lf 16846250203)) (node (node (lf 86321394720907) (lf 8265123215508996046876) (lf 86321394720907) (lf 86321394720907)) (node (lf 101167217803412) (lf 90169349013516) (lf 101167217803412) (lf 101167217803412)) (lf 123709890863261) (lf 3326221)) (node (node (lf 83418980840614172431630340) (lf 136353804124246) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 13758963845) (lf 90166933291044) (lf 13758963845) (lf 13758963845)) (lf 1108016365720617126) (lf 3244363)) (node (node (lf 270351) (lf 14966423564) (lf 270351) (lf 270351)) (node (lf 15906480269) (lf 990910671452045372) (lf 15906480269) (lf 15906480269)) (lf 1990771) (lf 3195253))) (node (node (node (lf 4764803079) (lf 16107044888) (lf 4764803079) (lf 4764803079)) (node (lf 61026049810447) (lf 90169080578056) (lf 61026049810447) (lf 61026049810447)) (lf 136354476007624) (lf 1153060609606910172)) (node (node (lf 5301985295) (lf 109963242962996) (lf 5301985295) (lf 5301985295)) (node (lf 1107986675685179542) (lf 76973599424524) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1843297) (lf 3391773)) (node (node (lf 14429642887) (lf 8043699249423435006004) (lf 14429642887) (lf 14429642887)) (node (lf 127007486189767) (lf 1062939679261524004) (lf 127007486189767) (lf 127007486189767)) (lf 15906726091) (lf 3391829)) (node (node (lf 999887088542466190) (lf 14966636582) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 102158438020456222074355730) (lf 120960372670546) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 112434676557187077582258228) (lf 3383707))) (node (node (node (lf 40133852274697) (lf 1117010363385823256) (lf 40133852274697) (lf 40133852274697)) (node (lf 32439284441139) (lf 801715508247674888) (lf 32439284441139) (lf 32439284441139)) (lf 9224371956382669815962) (lf 2056415)) (node (node (lf 1224988445433233416) (lf 136351656640566) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 136351858475188) (lf 972858889278554132) (lf 136351858475188) (lf 136351858475188)) (lf 942183) (lf 3244331)) (node (node (lf 10537361547) (lf 1117002666804412488) (lf 10537361547) (lf 10537361547)) (node (lf 13490512009) (lf 990883184466690086) (lf 13490512009) (lf 13490512009)) (lf 139104396091627) (lf 3178845)) (node (node (lf 417827) (lf 1826876) (lf 417827) (lf 417827)) (node (lf 64327403610133) (lf 990910673062690904) (lf 64327403610133) (lf 64327403610133)) (lf 16577781943) (lf 688163)))) (node (node (node (node (lf 1106053) (lf 702640712344371216) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 15838576735) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 66526426882133) (lf 140754200232120)) (node (node (lf 11476885643) (lf 9297996768450533867548) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864341) (lf 972852294088065032) (lf 64325255864341) (lf 64325255864341)) (lf 68725718556701) (lf 2105569)) (node (node (lf 14161207443) (lf 13825114190) (lf 14161207443) (lf 14161207443)) (node (lf 11658900734477227950108) (lf 765702100633337892) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 7852564517) (lf 3277117)) (node (node (lf 121506572230797) (lf 9150566962934502342742) (lf 121506572230797) (lf 121506572230797)) (node (lf 59929625469003) (lf 97864320352306) (lf 59929625469003) (lf 59929625469003)) (lf 16040943791) (lf 3244397))) (node (node (node (lf 2483134469) (lf 1008892084880637976) (lf 2483134469) (lf 2483134469)) (node (lf 58827831894059) (lf 630578721601978376) (lf 58827831894059) (lf 58827831894059)) (lf 66526963769369) (lf 68727329366109)) (node (node (lf 112710479126669) (lf 9298167905236374257692) (lf 112710479126669) (lf 112710479126669)) (node (lf 93696104730989123407855638) (lf 91268860657676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1008927827197264028) (lf 3490065)) (node (node (lf 810733704834072708) (lf 138553095848026) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 13691846788) (lf 111061680865316) (lf 13691846788) (lf 13691846788)) (lf 8121098345) (lf 3359055)) (node (node (lf 188431) (lf 9932890132) (lf 188431) (lf 188431)) (node (lf 12322920488879339945998) (lf 118760544075846) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 7718199347) (lf 3252619))) (node (node (node (lf 11208302727) (lf 98961684070424) (lf 11208302727) (lf 11208302727)) (node (lf 11745452199) (lf 8707601867903835865096) (lf 11745452199) (lf 11745452199)) (lf 104576584825608357357895706) (lf 1056887)) (node (node (lf 13892722831) (lf 117659824472116) (lf 13892722831) (lf 13892722831)) (node (lf 31339772813337) (lf 738671709728833556) (lf 31339772813337) (lf 31339772813337)) (lf 12987084341976450695200) (lf 3440927)) (node (node (lf 48929945329673) (lf 981883680853753908) (lf 48929945329673) (lf 48929945329673)) (node (lf 963883583378350214) (lf 801731997163995174) (lf 963883583378350214) (lf 963883583378350214)) (lf 16846250187) (lf 3408215)) (node (node (lf 2214797329) (lf 91266445205542) (lf 2214797329) (lf 2214797329)) (node (lf 133055538446547) (lf 120960775323736) (lf 133055538446547) (lf 133055538446547)) (lf 2023543) (lf 10939924496))) (node (node (node (lf 110510650499205) (lf 98966515908636) (lf 110510650499205) (lf 110510650499205)) (node (lf 100617462112403) (lf 9127297032) (lf 100617462112403) (lf 100617462112403)) (lf 68725987057755) (lf 1153058960071049438)) (node (node (lf 9731956877) (lf 136351925076026) (lf 9731956877) (lf 9731956877)) (node (lf 67623924949035) (lf 909808495569223700) (lf 67623924949035) (lf 67623924949035)) (lf 1925349) (lf 3440943)) (node (node (lf 14698111123) (lf 981896874993287244) (lf 14698111123) (lf 14698111123)) (node (lf 1663051) (lf 111062083518506) (lf 1663051) (lf 1663051)) (lf 132507057823949) (lf 3342685)) (node (node (lf 1466531) (lf 14966898758) (lf 1466531) (lf 1466531)) (lf 1761367) (lf 70926621122649) (lf 14631067738)))) (node (node (node (node (lf 1138823) (lf 98965710602256) (lf 1138823) (lf 1138823)) (node (lf 2617548809) (lf 1004421478253002834) (lf 2617548809) (lf 2617548809)) (lf 53332287348761) (lf 8255332443)) (node (node (lf 1155085) (lf 8265060165114212745244) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 1062924286635638792) (lf 64324987297813) (lf 64324987297813)) (lf 105181121531399715324264476) (lf 3227907)) (node (node (lf 1220629) (lf 14362001492) (lf 1220629) (lf 1220629)) (node (lf 516143) (lf 801730900605157412) (lf 516143) (lf 516143)) (lf 1892455) (lf 3162439)) (node (node (lf 121506572181645) (lf 747672311309844488) (lf 121506572181645) (lf 121506572181645)) (node (lf 14832738507) (lf 12348981304) (lf 14832738507) (lf 14832738507)) (lf 13577380161132323242088) (lf 3285391))) (node (node (node (lf 11074084997) (lf 12214255640) (lf 11074084997) (lf 11074084997)) (node (lf 837765199679471754) (lf 81372987424776) (lf 837765199679471754) (lf 837765199679471754)) (lf 123709622509769) (lf 114852675792889672658419804)) (node (node (lf 918820095555379338) (lf 109962840309806) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 135802102669491) (lf 972854491232043020) (lf 135802102669491) (lf 135802102669491)) (lf 794719) (lf 3293461)) (node (node (lf 810733704834072708) (lf 136355548954736) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1630279) (lf 120957285662756) (lf 1630279) (lf 1630279)) (lf 1925227) (lf 3490127)) (node (node (lf 1319063) (lf 1004400584444756004) (lf 1319063) (lf 1319063)) (node (lf 1071978770998050958) (lf 115462277578826) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16846315699) (lf 3473785))) (node (node (node (lf 11208417415) (lf 963880277192015896) (lf 11208417415) (lf 11208417415)) (node (lf 16040452263) (lf 747672308961034248) (lf 16040452263) (lf 16040452263)) (lf 121510733373595) (lf 974959)) (node (node (lf 13892706439) (lf 136351522422836) (lf 13892706439) (lf 13892706439)) (node (lf 3825639449) (lf 7969741118750436147220) (lf 3825639449) (lf 3825639449)) (lf 1153045214564942040) (lf 3227941)) (node (node (lf 84628054252200188107210772) (lf 8265105214304626065460) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1646665) (lf 91266444918822) (lf 1646665) (lf 1646665)) (lf 68727060930667) (lf 3539287)) (node (node (lf 1319069) (lf 122606955954218) (lf 1319069) (lf 1319069)) (node (lf 1089990970954113170) (lf 14764802140) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 7986667575) (lf 10940022812))) (node (node (node (lf 109960357789828) (lf 113260167282716) (lf 109960357789828) (lf 109960357789828)) (node (lf 8929061901273685835922) (lf 74774575808520) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 51133398294557) (lf 8658034801)) (node (node (lf 10805715081) (lf 117661166649416) (lf 10805715081) (lf 10805715081)) (node (lf 138001260109979) (lf 9932963860) (lf 138001260109979) (lf 138001260109979)) (lf 1990887) (lf 3227955)) (node (node (lf 8043618171440365453450) (lf 963883575726997582) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 99740291179273090748661770) (lf 129753781469226) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1080994218402152652) (lf 3440993)) (node (node (lf 125356406513826) (lf 122608835002438) (lf 125356406513826) (lf 125356406513826)) (lf 119311441748167) (lf 66527500640313) (lf 16912769148)))) (node (node (node (node (lf 1335435) (lf 131951059927056) (lf 1335435) (lf 1335435)) (node (lf 7046750217) (lf 5460866824533992112136) (lf 7046750217) (lf 7046750217)) (lf 53332287332425) (lf 16980599003)) (node (node (lf 42333143965709) (lf 981870486714220572) (lf 42333143965709) (lf 42333143965709)) (node (lf 828761849185206420) (lf 6125057699778824273932) (lf 828761849185206420) (lf 828761849185206420)) (lf 139103053766861) (lf 3318163)) (node (node (lf 46731190542357) (lf 16643981396) (lf 46731190542357) (lf 46731190542357)) (node (lf 581699) (lf 7969822192339821985828) (lf 581699) (lf 581699)) (lf 16040911015) (lf 3293511)) (node (node (lf 990879889489084556) (lf 14966390792) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 121509793849485) (lf 14764703804) (lf 121509793849485) (lf 121509793849485)) (lf 1657395039200706664) (lf 3482023))) (node (node (node (lf 1155205) (lf 13825064984) (lf 1155205) (lf 1155205)) (node (lf 8633913991695749628042) (lf 666607519426314248) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 123159866687688) (lf 141304224653533)) (node (node (lf 1140973579) (lf 131953073193006) (lf 1140973579) (lf 1140973579)) (node (lf 135801968418983) (lf 9396092940) (lf 135801968418983) (lf 135801968418983)) (lf 1843423) (lf 3424537)) (node (node (lf 5838921751) (lf 7379517383576880857140) (lf 5838921751) (lf 5838921751)) (node (lf 98531217785703672605851654) (lf 972867686445547556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7315742763) (lf 3277139)) (node (node (lf 1269903) (lf 11006631972) (lf 1269903) (lf 1269903)) (node (lf 50033618231379) (lf 129755928952906) (lf 50033618231379) (lf 50033618231379)) (lf 66528305913909) (lf 3391869))) (node (node (node (lf 1122313) (lf 119852807913496) (lf 1122313) (lf 1122313)) (node (lf 1974447) (lf 93467615510536) (lf 1974447) (lf 1974447)) (lf 9224371956933029675210) (lf 2105583)) (node (node (lf 9346855575561) (lf 12214501430) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639157) (lf 801722105317441556) (lf 12416639157) (lf 12416639157)) (lf 1153045214564909216) (lf 3424553)) (node (node (lf 3959660571) (lf 9298140900131284402234) (lf 3959660571) (lf 3959660571)) (node (lf 1477229061188665352) (lf 11140923430) (lf 1477229061188665352) (lf 1477229061188665352)) (lf 13429734148749317144652) (lf 3359067)) (node (node (lf 1843361) (lf 1004418177570586674) (lf 1843361) (lf 1843361)) (node (lf 64327672045651) (lf 950376) (lf 64327672045651) (lf 64327672045651)) (lf 16712130743) (lf 12215148598))) (node (node (node (lf 2885787659) (lf 123155772080156) (lf 2885787659) (lf 2885787659)) (node (lf 64325524299827) (lf 118756383326216) (lf 64325524299827) (lf 64325524299827)) (lf 53332555767885) (lf 17249050865)) (node (node (lf 3422724115) (lf 136352864600136) (lf 3422724115) (lf 3422724115)) (node (lf 137451504287898) (lf 972858891157831700) (lf 137451504287898) (lf 137451504287898)) (lf 1990819) (lf 3424567)) (node (node (lf 33537050976269) (lf 981902372551442516) (lf 33537050976269) (lf 33537050976269)) (node (lf 113813212455051) (lf 97863514685490) (lf 113813212455051) (lf 113813212455051)) (lf 1957999) (lf 3539297)) (node (node (lf 1368103) (lf 14966997074) (lf 1368103) (lf 1368103)) (lf 9076798002144061571270) (lf 113643749955257345633878072) (lf 109956800512035))))))
set_option maxRecDepth 524288 in
private def p19855 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ed43a847218f6a1c823d4c7c10f7d1d863e087608e8f1f043a347838f8e1e0a34ec7c70d391d7e3e3875e8e9b1f1c3a6472f8f8e1cba383c7c70e0d1bf63e386fc8f2f1e5c3d4476b8f2e1daa3aec7970eb91c3e3cb870e8ed31ebc3b447278f5e1c9a351c7af0d451d6e3de875a8da71eec36946918f761a4239cc7bb0e7119663e686588f0f1f2c32c47858f9219623c1c7c50cb113ae3c284ea8f031e0c27546d38f0213aa368c78709d506ce36881b28d9f1b4c0d946cd8d9e06ca34ec6cd0365003634e800c8d331a6400646978d2e0032348c691001930be0f0850b185d32e6021833485e30c4c17842f386260bca226c4b908990fce25d83f287eb12ec1fa43b1897a0ec21bac32106e90de6190837886e70c841b943c586460f12266c4b70999132625b84c8899712dc265425183da094226fc4bf09bd32460f58c9098b3149462c403d83d200f2637c1d318dd31f62a08c7c87af16e41eb4cb78a1a30ca61bc313186d147618f851c984700fc6114bfb89462fea5ffc04117fd07de0f481f6877713141dd423783da08da11dc1ed047508e60f6823888bf130422f43b5898a0ed21d9c4c507650ee626283b8842307ac108420d83d60832109c1eb042508f60f6823c84e707bc139420b83d6082a203c4c3080d101626184048807130c201427783de09da138c1ef04e109d60f78274847f07b411f43ff89860ffa200c4c30801136e25f84da88cf130423344638982118a230c4c108c11196260846489b312fc26c44d7897e135a26ec4bf09b932d62898c40990307b464041fb83d207ea60dc4c31835068e0f781a299670e8c2bd4cb182ae32be3bb86bf8f6a1afa36fc7b50dbd1d563be87548dff1ed437f4cad82d20662128c251011a08ea3c5c1f50f550d56288878a81ab016c292835481a30354068802298a331445394cab8c3e128c3224ca982be0622653c1730192071a652c679097632941df875f0ec21f1c3e087730e9e31d40d283f28d971c543654ca582c618641df844c96ab188417e44d1896e134256bc03906652ac656b8b5502fe2ac2651c4290842103c4324ca18eee1ece3da87b294e712dc0e68483099928965128a730306061450f4a73947205fc5164a25946a28940c08a72993f013c64ec03500e131ee28a8c7a984300fc61046eb8e261baa64dc0450669326608583d4992f00d40988c95803201c2649c4c3097e1102648c04f0421323e26084c3079d3236291851f0cdd09a60f382689917042c1e94c898d060c72391c51303f11bb639186ec990f030c1264c858c420c02641c169033d32062a98093047910d61f8843498ff079403f823289bf1a2c26f4969886225a24b6c41d082e106c4b64c7d83ca020c11941fb8a2a01140fd4c17820200c414b83e3183a1ade60b812683eb1dc435b403d807a07d235cc7130d7131ee02281f898f313d427b862a97ef14945fb4c778246062263ac42109990ede25f80cf076d31ce34781df063931c634784dc98df12dc33d84ce98db142c0158c3098d7142c318856298d3143429f81e500fe30cc1188c678dca1b52359c5ad07ce03fc09382690dea1aca62fc68f18bd31960a783e7024d318e04182308deb1eec37a4c6183d20a7402081fa98bf12fc0ef84de98bb033c07c43d7822a0f5a157c315055d316e02a80d906a931661598bf698af05ac0b3838498ab130c0a3802302ca071a629c7c70dd931463ba86c78f821b1a61fc5d5187d313e391872e989b187405dc61b0a0102de05b80110175083e0f5820e9897022c1c34bf783d62fda074c1ab01d1312630f84a30c8d311e2c2859c988b1614100824c9807131406c8c029887022c1c4477b8efa1dea620c03d03f130fe18a82010b0a09340d782b0986f18640b182f0834716e408a8272834306840da81a28c1f13ac61b85628a3b147402483408c17183c32e860a987b19fc3204c3b8f1e1b5a61cc74d0f8e1aea61bc78d0f761e0261ac62f07d2172a619c1e1005e07ca618c1e1185f0a4c0f9455f8a7e157a616c6310ac130ae058818b0322071a3c7c7af0f1d30a61498c278c62172a612c5e902920b12611c4f118430e9419a4c1f87c604040944c1d8a1e0a5c0f94c1b8bd205242014c19839a06cc26686cd0f8e1dca60bc6d90d6b1e5c35a4c15807e0cc2609c13d0ba6056c608c5fd181f1b0c3be87b88273152428041338bfa1bf43e387b080f704e4009813280f301ec00780788acb12fc26f45618aca13842b04c0d980a04ba605c53d071e158a604c55301260e1a603c089049e08ea602c107020a071a601c593076d192e262859307751926324865b0c95300626283b68e3f1dc438f473f8cb216743e287238f8e1e6238bc7bb0e451a4e34987168dcb1eec372469b8d361cfa3c5c3a306691a5634a878a8df31a6c37c47198d2a1c625ffc1e9053a07d234fc69f0dd11cae2b187230f761e3234fc69f0e5507e60f481f88def1bdc373c7af0dcd07f60f481fc97fb074425b8065099e03b4356c7790afb1e7c35641478286051c01145798afa13bc2bc4145828a05040114bfb8c3e05ac2314bf9818603aa5fbc05b04212fd6260837d076d2fce21184210816219a5f8c1b7037a067a5f7c16702d60e2254cc1b9037e067a09bc03b026d009e5f78bf1004e00ac54c4bf197de28cc0178a1e97df00a401680311441) (ReplayFast.packedGroup 6 0x1e1e3aa87869ba3004c19a4d0f9a1e1c0a6e7c00f06691f063c587c09b9b141c14285ad1b81372e3a086da9b93144419a4dc78db61a940524dc58a320cea6e1c05106a50de6041854106f137062f883e70b9136fe38186c302ad36f636c87970b8936ee1d383349b7304542dc82769b6f00e41984db5807e0cd26d9c78f0ab936b66d680a2800b000c00282330dee09aa6d8c07f014936be1758c7f8a7e31fa6d6c6a30dad04de0cb81369b5717c446b4da98a220e8c1964da7821604d26d2c36b15ad368e027820a9b0f10746c34da1879a101a2d9c5b70b65367e30a863a9b3b2b845cb82971639344e0638d129b3702bc0ea819e98c719d46314d9983a2019c68d40c98192032c0114d338d0234ca6cbc15f0c2a0bc26cac1df0f3d364e2f382c89b230dc45dd4d8f83b2136a6c6c1dd0ac9362e0e984d09b13175c09f82b09b0f04f42e983f28e131bfc3844d858dba1b426bfc26505491dfe3bb87790f661e742fe86570b2d1c16382877e9aef0514011826f058925b616a8d7e92d30b5409d85d50561219620e8429130121664b4886910b21064432496992da25a44c8485b926623ec218884490af35dc431841f10b510ae2158856953b060c0c28a9c9b07360c49784711109360e237848910f932962978ca4885710b42154cf78292101a4b5c1d119ed219e0e8815a90af219c4b5842f10ad219e20a841710b510ae215841310cd36062e985f891c304ec09e88e09aff04ec3a54d7d82ca06626bdc113021e071a6bcc55b12750d86298836092cf10b421189669aef10ac21088548e9719e40e8842f19ed1d161f587450e961d7c362844d035205526bac169038d35ce0b48300870305ac1c084649a4b019c6924d718b2603641dc4d5f827e357a6b7c043026935b60448d6b8a9208ea690c61919c51e0e3c18d209a3319cc0e984811a3105360e984b701d61aa42be869d0ef205342684c35896e105c09e8c3509a135a6033815a9acf04740e481888d931b240c44d658cc6178c2f48c8b08c530de1338c369ac705242024c63899a318c31c46598e0a19626b0c1af01d5357e2eb82ae9ab70df46ad4d599ab2056a67fccff0e6535760b781c69ab7196c32f8465037e3002364c6c90e15356635f86cc9aaf00ec0584d55837e11926a9c6df045135460d08a99033e03e401a806d1a4d353e01f83549a9b301409a4d4b806a30c40114d49806a351e61880709a8b318c2664d4380720cba69ac67f0ae234d2667c61f199d35062b885a49a7f00d409a4d3d82d612740cf4d3b94de2c8c1128ba09a732a0c523821914b134de57c8be107c62f2c01f8c23065e10dc1e74d358c8e19942d24d33894a1372698c11f030d34be3b087749a0307642538d009a5b073c03280ea89531a042544d2b815a3152681c15f1a0534a62c28c450dda166a693c16502ce008a681c3091a05349609d815a9a4705ac0cf47318ec21cc2690c7990b35347e298806918e1347667880ea9a371344657815c9a33341c6374d178bc219ba68ac3711a27161c1d745b38b6619ba688c5870495320e0eb8c829a1f1dec2684d0d8c3e126c3234d0b8daa07ca684c66904b5341e3bc879d0afa1dcc62980c30b0a311c3d7821f01d5341633283009a0718541794d018d16137267fc75107e933f603380ea99f732f42cd4cf983a6019c2168cf789a232bc0ad4cf5807e0cba679c681094a32fa678c6bf0d5533be35684d099db314c3544ceb8c320dc42274ce9818e0ec2673c62908cd339608f81568f8704fc1fa46cb8d961f0a671c163089d33860d580e299bf013c1074cdd8a220cb266dc13d02b5336628981f699af05ac2324cd58a4a0d4a669c1bf01f133461128a84999f0df42324ccd8a1a30ee65b8c3b0ac5332e0ec84a709b933261a283b4998f047c0c4459f82aa1b143b245998b3e19442cc4cbb8b161692254c4a9197533162be80ea9987022c05c4cc18b060ce41d84cbf83ba137265ecc7509a132ee0ec84dc994f0efc2264ca58b061672643c34118eb1dec3d046b18d6203aa3d1c58704991b8e37187a298e303ac358859c98cb184c2264c638f521dd261fcc6f0d5a03aa375c6eb0da130d634e87729863012c02681c6985706cc3c346b18d621e8a614c79709d530761a28404983303140754c178cea12242664c13822a16e413a4c078c72142c31d47cd807630aa3e5c4b718311f262e98ca48d67079c35947c785a630fa3e2c41d18251f060148c648f7f19e463a413983da04e23dec50b18691eee2878c288f6b130465347af862e321a3cfc4bf18e11df60f08c168ee3150463147638062307238ac50f1861133e0f68c0684970c5c125423383ca08ca118c1e504610dee190837a868312dc267433b863e0cea18ac31f06810ac618a82b0849b0c5c126437786420dda124c317049107ce0f081f284d7079c13543c386460f0a19ec31f06790cfe18f833e86870c7c1a143c186460f021e3c323078d113e25c844e875f12f41d746cf8e2a1b3a382c7150e091b8e38a86e28d8b1c5436246b18e2a1ac20d9c77d03651b263be86c88e6f1df439b47138efa1d8a357c77d0d5d1b0e3be86c28dbb1c4c36e46a78e261a9a37dc7130df500363b8800c8edb1dc43b646a58ee21a923a0c7710e811e763cf879c8e6b1e7c39a46f18f3e1bc2370c79f0dc11d263da87488ea3)) (q (ReplayFast.packedGroup 6 0x1a9437287950db631fc2b18cb7060e279a35cc98713ce0e3403f802f141a26d435c8a14936b14fc28484bf098206144da856315b6281a4dac78d0f2a1b9436e8c7f060a32da4c3c1c5164227524bfc1c510bf0e6451e41c5838a217c50889fb072614f40408987141a14144da897f142a30bc4f349b5897e130436d86d70d4a26d24ddc035192a04d24dac78f014a158c0bc8ada92cb0bac4b24987805e25fe63d89c090bf071459889b09053152411e46b780821c8a1ecc51b0a3226d406a89ba838b26c453e89ff140e07141ef8a14838b281c4fd844b12fe0f6404b8667038a06ec26086b70756144442f8da501f220a4032899e87b329f4330866b098218144e389ff08960f644c349c78982287450b83df19a925fe50389fb14fa28fc25f84c30982271c50e8a1b07b225fa4e3ca0d0be2285c1ef89c69b7729f44ff47878f0e361a6b5c0c503a633be67780ea93e7067c09749cb898613144e580d513e5344601a89f7809e01da4bfc44b130a10544bf49d1898613144e880d513ed3356225898693eb042413a49cd8986131428d8519139a03544fa4cd38a9215d24e3c44b0982130c4bf8a0d098a280c1f889ef01aa2d044e3821f133d30ce2848c3297db334c25f84c317da260a669c4bf0986219260fc5ab0f16307a649c03f0a2236ea5b5c03f06aa2daa5f6c41713152f8e25f84c306d610fa432c42f10c92ed609e81d1082e19d45d6ccb109992dee16e87c496d7199c33084bf09820e9432184ac9683130c262805106ce0d3a598c3a3165b144465c4b2b897e1304452898908e22632590c4c1098a2c6e049855307152bbe1cb8ac095b718b42584ac7897e13042564ac1898213141c28383002213bc19a43d7898613041eb4aab821204d2552c1270f171e2c2e54aa3818e3442550c1cd06822a5e63a859c94fb130c2608a7982160f42526c0370e4528fe2f68c92947b13042628547070528d6237889e946718a40ba83009463016c66a47bf896e12042dd87bf194217e2516c6850c1928a60da8cd2944f141c6e0474183ea1d04093841d0785259613586f718fd258e27d823c8efb1a1430286d18cd2169235bc3bd08d21ada35cc50f0526371c0f946b788be112c1c8896e8d6b15242bd45598a9215da275c24f1ad50f162e1855b0a690cae0f087628653154c1c44025807e00e402280430a220cac194802506ee0f8c543837707c62cf41bb83e3044a13b45f68b49158e2a5435c83c4889302041c980a2878b003c10b8b6b041e09041278c6916f50dde57b8377146d0cee25684b5013705ac23340258676009404d8377844a2b2a1adc28315b50cf6040853d06ed026e51e8a33147e287c2d5809b196e1b643cb87bb1469026e1498a34804b13bc28184ed004a004400786b701360cf45278a2114ee291219ec5ab02020c8c0f0829706b628c419e83c3078a0fbc22483530712289c51485190a7a112c2758a2d0f2e1ad42e58c1f0c5a05e4259435b950a0a5c2d5810106b632dc36a86db0db21ce40fa8797078a307c2e58dc10f7a11240bc862d09662a2204dc50309da1b4452682250b560404277850309da0c8c58a81e7050a15640fa8741183e25941ae804712c6026c00645598f5616ac2e485ed1676172c6e0810106461df434d8b1503ce14ac29984eb0ab2258a526c4ed044a089c10f8a4d16421c7c5854a4d843e089c2818a77149a13b41088b0294ef0a54613817f0f5607d460f4a4d96060acc58d496587860fbc1a98b288fff05fc591477d87860f141f7844906a60e242218b4116622cac1c9835d12c51b463688225044e087c5528a9f0e3f0acc10846fb8c42190a368c6d1050a0a5c55146d18b560404191821f044a2a7c5518aab0422083c0f382a9049e09a455086f50df614fc3d286d10a56172235bcac10d6e2d2c1128a968d6f009435b8a510e3e04045288cb70db607d4094817f14ed1c7e1488a768d6f089459e437787260dda1e3c2b304e50cee27884ef09da00940098011001e2bdc19d83c717da2d2456386b70d730a445d646b78202009465b86db03ea04a40bf8bac878f040428180250b560f1c5f48b3f03c20a5c19e8763078a1b6c36c844903ea1e5c60f85cb0f7a05e431684b317c50f1e28183c6867b078419e43c796720d6e2d5810103c20a5c3b186d50db21ce43cb83c30b920fbc2f68442867710241de833b06a60fbc60d86b7078e2a4c1ad8bec8d6f2b1c517835b829e0d6a1e3c1010d6e053c1e346b782020d6c5a486b90d6e32da35cc279050209cc5c7435b820216ac1e187430d72049c13c8285052e09cc58b433b86762cb45da8a79029e1df219dc10107e20cec1ad83c7952a29342d581e107860cf66e5876286770fc420483bd0ffe258c4b28855029e2a4c54a8a4d145e0e4c19d86db0ec50cee1f883ff080219a40e1833b070e2154577814f14f90cee3a0871f075a0eec19e833b0712001c2738449078d37ae331865d0c8533de2f48cf68e57020429e83930e560dda6f4c01d01712586004826a92bf151c2bd488f92be2584238888e9bcf1e5c3c847118e3e1c426f2c03b1bc7042c0984de18026007405a4ddf802e02d2059c013003a02ca613c3e30b56309a002c2eb00091b3637f86cc9bbb13b427a85769bb7042413b4dd9981e055a6ebc00f003204d26eac07f0145374e2a98093047d) (q (ReplayFast.packedGroup 6 0x19d45d6435f8672109c67487330e420d7a717ca33095d38b60b0869c9c2f13dc27d85949bb3232c1b888d09b9704ec2ea8dd88c8315c43204bf385fa2fcc17f47478cea047424487468c73123c31c45ff8bfe21246e589328bff17fc70b891a98ef057c1828c769c5710f46c64bad83a2108c0908481175938a665784cc9c4f07443df4e258a8615d2711c1eb03de0b0a6d0cca10bf51d1e0e484cd0eee1dd435f86c71b42055a1f5c4291b0e0fac3a3874e8d93285c184815f0d9138862a185768bf319c42dd85f89c3f120c08f84cb1c3b32bc0aa440d881a23dc47f840f11e9109621288ff1092109c48f4425884a10c421488f4884b20ec21288409c3704842df8dd89c3300ec0984e178bfe372c4204e158fa21402709c7f50a0138463f885009c1f063c05c4b43852a2d0a658c42303a2047c6588a72881b383c20c840d123d383e48b8425124d3836216891a9b3f326c41a8841024620aa660c147080917fe2148421108917ee2ff864f0bf5132633a84c89393170409183ea899312142644731943a1cc451e46cb8276272209fc0c7027e330231cc63903131b2c0c44d459a8a367a660c3390bae33021f6c48b024217041f681568f6b05243da4e0b8cea25aa704c8c705be236a1f6c3ed0e8e1af2703c4a319ad37666ec85f89c0b007400c80da89bf10dc26f4e039962132a700c149059134ce0ef8d329bff04fc1f948a39bfe228c4464dff823a047c4a948a38242228a39ac65f0cd21cd264dcdff193621ba6ffc11d023e23326fec2e50c0d37ee171860686b70d6c59e8acb050a2c5267fc67509021332660ccff07611d5e1df83f28ea707542624735887a1812362cc3902b5165e33b859687eb04ec19c85d707ea1d4c3ab87350d8a33040d3815a9bf304ec4b54df5886204f46fa4df7837a0b224e6c13b1399343e33c8d0e9beb0ce46f9c5d307e9343e0e88d0e9be319ec2684def8276055a6f6c6ff0561343e4b4842f1a1d37462ea82d50bf9372e211842f123d0fee06783fa981f303c0ad43fb810e022c26283fb0769371e217867902b6303c2fc4dc182920b1a6d9c42d1b151ab66d986d681cb1ab40724133826636220d2c1b708090576332865f0c8505660ae81a502b136860d481889b33015c1084d97874a0cba6b1c04d080d357602d820e9a37015c68d4c118baa304451f49678b7a36021fdc05907f60d4a42bc96710ad356e0e8842f0baa04ec33c84d10eee1afc37f87b3139a055c14285f89aa308ec69ec011002e01da692c67903a210bc2684d1b8572084268ac8d90ab62322675ccb109a1335619c83f4999f04840ab4ca3803a02c264dc12110f1319e2ea85fc988b0a640cc45978b2e17f461ac7b30f35096612c8594984f022405a4c1f83aa0662004c129001202925fdc01704752fce047823a97db13c427682b30e3e006413b4b2187c6307a577c1d11a352b6e0e88c3493af17844eb49c9885a27220fcc3e103f12b1e14a8c268f7f19c43df4a778a1629da555c42d1b3128fe0e78d248f9310543e446b3850a1aca434cca310d1259e2178966947b031c68a4a1d82c633aa50dc317188928662f08da0942f0c246cb438189420e020ecc1d91a7927de24f8cce8f3f076c3cf477183ca1dc24f9c4c117f527c601f839b198527a603f853f0461279e228838893af13fc0a38023069610124eac1d51aa127462f48d628f7f10843df49cd8baa0aba4e5c16b08c513660ec84d8939301ac16888668793188c1e4434f80b20d3a1e4c16b0792128423149c780aa071a4c8c1d50196071a3b4ca5f14562a146348a4686b70d6c140829717190d6e1ad8afa898b131406781c68e7b1da439e486997e621a45f984111321271624c837d1ab613740da81b908ca199460049b5811208f2320c65f0cca19024cdc67d0c0926662608d5c930f07540578c5c92ff019440e496583ae0c721e8c3d109e23742447c51519351e4e1b587928f6316b413447958e9a1ec23c9c4c30982323c1e884f100260cca3b1c1e10ec6319c3b844b18c8612c20fcc295111d00de01b81f88a370f8c2e44517856609cc00c871e87b3146428d85170f2a272c4b289c512fe0f643c9497f86d600e44fb43d998f608941ec4965898613141b2834c911f060c3198c1e8f2b223c28c851b13a217c4204866b0cc218143ca8862911f19ac20486610c0a1e545f6485f832e01ea3cac5190a36274428c851b07b60f9c3ca8a7d13611e5626184c5139203544f84793898613144cd80d513311ae614c8aaa87b3130c26283d88d4f022411d460f8a32183a2e5c9b103fb06ec5ff866106390716084829b04ea13c40fe4097838a217c04b4557803a0044098409793621a9c04b89c088fb11f42448984812f284404b81c48a6b155c29a409794fa2c8404b8a0d0cce198425f81bb038213045778ac10c820e340fd827905360c040cf86b913aa079429f85cb13d228644ef863105d6223a2e5c505064616ac4f38c6b0c621e443078797139a0f7c2e546b993ae286c4f589e10b5e040c4b246a792fe28444d88987038a1a9c26084c5070a00740088a0d0d720e545778a068d7300bc35c86db0d4a36c40bc89b513cd1ae629f802f0a12025c0dd81c1196e09e435c85630c5a2b1c4f946b98f261a946d88179025d1a9e4c3853f005e2834284838d0d7205e46d886a10d4e) (ReplayFast.packedGroup 6 0x2d9e3348b67058d2d160178b4503e52aee5e98bb907262aea6bccd79126d3b6660d8bf69daf27446ae8dc09dab177c162426f84de0b0275bcd2703310cc60228515066138b66028d3e827f161c09f45638a7e158a684c0451a11318e00b8eb68b4b1a342d2464d8912073463143f38c9e19341df83f3089a1d843a744d79c5a055a0b9c6810936135a0b7c17302dd3b4e17189649da30b7c639434782ea18a417f4333807e0d1c1994c1d8bba10ec60e4ecf836e0662766c18d02613a1632f865d1d093aa6754833482df05bc0114ecb83aa3172608c2d5182139fe73f85009aab0ecc1da86651aa9339e0ba8ce68c4f0b9418e46238c46189c2804ec98c3e1912763c0cf07713b1602183329d87005401081309d83093c6ae4ea980720db24bdc5f112f5062608f81888ecf16843374541897a12e4041854106f50dce1b987671d513afe3428ebd8bba1812753c0511d4d3aee00c81309d730dac03c4eb7802201c2395c72b0b8232da75ac08b007602d2759c08b01693ac66f083d29d5f10dc62f4ead806a378a1bac4bd09720dd2755c24104c53aa625c84b71d511cf60bc8de2878312e425d85ab0781124625c84bb0b560f7c248873d0781124625c84b70c5e0f7c2484ea98c5e12423aec75d0e390dce25e84b90a7a0dca753c36700ed371625e84bb1b890dd604083749d4b060424947678e2e1d9a2aec6310a161572375c1e50dd53a8e11c8dd318013a8624d8d949d3f177c3374c11886230425bdc1cf00ca2dea74ec4311ba10ca6049832886a3016c1a84e9b8bba181a74cc015003e02d274bc84d00ca208a1a8c52506a13a56035806910093a4e2f284049d2316cc13845b18b6a16c43374e8f8bc219bc2da84069d1b04ac09680d08f47031c3d145db823e10440ab8c3907e517662ed85d90a013a2e34482e512c93a262e9841d0bf93a1e2ee8e85868a30740e183b89be704f420e8df29d0732f46234d69839e35a26fec6831bf9362e33d8d8a9d030d146b84e7f803e0e2273ec67f0b4939ee2ee84049cf30eac28883329a13145419946ed9a120b22126c5850b361bb41264e5d8cee397273bc52d0bf930d627684f50ae9167661a859c9ceb010c1974e738a9e0e0a738c5450ae93986332865b0b4938ae3438564954319ec5504ac78a162b1a53bc02d14ed1f2623587c884b3153412c4de5832e37924e6c2d5139933a62c38ce89c3b1a1c7154e078c3e381a6e0c5e91b8135762928d5c9433050c50c43818c4e0e023a0c1010e8134a618b8d289ac701446b14b519cc237c2583cb51044608745834b51967e08545b2498b972a2d4410c8b1c90d319e4266486583a23872430c013003201da31dc8690c7621844c5463b90ca18ea706c8411c1a23d2737c8411236105c48b4e6d91be080445d440b8816108c4214e118a02385470884170fd9330e1cf8cc29cd717fc5ad4e698a960e0a701c219157d0ea61d4815c96b72cd45ad821917a10ea61d486650cbe321c3224b6996a62da45914c8780720d525b4c21917412b5e2888ad696cf013c6f44b4788f6121c4c24b458db61a9405043a987522c2e2d0815c9497077462e466d949619b4112821716cd2ace28f820c8dd71504375877094bb19ec643859a84b3147c12c43a987520572527ca4f16d22d1c10b8a92949f2acc527821914b92ace1128b0a952307447014a5b802a39a2525ca5b149608645484aa99552085c5594b0983b63222517c5111c41288e5118219145d2a7e554821f153d19b65a2821f16110ea61d485430cca197c12e81db18ba191433683a30aed2c2e585821f168d34c61538d31054137a628f820e96af147c12b820e94eb004c6f44a5796ae29d4522821914ad2d5e5ab8b27043e2c0a5abc217044a2d5a734c02103de399e09882a494ff29fc1128b349ccb29fc59a821716b529667328e6714b2291a733c21b04422c12732cb51163a085c5344a59842a29621d4c15d075216842a1857701ea13b47328cb51a71399612b820d05be322269ccd391cca087c1128b049ccb2ce410b8b5e9cc714342828b3e9c9f16e47274e618cf62a5a4b7c47112dd397e00a801f01713976296859c90b7199432f864490af215c42d442b880a10aa698c109026109261588701049133ee33d8cfa90c7072469848619306105c431485d86fa0ed231dc85d10c106260c4863a9cb709dc1524a3f886228fa72cc43100ce0562607c13d181e3602663c48f198d395e16d842f0e8d39561a284068e031bc43804e5385222bea728cb950be22e5a2f9cb9317aa17cc5e846378f5218da072c0e50681393e08a83d49c8709b472182fe834b06942b24d4589123512622c169188a0bfa5c6cb8d04f62cf25becb2316fa0a0c5d24e3b819e0ed25d7c5bf1c75032e065805c8427015c109485994fe2ebc1ae8bd08cdb13b4336442b88562162336c4ef0b29084e332866d0cbe084a726c087010a071a725c54d047539261338d5e9c8f023c0e34213991a084a722c18b0171217620a885c9c8706f41624e41801e005c05c4dcb85aa372a71fc671085e12142664e3d8846132a716ce2d0d7538ee1df83ea9c7311c40b087ca8473153411c4e37827a174c70dc42905b6386a71ac371177d372e33881c90852047c2dd8dca8753199432f864307521912719c1ef0591107e211841f107538c61008d88975b)))) (q (q (ReplayFast.packedGroup 6 0x1fc43eb81cd03de07b40ba8b550fc203943ed822f0492007c3ed8021016308043ef402183de07ac38e87ed0dee1f443fa8215042e086433c87c4803f005400f80b10f9e1f5c0f781750c5a00840f58b4f155a027c3f1857116b2143461d8279050204ba124ceab0fb503960ba87db049209843eb87f10f9e030c54f86330de6092c328857f01ca288c3f1463384c21f3c54f87db01861f5c0e686af01d509260f781ed02ea2d543ed824104c61fcc0ed8585191209241778a4084930b2c3ed830705be1f443fa87df040204ec2ea8248855b07a40f58b6882eb1f6c0f7802103d607b400a81750c661fdc1008673055a39dc17e87d70c2219646a087dd06160474097c12f15a50ab60ba87f70ce61f6c319820103de07ac3f086150cb20ab43ee8267169d19663ed82010b0a0c5c0f583070fea1f4429785d512d2273c32c4633961e18cc3ef4b0f8fbe1f6c0ba8585062e07bc0f5871d0fee1f443f087ed0ce6185425d86f70fea174c3c287b30a5e0b7474446f783de07ac37b4a4183d207ac0f68b4d16da2c3a0bac17504c21fca319c1ef03d607b417e82fb0cc637da0ecc1d71a4505d60ec87f10fb60c5c0f7801b03d207ac0f680151c061fdc3e78d410cea030c0e9807119de18cc3ef82010276290452a8a5304f60bac3ee87e1060e05d473b87f50fde1f5c2178e388c6713fc0f784f309fa07ac27c871d0fda38443198e130def0b8c37b4633827a19d416e85d31b8e219c3198e289c071f3c54fc0651a8107663fb81d914b72a7c67741d983b21f5c1858a5b0fb907663ed824104c60c5c0f7801b03d607b400a8d011cee3a6415681d91da20c1c03887e10f9e1fbc3ef87d10fea030c25c8163040201940e78e030d99296e0f48a5a9c070bac52943079d160c1a677c1e903d6295a615c1d300ca33ba183c1ef03d20b94761829e85df1f743f083050fad0ab63ee87f7060e1f82155c2ef05560ab46154d4189fe13cc27e84f91c292abe5578e03154d288e33f8d408fb7288c12e87da953f006c00a80709447006c0f481eb002a01c469c4a21953e288c5104e578cbe07746c68edd01f12db610c8b6c858701940ac42c185860b0432e8ef0948b3804761477b839e01940a9470b80e2019452243038a5e2c9a0bac1750605163e2c7825a8d930b7c4b241518392285c244870b0d921dec0a88ed899ab198c32e8e5705fd0ce619c872f0e9a0ec432b8cd49aff28a40568d26956b04ec35f86ff02ae273408b8d7e93270fdc51846a785fe0bec2a886a68f2b3a243ca8df28c5319a432f860480eb00e403a44b588ee123c2418992890f2ad45cf818115c50c0e0f781ed0c520c0a072c1cd090e027c072446788ce118430f84b49df328a40cc4ef7842234e2342c6850c0937fe2eb8dfe9deb177c7794c77890631da1ddc0bd07753bce33e86069de306dc18e4cef818a33ba76cc6750999135e25c811f09ad389e2ea8e269c7f198c3224e2785aa389a608c6770a5a30426ffc3bf1bfd33ae0e88cea954316145504caf995e21a2654c1d11c7d1a3634689648c6f0c2465445af8c6e1dd2166c2cd1c61040e2d781029d7f14bc39f4ea3867233a2676c06519d93a0e0e0866e8def177c1614103820609ae175826b0dee31f273bc16905f536160f0850d0a7a36140f94aff85260a4457f4c718cee03142c1852f18e139ce15d8210955304f420b896a953f2aa454f4e57836a0c72700c1d71911370e1728c7296f719dc2978b7a972f160c67d46398246170431c4b19837a06dc0ce4adf8b120eca325c0d90c9505960b2812b03392b4621d8ebe94bb156c52e4287972e2cf41438ba495932b241498ade95932c64568827f15912c6613e8295163136be31f863d0cdd227e236848708fe227a290c5210bba370a2a1c5430a8a19ba3e1c30b1cad1d8e5ea8af317722cd43b18b708a6b300c29a44d9832e1362362c5d7027a1b143e1496182862582697c6b3171130de2ee85e905cd2e0611d82370aa20bfa4b0c5dd0805206e567827d162d0f361a4814308060f34280474187ba1d02401c2eb12c208ca012c32f004a0cb21b0cdf10eee1c841b047898d0e10e46c647818a6219ec2168e828e771cec034806b10051cee40d806510751c762f48e008e1311447274695868a3b1a2a9c267186e1c246af45359db203521e2c54f08aa0e22049c0930aa608ea1e1c5b107a90c5622a8e7280170fc428c831f0be20f6c2d583c30016001c18a871d0d261c643cb87890f0214d42e143c38b56146428583f10be20f0c39d87390d2a1e941e24aeb88a20f5256fcadf05020a445c04adf95d609ec56f440f881e17f23d8c5d3083239da366c13b0d9a2732369c23701a63a8a101cdaf04f61b9436a8cb683c71bd40f185ad01fe1b4c34882030f61345e2618d168b2316cc13b43fb84aa083a076c1dd01160edc32f859107f63632073c0e7034e03b2227c3411a5e113a777c43d18bd086e10d821f0bf92aa61128aa89ddb1a24775c1db06393b4e1a28e3a8c4f1a243134bfb841a082c27a8bfa9d6b031c6944e078d122592624c6891da50e860b58e07094631240ce819f07423ad2774c4ab0c91391e11b808d1c8d33b610080c30b0a1ebc67680ea9dcf0b7c6e04ee585ca182a771c42d09a13b8616b82dd11ad3b7e7278cf69dbb0dac6a14edb8a5e08a25e9c3bf1b0d) (ReplayFast.packedGroup 6 0xe161c383850a9e118a3cfc1371a4e0f5a02cc5dd08761832005c00b00b11e4e0058d468067002c01945d78016175a3c1c00b1d21150e00585428787002c1e14781801636ba358c00b1a9919be0058e468b23002c2c8466b801638b2333c00b1d1d19860058e4c8b63002c2d845cb80163a7a2d9c00b1321169e00585b28987002c6ba44c1801635ea25fc00b1a9512c60058d4888fb002c61843f180161f321ecc00b19190f5e0058c0c83fb002c60241c7801619ba09bc00b038d025e34384391d79011621189568017011423e8a0700720d5423e8a0700160e5c0fe8a15142227ec501850b0a7a04dc04b89fe83fb2f8c0224137942a01145a089ef07e20f6c5068409142a1984261866b0be218144c14097808a2d044f7831f012e29f41eb87931362169c4ee8a0303ce28341ec8c29144d002e0228b410cc2130c3358a0d03fa18142588a1513de284409b89ff06b217c428383f1001625ca09bc47d140e29f45b581368963280c0fecedd008907060bf8b44837732dc0178dac808b01144e0899f044a2832022c1fd008a04dc23e8b6b140d011623e8a07008a0d5209bc1bb0382066423e8a070cce198425f84c10961006e423801b11c9025e0fd86b1138627ac14885cb13c226cc084827908fa281c09b809713511ac635885cb13b207ec4dc8297135a042413c847d140e025c09b89a28d6307ec2e5827908fa281c1498295136e26ac0848097026e26820fdc27903f5172e13c86b104fa09ec23e8a070b9626c404b885f13411ac6358828513d51ac613c89ad08fa281c04b885f134510d63ae84348b8718b42e144b587e21472237c8d111a611bc46c447d8cc2199c23486450d6212d423e8b2a896b12fc26084b50f0211ac23a88ae8f03130425f84b511521204453447d8d6212fc260847d146a228223ec4bf098211f22d3c5a70b5616b464789de8e2b004400e81348d63130435887150e8e1d9e490846f12311d1e240846b125d1c5638a84bf098613044918929077e246a38ac469037607046dd819c8d6311a40dd81c10d62067c3338661074e191a389c5d30cee3afa358c4bf0d62242426086b1120a11ac483470b827a33aa37bc6f7090625ba37bc89508d6224a379c4fb09e215da358c6b1158227ec1c88c93134d1b360078dde8d632b04508838f13f51abe2108a728cb30f5430d86448ca3126c65f46338cea33e2264ca1d0ebe1dcc26442c585be335472182c50cb63bc230cc6891de23b522ebc5a30ecd161e2b4856f0a0113f61728b08806700cc6a34143946609da003c0070286100227cc6871995102e3478cca87eb39bc20588450822248a02cc059138d0fb633b824c876f1a0c65543a181ae008a1afc0ad183d0d466ae8c0306a1049e0e98c3e800f0ffc4e885e104e500060008007024d0c1e0438e448607121452e42ef839e019c3588e5c85db108c66742ad89321e7a155c21917b90a7e2ee843b145906ce0e681b282fb108c0be426f839a31da133c1d11dc5092e33b87b0849307443c0424788763a1a072c1d101c9091601787148487050413740d184821f6c068422f8b0e0d7a0f6c42707d906ce33a8d4482fb072470f417588360fd2097c1c9198d039623f8e3c81c70c2c3a340b1891a2d1a00fc2d5147d006e16d8d5a802b0ab400f817501c612ac00a85550c91005600f801b02ea038c2558d9b015e07bc0f68b550fc202c40b587ef0c3233cc3f8867b096e2fc43ed8585062e13fc27984fd03d613e42cd87830f42173c38982c90fbe175c2ea87ed1c26005460e8eb50fc900560f781ed02ea2d543f08619003e12ac00a8e790fd20dbc2358ce281c713cc00a833481631fcc130801b8f9e007c0ba82490cfe075c1d08e0101ca04bc07187f50fde12e40b187db01860c5c00d801500e202c43e840e38fb6030c165831703de07ac3fa87ef0fbe12e40b1871d0fda038c3e8412f803e039400d8015060e312403887df0fb607bc0f582010fba1f44133806514a902c60e786cd05d602c2071c41d027a073c0328d58804310bc69282d5156a1dda00fc7d7003e05d40108cf31cbe05d467984ff09e613f427c82610aee04bc07187e51cfe033c72b83b6825f1f8c0f781ed02ea2d543f087db09e613f42bb80e30fde11ec39840218f9e03740108a5a81cb07bc0f6817516aa1f82071c6811a1900860ba81ef03da2d54177801f18e60b2c0e587db018603740f781ed02ea2d5418b801b03d60054768830700e200843fc87fd0fa61754100806502760ac44cb87030d5e06cc0be80e28043037400d8015003e01c41838ed103961f6c0f781eb02be00843fd87d50402019405882eb14a9008600f8ed10fbe037400d801500e200841758d4101631f6c0f581ed04020194529402189fe13cc27e84f91c2a1f6c061831703de276c366401f81ca1fc400f84b70fae07340f781ed02ea2d543f0815f0fb60c5c0f482ef05d60bb418387d10fea19e4217802105960b7c3ef85d5156a1b341238784804305d40f781e9148a0a7a00fc7f1096e1f5c0e681ef03da05d45aa87e102be03943ed831703d207ac00f8b031626091412180210fe619ec15587df0dee0c0c3fa402183d2006c00a82610f9e1c2c3e8401f8fe21f5c0e6801f004207ac5a940218fb602c40f781eb0e3a1fb413087f30cf61bdc3e887f5042a085c10c87c4803f)) (q (ReplayFast.packedGroup 6 0x2dbe29a836c96db38642ab8107020a1fd46ab4a27821a09da2e6c0890171171e03281cf18e1138e2e684e30b8d1dee678877a81ab289c06a4b6b8c1617fa5b1c25f1ab92d765ca8a69044a2c725acc29317212d4e0448b4f84a6392a545c83500ca205a123c24707e91fee3fd822104462a2a5a6c58519f50b66770884905b220d25a3c10d04e92d160408b6e8de31bc43604b419902300a53ec4fb14f9050e0a18e4e85570aac5b04b2b8cea35aa593c2931ca51fc63f88b22914300d40c9818d0f251ede5eb8b5d04322cda058c0b111411b8676d852f0dc21edc4d84b1f887639ea58dcb6304322f7a4dcc9b916292b5656a8af704322b2a081cbc716e62eec0818b8696270a04593498d8cf619cc4c64b0f837a3b3a2c7cc5b0b1d2c0e3438a4109b914d629a8d5c95d70b7416888e692bb0434011479f83d60ae43cf495991fe14bc47e485392ba214c20b895893cf279c27d8aea88b7116c50a410d8222043409b4afd91ae14cc2978942941b14bc3bf8d248713152c1c4496f8d0628322a5c54b12dd2ba629788d495bb09fc1498b14808b10440224ad385ae21022efc5df0a852ad655a8092957b2e7c55e817f15e92b0e561817f15f92b061d487808e131104612870919ed2ad66b88c08955b211c492841112392a7e331865b0c090d1e54f8dd286530ca41a38dd2953f0d1c58d4a7d89e215d2535c6650771297624c84d314b731e41ec4a558026325234fc90b0a5e2432140c281052209ec56e428196fe0a0457443798ee21a7c1bc4a5391a6233c20b8834948b21bc46c830911890fc600b83f083830a440e0470b882e1c2a4e4c48f13910bb60e882ec925f005475b45db8392176a2bdc2db125d0b1621682c4838b09842bd404180820712520c03f1b2d28fe0e68c1692eb1a0c3ea46518d021942357c6790d5d186617186188b6f16dc4ba445188a20e5c2778389003a13c41ea44d78392135a3bfc6770efd18e618586388bb704f42ed4a358cee3292375c3210dd5275600a89d4945b388c6bb4a2798063572145c28b1b3928760af8d66885710242154a19802a03220ddc3930375103e2e9840e942b13041e145af8cea16bc1a049919322071a0d9c3090365284658a8b33165e2c440818b229247015c107416982d605a247bc40913a2104a213c8e3040222f2209c8f70826248c422441f9c1a107c422842711f5283630f81c69247104c20d8922940f23840ab4a039c6221c24b8c971115d1f4e0e487d2825b04ac09680228c5718c454341699d0605a431549ff83aa02bc07c49fb898e10fa209c8f7082610b442149ef98f634e24f5c03f074a217a47bc83b11f6105c47b49e1963e2e641128a6a8d5b1ab40f9470184020ac438087a2869f0f64106434d869e0d324efc71d1aba33da1a6cd5d1b260d324afc3211b0924a61cc895e88eb11d449449dd957e0894515435d86ba291a4edc015033e068401a8d2692e70d241a5897293b305bc23049d7837a02540a249cf802a35fc0ce497585ee044413b49718ada159c2d18918913f0514011813702220b220cdc0af1452066a44bc1fd02611bde2f2897512e211dc44b45e5913e1bda2f0c0391d4d161e0a38cc11d2617842c345278bca149a4e3c5111b6d1b4632e86d093870e6c62549c193a218ea4dcc5ad167908de11b89570cdd1fee59f822714910a2e3fd828b051a2bea4dbc1cf102125a609d8dbf12d126ce2178950847b023c11e43cd93ae0f3450c49b18cee17f2183c03b060d26b62ec86049357150c2ba49a9814e34aa315c5430c55255e00b8956934f16c41e949a386fe30023e7c6890f9d268602b820a833707540cd499f8bbe0b84779499787b208422f1c1c707b2178c10849938576071a003c1a3000d18962a286250a01264668b85e50a01260e2238e9b087d149e1a485268993121426445e789820f4a2f1c5e70bc614024b9c62308cb05bc232496f8a9e071a2fcc4290bf12196432826692af00740a5492f885204840ac478b9b2a1102300c6010c06071a2bdc3a91c4904a63c58128817702ec2bd49198bb2181a483c5430f0215ea457c80f0cc63bca353c0890d4e08da454c5eb0a8522562918e729127169c15f85430a01217e0438e0e904b0fe423384ae901f19f4321480d837e06e40ce48058cc6196c30347fd832a063c09b47fb85162b2a3f8c7f117491fe633080b48fef042401147f581ea03bc09b41238fea1fdc402812310011fde08f812110191fd64038825023a203a231c837106620ec41f813f108508d611a80228013002436d402d82de118a004c02d03ea1a94004428f821a052a145c28b051e2cf23f9c14708011d763ae8432826717540994283966a2f541418b848fe30a5c57147ef852e2eaa22ec5a704e50e2e22e854f0715116e22d8e828fdb2f145c28b71173a040c5dc47e996762cdc31a8b228fcb188c232423f85f208fa0ddc081037505c659b8181154d05b60b8816d004504ce10082d302651f8e06480f88fc328cc72742c583a201ac1b0426d84da0b123efc3651325136e340849b09b51f76068825a80af015c02981368b1b06fc62b8bef0b1a0ee21e3c1150b720f1a1f8c04d00da012c1f847d785ea04da3eac6210c891f4e2148ce48fa3023c09b47cf8bbe37ea3e6c52f05ba17ea326c615061219323e2c0c50b06347a3d8c1d71959) (q (ReplayFast.packedGroup 6 0x31ec32c8c03037e15241288cd3033e21344ba896f0c8a186c4148139142a155c047882f026e18ec4ab87ef05be16520dfc26304e60e6437b85110cb231ec19383a7006a0c6402a8c5f048200540df85ff0ec601ec14c8de3050615620dfc1a11532076437981fd037e096c0278b6e833f320c0cf8167105100d602a87fb149a1bdc14582a7193e00d4038804d07e2325c7008965190629f432e82c6851701543fd8a4d051617cc46b428b8ff626ec14545958b2a17d217bc2f709e2322a02ac0550bd609ca02acc7b00a91dfe244891a8def0e8c1394169969a2e5c45c405582d2015420482730aaa098c1d183a706d60d941938d711a620c6413186f71a72121c12a88968def1bdc40882710cf213443bf8831172e20b23bfc67905ba1dfc4098c2b11350b0e16e82c28def22b444e88148d4306f40e1895a8cb3216c712416998f609cc1d381d7088205e402a827904e60e3400a865905be14441d1836b06ca0c9c1cc81d91906068454c8bf102ca1bcc02e81bf0532005c20388290cba21340b48991048214dc50889dd0d4201fc5a246a1805e029435086a50dca1b6c1188c3316e9196602a8273002a38044b282a7186a1974095851107460d941c08bf1037e101a02ac27300aa17ae1d18d94873b0c2c490405584e60e9c1ce805519b2155403d8441081219641318e810bd50e7602a840904e60e7466c85550dee196603d87d080ab2004173840903ae110402a81a1153207f46b741bf993229f4341865880ab17a40a48cd904e60e7425584a114fa06fc38a8c991142064c72a8cf700aa1ec606d82551a7106fe0eb8cd90aaa1ec40df8d7d04ea33241ad85f4900309cc1d3880118e61104427840919b201ec145855504c63a042fa484f83422a6464181d71c02259438a882903fa30d453e82630cbe096c09a8275001e30941084801881209cc1ce8c7319b2155414386f784c6300c2fa46f39a4e067a2fbc8d910de122446945eb890e222c446888704e22e5a243c487157909ce59682728ab317fc3f64289813e2072139c2891bba1bcc2bc82730d023b4462f84370bd617da1aac5110ab109ce63d8273051237743798579002a14442ac8c4d0d060b7c3228355136627d2139c289054e0a8c2898723002615647108ddd0af200543418b7f191216440dc827304c50a2637b828900f51bde2bc86f718e60b9c3408cd90a2215dc19a854300720aec69c46f78aaa33643e8859511ae0b6441a88d3141a2352139c893170909c60e88800822309cc138811119091bb637b885512a1189601d8de102690a2664985790d060a24598884d0bef150c146c5110aed0a2614682e7051116564288595109d17d641a88d511a62fec465428d961e06fc0d086f30af20a240eb87b103322d1c131816710521bb415d82570f010a267008578850f17dc1438289051a2c8a163c2c7178917ce2f985f51ca117de1438b59163917d62fa85f717bd0c0631283008fdf1fbc57f8b431599290e2978596843f087c52b482f86920ffa1d9c3b3076a197c41749f58026010c72d49b39ae638ba3f7cae70fde2c921f0c3e107d20f7c5784075809e01d206bcc031aba035a4d1cbd71502089459b44878306121a4a3cacb16660f8c59e494387c22f1c1f18af487c32bec5e683e117b50bde53c816b05ed22c606983b89157008c06989a291332c8c0c28aa68acb06e42b2434d8e3a0d32417c1b909b9060e0c181851535204641788111156171c44c489d83a622745cb88b08bcb075c497402183a200822cac9b311ad11ce0c98b708163179423980b081af0ed41d980d71bd10bde6458a7909ee1f9213ec27d04fe2bea0dfc1bf0372066215bc2b5056e0bdc7418136843f29444a3827f14862c0410f8b16874316540e340d381a60e8249fc7d113ea299a49ec10d0b21213632e8e3e904724f44268943104624fc0e78cec94a3295c4a38a5094cf2b745be41938326063409b4a5b8e3a2c9c67b459587b216524adc095028d25262878dbd03e51c46388830e85ef04dc17b8b4685930514164447b9112251423d894e841f296c107494784f60a4c5338225171d21564a7846d12891bde4ad894708d62522058c5e501621bda413c85500ca209a606c65d1321302660d863a980b14bc2cc48a78a5e311a239c6f708e612344534bfb83a22e5a5c6c16b08c11dfe297877e969318843c14169841a26841058ab30a462c3427b8169001e0064733445b9aba08344d08ab30a4606f40df845b080d256e23f847312b52c9e7278a3318252c3610689a10b6e0f62528ca511692087c5864a4394a209fc5214add95ba2e324c8c6630cd226423f8cd7117ee2782325c9e117ee192a3f0c7e11b711f463e887f088bb18a422e835a8fa32c9c59e829515950f260c887f887030e041e48500811b02343e84bef8026328a4d3c013134d2f8e09d863293af070c4eb47d7851e1f5a404c1cb101120060e981cd10012f161508ddb054d2eee007835290a3235c210842910a12eae06d81fc974b14c449b47fb98be1fea5cec3d912452e66086827297231a2c65d4b87869601725b5c52506d91fee5b58c7b0ff5240e4818d2518ea28d2225c44b06f12bae48682dd10790b4e575884905a620da5c2c5591c42096a4f0c59317091fee3fd89e0970b036412d4b7f991206d46424b73849e2fea5b8c00f1d75) (ReplayFast.packedGroup 6 0x10c436f86bf00d60b741158edb049605640ff887b035b0a5c773886e834b0394441857f013a21cc72e879b0f6620ac21887cc8273031460c83390d51039632f86690c0e0b9441580e5110202744398c9b00f614c457b40e581ca21fc04e88730afe09842c4858b101621dc43680c51056019c0e78c190d521cbc75183b110f60cdc21c8e7b036e38aa072c4c701ca20aa04ec65f0afe20ac072809d10ee12f40d28139110219dc43c8429069622142dd83711016363421b830310f611a40d6887d093221d42ad859b0f361ecc3e641ad8ba6184c1df8d870e9e1d443b08785035a31921b8c82b01ca027443b81a50272171c440434b905603941b8880b069621d4252830286e321e40d2882b01ca197c6c683a9086e1944181886f193621ec43e8469175d0d2e41580e5013a21dc09c8881034a0d2c3d08a34869720ac072857f013a21dc0d281df018a19943aa8737075e0dbc1b8887d0936136c22f8437077a361c43d413990f220ac07281a508520c0c1a5849b110a16ec09c887b086e2f5209cc5bb0ce2098440581cf05ba019409c434b9056039404e8877069621d40d284290b1621b443e8e6906e228f45dc8733086e1d445e9887a869720ac0728303093221f4252882b01ca06942c5886d062e027443b84bd0afe2214338861303be137c43d85d3077e1e1a181c82b1b2a03920d2c88310561cd4072409d82a60272072c87f034a039444141a590fe0d2c40581a506050d2e0e8857f04c203944408883085e14bc5a84341997a28d204ec87b0b12027443f88810682174c20a882b1a4a1ddc3d9852f05ba26c21a0c883105603960728878813b197c4158589110221ec2bf8eef110619dc2e9841d16f6202c65f80cf10f214bc16e8e8914861e543dc83370eaa0ed46c3809d077e21d443e855b093622120a9c34502a50c0e41581cf10ee164c4368589110219dc6838d24834b074c0d28c1900ca20aa0fec7af10d906962be87791a4a20aa072c4c708460c0c43981fd1016069403388810b12039443b8b2b11090c0e21184c706062204130858901ca202c43b88850cea30aa181c67b084606944058629087621ec77682cb0e160b9464d41fd84c2220433d857f10e6099c2988a9683c7108c43c41a583a219ec6c587790afa01946838c1910da164c43b40e590fe108c0e882610b12202c43b80c500ca03ac2be877909960394234864110e9054e32f8669086e069204ec3971b29026640584850cea074c1a087790f3a156c3bb86ff0d7e1f6418185990cae19542c085af0a0e301444187cf105621c45fe806505a204ec04e809902a637e415882af03c61e946e641678086076c4b086b080a30c6c00a804303fa064c079834b05ca10940c68d2702ce05ac6ca89d500a2111c66087f30cd20f0a212c193002a07f40ed84bf1a7a0dac0c9825d06960b7c6d18bff18be0b94735434b83fa35ba0c9c043002a07f40ed8193014e1f8a0c9c043002a07f40648bff063609740ed8c55028e064c484813505be116c1a584251cca32fc2234909808624240fecbff063609740ed81fd0216042407889df08b634e24b0ca9900f5256e21781d1195e055a486cda718360b9c4b081348cdf065c5b6434d9b4e0b9c35c8443069a33da17cc04303b61ac211fc66f05f208fc2a68bf292130b9409a490384c2256a41ec261121a242c41e89031211258e29f823292b720d446388b311aa0924469495985ae219a4a9cc4f1a25254603c87fa928712746c7420d8b76368467f41cb857608320c3c1cb013e061a1d0c4471cc9024615c82bb026e02441d04259857609621a6cd5d069922b633c88ac8aa302bc5b6423b8aa208ea45cc8b9153a2b0a45ccae7156e06045d348ad8cf624da0aec67d02ba2d24407488d881217fc44683f49153387458148a1874e0e94324488b95ee089451b434b8696222a44ec1d51df1214655f8b3910a22f721f0c3e1128506ee5f481bb15890bd615a82f491371c740a482f585ea04da09fc8c7106a233c20d813e91272204246891c911b17744cd488b828e032a443c3f90bcd21964a989550ab6251242aca19032520a6237866c900318ec141880108d220a2340c6810c8506ee59f81bb178502c605889a2847f023c7418551047d21460dd8bbc909f14b42fd483196821fc2417cedf184920b6416848309022212416c935091e21fa2a5ca85167608945ee4301802a0c021d0c54b074120a646b886f11aa22cc469852f1541209612b899285eb023c17a8963168d206e6068406902b38cc44f425984b2071a099c52f0265204e57b807f038120464ac853317490a06140881b162504fe46588cf118604fc45948098a12141c2828b4a9003192446c85f717ca2f9c3188ba6892f060424b47f783922022003c9d1000d1fbe05b81950ff11cc646588c91166234439888c4879302dc01d83c8870b0e14230476388763af2389c2df1151036e04280da8def2fbc70c45f58402343a2f9c6a11cf516561b283b4843b087459c455996ba15645418223148d156611382211671100635084008263155c5d58130820f041c766438b84c215da048c091071507be0f787f683c70a140f143cd89e20f321f8c1bd10490b1e25d8712851707544e741bf885a219209cc41d181d015600a8970806b015413985550dee098c62f803506360c6428883a70732))))) (q (q (q (ReplayFast.packedGroup 6 0xba407982cb00da01bc77082a105a601546e085e518e60b041fa844100822c1a150c2cb00de09746d1806d19be148c516801d01e613b401b80f705410af63da882e831318540e4815f091e0622150c2a1054e34c415e885513b50f5e4ab808c8397198c32e83d903950f0e2d5851a876b04f40e484770132047c2cf43b1873233721d7c9a706690dc660683fe8177151405d4363874a223a1b0c511073215da1a5c5111b490a8e35b82a2868309e4335835a814b01fc37386a30f1e31fc05283090ac50ce646188c711b2234c40b8be310690c0e1c4801d07850b16372870c856f034c66442b183aa01bc036892e853f326420142898b0a2d42124c32d065e13b45dd422f8a622352115c7dd04c507f6443813683c70c6409b41b1851224120d6ca57144219b40c280548353010c1eb41a5856e2e620bac4f109da145a0acc1a1117201520a9cea9065903960a981ac81b303cc019409982c2329a02ac82b01ca220400f887f00aa221433a81d1013a05640ba880b0132019443a81a510ee03646008bf506de21f46c18613089e06ac09341a5803e21fc02a88850cea078c6b5417584ba05660ba88830d12056443980e51102007c43f8055110a19d40e8886d034a202c0d48871060604ec10081b119d637c43bb86ff19363624172805910f506c600f81e310fd06a61718eec834b03944408055110a007c43f8d1910f105d602a888501ca2204297801f10fe074421782dd041a21e20acc0e51102007c43f8159049206920acc80b00ce007c43f8055110a19d4072888104ce1ddc390842d029b14c41b140e584c2202c03280e5003e21fc02a8885029a0564439414d8cea18cc0a68aaa82b305d443d815915a2220a072c01f10fe0154442867502b2220c0ba887b05960a7c43982670ef215f4130880b00ce07440724175803e0984405887f00aa221433a81d1082e13443bc857d00ca039612f80e482b30984405801f10fe01544428675085e074426887790afa019416e8d611c1504ce3bc81af198904a62d680ff025102f609d82cf05d90156099880b003e21fc43c8423013a01940ac888300aa21cc05e817510e204ec36582d10d7637e437e864f0562080412f886c82eb1a0c17188050b9502f6439880b00ca007c43f842303a2220433d8d8b06c2341c3e2833710da35c443b405582660564441880b00ca007c43f88790846074402a88810cf6362c3bb87790d7e15f469681af12d605541688c9b133e21c202ac13302b2220c4058065003e21fc43c842303a202740ba843b10f6015435f8777099611fc05e4055803e21fc43c842303a2336c165805482eb0564441801f10fe21e42118ee5193601ec579415985ba04cc4058065003e21fc33c887908461d2c577814d835e06a40d8814c8267007c43f887908460984440867b02b221cc13387770f6605d444184470a5a04cc6e8887b10e2274419b82c482eb21e40ac8873003e21fc0ed8261110219ec211862710de326c03582d715dd056600f887910fe0984440867b0846076c0ac88830c4e21bc64d82d704ba33ac385813b10f621c421d81fc82b30274099887b0d2a21dc00f887f04c2220433d842303a20d02099c01f10fe0984440867b0846074471b886f04ba2c2416f886d026621c200fc01f10f621e40ac88830d1e077c0ba880b039e174c208806505ba336c35d86c30e9a1ee46c385f9077e221443e849b09b905d60ac888310f208ac436801f10f6098444085850cee14bc16e859d081d056619c880b1c3a21cc13088810d0e007c43d809d02b208bc40286070b9621c4181817510ee3b1c29081dd1152292a117c33910163874035887282b30ce44058e1d10e601ac19c880b003e21ec43c8411045621b411782cb04c222040d382e505c6326c43881590de2286a117c2cb0672202c70e8873003e21ec43c8411045621b404e822f10ee3b1c19b86c50f9e21c219cc339059608ac43681cf003e21ec43c841100ca336c35d86fd0f9e280a19cc339087a182a19cc22b10da030c0e7801f10f621e4208813d10e6019c19c8d1d1ad10ce6343809d100a172c181c2d110e108ae115825f11020c0c441801f16f621ea181c25f11020974405806518be10f443982ef80f2092e2988a828457097440541fd85c63b5a00fc01f012e220a0d6c437068a3a142b283b8803f007c7578872817b288c43a401f86ae02f40d6880b00ce073c0ef81fd1102097c43680c301d61aac35f801f10f221c42bd886f00f20b7c16e8a6883fb202c033865708620d5c2968c110b0a160c438886d10ee036403c82dd0dc229b40ff82df113627820d6c261110216140d2c25d10d902f605e880b04c2220472e879b0d7e1b7c3d98261110219dc2968e9d10e210c403582dd1db608ac3e6815903fe06b205ec067039e02f44388c11003e2204360825f0afa03965fc886c817b1a3c0ef81cf00ce027407281ff1b821c7477385a710de0adc05e80eb0d561afc2bd887881cb019c1ab85ed01ca030c436825f1102204472e82dd0dc608a2072c1cf00ce0bbc07588810d52097c62981fc813b15fc04e887301ca220c0d2888104c216242c5880b10ee21b44158067039e306435586a90d7e1d44629801f1bea1ebc438887b03fe37041658e591dce326a0d2c1a501ca220c2bf809d10e639743cd87b30a5a19dc4158e9d10e2) (ReplayFast.packedGroup 6 0xbec10f8d5d124607c41a6840d050507c6276836d197208ac22041a5814e062c0b6c1450fe9041e2808c4d0a86191a082c451066a004400989e681070cfc20c834280b705b416282bd177a0e3401f8bdf00b62f445208edd184630841ab836509de020c57b819701f7386408381050545020e5418bb1008e00ac0f0832104422e5419586d50dca1a4c0f88b750106258c34882e901f603fc0d28b8907de09dc28e82b316bd07c619586d90f2e2e845638bc90b9a0944158405b88120b145ef82bd03e20e3467a8c2109da19bc57b803105422a0c1b6814f042e2d7c02d85591dee1c7c1548d2e85430b145ef838d057a33d4611866f15ee00c461084ed06ae1024020836717620a845e48eb107de27445d08bdf185e1b54349851d19222d7a150c50d05420caa162cbbd071e2f5a160c0ff0b5a2a9214acc7d058a0c32135c29501fe16b413542bd871a223c59c414382020a543e08ac6822b045415985b902850ac60ca88870ff90a8e3fa80b285431b643cb86db00620a5c2d58741078505b60b68abe847b13ec11e409988ee0262107c481041d0a7602983fa853707343fb427584f211720cfc1d7033d09be13c893e84b707544d44243802a161a11ec4ff079908e621b83f0846f0054379423585aa25a2115c4a514b9083e0e884231db1082e0328d610e9507de59c835d1651078e0f18549008209746a841e38a9209440f181db01f1078e12e8d6c80e700e41b58072838b0154416877f124106ee2888928811f09442758b73011e0ae40f141a581f604041e98bc8833300ac0188a36830705ac1be87e507560ccc6aa416f81e601e20b6c393177902962438054807b060c0d0805480671bdc01e829d0316064405280330ff5029601e829d014a1a3413140a5807a3a2c00a803d053a062c0c8803b014a3a3409b814702d902960448015007a06440c58e8d026e0a6c14e80a504b631042768d99184a3a2c0b6cc7308810296044803d02560a7401d8257014903de0cb8648814b2594346865f045502463a38475126901f64da823d033101be28982a303ed01b600a810d04ea05640b68d04808301041b5806d0bc201bc03e80910541027607b80f10cd502461c6831b01e6097407b80f104c22d5c66f8da3077237740488aba80fb010403e82e506d6317c2ff407d80820dac62f85e1014a01041b58c5f18f60c6c07b80f105ce3af431481590682294a037c04106d6317c2f0831b00de01f404e80a505ce3af41b58c5f00de0fd404e40a585c6270204ecc7b166901f6037804106d6317c63d82e50bfe2cd2037c04106d6317c2f080f304ba03dc078806d00de0d5c04e807d05be0b9410585ff17522ecc5b28ac502de037436a86db0d261a9428e820f07de08dc5bc407d808231ec18d80f101ee01f40ac8341013a02920acc5a7034902961b58c5f106a234c0ac8bd080fb0274020836b18be178400a80f301ee03c4036806f01ba19a45ab80a505c6274444f863b00fa2ea4562802f01461a9436d816f848a2faa052c0a500820dac31482e682b3108c46640a5813a01041b58c5f01e631ec12e80dd04f20b940ac85ff17522fa40dd8e63158a32dc049802f0dae02945bc41598a22071204ec06f00da03c407b804104ba03cc1b582bd02de090c2f0823513a20b9c0ac8665047215345f98299188a082c62f85ff013a0864558423598f6097407b80f104c208dc16f82f506822ba446b415982b201bc03680f101ee010412e836b18f60af40b782430562178400a831b13a20b9c105826f0a4e0a94280810d046a24f2158c36b18be0c9441e426f80de01b407880f7008209740b7823700a2225a11bc015046e0f5c0b687d71701090e00a831b05ca0b8c3148a9f0c0a069461b823702da0bfa0acc5e106d603c471d83b90c5205620b7c04106d6317c63d831b04ba01b40b7815905ca0b8c302820b186e0fd45ad416f80820dac62f80f318f6178400a825d00da01bc137816f05c6082c5ad416f857a17841b5801501e603dc078806d00de090c20086a1098204dc0b783d48487098407980410d3e01bc00a836b0bc2317c1378c7b04ba03dc078806d04862d6c6d182df05661e7c1588800857b010427d825d063609842f0836b002a13c44d681591c76385c62f85b106e218ec27b8cdf054331ec5ad415986d6317c07980f701e201b403782610bfe1a7c1cb815884df0fd42f985fe841f00bc6ea41518a8e0d82020c151008231ec4c54151808231cc1078eed06d617844e8815084870dac1d1863b02b3276c44b8158841f01b412e820a8313084427b8a2682a318ec5c9404185963bb416580f71912010442480411096010412e82cb01ee01b40378261063a197416c82d31066211c1368a2d062e161441c81510c2a0b1c421415184ba0b2c07b8ed706d20af2020c2dd0081050624e8d948083010416c405f88463144137404185962c2449d826100de01b407880f70596097402082431612005449b82e9061219cc169814100be2bac6bc8189123d017e12e80f311820b4c121861505d20104165806d00de017c1078915018e05444998c5f055a247c2048437125a0ed449341518ce6057c18982cb02a2099456d8c25124d090e15082d8841f1b4c1604141803a090c0a08999145a197410742c1804622ac1bf89d716cd01060208ee105430b4c13688ee8083)) (q (ReplayFast.packedGroup 6 0xd5c1b28dc513d90b6e76e888f1416267411289be85a70cf439686dd0a161caa0b9c10b072a12e425b8ead1a7e05e413c849505a632da0a9c4bb096e0d642f8875d1b89020616d8357192602041b58365134a282c4ce89ed1b8a1c6c3938153044a223c4df4153871a0e641ba89f881030b6c6498a13097212dc4d28a0101020e341cc83a3064e27e4502837507ca1ca434d876b07820bd424989fd0e7a26ba040ca011926269428882db1426054c4fc808102e60be42f88a0a85f30d5c25e84b9097612dc21987590eb61c5c3d3854106f6274c27084e90b861ad20b9c3e7165a26ba0a9ca010a220b6c50984b9097612dc2a38151037619fc00a8a0b135a17c40a9893302e60e0c1a2898e82a714440a942f5897212dc1c88ea485b70ec46498a130a2226944fc82db1b52281216dc4b9096e0e441ba87290ed63b144d783e91d490b6612289e485a71b743b740a9844a282a04ac0a914520252162c3cf07a6127405942c198f6296215ecc7b0ab10a9668a88d485470f441e742a180b62f72119ce611879056e03381cf0eee1de435f857d02b606bc1194205840a2e1a0eac1d5025a0d7c4ae81f08513015c4cb4223860a287210ec2e51dd908564c5821d042a088c5af421d843a2c1213dceb91dba01040088015008234f443080cf1b4a178401c84f11d8e38ec42e802307aa19a41cb8d631b2a10fa12cc09d137509460c5812d0322002a126c265022e07c2119c1cf19f908ae0e48dee84530474571422180f62b8a10cc6c3140d080e46688d3090611ac02a89f311a1000e175827b0a1a18d429f830f0e1a1c3c37286d90466000c0f941f198f60a920f7c39b1d6500de28a8036839b0b6c4b341b183620152082c3970209070607f8124835b013c68880411939069e18c879281f3070c07c4199882a21a2014c3e7029e00a4160419394e22a3c3188a8c80e30104038418d874e0e8c0d08a2500a903e642f87f50fdd03c618c8c5d00a1032618c8c5d0021031e318850b0a7e158c3c680938dca1bd42d68802803f0e5c194401198f6007c028825d04c20374008827905ca0b7c408818d17422ce45ee806b0a1a2a0c0798da310a22afc0498b7500fe080c0e08b8905322b52008c25d0192007c0288015063609740ed826110220b9c5d08b3917ba14340088b75018e34e454182b300d62e2413d8834818f2e8406e80f101e60be44098abe802300445a7823b018e071c2f4840d08862d6a063c26100222dcc11d8258803f03e4165825d04c220ec47e88f3116e031c00f88fb03de0b9417188c711b6286c09d86ef0d7e0bb447a401f84ba22dc18b826111fa20ec1658c5f1b2a33cc15684a7003e102448088f511f2072433981610c26135c31c813b1c1103e663d826100a2097407c8b3b17ba0864408822516c20b8c6d18a8481f3098447e88f104ba03e440881f081f3097417280c981f20324481416785722682008c011003a34f404487e2827f06645658029148d03e6172813e80a303e40288ad681f3064c0ed826101f2059c61a829d13dd059e0d38cf303b6064c514816700a2097463d81ad1a722684159835b1205069e63d82611bba064c0ed81cd00a2271a0b3c051032600540ed8bff0086059c11080f110c234f425f807705f206f423981a6844309846ee81db039b03e414e8d3882cf2ffc0c9816680a3064c0288bff039a059e0d68b3102cd07360288bff03b6064c0208a2904ba09846ee89231a7101460ed8193008228a412e826100a2377449189ee80a317ac63d8041032622742aa826100a2015424383a3111a15e20d6c3a3034f0b7c1728193063609740ed8cbf034e155442b8050834f01044ea8a29134206b20c9ccb501e634e418d825d0396150c1d38511071505a60358228828b3a8449c4051859609741308051028a0b9416f818d032605a445e8911084e24cc06383ec82d3098412e82cb05ca0b7c0c6819302d236520c9c913117e24dc472813b0baa1c020b4c169031b08844244169859605a448a88c10512239a0b4c2cb0cee3014297879b0f66319c3e685fd116a23742e780c7049a39b42dd8bdd158223a20a2c14504c2032446a414580a20514165825d02d2032446b88b3119614bc2c285970b060b9c12e864f0b9e166c3d087990e6e314c06488d70ba622cc46780c7049a33a455181ff066e08b438e8149164e101a0b4c2cb04ba0b8c09f88bd1222109c47180c70f46093409d8250827f0b8c12e8eef0f1204fc064c0c914cd0516165825d04c221144238835028a212477782e30f12118a0a2cc050a5e1e6c3d9818c80a30b2c12e81450cf605a40d381d1039a20fc41980550b0634a441b82df05c620d44248a430ba6210c02887d0828b131c12e8261108e051417282df045624da0a2c261108e23540a280c98fa20054084804301920be20a2c35b028a03bc17c4145822e0b2c0b382f908d203c403d8a91028a064c62488e0843734943bb87b3085e19e468785d5043625b2144c13b0402031c3d18d2904a31bbc3278dec845722fc49885f511c908861308847107e20cc41b8a350f32314c37e87c683e3016c1b788ff11e622dc4a98a3483df215c13088fb107623f445b881103a20a220c6c5fb0b7e21020a2c27905ce005412e81db008601440d28167031a1c540a285b303de063400a827905ce2ffc0a28b81098a) (q (ReplayFast.packedGroup 6 0x168c2b4836518be0d9c5ff8511002a2d8c4d6863b1cc903ce05c83650a2206ec6698a7d186a15d464585350b1e098a065c2e50e2502e613085790aa203c204fc09f00a902062b88b09017202044a840b98ae215cc2b58b09002a18fc058c9190069004e35b872303e2004c2c840af849e1fc2053cd9f00f62b82042cef50af101b6451822080bb2bf45e8403f82120a646b7401d80ba223c036801d1d72009401f8b19197213b40424097950e2cf41128bde807f00fc00e805d03ae1fe200ec0f3004a01b401f805d014e03d40778015111e003c6da801d02ca008c04b87f50196130c1838bed03e1025e6da84ed01e6223c042806d911e01b476e801c80db223c15380970ab1017644780b701e601740128d9480bb009403680b0803b0094036803f001e36d42778c4300ba007405780b394ce1ae414340af8322268c3768dd707661c5435880ef0f61007602e806d1b6a13c4012803f015e0f5400e8019051602d2057c06d1b6a13bc6218cf5004a017440685950fa20f844a2894f129636444a789450dda11e4254895480bb01ec0128c9300da01743e883e108f6009c5ec405d9b6a13c415183d507f202cc08987f4804b01b401f800f111e30846a78c23004a12bc07d84b309aa134c05b805d1b3e0dda02ec0ef007e0ea46f58681054e07c4310810d127a2fb4330805d1029009601f80f9004902a60578764804b00fc67a806d111e353c6118c2109da13bc27980b9184e065c3e8813f031e06540bc8c430a061ff41588595025212b43168c85021a2d1c0ea80a902960092054c0a9178107560548aec82971f441f180a9176d04a661381970fa211a421b812902962e447308d730e61052e254819702960a9469b414b928a252c4328e35129d04a63fe8197054e07c415a86cd051d02e60cb87d1031e065413080ef014e1fd42a58147017212a415281d500ae34e205cc4ad088237ac77980859a3634e2036c00f010a223c6108d4f184613bc279806d032e06540c784a30172098407780ad0fea0ac40948ce7021a09bc152854a8253029c1308195032e0f1455a83871ae60ee46b88a27021a084c1ad82a5149d02e6042803f01f202e2086c2a703e2043415a8276817307bc0428c2300da0ac401f8c271466128c0ca81971a9e223c04d865b0cca398413780b903e21b2451340b9863a309c0ac82a5010f2e8c5c58b7715f22f841358bbe80db02dc01f808510be021401f8c2114ea03d407784f3184633d43fa81fd00da015c011808b08ce08e40a582b918e501b604280f5184603bc0fe87f5007e17344478cf5198602e4720846719ce08e44ab84d30ca231cc768806d041a291452b4085810e05ac01f800f1b6a13c4279812903de02d436689d9010a075c0fe412982d603bc07a80a703fa272c5358384810f00fc72f80b7017239044f880ef01ea021c23289d90b6a07f2013cb9f178e2cdc5ed85ab0525009659081291705003e1b28cdd004e003c5e583650049009e1b283f70491003e1b28d4306ca0cb4276832f001e0d4c1fb8025179a0d94012832d09da0cbc007835307ee2e6c1b280251cea0cb4276832f001e0d4c1fb8af106ca0cc467a80251cea0cb4276832f001e0d4c1fb8b33004e30bc36c870f0c62094c55c817f06210a4e3dd87ad0dba31b41958a3884a70a5c1498ae4812302443b3891a81e3010407841ef807e07ba113c65b1395084603d8afa841b09e403d835a8407108410641fb89ba10fa0b6c13d0ead02b60c780ad014e05b20f4c2cb1c0104e609e81cf00ce04e20eec459060506162ec8780810331cc04086891305060e06b845508ae2e7206dc2030bed014e02980da82e7188417e8253038d054e2048c08821f0afc291821100321642004c0090e7d0396004869c815f002436740a99bb2232204bc36b1ce9020601a844680e703bc0194009942600244d2807301020e941b189bf141602a404b89ae81530f9c0a940978012269404080731426025c6f289fc812f0f8c33789ae810301cc00489a50102283c509809713fa0f0439c87a50b560e9444789bf0f76279204bc073001226941d2803f097a12e425d84b7020a0cd419784f3012e25e44c2898107960ada04bc073001226941d2803f14160cbc50984bd097602a44bb8437012e25ec50040a998460e9401f832f01ca0a8c1e982c508a6043c0ee84c480e728140398081141e284c00489a5007e02a4447832f137e282c057815394023b7417a40af82a608944f68367133902a61c6839b06e627e2039ca13001226941ef83e507d227f450089af02e626fc054899d1d5a3b74057818b032211f40394173807e00cc684888f01de01044ff8de2801302045098a0f05b6281400489bf0a2a05cc4d7818307ca28046d28a0b133a089c63089e28307284c0408a0f05b628143178173135e00244df8515197207a425e84b913ca19240c2897d1312060c4524173801226fc0fd83e90c5e0e5425b84970ed61e443b687ab0f7a13a416c4009872a05cc4d783e903020cac14b800882e70b4c4fe862f02e6282c17ac22513390b6e5098081141e0b4c4fe84bd020a27e429e8393067a1c5c3c682d998d62792169c2d313f20bd450282db14020f6c1e087430dba0e5c44782d9137d0bd61ca849085b70e5c16d42d3897a0cf439487250d361c641e083db05a628044df8d091416) (ReplayFast.packedGroup 6 0x3dc5fb81388007064401d86b100a603bc00584d905ce054c0c8803b0d6201cc38a80030d7200540cb8033109a03cc16440538016136417381530322062c06c803b0d6201cc38a80030d7200540cb8d6505920a0c12a8d5d06da0172019c28308de2f3a001c00b0076014c4868c9301ee014c130803300761ae400584d9002a065c0c5819102f2097c74582df0d4e2684258800306da0944045866107fa2e3409c400390ae1cec5468a4915122994530800314e1014e0c8803b00a61ac46498135011a1692029c26103160644258803b0d72002c64984d900a61df431d405381ee09e400a819700a60944045808905ee1fb2029c26110b20db4480873b0325002e029800b032e1e2a029c053032e062c6cd801c80a7005405a800b032e07bc029811306d613e4649803301ee065c01d80b31d1611bc4d140b58016180c0cb819103f5014e01d8625016a0f241708956801700ec0058015028e02ac00e400b826200ec0058da700a63a2c223405383161fd41e4803b0016064409b810b01a2324c07b801501a6014c33084bf02622ffc0cb814b03de13dc29380dd1931052e00a8325070204e6048866c8017062c3fa8191026e00540058407192604e474686d104c504e60058c37080d002e0c587f50322002c64e813717fe34e412a8d5c8263065c6ca4129882a3604650819882270bdc5c64111843e20a2087c31f0a0e183a063c27f018d03c60788010804b0e94012410d8d0605ca084c41102d9040e20d813881f719dc45340f9837a059a047c549011d0236130808c807b11a401e40f588220ed2079c25504c503b6008807881bb199466b40db9d2a3a5a06ac35701ba019c03c8a94819f336432440bb8a4a35745fb80bb1049032e0d080a4819309cc66e40b98a1e14345f040ad966202e2016c9cb16e200b2046c58b0b12381200dc67505ae10b407180550036023404e81d1015a0b8c410853304062072056c3570e7619d404e842d172602b46e081ff0d1a207c13385311aa61dda056c35713f502361ab80111c0e099c3bb86df085a0d5c0088b9304c2131c2228dc103fe20440b4401b885a0b5c33a84c704f202b413082670eee1afc3d980c90036023436588e681930d5c058c0111dd902b616b8675013a206409d8bad10390276216815b1b6502566cf8210803724c449b801b11a9004663d8010811b16f4427401183b60c6c12e8011013a02346ca80ed019619bc13080b1102205bc00a809505ce02b406440cb8396035c0c1839f071103266cf8a3b159e085c56c409580220274067816f04ba0b7c04a8d38811b02c404e816f0022033c12e88570192023406540c98162215c04e816f0022033c12e80c905be032e04a83a081930984408816f05ce240c14082b31a7102c600880cf04ba0b8c04a809d02de34e204ec0c90162032406582e510c2097418d8903013a09ec064409d85ca0b8c04e827481970324058885704c2204413d8bd0816309ec62f40959aba2acc1dc408d85be00540ed8043034a06a2042c08d047e2e02040c041002101de6318cc10c7501d654f880e80e331ec037804f16d101be01c803480a3013c01ac07100ed006601a826300321a0c02885490a8e177c32540518032098c341801512321f3c3058513015e098c6b8836914b1006600980190a26085200cc0190026322402881b904c62e142b58683002a02c200cc01300a201e4160401380a207ac341826304ae0064027806f0ad615cc2f18013189901be00c8ddd192201bc042827300f101be171809480331a0c03a801909de15ac2a1806f1b9e2252037c26300ea0064341854304ae13bc1278c89036a0c04087806f0ab101d6009826280330a341318257049e07ac34185730a0231342d385e3002e006403a83190c8a2d54065805680eb1a0c040864480a3014458440138a4609740098075006a3ae44cd4095806a01e2009c6830a3e148c1ec8621040e004c12e84f7012a37f45e280350632035204ac207049e13dc29184f50222147c34183d90c42004c1378ddd04ba082412a87811b2a156469d831901aa025401a843b064e22841cc85e7046e036c08140138026336206acddd0412095412782070a461a0c1ec8621031231ec69d8a670c5a0e6406a88111bfa08bc46340d596ea2ef45c482eb0529032e24f84ab02ed02565b5829d002a144462685010aee0254131825707461a0c42681c6812b078c19383a307320db404a884d047a035205cc0f301722cb407a80cb0b4204241b680fb1a02043433180f8821302e459680f301ea032c2d185691926144400a834b18be26b464b81d90211032e2888a7d186a38942ba8e710bd604341b6831b019626ea086c601088103e605c80f30a2203e407d89ab0d1200d207dc04303762b7c5b8825f063204c207cc0f501722cb45ff85110376005417b8b8d01f2317c07d8685021318ec0488bce81f70c6c4d540f98a2203e47128e710c0200d207cc36b037634045c68091134503d605c8b2d01e6324c0218511002a03d42b485a10b4603e440d8667193207646f140f9836e070c5f8889681eb010c28881bb002a334c3508b1f006903ce05c8b2d1926010c28881bb002a0d940798973069203d456885dd19a629f4350829e81eb0c6c0218511002a03d42b4803481eb15d460685010b4216c411e840317e2155a079c0f3165a)))) (q (q (ReplayFast.packedGroup 6 0x13c49880530d1e1b2447284a9127219c400d8925108e10746c087b90eaa37fc48e4053809e24c425489390ce2006c4928847083a174c46a81cd0f721d54084891c809f006c49285d3108e04f40e88679009e24e402988e50d061b2446a8e1b1239014e027893903d219e442381d10016242c00d8925027a0edc495846d12b604a4029811704ca0a140f888d4809f19e442381d10036249420e800b121604f465484850eee1ecc0e688d5009e239416a8053049a256a027c8470016242c654801b124a107433c87770f66073446a87511be60cdc3b9875f090a074409e826d0d9223b432f8313009e24ac2648d2102c6244c1b783bb01c9013e00d8925108e107433c800b121632a43bb87b3039a2354364865b05be1d446f983371b0e0ef426385ed1396026c38482dd1725002e423801b124a013c49881d1082e002c2e9867900ae24e448e820f0b76389c71b87bf0eee239446a82cb0ea209b46c3810911da0ef4495864d00aa2594250822680af247402b86831d92002c00d8925009e015c498892b0f9225d447640578036249400585d3108e013c498841703a211a424f8869123a24ac3bb87510211002e00d8925108e013c4988417027a24dc344805d00aa01b449c805711da1f54234849f123a24ac0b083f314e61ddc3b987510ebe002a02bc06d127224dc02e80550d12006c4928847009e24c420b813d02be015c039891d07e624ac24f8ec880af24dc02e8055108e013c498805711aa017c48e4057926e017402a815f062601b449c868900362494423804f1262105c0e8813d09fa189c40f81b500e613343e587770ee603143a8875f122627dc02b892a80e711a423886450c3e24aa036c93700ba015400d8925108e013c4988417071a19d451f84890ee61dd438386c70f5201b40af82230612185450b864d0366340c0978c070b5a17246f3855e80db006c4928847082e28fc3bb86bf0d1204f4476806d11aa0b941368eeb11ca207c168806510cd01b600d8925108e105c16b80e280bb3a2c46a8847009e24c4036893905ae0172036c06d1d162354344801b124a07a42558e01076e1f54171892b11da154c472406d9d162354344801b124a211c0278931082e07447038c490596239403689390956033c3ea885b11da1e0c7248ac90e06045c10c406d8596013c498805d80362494423813d175a2472027c04f11fa0174777893680bb34cc49c8847003624943478d95199611a424c891d00aa24ac08f83bf0b760faa027c40b1a6624e4027805480af002c48e404f80ae24ac027891c80af211c00d8925055a271440f81031225013e423801b124a184c03580f48037211c027881f003624dc02e893103a234943bc857d05ba082a027c01b126e017449881d100ae013c0088e011272204416e82031239013e00d805d009e239449b821b1261013e020801b126e01744988057002a0524692877318a61cbc039804f122601b445f80cd040a096a039c04104ba22fc0368ecb122501b667487a315460cdc0ff822d1dce296a027c041130e3b4c1a2858d0ea5006e02b805d00da24c402788fd1d16004446a8e01003624e2027c05d126201b447e842d03a2015c40f8e8b11aa006c027893902b60edc265892b08d62472036c6890ec5017675780570d1e12a462f843900ba207c008896480bb247449c89370b7623f440880d480af015402b893900ba2354185806c80bb017463980571272015416f82e511ca24dc6e5891c80bb24c448e805500ae24e424481c9041e108c08f87770eea1afc3a486c70c6e23b402e88d50f86006c05e89c9126e23f447283bd0876306a02ec055023e09b447282d10455015e02a81c900ae235402e80730cfa0b946e184fd0c1224c440f84090876247439d848302fa04cc2654073923a022c498893700ba01540e4811f08520254472823500e61aec35e86fd0d8e27341328d331216224c10088bf04ba043440f808d11d90256045893100ae3b4446a408d80aa057c4318d330075022e49b805711aa0154217891d023e1abc3bb86bf00e6239416f8b090586207a039c2d5045501762f488e50bba24dc16a813b00aa072402e89311a66242c48e8893023e10a43e982350d7a1b0410086c70afa22fc12e881f00ca00ec670818680bb24dc16a813b115a32c448e405785ae015402e8931123a108c13c807b023a029c02b82e311ca04ec1158cb10d7601b432786fd04fa0aba02bc27900ae247202ec27900ba239416780a700f6015408e8d331d5e004447e881f016e01e4033803b143d017613c891d18e60b8c02bc9370b7e0252029cd5f0e0a0662027c2d7108d00ee04f890a8067005434186490c8a186c4268511020d00b6490855b1209000e0eb816b03b2000c0ce402394aa318c01c804f0045002e04c86530211000e0c8803b00063a2c35886890016369c039818b01b21ae430c84d9032e324c07b8a9f0512272c08840038076002c00a819703160644001802d0156022c33082f707fa03641b6832e805b00ec0018da718f6042c00584d9002a062c0c8812d04a212fc02b836d10ae3992001c03b002a065c0c58003025600cc230802d0116153c33282511162270a019c0030322062c06c8c7b0016136400a803b0066215c029812d00ae3992029c0ab065d00ce00181910316036416f8c7b001613640cb8c9306da) (ReplayFast.packedGroup 6 0xc6c1a782df1516231452f82eb14c5004663d8d391aba004c04a836d0022398418d8c5f11ee0d3a008cc7b1a7202541ad8d5d06da072c008831918be03e4202842b05ca0b8c42980db0496208a01bc0370bc200e402a801304f600f45ad806f009a03b4020826318be1b4420283f480ab014410a4053967a1f446d5404f91ae17c459e403d80720142002c5ad000a024c68540219276212c01088e8805b1434356401980b60064172804f00161a24420802d00ae207402988bb0cf600f402a8d8b1ad61ddc48787211d02053447a40558bba0152029c5dd00be014c02ac4090c19014e0618d8b0ef215f402c8052809f2074016884100ae017c005804f117619ec68383f51b15013e40e800b0cf6006413c802d1082015c02f86890482015448b83f5007a1fac3f3813d1b162aa46b587770ee61de4168890f0d7e1c1c2be88df0b26055407580e704da172c08d8119035602fc060817f11d6184434c869705e20bcc37c86e704d213a41184019805a015c420805f103a006448d807b1b3e002c33d8841009e0b2c3858916809f2104570804f082e2b4c4a6404f9082362c3bb87790d7e15f469681af00ca055200cc02d1236177440e884100ae1a24005867b00322224569809d112210ec302401980ce2074005867b00ae00b4420806500320b2c64d888d15dd0066420881d00ae01ec0338c9b10820194005867b15c2013c56980191281019e02b807b10822334035892080af2074420800b00b6381c165801300ae019c23486491241019e032867b024e06bc4b5840900ea248202bc00b1082015c02d802d1d16019c3168e0708d2000c048406780ca19ec0e78c6f024e1ddc68381af018a1afc45d88cd121e25642c9824680b700b448d4057801600b447a884100b62634344891b00ae0272016c06d0d12332c016405380a603aa016c81d001601a42bc802d1dde210447a806711ea01e42988a9280db370c039806d1dde2242036c84100da048c033835705de002a039c84100da0474466406d80f601a44208ae300da22941ce895480db2334035805480d3077c42084a90c4e34cc63982cb05c606c440e803d1936237c073813b0ef5013e0e98267026606fa01ec97f1081006e0f081e71629004e00d80131b52365200dc0130bd6004c00d868b18be0d2c2888c7b1b2a097c2d08907039634e200dc01b0026317c21e8d9507460322009c03d009e01a40a880d7002601b42bc4069803601e4027803d0036098c12b825506320c6c0478c7b05961cec541881105ca0b8c0ac87f114ce004c19c404f807a006c4f7834b04c601a40278355145e00e452a87dc809f0c9c63d83a3074e013c2f08d38809f006c01e851106da098c52a86590fba067c64b80a4807b006c63d8087007a34e41a5807906ce318c01c8b5b04860fd201ec03d010e15bc2b8807d00e631ec00d8015013206ec01181c501220db40278cd6813301e420f8094807b021c2b7801b04f600f439d8ec5031900f613d80870ae201f463d80ad074e00f2046cb2f044a2ef201ec03d1a75021e0398087003a2cb4065408b86320b8c22d40878b4631ec0438d390116023404a825f03960c6407c84050825025653f8bd0811b168c0438c7b1a72022c2d08d5d14622fdc1a88c1b05760774412408b802a144405d836c810f00e46e4407d80e631ec00d8015166e2f5c3db822500462a02039c5a100e6168c03e81bb0a220e8c04389070a8a17a41d7833a80fb01cc03e8545010f1444659407d990e168c63d825f069e34e2039cc7b0c7a175c12f81cb190e34e2036c0ad07460e9c06540199dda0064457406b861608a202fc29b04e226da02dce0100be016c13182e300d202bc009406981da27ba02dc05b1dd20cc202dc05b1dd239d202dc80f0c3a38041718e8b02ba017c32487d1063212ac33e86fb04c620c403e8315010e002c46488c70a62016a02fc01500d22c2c02f4069846634d46498e750341017e73e856d0ace061202ec01d06d9014e413806b00d2201a027c5250c4500ee0d682148037324c078400b8036014c6e1804f108e247408f8179001601ec02e881f016e00ec54d405d91aa006c029804f02f2211c70e801105ae029a00dc053009e24740bc801b124a211c09e893100ba017c46a82d705da029c35d82e30dfa097447282cd117d017e02e821d00a50176498800b1216013c48e848d108e047c00d8925082207240bc881f0076132c3ba87790d8e15f4074818680a7002c485804f123a1234423811f0392006c492813d126e014c49888ad033232c471b877505960b5446a86c711ca09b4476815f0c6e061c49c8b09103d014e49b8847123a006c49285d3009e047c20881c9027a014c2ed8157077e1b0c49587b90bf20512029c2dd108d013e423801b124a015402789371d1623540298939095207a41db8e01126224ac17188e5123a105c09e82ed187237fa029c055009e24dc74588d5108e0b5c4238055009e24dc74588d5123a002c485801b124a04f402988fd03da073c058881e80a7014c4238055009e24dc74588d5123a048400d8925176a24c42e08aad0d1210f470e8943103e24ac0e78613077e01943a2405380160174485404f80aa013c029405d89162472027c04f12621a3c02bc2cb12c9014e02a804f1262050402a804f126212a449c892b00a616ec48e405380aa)) (q (ReplayFast.packedGroup 5 0x2cd40098b3b0bc235c40408b390072003c16f82e5167a0c6c0d385f10c6216dc321886a801f2ce42f08b2904f62cd41ac8acb001a17b417181a3166612d41ee8434801b014c59c40098bc235c412087db001a02040048023001e2b52004c00d0026002400e82ab0a1a2b5401887b70bc235c4040803903e61b6438781a700e227ac557817f062218c458d401d8bc235c404082410fb6008a004c5e11ae2003404082410fb600240118ad4801317846b8800d010209043ed8009052e008c58d4009801a17846b8808104821f6c011800d002602e42f0827b05562c6c5ad83e90c5e00c40f986d50db21a4c3cb87bd09c613a427385d10b5217c42f7802d14122ec45af80090092160c041400f852201c2006c03900a900062ac800b00ae291c09f82411a72093c5888001001a003c599827906b631640ba8033071a0e941cd8b3708962cba006cb1103ca004c59d8acb154e27a403f86e90d4a003c59983230202003403087ff0141003e13c83c706b5000669c824f1622079459c8a4700262cec565813f0482007455389e900fe1ba40fa802500022ccc014800f01fe045458a400f8d4a07d4007800c805334e4523831f06422ca459787df18b2041404a8b1502e2053c0e0400f954e018c0308125089205c40828b2e800307d4523832302020034031804700022ca41ee800f0129009655389e90dca1e3437486a500fe079428289bd071a157c0518db10a52038403080df02f606040b88397165e0c841bc86eb001a185c07e81010152113200ecb1100262cec59c8505003a0e941cd8b37165e1dc4372878d0fd2302a00ecb391a72007404a8b23148e2b2c0a780131676141409f8b3d004a00dc31887e10051015e005825d027e222c69c824f0022004c02b850d0482016c02c81f30ed21b540f786e50ee229ea02dc13f1116004c02b8d39049e0044120822500b60a445d0405b8a1a07cc63486d513ba1b940f78771011901661488a6e80af33445ee403785520acc3598b1480232dd41128a5e801700dc0058c7b002234e201eca83150a291c53d852b12bd004615e81cb06320c6c00880f90109009e5a9823b0636071a005c03700160af2012cacb0a1604fc5998947028607e453b8027166a0094553400b806e002a002c53f000900a656580291629002e63d8d390022002a019c05d18290046159831906362c32005c011007a31ec1ad8d391aba098c00580330cca3b1c0f8831b03fe0b2c45988cb0f461bbc62986ff0f3203ec46b82e30116230c6c488ce80670c6c0ed8c7b173a0f641a78a2905be009400e8cbf033600cc2fb89a2807b31ec1ad8d3b1a72004c1308e6105fa) (q (ReplayFast.packedGroup 4 0x178413d8b5b06320c6c62f800705ca00d4026804b002e03b40208c9708e601dc31d80030cd228543f9400784b2001663d8d3b001200fc0048c7b012e299c009800b148e2a0c5428a630a12001c0028a5e800f025c53185ad0026001c5428a83148e299c69c824f039600345158245005e1b5c4a4878f007a14bc194838d0ac1002e63d809714ce34e4009800b167228245ee8b89005631b431885ad0daa1b5c4a486930f1e003c008824f1d82072c5d8800d008e277400c8ccd185a139429c853b0a7a0b1c5de8343075a0d1a00cc38d06520a82007c53f0125002e63d809714ce34e4009822510122cec58a89b90c62002c0078b110a7e024c3c687a50aba14bc2e2400f871a004c59d824f0652072c0468393154e003604480268017004c59d8631162a006c0638b11049e3b040fb8b29008e146408785370a7a133c5978dd3003e0d1c1748b37075a2264388833e801331ec01d8558800f2a143158a6e800331ec000803900a2002c00087d100120854582827b000e00340f88834801b17846b88081007200d412f804d03e2317c59a8b39009e39ec00c4007801209ec59a85e11ae202043e88b390072003c18d81a704be317c00e8007001a00660228018803b2c8c0098b3b05be0b942db8b3d0c8617c431880211329003e0048b2304f6) (ReplayFast.packedGroup 0 0x800918f6010c00a8005035a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19855 : (runProg 6 (evenMask 217) (s19855,get4 s19855 0) p19855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h40 h76 h84 h86 h88 h94 h96 h98 h104 h106 h116 h122
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s19855 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4733 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z922 20),(R (R Z6635 u40 40) u104 104),(R u20 Z922 20),(R u20 Z922 20)⟩,Z2237,Z3107⟩,⟨⟨(R u1 Z201 1),(R (R Z5085 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1296,(R (R Z6865 u40 40) u104 104),Z1296,Z1296⟩,Z2360,(R u127 Z3293 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5381 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1497 u94 94) u95 95),Z7175,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,(R u113 (R Z2540 u97 97) 113),Z3577⟩,⟨⟨Z689,(R Z5839 u106 106),Z689,Z689⟩,⟨Z1905,(R (R Z7587 u94 94) u122 122),Z1905,Z1905⟩,(R u63 Z2808 63),Z3765⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4797 u22 22) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z984 20),Z6714,(R u20 Z984 20),(R u20 Z984 20)⟩,Z2254,(R u127 Z3154 127)⟩,⟨⟨(R Z268 u22 22),(R Z5174 u106 106),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6902,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2383,Z3372⟩,⟨⟨Z475,(R (R (R Z5402 u22 22) u86 86) u106 106),Z475,Z475⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7236,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2634 113),Z3654⟩,⟨⟨(R Z722 u94 94),Z6036,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1960,(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),Z1960,Z1960⟩,(R u88 Z2889 88),Z3831⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,Z6748,Z1129,Z1129⟩,(R (R Z2291 u76 76) u106 106),(R Z3224 u122 122)⟩,⟨⟨(R u15 Z305 15),(R (R Z5325 u22 22) u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1388 u95 95),(R (R (R Z7021 u40 40) u104 104) u122 122),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u127 (R u79 Z2443 79) 127),Z3436⟩,⟨⟨(R u79 Z550 79),(R Z5544 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1789,Z7285,Z1789,Z1789⟩,(R u49 Z2719 49),Z3704⟩,⟨⟨(R u79 Z750 79),(R (R Z6208 u40 40) u104 104),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2104,(R (R (R Z7802 u40 40) u104 104) u122 122),Z2104,Z2104⟩,Z2984,Z3875⟩⟩,⟨⟨⟨(R u20 Z147 20),(R (R Z5038 u76 76) u106 106),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z6788,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,Z2343,(R u127 Z3251 127)⟩,⟨⟨Z364,(R (R Z5346 u22 22) u86 86),Z364,Z364⟩,⟨Z1424,(R (R Z7111 u40 40) u104 104),Z1424,Z1424⟩,(R u49 Z2510 49),Z3512⟩,⟨⟨(R u15 Z622 15),Z5704,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1843 u40 40),(R (R Z7381 u40 40) u104 104),(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R Z2777 u22 22),Z3735⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6448 u122 122),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2143,(R (R (R Z7832 u40 40) u104 104) u122 122),Z2143,Z2143⟩,(R u127 Z3056 127),(R (R Z4266 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4747 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z962,(R (R (R Z6641 u40 40) u104 104) u116 116),Z962,Z962⟩,Z2242,(R Z3120 u122 122)⟩,⟨⟨(R u65 Z226 65),(R Z5108 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1301,Z6874,Z1301,Z1301⟩,Z2364,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z5386 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1510,Z7184,Z1510,Z1510⟩,(R u49 Z2545 49),Z3593⟩,⟨⟨Z694,(R Z5846 u106 106),Z694,Z694⟩,⟨(R Z1922 u97 97),(R (R (R Z7615 u40 40) u104 104) u116 116),(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R u127 Z2840 127),Z3793⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4884 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u20 Z995 20) u24 24),Z6723,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,Z2258,(R u127 Z3166 127)⟩,⟨⟨Z277,Z5186,Z277,Z277⟩,⟨Z1341,(R Z6914 u116 116),Z1341,Z1341⟩,Z2390,Z3392⟩,⟨⟨Z484,(R (R Z5408 u22 22) u86 86),Z484,Z484⟩,⟨(R u98 Z1754 98),(R (R Z7258 u40 40) u104 104),(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R u20 Z2654 20),Z3666⟩,⟨⟨(R u15 Z731 15),(R Z6100 u122 122),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1970,(R (R Z7724 u94 94) u116 116),Z1970,Z1970⟩,(R u49 Z2917 49),Z3847⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1151 u24 24),Z6759,(R Z1151 u24 24),(R Z1151 u24 24)⟩,Z2295,(R (R Z3228 u94 94) u122 122)⟩,⟨⟨(R u79 Z328 79),(R (R Z5331 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1393 u95 95),Z7040,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R Z2475 u40 40),Z3456⟩,⟨⟨(R u79 Z557 79),Z5555,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1799,(R (R Z7291 u116 116) u122 122),Z1799,Z1799⟩,(R u113 Z2733 113),Z3710⟩,⟨⟨(R u15 Z759 15),Z6272,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2121,(R (R (R Z7820 u40 40) u104 104) u116 116),Z2121,Z2121⟩,Z2989,Z3883⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5052 u76 76),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1259,(R (R Z6822 u40 40) u104 104),Z1259,Z1259⟩,Z2348,(R u127 Z3257 127)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5351 u22 22) u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1447,(R (R Z7125 u94 94) u116 116),Z1447,Z1447⟩,(R u49 Z2518 49),Z3524⟩,⟨⟨(R u79 Z647 79),Z5775,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1853,(R Z7395 u116 116),Z1853,Z1853⟩,Z2782,Z3745⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6512 u94 94),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2155,(R Z7846 u116 116),Z2155,Z2155⟩,(R u127 Z3063 127),(R (R (R Z4286 u22 22) u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4764,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R (R Z6648 u40 40) u104 104),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2246,Z3124⟩,⟨⟨(R u65 Z238 65),(R Z5150 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1305,(R Z6878 u116 116),Z1305,Z1305⟩,Z2369,Z3317⟩,⟨⟨(R u65 Z449 65),(R (R Z5393 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1526 u22 22) u32 32),(R (R Z7195 u40 40) u104 104),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,(R u113 (R u98 Z2573 98) 113),Z3603⟩,⟨⟨Z708,Z5858,Z708,Z708⟩,⟨Z1933,(R (R (R Z7636 u40 40) u94 94) u104 104),Z1933,Z1933⟩,(R u127 Z2849 127),Z3814⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4918 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1046 u22 22),Z6729,(R Z1046 u22 22),(R Z1046 u22 22)⟩,Z2262,Z3195⟩,⟨⟨(R Z294 u86 86),Z5190,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1366,Z6927,Z1366,Z1366⟩,(R Z2397 u106 106),Z3399⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5412 u22 22) u86 86),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z7267,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R u20 Z2666 20),Z3682⟩,⟨⟨(R u15 Z736 15),(R (R Z6144 u40 40) u104 104),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z2002 u40 40),(R (R (R Z7779 u40 40) u104 104) u116 116),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u113 Z2952 113),Z3858⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4975 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1158 88),(R Z6763 u122 122),(R u88 Z1158 88),(R u88 Z1158 88)⟩,Z2326,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z340 79),(R (R Z5335 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u20 Z1402 20),(R Z7052 u122 122),(R u20 Z1402 20),(R u20 Z1402 20)⟩,(R Z2479 u40 40),Z3465⟩,⟨⟨Z581,(R Z5568 u106 106),Z581,Z581⟩,⟨(R Z1814 u97 97),(R (R Z7336 u40 40) u104 104),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u113 Z2744 113),Z3719⟩,⟨⟨(R u15 Z765 15),(R Z6292 u122 122),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z2131 u97 97) u106 106),(R (R (R Z7824 u40 40) u104 104) u116 116),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R u63 Z3019 63),(R (R (R Z4058 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5075 u22 22) u86 86),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1283,(R Z6834 u94 94),Z1283,Z1283⟩,Z2352,(R u63 Z3265 63)⟩,⟨⟨(R u88 Z385 88),(R (R Z5373 u22 22) u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1470,(R (R Z7152 u40 40) u104 104),Z1470,Z1470⟩,(R u113 Z2527 113),Z3540⟩,⟨⟨(R u79 Z658 79),(R Z5798 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1873,(R (R Z7469 u40 40) u104 104),Z1873,Z1873⟩,Z2793,Z3756⟩,⟨⟨Z864,Z6580,Z864,Z864⟩,Z2191,Z3085,(R (R Z4298 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4786 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z974 20),Z6660,(R u20 Z974 20),(R u20 Z974 20)⟩,Z2250,(R u63 Z3140 63)⟩,⟨⟨Z251,Z5168,Z251,Z251⟩,⟨Z1317,Z6884,Z1317,Z1317⟩,Z2376,Z3323⟩,⟨⟨Z460,(R (R (R Z5398 u22 22) u86 86) u106 106),Z460,Z460⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z7226 u122 122),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,(R u49 Z2597 49),Z3644⟩,⟨⟨(R Z718 u94 94),Z5968,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u98 Z1956 98),(R Z7679 u116 116),(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R (R Z2882 u24 24) u40 40),Z3826⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1071 u86 86),Z6744,(R Z1071 u86 86),(R Z1071 u86 86)⟩,Z2274,Z3200⟩,⟨⟨(R Z298 u86 86),(R (R Z5319 u22 22) u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1375,(R (R Z7016 u40 40) u104 104),Z1375,Z1375⟩,(R u63 (R u15 Z2417 15) 63),Z3420⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5416 u22 22) u86 86),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1770,(R (R (R Z7275 u40 40) u104 104) u116 116),Z1770,Z1770⟩,(R u49 Z2701 49),Z3697⟩,⟨⟨(R u79 Z744 79),(R Z6192 u94 94),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2028 u104 104),(R (R Z7798 u40 40) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u113 Z2958 113),Z3863⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5017 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1168,(R (R Z6772 u40 40) u104 104),Z1168,Z1168⟩,Z2338,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z346 79),(R (R Z5339 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u20 Z1409 20),(R Z7065 u116 116),(R u20 Z1409 20),(R u20 Z1409 20)⟩,(R Z2502 u104 104),Z3493⟩,⟨⟨Z589,Z5574,Z589,Z589⟩,⟨Z1826,(R Z7351 u94 94),Z1826,Z1826⟩,Z2761,Z3725⟩,⟨⟨(R u79 Z788 79),(R Z6408 u94 94),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2137,(R (R Z7828 u40 40) u104 104),Z2137,Z2137⟩,(R u127 Z3045 127),(R (R Z4127 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z5081 u22 22) u86 86) u106 106),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1288,(R Z6853 u116 116),Z1288,Z1288⟩,Z2356,(R u63 Z3270 63)⟩,⟨⟨(R Z401 u104 104),(R (R Z5377 u22 22) u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1493,(R (R Z7156 u40 40) u104 104),Z1493,Z1493⟩,(R u113 Z2533 113),Z3559⟩,⟨⟨Z671,(R Z5819 u106 106),Z671,Z671⟩,⟨Z1896,(R Z7480 u116 116),Z1896,Z1896⟩,(R Z2803 u86 86),Z3761⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z6603 u40 40) u104 104),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,Z2219,Z3094,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z937,(R (R Z6636 u40 40) u104 104),Z937,Z937⟩,Z2238,Z3116⟩,⟨⟨(R u1 Z213 1),(R (R Z5086 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1297,(R (R (R Z6866 u40 40) u104 104) u116 116),Z1297,Z1297⟩,Z2361,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u1 Z426 1),(R (R Z5382 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1499 u95 95),(R Z7177 u94 94),(R Z1499 u95 95),(R Z1499 u95 95)⟩,Z2541,Z3578⟩,⟨⟨Z690,(R Z5841 u106 106),Z690,Z690⟩,⟨(R Z1918 u97 97),(R (R Z7612 u40 40) u104 104),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u63 Z2814 63),Z3767⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4816,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u20 Z985 20),Z6715,(R u20 Z985 20),(R u20 Z985 20)⟩,Z2255,(R u127 Z3162 127)⟩,⟨⟨(R Z270 u22 22),(R Z5175 u106 106),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1337 u94 94) u122 122),Z6904,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,Z2384,Z3375⟩,⟨⟨Z478,(R (R Z5404 u22 22) u86 86),Z478,Z478⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7241 u40 40) u94 94) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2635 113),Z3661⟩,⟨⟨(R Z723 u94 94),(R Z6060 u94 94),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u98 Z1967 98),(R (R (R Z7716 u40 40) u94 94) u104 104),(R u98 Z1967 98),(R u98 Z1967 98)⟩,(R u88 Z2900 88),Z3832⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1141,Z6751,Z1141,Z1141⟩,(R (R Z2292 u76 76) u106 106),(R (R Z3225 u94 94) u122 122)⟩,⟨⟨(R u15 Z308 15),(R (R Z5327 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1389 u95 95),Z7027,(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u127 (R u79 Z2446 79) 127),Z3437⟩,⟨⟨(R u79 Z551 79),Z5548,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1791,(R Z7286 u122 122),Z1791,Z1791⟩,(R u113 Z2727 113),Z3706⟩,⟨⟨(R u79 Z751 79),(R Z6232 u122 122),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2107,(R Z7809 u116 116),Z2107,Z2107⟩,Z2986,Z3879⟩⟩,⟨⟨⟨(R u20 Z149 20),(R (R Z5040 u76 76) u106 106),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z6811 u40 40) u104 104),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,Z2344,(R u127 Z3253 127)⟩,⟨⟨(R Z374 u24 24),(R (R Z5348 u22 22) u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u96 Z1427 96),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u49 Z2511 49),Z3515⟩,⟨⟨(R u15 Z634 15),(R Z5754 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1844 u34 34) u40 40),(R (R (R Z7382 u40 40) u104 104) u122 122),(R (R Z1844 u34 34) u40 40),(R (R Z1844 u34 34) u40 40)⟩,(R Z2778 u22 22),Z3739⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6467 u40 40) u104 104),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2146,(R Z7843 u116 116),Z2146,Z2146⟩,(R u127 Z3057 127),(R (R Z4278 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4752 u22 22) u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z964 u84 84),(R (R (R Z6643 u40 40) u104 104) u116 116),(R Z964 u84 84),(R Z964 u84 84)⟩,Z2243,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u65 Z227 65),Z5111,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1302,(R Z6875 u116 116),Z1302,Z1302⟩,Z2365,(R u127 Z3298 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z5387 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1519,Z7186,Z1519,Z1519⟩,(R u49 Z2546 49),Z3595⟩,⟨⟨Z702,(R Z5848 u106 106),Z702,Z702⟩,⟨(R Z1923 u97 97),(R (R Z7616 u40 40) u104 104),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u127 Z2841 127),Z3794⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u20 Z996 20) u24 24),(R (R Z6724 u40 40) u104 104),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,Z2259,Z3175⟩,⟨⟨Z282,Z5187,Z282,Z282⟩,⟨Z1355,Z6915,Z1355,Z1355⟩,Z2394,Z3394⟩,⟨⟨Z491,(R (R Z5409 u22 22) u86 86),Z491,Z491⟩,⟨(R u98 Z1757 98),Z7260,(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R u20 Z2656 20),Z3668⟩,⟨⟨(R u15 Z732 15),Z6104,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1974 u104 104),(R (R Z7726 u94 94) u122 122),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u49 Z2920 49),Z3848⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1153 u24 24),Z6760,(R Z1153 u24 24),(R Z1153 u24 24)⟩,Z2300,(R (R Z3229 u94 94) u122 122)⟩,⟨⟨(R u79 Z331 79),(R (R Z5332 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1394,(R (R Z7046 u40 40) u104 104),Z1394,Z1394⟩,(R Z2476 u40 40),Z3458⟩,⟨⟨(R Z562 u76 76),(R Z5559 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1800,(R Z7292 u122 122),Z1800,Z1800⟩,(R u113 Z2738 113),Z3715⟩,⟨⟨(R u15 Z760 15),Z6276,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2122,(R (R Z7821 u40 40) u104 104),Z2122,Z2122⟩,Z2990,Z3885⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5056 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1260,Z6824,Z1260,Z1260⟩,Z2349,(R u127 Z3258 127)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z5356 u22 22) u86 86) u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1452,(R (R Z7127 u94 94) u122 122),Z1452,Z1452⟩,(R u49 Z2524 49),Z3525⟩,⟨⟨(R u79 Z648 79),Z5777,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u98 Z1859 98),(R (R Z7396 u116 116) u122 122),(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z2787,Z3746⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6532 u94 94) u122 122),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2159,(R (R Z7847 u116 116) u122 122),Z2159,Z2159⟩,Z3068,(R (R (R Z4287 u22 22) u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4765,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R (R (R Z6651 u40 40) u104 104) u122 122),Z969,Z969⟩,Z2247,(R u63 Z3127 63)⟩,⟨⟨(R u65 Z239 65),(R Z5158 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1306,(R Z6881 u116 116),Z1306,Z1306⟩,Z2370,Z3318⟩,⟨⟨(R u65 Z450 65),(R (R Z5394 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7216 u94 94),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2574 113),Z3613⟩,⟨⟨Z710,Z5865,Z710,Z710⟩,⟨Z1934,(R (R Z7668 u40 40) u104 104),Z1934,Z1934⟩,(R u127 Z2852 127),Z3816⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1048 u22 22),Z6731,(R Z1048 u22 22),(R Z1048 u22 22)⟩,Z2263,Z3196⟩,⟨⟨Z295,(R (R Z5313 u22 22) u86 86),Z295,Z295⟩,⟨Z1369,(R Z6929 u116 116),Z1369,Z1369⟩,(R Z2399 u106 106),Z3412⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5413 u22 22) u86 86),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R Z7272 u40 40) u104 104),(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,(R u20 Z2667 20),Z3683⟩,⟨⟨(R u15 Z741 15),(R Z6168 u122 122),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2024 u104 104),(R Z7788 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u113 Z2953 113),Z3860⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4976 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1159 88),Z6764,(R u88 Z1159 88),(R u88 Z1159 88)⟩,Z2328,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z341 79),(R (R Z5336 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u20 Z1403 20),(R Z7057 u94 94),(R u20 Z1403 20),(R u20 Z1403 20)⟩,Z2492,Z3467⟩,⟨⟨Z586,(R Z5569 u106 106),Z586,Z586⟩,⟨(R Z1815 u97 97),(R (R (R Z7346 u40 40) u94 94) u104 104),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2745 113),Z3721⟩,⟨⟨(R u15 Z767 15),(R (R Z6323 u40 40) u104 104),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2133 u97 97) u106 106),(R (R Z7825 u40 40) u104 104),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u63 Z3024 63),(R Z4074 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5078 u22 22) u86 86),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1285,(R Z6835 u94 94),Z1285,Z1285⟩,Z2353,(R u63 Z3266 63)⟩,⟨⟨(R u88 Z391 88),(R (R Z5374 u22 22) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1471,(R (R Z7153 u40 40) u104 104),Z1471,Z1471⟩,(R u113 Z2529 113),Z3542⟩,⟨⟨(R u79 Z659 79),Z5805,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1892,(R (R Z7470 u40 40) u104 104),Z1892,Z1892⟩,Z2796,Z3758⟩,⟨⟨(R Z889 u22 22),Z6584,(R Z889 u22 22),(R Z889 u22 22)⟩,Z2212,Z3086,(R (R Z4302 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4789 u22 22) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z978 20),(R Z6672 u122 122),(R u20 Z978 20),(R u20 Z978 20)⟩,Z2251,(R u127 Z3151 127)⟩,⟨⟨Z256,Z5169,Z256,Z256⟩,⟨Z1322,(R (R Z6894 u40 40) u104 104),Z1322,Z1322⟩,Z2377,Z3324⟩,⟨⟨Z470,(R (R (R Z5399 u22 22) u86 86) u106 106),Z470,Z470⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z7227 u94 94),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,(R u49 Z2598 49),Z3645⟩,⟨⟨Z719,Z5996,Z719,Z719⟩,⟨(R u98 Z1957 98),(R (R (R Z7712 u40 40) u94 94) u104 104),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R (R Z2883 u24 24) u40 40),Z3828⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4942 u22 22) u76 76) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1072 u86 86),(R Z6745 u116 116),(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2276,Z3201⟩,⟨⟨(R Z299 u86 86),(R (R (R Z5320 u22 22) u86 86) u106 106),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1376,(R (R Z7017 u40 40) u104 104),Z1376,Z1376⟩,(R u63 (R u15 Z2420 15) 63),Z3432⟩,⟨⟨(R u15 Z518 15),(R (R Z5417 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1786,(R (R Z7276 u40 40) u104 104),Z1786,Z1786⟩,(R u49 Z2705 49),Z3699⟩,⟨⟨(R u79 Z746 79),Z6200,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2029,(R (R Z7799 u40 40) u104 104),Z2029,Z2029⟩,Z2977,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5019 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1181 u95 95),Z6775,(R Z1181 u95 95),(R Z1181 u95 95)⟩,Z2340,(R u127 Z3248 127)⟩,⟨⟨Z349,(R (R Z5342 u22 22) u86 86),Z349,Z349⟩,⟨Z1410,(R (R Z7100 u40 40) u104 104),Z1410,Z1410⟩,Z2503,Z3495⟩,⟨⟨Z590,Z5577,Z590,Z590⟩,⟨Z1827,(R (R Z7378 u40 40) u104 104),Z1827,Z1827⟩,Z2767,Z3726⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z6423 u40 40) u104 104),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2139,(R (R (R Z7829 u40 40) u104 104) u122 122),Z2139,Z2139⟩,(R u127 Z3049 127),(R (R Z4254 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5082 u22 22) u86 86),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1293,(R (R Z6856 u40 40) u104 104),Z1293,Z1293⟩,Z2357,(R u63 Z3272 63)⟩,⟨⟨Z406,(R (R Z5378 u22 22) u86 86),Z406,Z406⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R (R Z7157 u40 40) u104 104) u122 122),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,(R u113 Z2534 113),Z3561⟩,⟨⟨Z676,(R Z5821 u106 106),Z676,Z676⟩,⟨Z1897,(R (R Z7487 u116 116) u122 122),Z1897,Z1897⟩,(R Z2804 u86 86),Z3762⟩,⟨⟨(R Z914 u84 84),(R (R Z6604 u40 40) u104 104),(R Z914 u84 84),(R Z914 u84 84)⟩,Z2224,Z3095,Z4462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4737 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z960,(R (R Z6639 u40 40) u104 104),Z960,Z960⟩,Z2240,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨(R u65 Z221 65),(R (R Z5087 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1298,(R (R Z6867 u40 40) u104 104),Z1298,Z1298⟩,Z2362,(R u127 Z3295 127)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5383 u22 22) u86 86) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1506,(R (R Z7181 u40 40) u104 104),Z1506,Z1506⟩,(R u49 Z2542 49),Z3579⟩,⟨⟨Z691,(R Z5843 u106 106),Z691,Z691⟩,⟨(R Z1919 u97 97),(R (R Z7613 u40 40) u104 104),(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R u63 Z2815 63),Z3771⟩⟩,⟨⟨⟨Z35,(R Z4819 u106 106),Z35,Z35⟩,⟨(R u20 Z986 20),(R Z6720 u94 94),(R u20 Z986 20),(R u20 Z986 20)⟩,Z2256,(R u127 Z3163 127)⟩,⟨⟨(R Z272 u22 22),(R Z5177 u106 106),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6905,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2388,Z3378⟩,⟨⟨Z480,(R (R Z5405 u22 22) u86 86),Z480,Z480⟩,⟨(R u98 Z1750 98),(R Z7243 u94 94),(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u113 Z2636 113),Z3663⟩,⟨⟨(R u15 Z727 15),(R (R Z6075 u40 40) u104 104),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u98 Z1968 98),(R (R (R (R Z7717 u40 40) u94 94) u104 104) u122 122),(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R (R Z2906 u104 104) u116 116),Z3842⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1142,(R Z6753 u94 94),Z1142,Z1142⟩,(R Z2293 u76 76),(R (R Z3226 u94 94) u122 122)⟩,⟨⟨(R u15 Z309 15),(R (R Z5328 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1390 u95 95),(R Z7028 u116 116),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u127 (R u79 Z2447 79) 127),Z3439⟩,⟨⟨(R u79 Z555 79),(R Z5552 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1796,(R Z7287 u116 116),Z1796,Z1796⟩,(R u113 Z2731 113),Z3707⟩,⟨⟨(R u79 Z755 79),Z6260,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2108,(R (R Z7818 u40 40) u104 104),Z2108,Z2108⟩,Z2987,Z3880⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z5043 u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1235,Z6813,Z1235,Z1235⟩,Z2345,(R u127 Z3254 127)⟩,⟨⟨(R Z375 u40 40),(R (R Z5349 u22 22) u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u96 Z1433 96),(R Z7122 u94 94),(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u49 Z2514 49),Z3517⟩,⟨⟨(R u79 Z645 79),(R Z5768 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u98 Z1846 98),(R Z7389 u116 116),(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R Z2779 u22 22),Z3741⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z6507 u40 40) u94 94) u104 104),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2148,Z7844,Z2148,Z2148⟩,(R u127 Z3061 127),(R (R Z4282 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4754,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z965 u84 84),(R (R (R Z6644 u40 40) u104 104) u116 116),(R Z965 u84 84),(R Z965 u84 84)⟩,Z2244,(R Z3122 u116 116)⟩,⟨⟨(R u65 Z232 65),Z5112,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1303,Z6876,Z1303,Z1303⟩,Z2366,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5388 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1522 u22 22) u32 32),(R Z7187 u122 122),(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,(R u49 Z2548 49),Z3598⟩,⟨⟨Z704,(R Z5849 u106 106),Z704,Z704⟩,⟨Z1924,(R (R (R Z7617 u40 40) u104 104) u122 122),Z1924,Z1924⟩,(R u127 Z2846 127),Z3810⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4913 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z6727,Z1023,Z1023⟩,Z2260,Z3177⟩,⟨⟨Z284,Z5188,Z284,Z284⟩,⟨Z1356,(R Z6921 u94 94),Z1356,Z1356⟩,(R Z2395 u106 106),Z3395⟩,⟨⟨Z502,(R (R Z5410 u22 22) u86 86),Z502,Z502⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),(R Z7262 u116 116),(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,Z2664,Z3670⟩,⟨⟨(R u15 Z733 15),(R Z6128 u94 94),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1977,(R (R (R Z7731 u94 94) u116 116) u122 122),Z1977,Z1977⟩,(R u49 Z2921 49),Z3849⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4969 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1154 u24 24),(R Z6761 u116 116),(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z2318,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5333 u22 22) u86 86) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u20 Z1396 20),Z7048,(R u20 Z1396 20),(R u20 Z1396 20)⟩,Z2477,Z3460⟩,⟨⟨Z569,(R Z5566 u106 106),Z569,Z569⟩,⟨(R Z1812 u97 97),(R Z7296 u94 94),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u113 Z2739 113),Z3716⟩,⟨⟨(R u15 Z762 15),Z6280,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2125,(R (R (R Z7822 u40 40) u104 104) u122 122),Z2125,Z2125⟩,Z2991,Z3886⟩⟩,⟨⟨⟨Z174,(R (R Z5073 u22 22) u86 86),Z174,Z174⟩,⟨Z1262,(R Z6826 u116 116),Z1262,Z1262⟩,Z2350,(R u127 Z3260 127)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5360 u22 22) u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1456,(R (R Z7145 u40 40) u104 104),Z1456,Z1456⟩,(R u113 Z2525 113),Z3536⟩,⟨⟨(R u79 Z656 79),Z5784,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z7441 u94 94) u116 116),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,Z2790,Z3747⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6575 u40 40) u104 104),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2162 u34 34),(R (R Z7852 u116 116) u122 122),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3071,(R (R Z4290 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4766,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z972 20),(R (R (R Z6652 u40 40) u104 104) u122 122),(R u20 Z972 20),(R u20 Z972 20)⟩,Z2248,(R u63 Z3128 63)⟩,⟨⟨Z244,Z5160,Z244,Z244⟩,⟨Z1307,(R (R Z6882 u116 116) u122 122),Z1307,Z1307⟩,Z2372,Z3320⟩,⟨⟨(R u65 Z452 65),(R (R Z5395 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7220 u40 40) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 (R u98 Z2577 98) 113),Z3620⟩,⟨⟨Z712,Z5871,Z712,Z712⟩,⟨Z1944,(R (R (R Z7670 u40 40) u104 104) u116 116),Z1944,Z1944⟩,Z2855,Z3817⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4938 u22 22) u76 76) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1069,(R Z6737 u94 94),Z1069,Z1069⟩,Z2266,Z3197⟩,⟨⟨(R Z296 u86 86),(R (R Z5314 u22 22) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1370,(R (R (R Z6985 u40 40) u94 94) u104 104),Z1370,Z1370⟩,(R Z2400 u106 106),Z3417⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5414 u22 22) u86 86),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R Z7273 u40 40) u104 104),(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,Z2668,Z3684⟩,⟨⟨(R u79 Z742 79),Z6172,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2025 u104 104),(R (R Z7795 u116 116) u122 122),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u113 Z2955 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5014 u76 76) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1161 88),Z6766,(R u88 Z1161 88),(R u88 Z1161 88)⟩,Z2329,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z343 79),(R (R Z5337 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1404,(R (R Z7061 u40 40) u104 104),Z1404,Z1404⟩,Z2493,Z3488⟩,⟨⟨Z587,(R Z5571 u106 106),Z587,Z587⟩,⟨(R Z1817 u97 97),(R Z7348 u94 94),(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2753,Z3722⟩,⟨⟨(R u79 Z786 79),(R (R Z6324 u40 40) u104 104),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z2134 u97 97) u106 106),(R (R (R Z7826 u40 40) u104 104) u122 122),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,(R u63 Z3025 63),(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5079 u22 22) u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1286,(R (R Z6836 u94 94) u116 116),Z1286,Z1286⟩,Z2354,(R u63 Z3267 63)⟩,⟨⟨(R u88 Z393 88),(R (R (R Z5375 u22 22) u86 86) u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1490,(R (R Z7154 u40 40) u104 104),Z1490,Z1490⟩,(R u113 Z2530 113),Z3553⟩,⟨⟨(R u79 Z660 79),Z5807,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1893,(R (R (R Z7471 u40 40) u104 104) u116 116),Z1893,Z1893⟩,(R Z2801 u86 86),Z3759⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z6588,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,Z2214,Z3087,(R (R Z4306 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z979 20),(R Z6688 u122 122),(R u20 Z979 20),(R u20 Z979 20)⟩,Z2252,(R u127 Z3152 127)⟩,⟨⟨Z260,Z5170,Z260,Z260⟩,⟨Z1328,Z6896,Z1328,Z1328⟩,Z2378,Z3325⟩,⟨⟨Z471,(R (R (R Z5400 u22 22) u86 86) u106 106),Z471,Z471⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R (R Z7231 u40 40) u104 104),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,(R u49 Z2610 49),Z3647⟩,⟨⟨(R Z720 u94 94),(R (R Z6003 u40 40) u104 104),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1958,(R (R (R Z7713 u40 40) u94 94) u104 104),Z1958,Z1958⟩,(R (R Z2884 u24 24) u40 40),Z3829⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4943 u22 22) u76 76) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1074 u86 86),Z6746,(R Z1074 u86 86),(R Z1074 u86 86)⟩,Z2285,Z3211⟩,⟨⟨Z300,(R (R Z5323 u22 22) u86 86),Z300,Z300⟩,⟨Z1381,(R (R Z7018 u40 40) u104 104),Z1381,Z1381⟩,(R u63 (R u15 Z2421 15) 63),Z3433⟩,⟨⟨(R u15 Z519 15),Z5421,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1787,(R (R (R Z7277 u40 40) u104 104) u122 122),Z1787,Z1787⟩,(R u49 Z2706 49),Z3701⟩,⟨⟨(R u79 Z747 79),(R (R Z6205 u40 40) u104 104),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2083,(R (R (R Z7800 u40 40) u104 104) u116 116),Z2083,Z2083⟩,Z2978,Z3868⟩⟩,⟨⟨⟨Z139,(R (R Z5036 u76 76) u106 106),Z139,Z139⟩,⟨(R u96 (R u88 Z1216 88) 96),Z6777,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,Z2341,(R u127 Z3249 127)⟩,⟨⟨Z353,(R (R Z5344 u22 22) u86 86),Z353,Z353⟩,⟨(R u20 Z1414 20),(R Z7104 u116 116),(R u20 Z1414 20),(R u20 Z1414 20)⟩,(R Z2504 u104 104),Z3496⟩,⟨⟨Z591,Z5581,Z591,Z591⟩,⟨Z1828,(R (R Z7379 u40 40) u104 104),Z1828,Z1828⟩,(R Z2775 u22 22),Z3729⟩,⟨⟨(R u79 Z793 79),(R (R Z6424 u40 40) u104 104),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2140,(R (R (R Z7830 u40 40) u104 104) u116 116),Z2140,Z2140⟩,(R u127 Z3050 127),(R (R Z4258 u22 22) u86 86)⟩⟩,⟨⟨⟨Z194,(R (R Z5083 u22 22) u86 86),Z194,Z194⟩,⟨Z1294,(R Z6860 u116 116),Z1294,Z1294⟩,Z2358,(R u127 Z3291 127)⟩,⟨⟨(R u1 Z408 1),(R (R Z5379 u22 22) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1495 u94 94) u95 95),Z7163,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,(R u113 Z2536 113),Z3572⟩,⟨⟨Z679,(R Z5822 u106 106),Z679,Z679⟩,⟨Z1899,(R (R (R Z7581 u40 40) u94 94) u104 104),Z1899,Z1899⟩,(R Z2805 u86 86),Z3763⟩,⟨⟨(R Z915 u86 86),(R (R Z6631 u40 40) u104 104),(R Z915 u86 86),(R Z915 u86 86)⟩,Z2230,Z3096,Z4506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4744 u76 76) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z961,(R (R Z6640 u40 40) u104 104),Z961,Z961⟩,Z2241,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u65 Z225 65),Z5107,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1299,(R (R (R Z6868 u40 40) u104 104) u122 122),Z1299,Z1299⟩,Z2363,(R u127 Z3296 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z5385 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1507,Z7183,Z1507,Z1507⟩,(R u49 Z2543 49),Z3589⟩,⟨⟨Z693,(R Z5845 u106 106),Z693,Z693⟩,⟨(R Z1920 u97 97),(R (R Z7614 u40 40) u104 104),(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u63 Z2826 63),Z3774⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4861 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z990 20),Z6722,(R u20 Z990 20),(R u20 Z990 20)⟩,Z2257,(R u127 Z3164 127)⟩,⟨⟨Z275,Z5183,Z275,Z275⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z6910 u40 40) u104 104),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,Z2389,Z3380⟩,⟨⟨Z483,(R (R Z5406 u22 22) u86 86),Z483,Z483⟩,⟨(R u98 Z1751 98),(R (R Z7245 u94 94) u116 116),(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R Z2645 u116 116),Z3665⟩,⟨⟨(R u15 Z728 15),(R (R Z6076 u40 40) u104 104),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u98 Z1969 98),(R Z7723 u94 94),(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z2912,Z3843⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1145,(R (R Z6757 u40 40) u104 104),Z1145,Z1145⟩,(R (R Z2294 u76 76) u106 106),(R Z3227 u94 94)⟩,⟨⟨(R u15 Z320 15),(R (R Z5330 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1392 u95 95),(R (R Z7035 u116 116) u122 122),(R Z1392 u95 95),(R Z1392 u95 95)⟩,Z2454,Z3452⟩,⟨⟨(R u79 Z556 79),Z5554,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1797,(R Z7290 u116 116),Z1797,Z1797⟩,(R u113 Z2732 113),Z3708⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z6268 u40 40) u104 104),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2109,(R (R Z7819 u40 40) u104 104),Z2109,Z2109⟩,Z2988,Z3881⟩⟩,⟨⟨⟨Z159,(R Z5045 u76 76),Z159,Z159⟩,⟨Z1236,(R Z6817 u122 122),Z1236,Z1236⟩,Z2347,(R u127 Z3255 127)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5350 u22 22) u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z7123 u94 94),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,(R u49 Z2515 49),Z3521⟩,⟨⟨(R u79 Z646 79),(R Z5772 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u98 Z1848 98),(R Z7392 u116 116),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2781,Z3742⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z6508 u40 40) u94 94) u104 104),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2152,(R Z7845 u122 122),Z2152,Z2152⟩,(R u127 Z3062 127),(R (R (R Z4285 u22 22) u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4761 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R (R Z6647 u40 40) u104 104),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2245,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R u65 Z237 65),Z5137,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1304,(R Z6877 u122 122),Z1304,Z1304⟩,Z2367,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1525 u22 22),(R Z7191 u94 94),(R Z1525 u22 22),(R Z1525 u22 22)⟩,(R u49 Z2550 49),Z3602⟩,⟨⟨Z706,Z5855,Z706,Z706⟩,⟨Z1932,(R (R Z7631 u116 116) u122 122),Z1932,Z1932⟩,(R u127 Z2847 127),Z3813⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4917 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1038,(R Z6728 u116 116),Z1038,Z1038⟩,Z2261,Z3194⟩,⟨⟨Z288,Z5189,Z288,Z288⟩,⟨Z1364,(R (R Z6925 u40 40) u104 104),Z1364,Z1364⟩,(R Z2396 u106 106),Z3397⟩,⟨⟨(R Z506 u76 76),(R (R Z5411 u22 22) u86 86),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R Z7265 u40 40) u104 104),(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,(R u20 Z2665 20),Z3680⟩,⟨⟨(R u15 Z735 15),(R (R Z6143 u40 40) u104 104),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2001 u40 40),(R (R Z7777 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u49 Z2932 49),Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4972 u76 76) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1156 88),Z6762,(R u88 Z1156 88),(R u88 Z1156 88)⟩,Z2319,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z335 79),(R (R Z5334 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1397,(R Z7050 u116 116),Z1397,Z1397⟩,(R Z2478 u40 40),Z3463⟩,⟨⟨Z580,(R Z5567 u106 106),Z580,Z580⟩,⟨(R Z1813 u97 97),(R Z7321 u94 94),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u113 Z2743 113),Z3718⟩,⟨⟨(R u15 Z763 15),(R Z6283 u116 116),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2130 u97 97) u106 106),(R (R Z7823 u40 40) u104 104),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,Z3018,(R (R Z3986 u22 22) u86 86)⟩⟩,⟨⟨⟨Z180,(R (R Z5074 u22 22) u86 86),Z180,Z180⟩,⟨Z1264,(R (R (R Z6832 u40 40) u94 94) u104 104),Z1264,Z1264⟩,Z2351,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u88 Z382 88),(R (R Z5361 u22 22) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1465,(R Z7149 u116 116),Z1465,Z1465⟩,(R u113 Z2526 113),Z3539⟩,⟨⟨(R u79 Z657 79),(R Z5797 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1871,(R (R Z7461 u40 40) u104 104),Z1871,Z1871⟩,Z2791,Z3749⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z6576 u40 40) u104 104),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2189,Z3083,(R (R Z4294 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4785 u22 22) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z973 20),Z6656,(R u20 Z973 20),(R u20 Z973 20)⟩,Z2249,(R u63 Z3136 63)⟩,⟨⟨Z247,Z5161,Z247,Z247⟩,⟨Z1308,(R Z6883 u122 122),Z1308,Z1308⟩,Z2374,Z3321⟩,⟨⟨Z459,(R (R (R Z5397 u22 22) u86 86) u106 106),Z459,Z459⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7224 u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2594,Z3642⟩,⟨⟨Z715,Z5967,Z715,Z715⟩,⟨(R u98 Z1955 98),(R (R (R Z7672 u40 40) u104 104) u122 122),(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R Z2880 u40 40),Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1070 u86 86),(R (R Z6741 u40 40) u104 104),(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2273,Z3198⟩,⟨⟨(R Z297 u86 86),(R (R Z5317 u22 22) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1371,(R Z6987 u94 94),Z1371,Z1371⟩,(R u63 (R u15 Z2411 15) 63),Z3418⟩,⟨⟨(R Z510 u106 106),(R (R Z5415 u22 22) u86 86),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1765,(R (R Z7274 u40 40) u104 104),Z1765,Z1765⟩,Z2700,Z3686⟩,⟨⟨(R u79 Z743 79),Z6184,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2027 u104 104),(R (R Z7797 u40 40) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u113 Z2956 113),Z3862⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5015 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1162 88),(R Z6768 u94 94),(R u88 Z1162 88),(R u88 Z1162 88)⟩,Z2330,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z344 79),(R (R Z5338 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u20 Z1408 20),Z7063,(R u20 Z1408 20),(R u20 Z1408 20)⟩,(R Z2501 u104 104),Z3491⟩,⟨⟨Z588,Z5573,Z588,Z588⟩,⟨Z1818,(R (R Z7350 u94 94) u116 116),Z1818,Z1818⟩,Z2755,Z3724⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z6348 u122 122),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z2135 u97 97),(R (R (R Z7827 u40 40) u104 104) u116 116),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u63 Z3037 63),(R (R Z4126 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5080 u22 22) u86 86),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1287,(R (R Z6838 u94 94) u122 122),Z1287,Z1287⟩,Z2355,(R u63 Z3269 63)⟩,⟨⟨(R u88 Z396 88),(R (R Z5376 u22 22) u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1492,(R (R (R Z7155 u40 40) u104 104) u116 116),Z1492,Z1492⟩,(R u113 Z2531 113),Z3557⟩,⟨⟨Z669,(R Z5817 u106 106),Z669,Z669⟩,⟨Z1894,(R (R Z7472 u40 40) u104 104),Z1894,Z1894⟩,(R Z2802 u86 86),Z3760⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z6600 u122 122),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,Z2217,Z3091,(R (R Z4310 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4796 u22 22) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z980 20),Z6713,(R u20 Z980 20),(R u20 Z980 20)⟩,Z2253,(R u127 Z3153 127)⟩,⟨⟨Z262,(R Z5173 u106 106),Z262,Z262⟩,⟨(R Z1335 u94 94),Z6901,(R Z1335 u94 94),(R Z1335 u94 94)⟩,Z2382,Z3326⟩,⟨⟨Z472,(R (R (R Z5401 u22 22) u86 86) u106 106),Z472,Z472⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7233,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2633 113),Z3649⟩,⟨⟨(R Z721 u94 94),(R (R Z6004 u40 40) u104 104),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1959,(R (R (R Z7714 u40 40) u94 94) u104 104),Z1959,Z1959⟩,(R (R Z2885 u24 24) u40 40),Z3830⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1075,(R Z6747 u122 122),Z1075,Z1075⟩,(R (R Z2290 u76 76) u106 106),Z3217⟩,⟨⟨(R u15 Z302 15),(R (R Z5324 u22 22) u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1382,(R (R (R Z7019 u40 40) u104 104) u116 116),Z1382,Z1382⟩,(R u127 (R u79 Z2437 79) 127),Z3434⟩,⟨⟨(R u15 Z531 15),Z5511,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1788,(R Z7284 u116 116),Z1788,Z1788⟩,(R u49 Z2707 49),Z3703⟩,⟨⟨(R u79 Z748 79),(R (R Z6207 u40 40) u104 104),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2084,(R (R Z7801 u40 40) u104 104),Z2084,Z2084⟩,Z2981,Z3874⟩⟩,⟨⟨⟨Z141,(R (R Z5037 u76 76) u106 106),Z141,Z141⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z6786 u40 40) u104 104),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,Z2342,(R u127 Z3250 127)⟩,⟨⟨Z354,(R (R (R Z5345 u22 22) u86 86) u106 106),Z354,Z354⟩,⟨(R u96 Z1421 96),(R Z7106 u122 122),(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R Z2505 u104 104),Z3510⟩,⟨⟨(R u15 Z621 15),Z5701,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1840 u34 34) u40 40),(R (R (R Z7380 u40 40) u104 104) u116 116),(R (R Z1840 u34 34) u40 40),(R (R Z1840 u34 34) u40 40)⟩,(R Z2776 u22 22),Z3733⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z6428,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2142,(R (R (R (R Z7831 u40 40) u104 104) u116 116) u122 122),Z2142,Z2142⟩,(R u127 Z3051 127),(R (R Z4262 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5084 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1295,(R (R Z6864 u40 40) u104 104),Z1295,Z1295⟩,Z2359,(R u127 Z3292 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5380 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z7166 u122 122),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,(R u113 Z2538 113),Z3575⟩,⟨⟨Z688,(R Z5838 u106 106),Z688,Z688⟩,⟨Z1901,(R (R Z7585 u94 94) u116 116),Z1901,Z1901⟩,Z2806,Z3764⟩,⟨⟨Z917,(R (R Z6632 u40 40) u104 104),Z917,Z917⟩,Z2236,Z3097,(R Z4561 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19855 ok19855)
