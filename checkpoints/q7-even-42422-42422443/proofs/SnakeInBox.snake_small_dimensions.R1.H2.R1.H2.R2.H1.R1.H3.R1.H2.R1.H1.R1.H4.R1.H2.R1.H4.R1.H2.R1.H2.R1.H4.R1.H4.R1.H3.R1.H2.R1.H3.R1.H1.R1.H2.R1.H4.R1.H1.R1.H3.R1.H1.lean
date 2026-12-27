import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s32086 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 6936741474914936373286) (lf 57349)) (node (lf 10994736881380184383498) (lf 123154966347792) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1679437) (lf 123159128375374) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 127558314950736) (lf 1957999) (lf 1957999))) (node (node (lf 909820593553129611) (lf 3416479) (lf 9003056040948131495986) (lf 909820593553129611)) (node (lf 64325255864341) (lf 9150503880653881835548) (lf 64325255864341) (lf 64325255864341)) (node (lf 51132995624981) (lf 122607894986760) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 909820588183601160) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691175955) (lf 98966985670700) (lf 9003056050843736145988) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 1080981565829988392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675210) (lf 945837291984273428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058959936684220) (lf 1098959680723648524) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 778267) (lf 117661167542358) (lf 778267) (lf 778267)) (node (lf 1728707) (lf 1008906384169156660) (lf 1728707) (lf 1728707)) (node (lf 860261) (lf 891816086688284732) (lf 860261) (lf 860261)) (node (lf 3490077) (lf 1044956066809085964) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3277139) (lf 1044926379995037734) (lf 1204363)) (node (lf 11745452199) (lf 927820693713305616) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 963882476215369804) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723048) (lf 1099000919121363032) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11745239183) (lf 918841536031588368) (lf 7748524324844804292664) (lf 11745239183)) (node (lf 1098981675520925874) (lf 13422133288) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 48934106587207) (lf 122610311200776) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943288) (lf 101160438923272) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14564139157) (lf 15033983020) (lf 9003056054142271029322) (lf 14564139157)) (node (lf 35738222026797) (lf 927840484519739436) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890977949) (lf 1004411579695415334) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023647) (lf 97861903990796) (lf 2023647) (lf 2023647))) (node (node (lf 8191210140627507527822) (lf 963883583041880142) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027664488512300269574) (lf 8043708256622689763380) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577798375) (lf 1004413780731969604) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 6789203541226405904404) (lf 3162411) (lf 3162411)))) (node (node (node (lf 565253) (lf 3178845) (lf 846770193803214890) (lf 565253)) (node (lf 16107552912) (lf 1116978477548240924) (lf 16107552912) (lf 16107552912)) (node (lf 62127843434573) (lf 981902372551442516) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577896691) (lf 5368807432) (lf 16577896691) (lf 16577896691))) (node (node (lf 1812111379) (lf 810737553593761820) (lf 8560280143281303289912) (lf 1812111379)) (node (lf 135801968418983) (lf 123157382332456) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061472918) (lf 122608700391436) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956185273) (lf 1098986069003108360) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627475) (lf 981891933230809140) (lf 9003002018643323879512) (lf 12550627475)) (node (lf 106115557138589) (lf 13422460972) (lf 106115557138589) (lf 106115557138589)) (node (lf 141302345474265) (lf 1004423674591936554) (lf 141302345474265) (lf 141302345474265)) (node (lf 17248952545) (lf 945859281344233484) (lf 17248952545) (lf 17248952545))) (node (node (lf 1466531) (lf 1080981571400237142) (lf 1466531) (lf 1466531)) (node (lf 128107668906183) (lf 1008919578443104310) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789404873) (lf 108858027147334) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424567) (lf 7305757411287486660628) (lf 3424567) (lf 3424567)))) (node (node (node (lf 891803995751956615) (lf 3457393) (lf 7969840214434912895026) (lf 891803995751956615)) (node (lf 8929043885775664726162) (lf 1008908581581832220) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102158438020455122562727954) (lf 122606687084582) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724904574675183108148) (lf 972858889278226440) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1220629) (lf 10939105320) (lf 9002983988851651575868) (lf 1220629)) (node (lf 66524816023593) (lf 15034023976) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885001) (lf 134155384815628) (lf 16711885001) (lf 16711885001)) (node (lf 16846250203) (lf 134148203872264) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280084) (lf 123157785894970) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788228421268288241696) (lf 123159664312364) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876163) (lf 1099000916571226162) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 945866977925742604) (lf 3293449) (lf 3293449))) (node (node (lf 1035927981531652258) (lf 8043483056850111528976) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291179273090748661770) (lf 918839882737614912) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181262891) (lf 972888576562495562) (lf 7181262891) (lf 7181262891)) (node (lf 3506497) (lf 9002902902068126203924) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 90119) (lf 3342667) (lf 9002812839971183280166) (lf 90119)) (node (lf 1053937981793255562) (lf 1008905282241593360) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132458688581) (lf 131954818023508) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194347) (lf 1004421478253002834) (lf 16175194347) (lf 16175194347))) (node (node (lf 42334217707533) (lf 3473791) (lf 7748479288848530505784) (lf 42334217707533)) (node (lf 7852171285) (lf 981870486714220572) (lf 7852171285) (lf 7852171285)) (node (lf 51133264076869) (lf 122608700391432) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577650871) (lf 1098971775351734280) (lf 16577650871) (lf 16577650871))) (node (node (lf 1499287) (lf 13423108140) (lf 1044943972181082182) (lf 1499287)) (node (lf 103916399583387) (lf 131956428636200) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956382669815962) (lf 990873288258060308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 882796790993436684) (lf 1007711) (lf 1007711))) (node (node (lf 1319055) (lf 131954818441328) (lf 1319055) (lf 1319055)) (node (lf 11953940561512599404548) (lf 900825490670485556) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1908965) (lf 103360469008444) (lf 1908965) (lf 1908965)) (node (lf 3473695) (lf 6936723450620822208532) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597587) (lf 3408215) (lf 8560262118987189125158) (lf 1597587)) (node (lf 16040452263) (lf 963849490866536464) (lf 16040452263) (lf 16040452263)) (node (lf 43435743043599) (lf 1008923977966075980) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200673872) (lf 1099000919389798492) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 11745222791) (lf 963859940119330832) (lf 909828285167910968) (lf 11745222791)) (node (lf 1499191) (lf 117653515894824) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 134155384815624) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554777) (lf 1044936275599491080) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 972878685320429716) (lf 837765199141748782) (lf 1098993765584617552) (lf 972878685320429716)) (node (lf 33539064438813) (lf 109963377033260) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101305037) (lf 972868785353195558) (lf 15101305037) (lf 15101305037)) (node (lf 1827007) (lf 882806686598234124) (lf 1827007) (lf 1827007))) (node (node (lf 1319069) (lf 123159128334414) (lf 1319069) (lf 1319069)) (node (lf 127007486189767) (lf 1080962874132299828) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911015) (lf 945863680263340100) (lf 16040911015) (lf 16040911015)) (node (lf 3457325) (lf 9002812830075578630164) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 9002857878166480322602) (lf 1006706695)) (node (lf 1466419) (lf 109961632120860) (lf 1466419) (lf 1466419)) (node (lf 1513271052884099148) (lf 131956428636244) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 16577880275) (lf 127550328242184) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570453523) (lf 878307490923020316) (lf 882808886426894396) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 918834384642424872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549304248486510676) (lf 122609103093772) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 9445854497302812360888) (lf 1044943972181000200) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698373275) (lf 837769597188259894) (lf 14698373275) (lf 14698373275)) (node (lf 864795044787683484) (lf 131954818023468) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1153045214564941984) (lf 1004406082942500914) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3187075) (lf 1098981670956531724) (lf 3187075) (lf 3187075))) (node (node (lf 1315106069726691332) (lf 1080983770423492698) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 127556839325892) (lf 900825491073138746) (lf 127556839325892) (lf 127556839325892)) (node (lf 136905372803273) (lf 972886377539240006) (lf 136905372803273) (lf 136905372803273)) (node (lf 3277113) (lf 8117414150532183326740) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1188972292462395396) (lf 3195253) (lf 9002893911361545863218) (lf 1188972292462395396)) (node (lf 3825639475) (lf 1008911880116764700) (lf 3825639475) (lf 3825639475)) (node (lf 133605361344659) (lf 107764958093380) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712114405) (lf 765703198936973320) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182836931262867980292) (lf 102265520603176) (lf 8117477227315245695044) (lf 10182836931262867980292)) (node (lf 12416639157) (lf 112155823800360) (lf 12416639157) (lf 12416639157)) (node (lf 67626206978123) (lf 1004400583371014164) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846332093) (lf 1044953867785797640) (lf 16846332093) (lf 16846332093))) (node (node (lf 103914654638229) (lf 918841539252813888) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559201) (lf 131956428636204) (lf 12953559201) (lf 12953559201)) (node (lf 1892547) (lf 1004411580903374904) (lf 1892547) (lf 1892547)) (node (lf 3260685) (lf 1098989367538040844) (lf 3260685) (lf 3260685))) (node (node (lf 3825541159) (lf 810727101253877776) (lf 3825541159) (lf 3825541159)) (node (lf 129206509478091) (lf 123158187900992) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925291) (lf 1044946171204460618) (lf 1925291) (lf 1925291)) (node (lf 3195205) (lf 972858889278717972) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 7969840207837843128358) (lf 1106053)) (node (lf 3020251149) (lf 109960827142160) (lf 3020251149) (lf 3020251149)) (node (lf 44535388872717) (lf 123159933681754) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943823) (lf 1044957723190165586) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000834017446539126980612) (lf 878287698908119056) (lf 9002857885863061717048) (lf 81000834017446539126980612)) (node (lf 103915996995733) (lf 1008926173768138780) (lf 103915996995733) (lf 103915996995733)) (node (lf 48933972254741) (lf 122609103093768) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528440393785) (lf 97861903990792) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12282159239) (lf 113260637044780) (lf 8560280150977884684358) (lf 12282159239)) (node (lf 138001260109979) (lf 109962840096812) (lf 138001260109979) (lf 138001260109979)) (node (lf 51133398229021) (lf 1098983322371915796) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105591) (lf 846770192460890124) (lf 2105591) (lf 2105591))) (node (node (lf 1269903) (lf 112163272949836) (lf 1269903) (lf 1269903)) (node (lf 125907571875973) (lf 109963243061300) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876165) (lf 1004421476776607804) (lf 1876165) (lf 1876165)) (node (lf 3227941) (lf 9002758786880050085908) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3211609) (lf 6936777505910978658346) (lf 1409359877)) (node (lf 131403384938639) (lf 1008926172962832400) (lf 131403384938639) (lf 131403384938639)) (node (lf 113813078204559) (lf 963883575726997582) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248952553) (lf 91262015340552) (lf 17248952553) (lf 17248952553))) (node (node (lf 1187857) (lf 123158389719056) (lf 972878680488017976) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 109962840096808) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 122606686879756) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775325369) (lf 103359462211592) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1269787) (lf 107214061338670) (lf 1044956066809086032) (lf 1269787)) (node (lf 33538661785629) (lf 109963645501484) (lf 33538661785629) (lf 33538661785629)) (node (lf 1826911) (lf 1098969576328912934) (lf 1826911) (lf 1826911)) (node (lf 8657969217) (lf 945857082320945164) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319057) (lf 117660831105108) (lf 1319057) (lf 1319057)) (node (lf 127008023109831) (lf 900825490804703286) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266164902) (lf 990899676537126980) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457327) (lf 7453313349478921994260) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764852231) (lf 3309923) (lf 8117540263416377835562) (lf 4764852231)) (node (lf 11289920815357093109778) (lf 6862999529118679597084) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 50033618231379) (lf 1080987070233444438) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 801722100888010760) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 927848736091652124) (lf 7748542341442337062972) (lf 12013707411)) (node (lf 31339772813353) (lf 123157785034792) (lf 31339772813353) (lf 31339772813353)) (node (lf 136904298930391) (lf 122609640030220) (lf 136904298930391) (lf 136904298930391)) (node (lf 9445854496202495295672) (lf 972888576092618760) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 51129237069837) (lf 123158390030390) (lf 51129237069837) (lf 51129237069837)) (node (lf 516143) (lf 963882476215304236) (lf 516143) (lf 516143)) (node (lf 942181) (lf 97862910869554) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 945863679390810124) (lf 3285391) (lf 3285391))) (node (node (lf 30239724216359) (lf 136354475565176) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 123158725607482) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425608) (lf 1044943972181205062) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506491) (lf 882786896194338836) (lf 3506491) (lf 3506491)))) (node (node (node (lf 5033271307) (lf 3252619) (lf 972875381953134642) (lf 5033271307)) (node (lf 33538661834773) (lf 109961632448540) (lf 33538661834773) (lf 33538661834773)) (node (lf 1089990970752647314) (lf 6375440392) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023543) (lf 945847186716147720) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645553156100) (lf 112161125400616) (lf 972885277557784644) (lf 10182981059645553156100)) (node (lf 12953526453) (lf 1080976068271767592) (lf 12953526453) (lf 12953526453)) (node (lf 104576584825608357357895706) (lf 882786897200971796) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105589) (lf 1099005860212703240) (lf 2105589) (lf 2105589))) (node (node (lf 8117414157133615939732) (lf 981891934036115520) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9445602264933595545760) (lf 918844286823923758) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925283) (lf 1004418177973239864) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 127550328799244) (lf 3457297) (lf 3457297))) (node (node (lf 57727112241161) (lf 123154966315024) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314800843) (lf 1117015865776078912) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 115455096930384) (lf 16846250155) (lf 16846250155)) (node (lf 3342661) (lf 7969939277134040809492) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 9002893904764476096550) (lf 1597573)) (node (lf 1433647) (lf 7600977371862391160848) (lf 1433647) (lf 1433647)) (node (lf 13758980293) (lf 927853679062138956) (lf 13758980293) (lf 13758980293)) (node (lf 16040714415) (lf 1004423677678944344) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301739535) (lf 837759150552727568) (lf 8117450199120411656248) (lf 5301739535)) (node (lf 134702859493557) (lf 98959536521256) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327672045589) (lf 118753631862792) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077785) (lf 846777889042399240) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14563860629) (lf 117658683621420) (lf 1044946171204337738) (lf 14563860629)) (node (lf 9224227824150619963546) (lf 837768490630152236) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1567303803656044572) (lf 1004403883113906214) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 2056431) (lf 990885382684229644) (lf 2056431) (lf 2056431))) (node (node (lf 1564823) (lf 1080976071694614604) (lf 1564823) (lf 1564823)) (node (lf 1026932878448541828) (lf 1117002670831239220) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274567) (lf 1099000917242314812) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 7305676346494193844244) (lf 3162407) (lf 3162407)))) (node (node (node (lf 106501) (lf 3342681) (lf 828755795293700138) (lf 106501)) (node (lf 16174669969) (lf 109961632088092) (lf 16174669969) (lf 16174669969)) (node (lf 999912930287337614) (lf 1008923978100293710) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679251) (lf 103358119641096) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035389081661512728588) (lf 89620667007004) (lf 8560235107285029503032) (lf 10035389081661512728588)) (node (lf 135802102669491) (lf 109963242799144) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 122607894986764) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641238745) (lf 1044938474622779400) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10537361555) (lf 819754099167117364) (lf 9002984000946279481426) (lf 10537361555)) (node (lf 12953559227) (lf 123158187737132) (lf 12953559227) (lf 12953559227)) (node (lf 1843423) (lf 1004410480452206634) (lf 1843423) (lf 1843423)) (node (lf 2105537) (lf 1098979471933243404) (lf 2105537) (lf 2105537))) (node (node (lf 15100813457) (lf 131954482479188) (lf 15100813457) (lf 15100813457)) (node (lf 8486466154191170060422) (lf 918844287360794678) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196222757368004648) (lf 1098986069003329604) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3227955) (lf 8117396136133673811988) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355835527) (lf 3342697) (lf 7969822200036403380274) (lf 13355835527)) (node (lf 102816485367955) (lf 810733700471226396) (lf 102816485367955) (lf 102816485367955)) (node (lf 50033618214931) (lf 1117024664016584816) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724918087124272316500) (lf 891794094777597960) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12013756563) (lf 123156242333724) (lf 1044938474622943292) (lf 12013756563)) (node (lf 66524279136297) (lf 1116998268757737512) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711885015) (lf 122610311200780) (lf 16711885015) (lf 16711885015)) (node (lf 2056411) (lf 115454224498696) (lf 2056411) (lf 2056411))) (node (node (lf 51129237020685) (lf 918836589504331834) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564847) (lf 1117004865827602476) (lf 1564847) (lf 1564847)) (node (lf 13060808272824844976194) (lf 1044957721042681906) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3482023) (lf 108857020432396) (lf 3482023) (lf 3482023))) (node (node (lf 100617059360903) (lf 6641530507245635469328) (lf 100617059360903) (lf 100617059360903)) (node (lf 58829979639883) (lf 918844288031883328) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960523) (lf 111057050402890) (lf 7449960523) (lf 7449960523)) (node (lf 3375425) (lf 9002893894868871446548) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13624270987) (lf 3506553) (lf 9002956961756329164850) (lf 13624270987)) (node (lf 64324987412501) (lf 918820091528314908) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327403610195) (lf 122605478772744) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130803) (lf 1098969576328445960) (lf 16712130803) (lf 16712130803))) (node (node (lf 12147990677) (lf 131952334995496) (lf 8117513256112264724548) (lf 12147990677)) (node (lf 1116998273120780468) (lf 15033073704) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 121510733373595) (lf 909808494965243924) (lf 121510733373595) (lf 121510733373595)) (node (lf 2007261) (lf 81369229328396) (lf 2007261) (lf 2007261))) (node (node (lf 270363) (lf 112163609403468) (lf 270363) (lf 270363)) (node (lf 680003) (lf 1008926174976098350) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 1098979471933562936) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178773) (lf 1044950569250865164) (lf 3178773) (lf 3178773))) (node (node (lf 1400875) (lf 109960826814480) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 1080976074177642572) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974501) (lf 120952655151184) (lf 1974501) (lf 1974501)) (node (lf 3260743) (lf 8117540251321749930004) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90117) (lf 3244363) (lf 8560054953404329705510) (lf 90117)) (node (lf 129205167055019) (lf 1116971880478507024) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388921925) (lf 117661166649428) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211023) (lf 134148203995216) (lf 7584211023) (lf 7584211023))) (node (node (lf 24740152582149) (lf 3359103) (lf 7305757431078695960632) (lf 24740152582149)) (node (lf 4094074901) (lf 7896134290838605381660) (lf 4094074901) (lf 4094074901)) (node (lf 64327135158341) (lf 103360468844552) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 945849385739436040) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838921751) (lf 100066497314860) (lf 7748542346939895201862) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 1117010363385823272) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8191345281055680184474) (lf 1004418175557320724) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056891) (lf 765703198936973324) (lf 1056891) (lf 1056891))) (node (node (lf 86441664369572614215221262) (lf 119860190797914) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 7084387492795500675124) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 1004411581171810364) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 1098999263142838284) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3293523) (lf 1098969576328790054) (lf 1335435)) (node (lf 11745452175) (lf 7896134284241535614992) (lf 11745452175) (lf 11745452175)) (node (lf 44535523139655) (lf 981896874993287244) (lf 44535523139655) (lf 44535523139655)) (node (lf 1657386792662138960) (lf 1044956066809110620) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 13892722831) (lf 927831143100301328) (lf 7969885253729721565240) (lf 13892722831)) (node (lf 1098979476296319124) (lf 112155286667304) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 65426781003847) (lf 127550328922120) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950812216) (lf 945857082320945160) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14564139169) (lf 131952334995500) (lf 972892974139195472) (lf 14564139169)) (node (lf 35738222026781) (lf 981883680853491756) (lf 35738222026781) (lf 35738222026781)) (node (lf 14832853197) (lf 1004413778718703654) (lf 14832853197) (lf 14832853197)) (node (lf 2023615) (lf 972875381952888844) (lf 2023615) (lf 2023615))) (node (node (lf 2214830097) (lf 981897979403911246) (lf 2214830097) (lf 2214830097)) (node (lf 12027736546106338197510) (lf 1008919578308886580) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257863) (lf 107757508788287) (lf 15638257863) (lf 15638257863)) (node (lf 3244331) (lf 6936777493816350752788) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3244381) (lf 7969840210036866383914) (lf 13221666949)) (node (lf 131954281660560) (lf 810733698323677212) (lf 131954281660560) (lf 131954281660560)) (node (lf 44535523155985) (lf 123159664312404) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846332147) (lf 115454223941640) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422724115) (lf 878301993364799516) (lf 9003002001051137835064) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 1080962874132037672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 108858027065356) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956054201) (lf 945864778902454280) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14698111123) (lf 123157383241780) (lf 9003056064037875679324) (lf 14698111123)) (node (lf 12953559221) (lf 117661166649388) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214564942040) (lf 1044957720505810986) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17248952513) (lf 972880879511109644) (lf 17248952513) (lf 17248952513))) (node (node (lf 3557138473) (lf 1117010368419266646) (lf 3557138473) (lf 3557138473)) (node (lf 128107668906181) (lf 1008923976489680950) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915977) (lf 122608834707526) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473719) (lf 7453331363877431509012) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9740061023700435124228) (lf 3482023) (lf 8560136024794692288562) (lf 9740061023700435124228)) (node (lf 8929061900174174208146) (lf 9150422815860589019164) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102158438020456222074355730) (lf 105014769737770) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724918087123332661300) (lf 990873288056143880) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 46731190509587) (lf 95668450738216) (lf 891820483728162884) (lf 46731190509587)) (node (lf 11511308765289750364200) (lf 131954818023464) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1117015867454570696) (lf 1004393986301149204) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16846250171) (lf 990907372917112840) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280076) (lf 123158390063162) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705601568) (lf 1117010363385823276) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876131) (lf 1004406083345154104) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 972888576092618764) (lf 3326217) (lf 3326217))) (node (node (lf 1035923583015338118) (lf 1008892088101863440) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233316286277107722) (lf 1008918479602548800) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1958123) (lf 1004421477716131914) (lf 1958123) (lf 1958123)) (node (lf 3522881) (lf 8560199058696801173524) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155655) (lf 3359055) (lf 828753596270444582) (lf 155655)) (node (lf 1053944578863022218) (lf 7527136352371890192400) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 42336231399437) (lf 981902379933450326) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194343) (lf 990907373118521426) (lf 16175194343) (lf 16175194343))) (node (node (lf 42334217805837) (lf 3506559) (lf 7969840217733447778360) (lf 42334217805837)) (node (lf 103916265447603) (lf 123155771981852) (lf 103916265447603) (lf 103916265447603)) (node (lf 64327672078421) (lf 108858027065352) (lf 64327672078421) (lf 64327672078421)) (node (lf 9150697582724241866934) (lf 828760191729549320) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1761431) (lf 13423370284) (lf 1098987168514834502) (lf 1761431)) (node (lf 138001394393259) (lf 136354475212840) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810525) (lf 1004423673115541524) (lf 1810525) (lf 1810525)) (node (lf 974943) (lf 91264834125836) (lf 974943) (lf 974943))) (node (node (lf 1564833) (lf 131954818703472) (lf 1564833) (lf 1564833)) (node (lf 11953940565910645915652) (lf 1008911881727377460) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443580645) (lf 122608163618876) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 7231871355800711905300) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 8560280133385698639910) (lf 7158066364012550996100)) (node (lf 16040452239) (lf 123154966675472) (lf 16040452239) (lf 16040452239)) (node (lf 100949364644900102929465358) (lf 1008926176989364300) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194345) (lf 1099005860212703327) (lf 16175194345) (lf 16175194345))) (node (node (lf 13892706439) (lf 981874338628845584) (lf 7969903268128231079992) (lf 13892706439)) (node (lf 31339772796967) (lf 119852807585832) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215052822) (lf 81370235961356) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775554745) (lf 1098979471933243400) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 118759605059732) (lf 864786796906020910) (lf 990910671452045392) (lf 118759605059732)) (node (lf 35738221977645) (lf 123157516566572) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101304989) (lf 1004421475300212774) (lf 15101304989) (lf 15101304989)) (node (lf 9445859000902036996286) (lf 891813885987192844) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10805813393) (lf 1080977173353726030) (lf 10805813393) (lf 10805813393)) (node (lf 113812943986823) (lf 1008923976355463220) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781959) (lf 1004418178778546244) (lf 16577781959) (lf 16577781959)) (node (lf 3359023) (lf 6936804515414115024916) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 882798990822244394) (lf 1543577607)) (node (lf 32439284441139) (lf 981870486713892892) (lf 32439284441139) (lf 32439284441139)) (node (lf 1513254010252525584) (lf 136354475212884) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16577880243) (lf 134148203315208) (lf 16577880243) (lf 16577880243))) (node (node (lf 82814444134824463330082835) (lf 109964250284060) (lf 7969876248729490063420) (lf 82814444134824463330082835)) (node (lf 9076653868811560468630) (lf 123157516566568) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 189121973370964) (lf 6375997452) (lf 189121973370964) (lf 189121973370964)) (node (lf 9445854497302812229816) (lf 1098987168514752520) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8043618171440365453450) (lf 927841589735833654) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532543) (lf 136352864600108) (lf 532543) (lf 532543)) (node (lf 1153045214564909216) (lf 882803389875388466) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3195139) (lf 891820483057057804) (lf 3195139) (lf 3195139))) (node (node (lf 1315106070263562244) (lf 1117012567442522202) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 1044953874296258756) (lf 1008911882130030650) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9150666052579048063176) (lf 1004421477447696454) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359035) (lf 8560136008302017871892) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188972292932182020) (lf 3277173) (lf 9002902918560800620594) (lf 1188972292932182020)) (node (lf 31339638579221) (lf 9150449837458353291292) (lf 31339638579221) (lf 31339638579221)) (node (lf 1089990970954113218) (lf 122608834625599) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712114357) (lf 828753594659684360) (lf 16712114357) (lf 16712114357))) (node (node (lf 10182981046450943836164) (lf 105564055535656) (lf 8560199085085080240196) (lf 10182981046450943836164)) (node (lf 12953526455) (lf 963882476215304232) (lf 12953526455) (lf 12953526455)) (node (lf 51133398212635) (lf 1004403881905946644) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056413) (lf 1098997064119549960) (lf 2056413) (lf 2056413))) (node (node (lf 121506840682645) (lf 927847087293972544) (lf 121506840682645) (lf 121506840682645)) (node (lf 17248559293) (lf 136354475212844) (lf 17248559293) (lf 17248559293)) (node (lf 1892515) (lf 1004413779926663224) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 115454224498700) (lf 3293453) (lf 3293453))) (node (node (lf 2751782921) (lf 109960826781712) (lf 2751782921) (lf 2751782921)) (node (lf 113813212455051) (lf 1080969471202066496) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943819) (lf 1044957722653294666) (lf 16040943819) (lf 16040943819)) (node (lf 3227973) (lf 990873288056635412) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 8560136018197622521894) (lf 1138821)) (node (lf 33538124898317) (lf 981894679593959440) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132727140365) (lf 131956429357168) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040943791) (lf 1098993765584724050) (lf 16040943791) (lf 16040943791))) (node (node (lf 81000834017453136196747268) (lf 89619861667856) (lf 7453367412465659838520) (lf 81000834017453136196747268)) (node (lf 134702859460787) (lf 1080987066341130268) (lf 134702859460787) (lf 134702859460787)) (node (lf 64327403610133) (lf 6375997448) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528440295481) (lf 945853783786012680) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14429642887) (lf 113262784528428) (lf 945866977925791818) (lf 14429642887)) (node (lf 7010609527555859234970) (lf 123156979630124) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51132995575837) (lf 1098959680724262932) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105583) (lf 882798990016725004) (lf 2105583) (lf 2105583))) (node (node (lf 1564827) (lf 981896882039767116) (lf 1564827) (lf 1564827)) (node (lf 1026932878649893058) (lf 963880283500363828) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443547845) (lf 990895278490615868) (lf 16443547845) (lf 16443547845)) (node (lf 3260709) (lf 6567806583544469602324) (lf 3260709) (lf 3260709)))) (node (node (node (lf 73733) (lf 3227993) (lf 7969795174040592597034) (lf 73733)) (node (lf 8781505959233624260750) (lf 1080987065535823888) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532717199) (lf 981897974504915022) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974505) (lf 93461307031560) (lf 1974505) (lf 1974505))) (node (node (lf 9346855575561) (lf 1080971122617221136) (lf 990893079265935416) (lf 9346855575561)) (node (lf 93696104730989123407757334) (lf 1116988373152940072) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 93464864047116) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956283625) (lf 945859281344233480) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3959660571) (lf 123156980588590) (lf 1098999263142838352) (lf 3959660571)) (node (lf 11658617006051033448476) (lf 123157785034796) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 778331) (lf 1099000915765919782) (lf 778331) (lf 778331)) (node (lf 2105593) (lf 972878680487821324) (lf 2105593) (lf 2105593))) (node (node (lf 1581217) (lf 119859854393428) (lf 1581217) (lf 1581217)) (node (lf 8486466157489772093634) (lf 7527136373262611120182) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1908841) (lf 1004423676336767044) (lf 1908841) (lf 1908841)) (node (lf 3506479) (lf 828743700665794580) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764917767) (lf 3178857) (lf 8560280135584721895466) (lf 4764917767)) (node (lf 11289920815357227327506) (lf 7084360458003596869660) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 63227757764691) (lf 1117015867252473942) (lf 63227757764691) (lf 63227757764691)) (node (lf 9224480056519836713138) (lf 828743699054886920) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 107212853379100) (lf 8117477222917199183932) (lf 14161191059)) (node (lf 66524279136309) (lf 109964048203816) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101272279) (lf 118753631862796) (lf 15101272279) (lf 15101272279)) (node (lf 8255135803) (lf 990902974870536200) (lf 8255135803) (lf 8255135803))) (node (node (lf 18143888187405) (lf 1116992774085738550) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581247) (lf 981896874993221676) (lf 1581247) (lf 1581247)) (node (lf 876647) (lf 122607492530226) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 990899676335603724) (lf 3293443) (lf 3293443))) (node (node (lf 10847144912193109426215) (lf 136354475827320) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 50033081294923) (lf 1008919578711539770) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621465800) (lf 1044957722384859206) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3244349) (lf 7748515297854340235284) (lf 3244349) (lf 3244349)))) (node (node (node (lf 5033287691) (lf 3375481) (lf 1044932977064804402) (lf 5033287691)) (node (lf 64325524299827) (lf 981894680399265820) (lf 64325524299827) (lf 64325524299827)) (node (lf 8929206034056095482002) (lf 14965374984) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 972868784883023880) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312403) (lf 119857706909736) (lf 990899676335702084) (lf 10537312403)) (node (lf 136902151184565) (lf 1117004865827602472) (lf 136902151184565) (lf 136902151184565)) (node (lf 121510733439179) (lf 1004410478975811604) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248985277) (lf 828743699054886924) (lf 17248985277) (lf 17248985277))) (node (node (lf 990895282853224602) (lf 123158188548160) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 565315) (lf 1008919577906233390) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 972882535221231672) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 134148203872268) (lf 3490065) (lf 3490065))) (node (node (lf 3825541129) (lf 1080943082922639376) (lf 3825541129) (lf 3825541129)) (node (lf 120410416439435) (lf 112163608494156) (lf 120410416439435) (lf 120410416439435)) (node (lf 15772246187) (lf 122609640030288) (lf 15772246187) (lf 15772246187)) (node (lf 3162439) (lf 8117513229723985657876) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3162451) (lf 891803991053746214) (lf 1138823)) (node (lf 11142112669538808283150) (lf 918813494458548240) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14832738507) (lf 7896134317226884448332) (lf 14832738507) (lf 14832738507)) (node (lf 8855513644349823500462) (lf 1044953867785855064) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301985295) (lf 878307490117713936) (lf 8560172056890246201400) (lf 5301985295)) (node (lf 134702591025301) (lf 100059182366760) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 122610042732552) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 882806686598234120) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14564139159) (lf 119857706909740) (lf 1098989367538090058) (lf 14564139159)) (node (lf 9224227823600260169882) (lf 864790088797028396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12839352759550854397980) (lf 1004406082137194534) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2056415) (lf 1044928579017981964) (lf 2056415) (lf 2056415))) (node (node (lf 1826967) (lf 1080976073842098252) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 918833285667848244) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 891820484734795844) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 7748398204264028389396) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 8560118005998136262698) (lf 4630618117)) (node (lf 16174817425) (lf 918820090991149084) (lf 16174817425) (lf 16174817425)) (node (lf 1071978770998050958) (lf 1008926177123582030) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 107756703023112) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389081661512728584) (lf 107212853051420) (lf 9002956965054864048184) (lf 10035389081661512728584)) (node (lf 101717107859607) (lf 918833285130780712) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 103360468844556) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641238713) (lf 1098981670956531720) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537361547) (lf 837768497676632116) (lf 8560280157574954451026) (lf 10537361547)) (node (lf 103916399665309) (lf 1116998268757737516) (lf 103916399665309) (lf 103916399665309)) (node (lf 1827035) (lf 122606955659306) (lf 1827035) (lf 1827035)) (node (lf 17249018097) (lf 882808885621522444) (lf 17249018097) (lf 17249018097))) (node (node (lf 15101075617) (lf 136352529055828) (lf 15101075617) (lf 15101075617)) (node (lf 8486466157489704943750) (lf 1117002670965456950) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044840) (lf 1099000917779185732) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3277107) (lf 8560117993903508357140) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 8117396152626348228658) (lf 11208417415)) (node (lf 133603213615283) (lf 1008905283046899740) (lf 133603213615283) (lf 133603213615283)) (node (lf 102158438020456222141603906) (lf 12818571276) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724918087124272316468) (lf 909808493555515400) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14161240211) (lf 123158389817372) (lf 1098981670956695612) (lf 14161240211)) (node (lf 35737953542185) (lf 112163608428584) (lf 35737953542185) (lf 35737953542185)) (node (lf 136904298930377) (lf 127550328922124) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056379) (lf 118753162035208) (lf 2056379) (lf 2056379))) (node (node (lf 51131384569877) (lf 927843788759089210) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581121) (lf 123159127375916) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 1098976173398417458) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 1044943972181000204) (lf 3178761) (lf 3178761))) (node (node (lf 127005875364007) (lf 900805697044971536) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829174300683) (lf 109964048367680) (lf 58829174300683) (lf 58829174300683)) (node (lf 7449960491) (lf 122609103142986) (lf 7449960491) (lf 7449960491)) (node (lf 3408193) (lf 891794095449096212) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11476885643) (lf 3539321) (lf 8117540267814424346674) (lf 11476885643)) (node (lf 4094107701) (lf 7896125283639350624284) (lf 4094107701) (lf 4094107701)) (node (lf 48933972369429) (lf 122606686879752) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130791) (lf 801734195516096520) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147925125) (lf 136350381572136) (lf 8560235113882099269700) (lf 12147925125)) (node (lf 1531963) (lf 131948912214056) (lf 1531963) (lf 1531963)) (node (lf 138003407855819) (lf 1004413777510744084) (lf 138003407855819) (lf 138003407855819)) (node (lf 2007229) (lf 945837291111350284) (lf 2007229) (lf 2007229))) (node (node (lf 270351) (lf 113263120769102) (lf 270351) (lf 270351)) (node (lf 1614019) (lf 7084369478396991160372) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1099000916973879352) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 1098993765584617484) (lf 3277077) (lf 3277077))) (node (node (lf 32438747504683) (lf 918813493921415184) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634004080183119200394) (lf 1117004871196672076) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974477) (lf 122610311200848) (lf 1974477) (lf 1974477)) (node (lf 3293511) (lf 8560280123490093989908) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3260747) (lf 6936777503711955402790) (lf 155653)) (node (lf 837765199679471754) (lf 900818891184701456) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132727140427) (lf 119860189937748) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584210991) (lf 134155384815696) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957921293) (lf 3383707) (lf 7453331383668640809016) (lf 24740957921293)) (node (lf 7852236853) (lf 8043708243428550230044) (lf 7852236853) (lf 7852236853)) (node (lf 46734814781461) (lf 122608163454984) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 990885382684229640) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237139) (lf 102265520603180) (lf 945864778902536262) (lf 1237139)) (node (lf 103916399648939) (lf 123159932780584) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675162) (lf 972858889748545556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056879) (lf 828753594659684364) (lf 1056879) (lf 1056879))) (node (node (lf 1319067) (lf 15034024099) (lf 1319067) (lf 1319067)) (node (lf 11953940565911115702338) (lf 900822192135553076) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 958565) (lf 909830485197799484) (lf 958565) (lf 958565)) (node (lf 3359007) (lf 1099005860212703244) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3342675) (lf 9002956955159259398182) (lf 1597579)) (node (lf 16040452267) (lf 8043708236831480463376) (lf 16040452267) (lf 16040452267)) (node (lf 61028331806791) (lf 123158993207372) (lf 61028331806791) (lf 61028331806791)) (node (lf 1657395039200723024) (lf 1044957723861254236) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 11745222795) (lf 89619862028304) (lf 8560181064089500958776) (lf 11745222795)) (node (lf 1098981675319574676) (lf 113254932512808) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 47834326425623) (lf 127558314950664) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445145505848) (lf 972878680487821320) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 101165808402580) (lf 136350381572140) (lf 990907372917112912) (lf 101165808402580)) (node (lf 33539064504365) (lf 123157382332460) (lf 33539064504365) (lf 33539064504365)) (node (lf 121510733389981) (lf 122606687223846) (lf 121510733389981) (lf 121510733389981)) (node (lf 1958111) (lf 1098976173398310924) (lf 1958111) (lf 1958111))) (node (node (lf 4362346525) (lf 981897981551394894) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504384708614) (lf 963869282075836468) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 107758515519556) (lf 15638257831) (lf 15638257831)) (node (lf 3375405) (lf 801722102901522452) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13154549893) (lf 3277149) (lf 8117414162626811232298) (lf 13154549893)) (node (lf 131954281660560) (lf 837755296490553372) (lf 131954281660560) (lf 131954281660560)) (node (lf 62127843434513) (lf 123159932780628) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662547) (lf 118753161478152) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570207763) (lf 837759151358033948) (lf 9003056044246666379320) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 864791188308672552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 122608834625548) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 972886377069330440) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12550627467) (lf 123158390014004) (lf 12550627467) (lf 12550627467)) (node (lf 12953559197) (lf 119860189937708) (lf 12953559197) (lf 12953559197)) (node (lf 1013431976714764448) (lf 1004403883919212594) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17248821441) (lf 990895278289027084) (lf 17248821441) (lf 17248821441))) (node (node (lf 1315079681447624708) (lf 123159933378650) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 1044953874296258756) (lf 1008926175512969270) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136905372803301) (lf 945864779774967878) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506487) (lf 846758099175309332) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1188959098322862084) (lf 3539313) (lf 9002857882564526833714) (lf 1188959098322862084)) (node (lf 8929061901273685835922) (lf 900825489059872796) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605361377491) (lf 105015306608690) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114419) (lf 1044916484389896200) (lf 16712114419) (lf 16712114419))) (node (node (lf 46732801122323) (lf 98966985670696) (lf 909834882237677636) (lf 46732801122323)) (node (lf 11511308769138242388008) (lf 136352864600104) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1794139) (lf 765693306889125908) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 1044950569250865160) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386186389) (lf 1116994973108994106) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806492703664705568800) (lf 123159932780588) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925351) (lf 882806688410271800) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 990902974870536204) (lf 3178765) (lf 3178765))) (node (node (lf 1035927981061849222) (lf 9150287701274697891856) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 9150503900445091135552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056427) (lf 990902975072010314) (lf 2056427) (lf 2056427)) (node (lf 3547567) (lf 9002920916466635718676) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3408207) (lf 7969822193439333613606) (lf 155659)) (node (lf 8633913991695749628042) (lf 1008911879311458320) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132458688525) (lf 123159665246294) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194319) (lf 1004423677276291154) (lf 16175194319) (lf 16175194319))) (node (node (lf 80999653353768227677749252) (lf 95668450910254) (lf 8117414170323392626744) (lf 80999653353768227677749252)) (node (lf 101716973740181) (lf 8043744272225569259548) (lf 101716973740181) (lf 101716973740181)) (node (lf 51133264076821) (lf 122608834625544) (lf 51133264076821) (lf 51133264076821)) (node (lf 2039929) (lf 891810587452260360) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 112161125400620) (lf 8560235114981610897478) (lf 12282159251)) (node (lf 102816351084699) (lf 1117024657037197352) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398294605) (lf 1044916484390510612) (lf 51133398294605) (lf 51133398294605)) (node (lf 115457138689183988937637950) (lf 972868784883023884) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826977) (lf 136352865214584) (lf 1826977) (lf 1826977)) (node (lf 97926681115943859833552900) (lf 918844287226576948) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 945859282216828988) (lf 15638241477) (lf 15638241477)) (node (lf 3178789) (lf 747678907372978196) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3490135) (lf 9003056034351061729318) (lf 1089541)) (node (lf 131403384971431) (lf 8043744265628499492880) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929432590) (lf 1080987069562355788) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974511) (lf 1099005867393450088) (lf 1974511) (lf 1974511))) (node (node (lf 13892968591) (lf 981891930814890000) (lf 8560199078488010473528) (lf 13892968591)) (node (lf 31339772796951) (lf 15032746024) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441748167) (lf 122605478772748) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775456473) (lf 891816085010481160) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 118759605141654) (lf 918841538044854318) (lf 1044953867785797712) (lf 118759605141654)) (node (lf 35738221977629) (lf 1116992771199516716) (lf 35738221977629) (lf 35738221977629)) (node (lf 14832738461) (lf 1004423674323501094) (lf 14832738461) (lf 14832738461)) (node (lf 8658034801) (lf 909828284765110284) (lf 8658034801) (lf 8658034801))) (node (node (lf 12953329821) (lf 1117005968225271886) (lf 12953329821) (lf 12953329821)) (node (lf 127008023060679) (lf 1080987067951743028) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 972885278027612228) (lf 16577781927) (lf 16577781927)) (node (lf 3408175) (lf 7231952420594004721684) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 972870983906623530) (lf 2617319431)) (node (lf 63225878470707) (lf 123155771654172) (lf 63225878470707) (lf 63225878470707)) (node (lf 1513271052884099088) (lf 1008926177660452950) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16846315731) (lf 747678904554258440) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 918823944650850332) (lf 8117450201319434911804) (lf 10134659219)) (node (lf 1515577) (lf 1116992771199516712) (lf 1515577) (lf 1515577)) (node (lf 189124053770326) (lf 14965932044) (lf 189124053770326) (lf 189124053770326)) (node (lf 9187586568371679461560) (lf 111056043720712) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1286173) (lf 107214598209590) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 927853678659469356) (lf 516155) (lf 516155)) (node (lf 843877) (lf 1004410480989077554) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 909834881834975244) (lf 3219847) (lf 3219847))) (node (node (lf 1315106070263595012) (lf 131956429054064) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 127557845983430) (lf 9150449853951027707962) (lf 127557845983430) (lf 127557845983430)) (node (lf 1117024664621465828) (lf 990900776048754758) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3391803) (lf 9002857866071852417044) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138699) (lf 3309941) (lf 7969903264829696196658) (lf 1138699)) (node (lf 64325255864371) (lf 918844285615964188) (lf 64325255864371) (lf 64325255864371)) (node (lf 981902380672499858) (lf 122609640030271) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905641205941) (lf 846767993437601800) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10182981059645083369476) (lf 13423108136) (lf 9002920942854914785348) (lf 10182981059645083369476)) (node (lf 136902151184567) (lf 981896874993221672) (lf 136902151184567) (lf 136902151184567)) (node (lf 67626072694859) (lf 846758100181942292) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056381) (lf 1044956066809085960) (lf 2056381) (lf 2056381))) (node (node (lf 846764701413228692) (lf 927848738507571264) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953526433) (lf 900818893197967406) (lf 12953526433) (lf 12953526433)) (node (lf 1990891) (lf 101161445752888) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 118753162035212) (lf 3326221) (lf 3326221))) (node (node (lf 7046766631) (lf 918813493921382416) (lf 7046766631) (lf 7046766631)) (node (lf 129207314784459) (lf 1008923977160769600) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943787) (lf 1098989367538212938) (lf 16040943787) (lf 16040943787)) (node (lf 3260741) (lf 1044916484390387732) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3260753) (lf 882796791798988838) (lf 1204357)) (node (lf 4094009357) (lf 123158725263376) (lf 4094009357) (lf 4094009357)) (node (lf 51132458639373) (lf 136354475868280) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911055) (lf 1099000918718709842) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 89619861700624) (lf 882806687403638840) (lf 1171471)) (node (lf 134702322573461) (lf 1117015863360159772) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327672045637) (lf 115455096930312) (lf 64327672045637) (lf 64327672045637)) (node (lf 70926621122665) (lf 990889780730806280) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14429905047) (lf 10939433004) (lf 972888576092667978) (lf 14429905047)) (node (lf 9224227824150620029098) (lf 1116988373152940076) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1567303803656110156) (lf 1099000914557960212) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 2105567) (lf 93463857414156) (lf 2105567) (lf 2105567))) (node (node (lf 1826971) (lf 123158993854540) (lf 1826971) (lf 1826971)) (node (lf 8412634141899923931268) (lf 123158725558324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1004423675799896124) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 6789167512429386874900) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3277145) (lf 9002812842170206535722) (lf 4630585349)) (node (lf 12953444497) (lf 1117015862554853392) (lf 12953444497) (lf 12953444497)) (node (lf 131405532684431) (lf 123159127425102) (lf 131405532684431) (lf 131405532684431)) (node (lf 2105585) (lf 97859890413576) (lf 2105585) (lf 2105585))) (node (node (lf 18143082815497) (lf 1116999919636250640) (lf 1044936275599687736) (lf 18143082815497)) (node (lf 101717107957927) (lf 819754091852234792) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 97862910623756) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283609) (lf 972880879511109640) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 6107144219) (lf 123158389964846) (lf 1099005860212703312) (lf 6107144219)) (node (lf 106115557187765) (lf 1116994970222805036) (lf 106115557187765) (lf 106115557187765)) (node (lf 778327) (lf 1004406082405629994) (lf 778327) (lf 778327)) (node (lf 2105585) (lf 990893079265738764) (lf 2105585) (lf 2105585))) (node (node (lf 1843361) (lf 15033720916) (lf 1843361) (lf 1843361)) (node (lf 7896134315035445444742) (lf 1008911881861595190) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642281) (lf 1044942872669577284) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162419) (lf 7748461254658811691028) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 6936804531906789441586) (lf 4765048839)) (node (lf 102816619602099) (lf 900818891990007836) (lf 102816619602099) (lf 102816619602099)) (node (lf 47834460741651) (lf 1080987070501879898) (lf 47834460741651) (lf 47834460741651)) (node (lf 2007157) (lf 846758097832804360) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 963877533110681628) (lf 972880879511273532) (lf 12013723795)) (node (lf 35737953558569) (lf 918839882200645672) (lf 35737953558569) (lf 35737953558569)) (node (lf 136903762043081) (lf 122610042732556) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056435) (lf 1044946171204288520) (lf 2056435) (lf 2056435))) (node (node (lf 51129505521677) (lf 864793393975787578) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564859) (lf 123158993141804) (lf 1564859) (lf 1564859)) (node (lf 942183) (lf 1004418177570586674) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 1044942872669356044) (lf 3318163) (lf 3318163))) (node (node (lf 10847144907794660253702) (lf 1117024662070427760) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 58829174317131) (lf 123157785247802) (lf 58829174317131) (lf 58829174317131)) (node (lf 1117024664621449416) (lf 1098987168514957382) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3277117) (lf 8117450179329202356244) (lf 3277117) (lf 3277117)))) (node (node (node (lf 5033517067) (lf 3424633) (lf 1098976173398556722) (lf 5033517067)) (node (lf 3557187605) (lf 123158725361692) (lf 3557187605) (lf 3557187605)) (node (lf 51133264076883) (lf 105013292728328) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147447) (lf 990883183660941320) (lf 8121147447) (lf 8121147447))) (node (node (lf 12147925139) (lf 15033720872) (lf 1044942872669454404) (lf 12147925139)) (node (lf 16711622837) (lf 123159127375912) (lf 16711622837) (lf 16711622837)) (node (lf 138003542139091) (lf 891794096455729172) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105565) (lf 846758097832804364) (lf 2105565) (lf 2105565))) (node (node (lf 990895282651873428) (lf 123158390112320) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 581699) (lf 123156979941422) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1004421476508172344) (lf 1990819) (lf 1990819)) (node (lf 3522833) (lf 972892974139195404) (lf 3522833) (lf 3522833))) (node (node (lf 7046897705) (lf 1116971880478474256) (lf 7046897705) (lf 7046897705)) (node (lf 129207314768011) (lf 981896882375311436) (lf 129207314768011) (lf 129207314768011)) (node (lf 1974507) (lf 118753631862864) (lf 1974507) (lf 1974507)) (node (lf 3211591) (lf 8560235087493820203028) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3195219) (lf 972868784883367974) (lf 1204359)) (node (lf 11142328850567594852366) (lf 1008918476381323280) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14832738501) (lf 8043708269816829296716) (lf 14832738501) (lf 14832738501)) (node (lf 1974385) (lf 1044957723592818776) (lf 1974385) (lf 1974385))) (node (node (lf 9731956875) (lf 109962102702096) (lf 9002893914660080746552) (lf 9731956875)) (node (lf 134702859460757) (lf 102258474057768) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974726248130400632900) (lf 120952453586952) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528305946681) (lf 891813885987192840) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12416458901) (lf 119859854393388) (lf 8560235117180634153034) (lf 12416458901)) (node (lf 1548349) (lf 109963242799148) (lf 1548349) (lf 1548349)) (node (lf 123709890977997) (lf 882796792805621798) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056383) (lf 828760191729549324) (lf 2056383) (lf 2056383))) (node (node (lf 1564815) (lf 1117004870861127756) (lf 1564815) (lf 1564815)) (node (lf 47834057990151) (lf 1008918478797242420) (lf 47834057990151) (lf 47834057990151)) (node (lf 6912794663) (lf 1004411581708681284) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 8560054943508725055508) (lf 3309863) (lf 3309863)))) (node (node (node (lf 172037) (lf 3490139) (lf 9002839863767970807850) (lf 172037)) (node (lf 12886327440) (lf 123155771621404) (lf 12886327440) (lf 12886327440)) (node (lf 1071978770998018190) (lf 1080987069696573518) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255332435) (lf 108856348868616) (lf 8255332435) (lf 8255332435))) (node (node (lf 10738606222) (lf 783715955829489692) (lf 8560262128882793775160) (lf 10738606222)) (node (lf 135802102669479) (lf 927840484519739432) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 122608163454988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641107641) (lf 107757508788232) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12550643867) (lf 109964250480692) (lf 9003002015344788996178) (lf 12550643867)) (node (lf 12685107381) (lf 112163608428588) (lf 12685107381) (lf 12685107381)) (node (lf 1827031) (lf 972870984376451114) (lf 1827031) (lf 1827031)) (node (lf 17249018081) (lf 909830483788398604) (lf 17249018081) (lf 17249018081))) (node (node (lf 1368227) (lf 123159664943190) (lf 1368227) (lf 1368227)) (node (lf 119310502125765) (lf 9150503894947532996662) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282196226605860028456) (lf 909835982755938374) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3309875) (lf 9002839851673342902292) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355901063) (lf 3375473) (lf 9002839868166017318962) (lf 13355901063)) (node (lf 6863008549520194945170) (lf 7084387479601361141788) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102157552558725185994768402) (lf 122605479125012) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724918087124272185396) (lf 81369229328392) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 14161436819) (lf 1080971123422527516) (lf 9002956967253887303740) (lf 14161436819)) (node (lf 66524816023605) (lf 113263120072744) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101272265) (lf 127558314950668) (lf 15101272265) (lf 15101272265)) (node (lf 16846315739) (lf 120952453726216) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569869) (lf 107214866645050) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806208975238779568160) (lf 15033073708) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925349) (lf 1098983324385181746) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 1098987168514752524) (lf 3211529) (lf 3211529))) (node (node (lf 127005338427527) (lf 7526974222785304559632) (lf 127005338427527) (lf 127005338427527)) (node (lf 99740291233317385855918146) (lf 123158725656640) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8255266891) (lf 945866978798223434) (lf 8255266891) (lf 8255266891)) (node (lf 3440961) (lf 7748524305053594992660) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13624369291) (lf 3187075) (lf 9002983983354093436978) (lf 13624369291)) (node (lf 3825639445) (lf 1008918477186629660) (lf 3825639445) (lf 3825639445)) (node (lf 51132995625029) (lf 122606955347976) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 846770192460890120) (lf 16712130775) (lf 16712130775))) (node (node (lf 810733704834072708) (lf 95668450738220) (lf 9002956971651933814852) (lf 810733704834072708)) (node (lf 33539064487979) (lf 136347495596072) (lf 33539064487979) (lf 33539064487979)) (node (lf 120410684874907) (lf 81370236452884) (lf 120410684874907) (lf 120410684874907)) (node (lf 16443482301) (lf 990873288056143884) (lf 16443482301) (lf 16443482301))) (node (node (lf 778273) (lf 113263121031246) (lf 778273) (lf 778273)) (node (lf 1630403) (lf 900819993112264756) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 882808887433527356) (lf 7852597349) (lf 7852597349)) (node (lf 3293461) (lf 1044953867785797644) (lf 3293461) (lf 3293461))) (node (node (lf 58827831877675) (lf 927820693310373904) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058123378647646346) (lf 113263120121934) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1876173) (lf 127550328799295) (lf 1876173) (lf 1876173)) (node (lf 3342663) (lf 9003001981259928535060) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 548869) (lf 3293515) (lf 801731998506172454) (lf 548869)) (node (lf 1053944579064422562) (lf 7527082309176361648144) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 44535388921869) (lf 15034024020) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449731119) (lf 972892974609006674) (lf 7449731119) (lf 7449731119))) (node (node (lf 42333143965709) (lf 3408255) (lf 846777890384609336) (lf 42333143965709)) (node (lf 64325524299797) (lf 1008919576698273820) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327135158293) (lf 107758515421192) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 1044928579017981960) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237127) (lf 105564055535660) (lf 990900775847329862) (lf 1237127)) (node (lf 138001394393267) (lf 1117012562409111592) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029609626) (lf 1004421474092253204) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 846767993437601804) (lf 1056863) (lf 1056863))) (node (node (lf 1319063) (lf 15034024131) (lf 1319063) (lf 1319063)) (node (lf 11953868503918561476612) (lf 1008908583192444980) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 827461) (lf 1004413780195098684) (lf 827461) (lf 827461)) (node (lf 3440927) (lf 6789149498030877360148) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335443) (lf 3490133) (lf 8117540261217354580006) (lf 1335443)) (node (lf 11745419407) (lf 1008919575892967440) (lf 11745419407) (lf 11745419407)) (node (lf 61028197556295) (lf 8043744298613848326220) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323209296) (lf 1098999263142862940) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13892706443) (lf 107212048072720) (lf 9002902921859335503928) (lf 13892706443)) (node (lf 1098981675520925844) (lf 5637505064) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 103367511432038939215151174) (lf 134148203995144) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775554793) (lf 990893079265738760) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 118757994446996) (lf 810743601377476654) (lf 1044950569250865232) (lf 118757994446996)) (node (lf 33539064504349) (lf 864791188308672556) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832853149) (lf 1004418176765280294) (lf 14832853149) (lf 14832853149)) (node (lf 1958079) (lf 846777889042399244) (lf 1958079) (lf 1958079))) (node (node (lf 4362346513) (lf 123159128072270) (lf 4362346513) (lf 4362346513)) (node (lf 118211393167559) (lf 123157382594612) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911047) (lf 122608700489796) (lf 16040911047) (lf 16040911047)) (node (lf 3391789) (lf 8560090972305744085012) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3293533) (lf 8560136020396645777450) (lf 1105927)) (node (lf 16107700368) (lf 864776894657429532) (lf 16107700368) (lf 16107700368)) (node (lf 62127843418129) (lf 1117012562409111636) (lf 62127843418129) (lf 62127843418129)) (node (lf 16443662515) (lf 120952453169160) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570256915) (lf 864780749122306076) (lf 7453367414664683094076) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 109963377033256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882133) (lf 111057050353676) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812360920) (lf 990900775847247880) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14698111115) (lf 1080962877555081268) (lf 14698111115) (lf 14698111115)) (node (lf 12685058205) (lf 15034023980) (lf 12685058205) (lf 12685058205)) (node (lf 9445746397716005191840) (lf 846774592856358962) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3162371) (lf 1044938474622779404) (lf 3162371) (lf 3162371))) (node (node (lf 1315106070263595048) (lf 123159933640794) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 118760746303684) (lf 1117015865104990262) (lf 118760746303684) (lf 118760746303684)) (node (lf 136904835899593) (lf 1004418178912763974) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211577) (lf 7969840197942238478356) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9740061023700435124228) (lf 3178869) (lf 882803388868755506) (lf 9740061023700435124228)) (node (lf 1482805) (lf 7527136358968959959068) (lf 1482805) (lf 1482805)) (node (lf 120410953375891) (lf 105015977697340) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662517) (lf 1098959680723648520) (lf 16443662517) (lf 16443662517))) (node (node (lf 46732801187861) (lf 100066497314856) (lf 7748542345840383574084) (lf 46732801187861)) (node (lf 106115288719541) (lf 927853678659469352) (lf 106115288719541) (lf 106115288719541)) (node (lf 51133398278219) (lf 1004396185324437524) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056437) (lf 1098993765584617480) (lf 2056437) (lf 2056437))) (node (node (lf 121506572230805) (lf 109964250579008) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953559225) (lf 1117012562409111596) (lf 12953559225) (lf 12953559225)) (node (lf 1990887) (lf 1004410481391730744) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 1044946171204288524) (lf 3244301) (lf 3244301))) (node (node (lf 8486322024707295297670) (lf 79167790317584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416455883) (lf 1008919579114192960) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925323) (lf 1004423676739420234) (lf 1925323) (lf 1925323)) (node (lf 3178821) (lf 945837291111841812) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 9518817189505810874372) (lf 3178833) (lf 8560118003799113007142) (lf 9518817189505810874372)) (node (lf 4094009387) (lf 918844284810657808) (lf 4094009387) (lf 4094009387)) (node (lf 51132727140421) (lf 1117010368754810966) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175194287) (lf 1044950569250971730) (lf 16175194287) (lf 16175194287))) (node (node (lf 81000833945388945089052676) (lf 734172510832263184) (lf 8560136028093227171896) (lf 81000833945388945089052676)) (node (lf 134702591025331) (lf 1008923974744850460) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327403610181) (lf 111057050353672) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528440393833) (lf 909824986230177800) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429642899) (lf 112163272884268) (lf 8117540278809540624454) (lf 14429642899)) (node (lf 138001260109995) (lf 810743593928343596) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398294557) (lf 1044957719029415956) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105595) (lf 1044926379994693644) (lf 2105595) (lf 2105595))) (node (node (lf 1269911) (lf 927853686511222860) (lf 1269911) (lf 1269911)) (node (lf 112713432342661) (lf 927851486481334324) (lf 112713432342661) (lf 112713432342661)) (node (lf 2007269) (lf 1004418178241675324) (lf 2007269) (lf 2007269)) (node (lf 3195173) (lf 7748380189865518874644) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3178841) (lf 6789203553321033809962) (lf 872488965)) (node (lf 131403384971407) (lf 1008923973939544080) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532717255) (lf 1117015866581385292) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194345) (lf 81365202731016) (lf 16175194345) (lf 16175194345))) (node (node (lf 7600842263877932630150) (lf 123156242235408) (lf 945857082321141816) (lf 7600842263877932630150)) (node (lf 93696104730989123407855654) (lf 136347495268392) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415315) (lf 91265840758796) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775456441) (lf 909830483788398600) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 118759605141652) (lf 927848737299611694) (lf 1098997064119550032) (lf 118759605141652)) (node (lf 35738221912093) (lf 864793387331960876) (lf 35738221912093) (lf 35738221912093)) (node (lf 1008927827197264028) (lf 1044957720237375526) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 8658034753) (lf 101160438923276) (lf 8658034753) (lf 8658034753))) (node (node (lf 15100813469) (lf 1117005970372755534) (lf 15100813469) (lf 15100813469)) (node (lf 118210990497927) (lf 1117015864970772532) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 1004421477313478724) (lf 15503777959) (lf 15503777959)) (node (lf 3440943) (lf 7305739396888977145876) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4764803079) (lf 3260771) (lf 1098971775352045610) (lf 4764803079)) (node (lf 11289920813158069854226) (lf 1116978477548273692) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1728595) (lf 9150566962934502342742) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 765693303332175880) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 918841536836894748) (lf 9002893916859104002108) (lf 10403094675)) (node (lf 35737953558581) (lf 109963645501480) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509769) (lf 115455096930316) (lf 123709622509769) (lf 123709622509769)) (node (lf 9445854497302006923448) (lf 945866977925742600) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 15944730714125) (lf 123157517459510) (lf 15944730714125) (lf 15944730714125)) (node (lf 516151) (lf 112155823800364) (lf 516151) (lf 516151)) (node (lf 876645) (lf 1004411580500721714) (lf 876645) (lf 876645)) (node (lf 3227907) (lf 107757508788236) (lf 3227907) (lf 3227907))) (node (node (lf 1368103) (lf 131956429316208) (lf 1368103) (lf 1368103)) (node (lf 127557845983428) (lf 918844287629230138) (lf 127557845983428) (lf 127557845983428)) (node (lf 1080992019110461640) (lf 1004423676470984774) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3473723) (lf 7453367392674450538516) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2885787659) (lf 3342709) (lf 9002920932959310135346) (lf 2885787659)) (node (lf 4094074931) (lf 927851484870721564) (lf 4094074931) (lf 4094074931)) (node (lf 1089988771729391762) (lf 115461539487826) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1117027414004498612) (lf 91264834125832) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 83418980840616371454885892) (lf 13423370280) (lf 945863679390908484) (lf 83418980840616371454885892)) (node (lf 16711622839) (lf 123158993141800) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961242) (lf 1004406080929234964) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846135485) (lf 1098999263142838280) (lf 16846135485) (lf 16846135485))) (node (node (lf 990879889489084564) (lf 981890282822516800) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 17248559289) (lf 7527082325669036064814) (lf 17248559289) (lf 17248559289)) (node (lf 1925315) (lf 122607895183416) (lf 1925315) (lf 1925315)) (node (lf 3375377) (lf 120952453726220) (lf 3375377) (lf 3375377))) (node (node (lf 57728185999399) (lf 79170474672144) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410282221707) (lf 1008926176184057920) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846250187) (lf 1099000918181838922) (lf 16846250187) (lf 16846250187)) (node (lf 3293509) (lf 1098959680724140052) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3293521) (lf 7748515307749944885286) (lf 1335429)) (node (lf 1351112876580225036) (lf 1117002668415320080) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 121509793849541) (lf 1117024662405972080) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911023) (lf 990910671653404760) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 783715955024183312) (lf 7748515317645549535288) (lf 3154255887)) (node (lf 103916265447573) (lf 95660598984744) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995510293) (lf 122609640030216) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926621122617) (lf 1098976173398310920) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12416376981) (lf 13086916652) (lf 990902974870585418) (lf 12416376981)) (node (lf 9224227824150620029082) (lf 819754091852234796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839352759550854397980) (lf 1004400584578973734) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2056439) (lf 972870983906312204) (lf 2056439) (lf 2056439))) (node (node (lf 1237135) (lf 123158994116684) (lf 1237135) (lf 1237135)) (node (lf 1026930679425286276) (lf 1080973873812209716) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986815079) (lf 1044957721713770556) (lf 7986815079) (lf 7986815079)) (node (lf 3326245) (lf 6936741465019331723284) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409392645) (lf 3293529) (lf 6936804527508742930474) (lf 1409392645)) (node (lf 16174817455) (lf 85764860084252) (lf 16174817455) (lf 16174817455)) (node (lf 1071978770998051014) (lf 1117005965339295822) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1990771) (lf 101158827950088) (lf 1990771) (lf 1990771))) (node (node (lf 44531361882121) (lf 89620666974236) (lf 1098979471933440056) (lf 44531361882121)) (node (lf 101717107957911) (lf 864790088797028392) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 122607492284428) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283577) (lf 990895278289027080) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6107389979) (lf 1080971124630487086) (lf 8117540285406610391122) (lf 6107389979)) (node (lf 106115557187741) (lf 109964048203820) (lf 106115557187741) (lf 106115557187741)) (node (lf 778319) (lf 882798991828877354) (lf 778319) (lf 778319)) (node (lf 2105569) (lf 1044936275599491084) (lf 2105569) (lf 2105569))) (node (node (lf 12953329809) (lf 15033983060) (lf 12953329809) (lf 12953329809)) (node (lf 8486430125394151096454) (lf 9150449851752004452406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282160193960349040680) (lf 1044957722250641476) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195187) (lf 7969822183543728963604) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 828760193340211250) (lf 11208351879)) (node (lf 133602945179827) (lf 7527082315773431414812) (lf 133602945179827) (lf 133602945179827)) (node (lf 63228026216531) (lf 1117015867520909402) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528305913909) (lf 882786895388639240) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161207443) (lf 981891931620196380) (lf 990895278289190972) (lf 14161207443)) (node (lf 66524816023607) (lf 1080969471201902632) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564384969) (lf 120952655151116) (lf 14564384969) (lf 14564384969)) (node (lf 2056427) (lf 1098989367538040840) (lf 2056427) (lf 2056427))) (node (node (lf 33537050976269) (lf 109964250529850) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564855) (lf 1080976068271767596) (lf 1564855) (lf 1564855)) (node (lf 942187) (lf 1004423675128807474) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 1098986069003108364) (lf 3350935) (lf 3350935))) (node (node (lf 10847144912192706764806) (lf 702640709391581200) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 58829979623499) (lf 1008923976758116410) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925227) (lf 1099000917913403462) (lf 1925227) (lf 1925227)) (node (lf 3350935) (lf 8560172037099036901396) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11476787339) (lf 3449251) (lf 7969939293626715226162) (lf 11476787339)) (node (lf 7852171315) (lf 7600977378459460927516) (lf 7852171315) (lf 7852171315)) (node (lf 48933972369477) (lf 81370235961352) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986667575) (lf 1044926379994693640) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 15033983016) (lf 1098986069003206724) (lf 10537312389)) (node (lf 16711688377) (lf 1117005965339246632) (lf 16711688377) (lf 16711688377)) (node (lf 138003542139083) (lf 1004411578487455764) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105533) (lf 882786895388639244) (lf 2105533) (lf 2105533))) (node (node (lf 990895282853224596) (lf 112163609141324) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 614467) (lf 1008923975952810030) (lf 614467) (lf 614467)) (node (lf 1597603) (lf 1044957721445335096) (lf 1597603) (lf 1597603)) (node (lf 3424531) (lf 990907372917112844) (lf 3424531) (lf 3424531))) (node (node (lf 7046766601) (lf 810727101253910544) (lf 7046766601) (lf 7046766601)) (node (lf 8634058124478226456770) (lf 123158994157644) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1925325) (lf 122610042732624) (lf 1925325) (lf 1925325)) (node (lf 3227975) (lf 9002956945263654748180) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597575) (lf 3227987) (lf 990883183661285414) (lf 1597575)) (node (lf 11142328850567594819598) (lf 9150503874056812068880) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120960038027460) (lf 1008919579919499340) (lf 120960038027460) (lf 120960038027460)) (node (lf 13577380161132323209296) (lf 1098997064119607384) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9731956871) (lf 918823943845543952) (lf 891813886658396216) (lf 9731956871)) (node (lf 846777897163571348) (lf 105557411594280) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1761367) (lf 120952655151112) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 909828284765110280) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563942549) (lf 15033720876) (lf 8117540281008563880010) (lf 14563942549)) (node (lf 35738222026805) (lf 918833285130780716) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101305051) (lf 1004410480183771174) (lf 15101305051) (lf 15101305051)) (node (lf 2023663) (lf 846774590507466764) (lf 2023663) (lf 2023663))) (node (node (lf 1826959) (lf 113262784577614) (lf 1826959) (lf 1826959)) (node (lf 12027736550504854511682) (lf 927840484922605620) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040927463) (lf 909834883244310596) (lf 16040927463) (lf 16040927463)) (node (lf 3326247) (lf 9002776801278559600660) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 7453331375972059414570) (lf 4630683653)) (node (lf 16107700398) (lf 1080949679992406044) (lf 16107700398) (lf 16107700398)) (node (lf 8781650092016033906830) (lf 1117015866715603022) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 111055640559624) (lf 7718199347) (lf 7718199347))) (node (node (lf 1204243) (lf 878297595318222876) (lf 9002983986652628320312) (lf 1204243)) (node (lf 135802102669463) (lf 98961684070440) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 107758515421196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956185305) (lf 945863679390810120) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14698127515) (lf 107214463991860) (lf 9003056058540317540434) (lf 14698127515)) (node (lf 12685107357) (lf 113263120072748) (lf 12685107357) (lf 12685107357)) (node (lf 1827023) (lf 990885382885965866) (lf 1827023) (lf 1827023)) (node (lf 17249018049) (lf 103359462211596) (lf 17249018049) (lf 17249018049))) (node (node (lf 1400995) (lf 123159665205334) (lf 1400995) (lf 1400995)) (node (lf 128106595147973) (lf 927841584434233398) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803303) (lf 1004413780866187334) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359031) (lf 7231970434992514236436) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3441009) (lf 846774591849726002) (lf 13356032135)) (node (lf 8929061901273753084066) (lf 900822190524940316) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 102158438002440724053245970) (lf 105013293342740) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434528969722038816768052) (lf 945837291111350280) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 7748434236364146507923) (lf 1116999920441557020) (lf 8560262131081817030716) (lf 7748434236364146507923)) (node (lf 66524279119913) (lf 13422460968) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711950553) (lf 134148203995148) (lf 16711950553) (lf 16711950553)) (node (lf 16846315707) (lf 127550328799240) (lf 16846315707) (lf 16846315707))) (node (node (lf 85835946946058649289785356) (lf 981886984287633466) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705601592) (lf 136347495596076) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990885) (lf 1098976173398679602) (lf 1990885) (lf 1990885)) (node (lf 3227913) (lf 111056043720716) (lf 3227913) (lf 3227913))) (node (node (lf 819750800901554310) (lf 702640712344371216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99739700883462732043010058) (lf 1117002671636545600) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8255266859) (lf 1004418179181199434) (lf 8255266859) (lf 8255266859)) (node (lf 3473729) (lf 8560181044298291658772) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13624500363) (lf 3219847) (lf 9003001997752602951730) (lf 13624500363)) (node (lf 7852204085) (lf 8855355975473992138780) (lf 7852204085) (lf 7852204085)) (node (lf 64327672045651) (lf 122607492284424) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 891806189405683720) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 107214061027372) (lf 9003002007648207601732) (lf 1237015)) (node (lf 67624059232299) (lf 123159664312360) (lf 67624059232299) (lf 67624059232299)) (node (lf 138003407790235) (lf 122605479264276) (lf 138003407790235) (lf 138003407790235)) (node (lf 1810621) (lf 1044916484389896204) (lf 1810621) (lf 1810621))) (node (node (lf 221199) (lf 13423370324) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 7527091336166825705524) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 1004410481660166204) (lf 7047258181) (lf 7047258181)) (node (lf 3326229) (lf 1098997064119549964) (lf 3326229) (lf 3326229))) (node (node (lf 10994736874783114616842) (lf 79170474704912) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8634058124478159274122) (lf 963883583377424462) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131957100675276) (lf 127550328922192) (lf 131957100675276) (lf 131957100675276)) (node (lf 3162443) (lf 9003056024455457079316) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p32086 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x464e29e9192a37b07048de519d86ae4672941c04322c9078e2d781e2a50300fc1c5527f818a298a93ec7c5105b212c41647c190ee1f0293dc13d02d949e609083cea4ef197c93ac38b24e71fbc43650198186298a7c5cf8b203149c61118077041149be3be886ca4db16b42d286c8a2df16448b7526b836a137409652698bea17e42bc5267828e462a118c72b04620682932c05f0b5e0eea931c1c10db61b5413240a581520294015438b86e60e2a80bc569003e47427c7c3570cfe0424163446f870211ba7c5cf8b1f1e126c80b4f8b890e120c7c55025821640920b0c1a5064604cc0b050f9890e43e287dc49b090e43ea930c5890ba11e0e3f28782a4bf04dc369845109dd49760d88124a4b71b6c18a5259898e2bfa92bc53d0a72138a92ac5a50ba1182630586090af1494e1ab8109058521d643b8874a4a33ae472481571cc9481e903925102b6057471752519cc6055c723524f8b4a1732903ce551c72056475b50ff8442081a59ac5790b9a474c8e14a6b9ffa43fc242913c94c70dcc01f80ed240e0e2a237c65108dd293e59a8a6b14c60c8452750258a7a1a141d684c0a0333e4481284852031493668a8e15090a36ea86ecfcd21ba1214867446f81ba11ba5e6c37f0be615e259acbcd16760c8c59a524b8ad2007c0f252498a7213740da87370a8d0c5e1aa8316a48f06140c78124821f11c4235810f09ae13021ccc417073149167368e4d02ae38c2921c18d03360492920c1a9031e05c291fc0d308e148f629d853d08d548ee2d685a90e5548e60d48124979b0ca41978bcca46f0e04069846ea46b1b6c18b51c38e6a470a919c73906e148c61c0846ea45f166402785b9245b01a442bc8570ec321243b0522b836204b2914c1090591489e7ae8f6908463dca912c1bd0b4a0782911c35303660d0c1b85221812e087a18cc3550631487e1aa86db0631487609e8172a43717cc03f820aa43315fc2dc52178c2e184c2bc438786e60e1a2a5c7410a95283e5078a6d010a2cf254aca35010a2a5290ac57f071543a62098411080e43a2909c7170e1e1b3a908c10b097d483e0c2818f024d080603a82008fdf21243f7520d830a063c096520b818a00f41448487232a48268c780ec8efb21243be51bb86e610540ac919b2376481e3f8877f8fae1dfa902d2050932120477352059dc6121c7774bb78b5e2eda901c0e702c148062c485a523a51c7638e871903ba08ca8ffc3530e8a06ec1b851fd8e8a15228fdc60506a2025c10e51f9882202dc50e51f781da093c3da8778a3eb474c399872aa3e70df429f853d077547ae3a291eaa3e31abc360872aa3df08cc03c80ad07f547b603a81fe8f6b21f43da51eb8a7206ec2a551e9836204be05180bc825704ac0c3812ea3cf037423942b1869e0ac28f2c035071201948f1c75d0fd1478601a8388a3bf0df402c80ad0775078e0de805f0452078a8eec13f02760fe28edc7d90f5722143d551d98316067405e51d783664756085812ca2f745ec40551d38dae1b542bc51d1837a078a5dbc1bd176d473e2c586bb0b99473609a84f0887714fc056843aa39716242f385fea39304240d982eb0259471e3698137060147161aa86e32387182439551c18a760d54372872aa37f010c1ca51bd8ca2037413041778c8215e433d866e82eb05d40c28176a37709e424d80c301dd46e62c081caa36f167402a83a4a36b06c405e51b383d607248d8c067235f1e3c3aec87f0eb946b60278068a3571e343f3885303960e2c32b85b8a353108c85846d18db61caa366c6d10e221b328d3c1f700cd46960fb81c8a3471d243f351a1850a083c0e6519f843202c430e82408ea31d444358660a33b1a2408a82c68fff1ffc43e87e6a337160c01f849b07194666318862b0e55465e24380c501dd46562c282890399464e3448115097d4646077918f8f261dee42d877aa31b1a9c359872aa3171b6428251898a72152a8c3c6ad230b1afc395475586fe1d528c1c11d022e06823aac5f300fe0fea3a6c57d0eba1d843a6875510d2215c32f85550b710e5e1bd83c3072d45fe3718314a2ef00148bf40cd819e03340d040078b3245dc003443b8c3210ea8c0c53f0c3210fa8abc1c1052a455a8bfc63b049d45f608482e902491e7e29f843a8eaf1d5c3cf47fb90921fea313c70d0c4e220c8bdc88510b945e643e87fe8fe70dec1cc47498e921fca8b2c37b22c91e8643e87a0a2ef1fec2dc875510ad45d63fa8800a2e7042c0d048218ea22082003c007000245c62cc83a2a2df10741cc516d8b7221563a688548f771d443dd47f58e9a1fd28b5c80310e2207a8b4c37b072d1e6e3cd887f0f6d459e43f879aa2cb164c1cc480781a203f23dcc755100d1e6643e87988f471ee443887a2a2c7166c2dc516181a603f23b8c8630ee1457e087811300554576088810d0055456e08381050055456636c813f0a092ede02f81e486c70d2c1b147598eb221843124ad980ee088c1064acd851a03441304ac5958a0b7416782db15992b165628bb705a22b62562c2d305be2b128abc0d10c8e09828aac187031e05ca8a9c1a9021204b28a8c13b027e0ff28a7c189032205ca8a6d14f229a09fc1349064a29f09ec8a7514da29a453e142826f20b9453682a82772121452e2208c00a293015c02d81a0a28f315c2638c4ca28b00cc01e80391c5d) (ReplayFast.packedGroup 6 0x141c990c1910f3d4c7e3e687aca63b042c8d5531b826a13ba98cc1910a0d4c5e1c4931581224c4e3b687f0a62321543f4530fa29e02f295fc1af257d4b461aa92d0a61b0e9c21b50cba1c23f1c24d90caa61717cc3cf53098b560ee2949c6d925254c1e3a09290a60b0eac21c5303976e0f32980c4dd23d54bfe0a48316a5fb1cdc8fe52fb8aba15b433752a5841208142f992a4a5f306a40b852f78bf6091a97ac3a707894bce7b7821521ad4bc676f81ed1cdd4bbe2c5866ea5db142c975c73725214ba6294854882c70d8c0b192e78f021f82972d2b10715488639b9220a5c7042c26152e18c961a2a96fc139027600aa95cc32125714b7632292368f0b1dc43c2480d9076203296dc85d0c494b6609e921ea5af164c33752d58d021caa969c3d30c0e10aa968c6df062e4b3e325872aa59b181c10e52cb835a4872964c5b9258f21543c752c58076024a961c7470f1a0732960c1330646058a95fc7410a914af62f48206a577164c8b451738a7a45ca95cc1a701121dca951c0f725454ade26991d4a54f1cc495352b58e6e14a491452b38322462a958c7970fe14abe0cb812489e31b4c1e984f0a55b457416452ab8dca1422954c109058d1dce1b1877301714a9e94588650c494a960a48506a54703cc01552a18312065c093529f82f20c0a94ec74123f92ebe2c883928c5318a45d7529b827e141a94cc60308554a5e2d783b8a52b064405e46298e6e18a2949c3e70a0d4a460da8548a51f0e6c1e3528d87ce4a260a486e50a0d2e6638f84c08c534a245cc46238c521c14311528b834a4a1a944d1fd175d4a1e3988362a50b14842a447738ee61f82910c52b244149de21d8240a4bf038409348658fc62192914c1b90a9148860d78548843f181c10f521590421fb230fc6030c3d48060cb812ca3fb13748f7c1b5231147b60d79188a3cb01dc03f879ea3c316242e651cd830621323bac0b90c4a1dd443251c38c1a10f28ddc58324ed46ce2c4924ea3570e9c26040bb813202ea8d0c0dd0ca2098a8cac011003a03f28b8c583235508c61ac8230821f0e0408750ff86ae48a2445c37323c922261bf91ee910f00cc8d948858a66497a441c0352429220636b91c290ff06f487f439986fe0e6243ec351244121de29c91fc90e306f4900486b86e64782431c03f237521862f091ec909714cc8e6484986ea45c241ec03d23291f962c291a086cb0d2c1b2421d86a208721f2c37707c90e7e1ba839e874b0dd41d242b3869e0aca10fc351043d086e1a8821a87c30ddc1f042af869e0aba1b0c34b06c10d7e1a5835e86bb0d2c1ae438986e60e221c2c37307090e361b9838c88bf0de422f43a186ea0e821d1c3750745116e1bc845a88c70de4231445d86f21172278c53309e110ae29b842a8fc71f943f147758fca1dd20c1c84b0305209e42588268f03212c3c047d7909620f23b9c84b0ee51e5e3eb87968edb1f5c3b647638fae1d8a007c849001d211e4248846906f212441b48179092205a3b5c8490ed5208e424882290b7218c43047b190c61ec23d4c8630f51032e43b80ca905721dc415483b910220ea3e6c8810f991e9e44087a68f1722143c54753910a1d4a405c88510151f2e44287ca8f7f22143df485190b621aa422c85b108920d642d88348fab216c3ea47c990b61f22421c8711085204e4388812900721c440147d390e21f4a3b3c8710ecd20c643f8830902321fc40847c790fe1f1a3c4c87d0f111d1e43e8746903721f440d470d91121c32427c8870e192136445870c8f17220c3864559909e15623c4c84d0ab11e1e428855883071e2c0c147858f12060a3bbc78703051d4e3c2818281971ddc065400f8ea6003a3a7c74f001d1d2e3a5800e8e8f1d1c007527180861fca180c34d06010c0e1a6830289df14cc27744a78a6a129a254c535095112ae29a84aa885b14dc21643df86ee0f7a1f1c37707c50f761bb83dc88c30de42305267837e49c28b7c37b22dd496e29d9266a47f0d5492d518b8a76462a2a5c5390a9548ce1a99232a42314f49084bcd837e2f3291ac3552469488e1c0923e8e3b0bc491142018bc20802054c0a90e3947761bf91dca3cf19448f3519b86e6466a8e3c34d238d46de1ba91b6a37f0dec8df52658b1a0e5a8bfc35522fd4566293915884670d64119443f8a7e10fa102c1bf040908260df8208840f06fc103439586f60e52280c53b0a010e4e1bd839287ff0dfc1ff43f986fe0fe21fbc37f07ed2b360e08acc887314fc21c44378a7e10da21ec53f08790b161ab82c485930d5c16442cb86ae0b2a235c38108d50c6e1aa831a862b0d5418a431386aa0c4a0f2c1bd03c907860de81e083cf06f40f3420b837e082a56cc1bf15b109760e0825c84c307041304473870211ca236c38108d9077e0de81de87730df41dc44c38a7a130a260c53d098112fe29e84be85870d5c16142c786ae0b1a132c1c104c9097e0e0825e84c70704131420d837e08321ddc37d07750ede1be83b687670df41d943b586fa0ed21fdc37f07f50ff61bf83fc88e30e0423844bb8a7a12ea25ec53d09790dc61a983708a8f14e42a345098a761422282c53b0a09140e29d85028a0f14ec283515186fe45422a2c5390a89150e29c85428a9314e42a4524b86fa49927c7c2ef1f1d409626b9024a47b0e0491e521b837e486a2bbc5772495)) (q (ReplayFast.packedGroup 6 0x398c31c8585005a0de463a87890f1a1f9437f8e5498eb010c01684791cc20f0c73283bd1cb2166423f8e6318f231d400980110bae178472d83fb07fa13dc21093350dea1bfc72a87e50f1a1d241d180551c9a48ec8e853a18c72010ca198e4f04224e845a780431cba1bfc2098e62a86b113c2859434a743010c7278585005a395414293a10fc950ce0218585005a004c22785e92866396c1fe84e5288620943cb94471caa512614282150399511e2f486ff26ae082aa21c5e90c72502472894431caa5116182820aa8871614a2154338c72010c2c2802d28663954a21c285042a4e840e6543387a2113c37686ff0a0250cc73152518b0a0a1410a93ab03993bae9288eeaa883136c2a5543f8d321322a1ec28702ae465aa1dc6d90a0150d6280943389ce1034611541789ce308a928c4870c7200b41448585286a494424386390086004ca0b9206a8570844905541782b21614144866110de1e5c41e821101163a145cd85e9067a082a928c5850512121c2c88043005a004ca0b883d042a0844a159433232e1bfc9288e7d287318cca1bc5e90bfd50ce31c9432a857505c41e8211042a0a242c281cb090e18e40f6942b286b465ca19c77d10da1982a15c6ff248a39f4a0cc22125b1505e2c28289090e18e49d04eeb818a00b400a8011089e3bac778942b240a505ca0c87950efa1bfc75d828302ae03a2a18c61d0bfd50ae7758ef1005a004ca15542f8d0a15e2a0cc581039a072413a827d03da3a5c7558e79056a50642b381e4a85716040628ee128563b842f485e71d123b5c1088407169d50aea15942d1d762d3c20986ff1ddd50b6141815723220732a15c2150422505c75d8e891dde082c0ac8413067e29e2a13c5e707f5505e10a86ff1d753bae06285910726004c008844f07860efc7758ee11d9611ec250942b080e3b5c2f383fb07fa108499a84e5282e16542ce9426a857505461054298be60ff2a13d1d11cf1509636c872aa847048c08d81a0a843002c034541f84ee3e92a0ec599009e0e8a9fbc59927ed506e2cc85b8a833099c13e8261056a3aaaa0bc39f27821172a0ac10b09794d263449348a8270f3c1d947d3808207323c8c585050a073419987d30f2138ee01c80331c750936064826f04a209340e652a5852a4a92a08c6f90a0d503e2799222a81b1cbc1b094070d45502e2c2863b0396093c126c7b50f19058e0d2816283a709340e95409819218fc23054078fc621eaa02c72f0d4621eca01c7e306c91d463a887eca80318cc2ff5209890e031490453ff89061a6c32f53fd89ce0f8a9fbc04f27ed4fee03388570b6d4fe61e69168a7ef108c1d153f58b3216da9f9c76522f20f829f8d17507c14fbe0089168a7db191491843978b160e5a9d7d3af03954fae35c812ca7d309fc0e553e7806a0e2c8f18066a7cb1fc43b18068a7c711ac06f53e18cd61b229efc55b0aca17fa9eec0d104c94f6e31d8660a7b313cc23553d7893640629e9c04f27a54f5601e81f326b94f4e0fb935ca7a34b940e553cf86aa0d5c1ac81df003a09942b381e0a79b01bc04853bf809e4efa9e5c35506b208362f9807f04194f26019827723714b1e96385b6a78f00441ca53c58bc20f829e1c0110fe54f0641087f8a593160496491b8a77f46bc03453bda35e07229ddcc01088628529dcc5af00be079a9dbc5c90d8d4ed62c887f2a767010c8b753b18b0e01040e693af8f2a1fbc1c453ad80e24eae3ca876b01254ea697281cca74f16641cf53a580ea17841f153a380e2024a9d0c7510f254e7e1e185d2a73b1a64249865ea7371e4c428865aa73306640c58124a72f0f0c1c95395807a03b29c9c3c3272316341c9538f81ba19441325265808649929c6c35506b24af28fbc63b018647dc16c926f81da49bc32f538b8c8e097a9c4c06f01254e1e3b38790a4fb49f49a64a5982b229629c2c591083a0e4a9c1c599009e0e929c0c03d231f03b48c781caa6ff166490c537d895a48da9bdc4ad0782168c1dc53798cbe4dde4288792a6eb0d641a991d904794dce31d865ea6e31914911536f8d9204843634773834e1dca9b6cc131802111450a52b1a5620722967c64f259d4dae7d98289216d4da63a09228a6cf06e42a55365831e14229b1c10b024d4d860d58172a6bf00cc0f9858504fe4d76034935ba35e072a9acc04d006a01a48f18386a6af05243728504a6ab027404f802aa6a706d4974c73725d121de0dd8876a6a31a1c165534f837246229a6c67702060aca9a5c5870715187e2da861ea693045426153478ce61a8a06dc13902d9035e06d80d703414d160b9921d0276082a9a1d2a902120a44094534185e2049219dc13d067605b299fca35088630fa99ec355027a068299dc13d06314ce626e9168a66f04fc1f68506a6170824308930a98b3316451a8445187d4cd630c80ad087949ce9398658a667099c996914ca65f0c0c9978362a6630c0c997c7cd0fb54b662f482088f530cfc96c47a583f60c8410b87a50f521eac3ef821d0e0a0d8a96dc13d24694a96323866ea40704d428792028f8b0fbc0a492a506311e2e0c89267063117563c592da8ba7174c2ad85d48563040c33b81830f8a0ac23c2c78501714cb6068825ca657045426053298216130298fc1fb23f64c7c18143ef87de051c283532787ce4c8a992c1a3010a1dd2991c70f0e26) (ReplayFast.packedGroup 6 0x3804708c085146138060c68539032a14ec37d8173152137ae37d817293c3513c0cf818d032a14ec6858cfb02de340c2738deb18f233fc05e80b713c137ae685815d0df633ba6e9c581007207326dbc59523e6373a6bbc64701a20a5413147d38b0e1f4a6acd45500cd350e29c818d032a14ec941944a9a5f02dc2118a251441343e05b8a2a99bb01542ce83a2994b14f429d846d247a00742b391f2944b14f429d853f14461144512405180a21d1a3bbc82b0eed03c60788cdc9837139c23f83e281e3350c6f5853b01e21be4712840d183636dca278e1109ce11f420f8c2298371be4712858f1a8637ac0cf818d0a7614fc700944f1c22139c22a8d0f008645a49ed84751c3a0ef465280bd1ba62a2605b8423144911560c681950a7603840ac816f09ce120454440f19a8637ac0388e2d01e238946ac94531c2211549d98db70906306c01d85831b2e09fc3f38d77024234bc70e4c1ba8a638449d98db70906350c6f585850072306c6cbc40b0719306e2c294531c2218e43a84455a8a6384460d845508b20f8a697c53f0a7a306c2508dd3249634bc6a18deb06ee1d1c0268ca49ab338b4a338d0f006e14e40c681950a7635647088d970ef61fb48cd8db7083a51ae29786ff02d9365e01b943d0dfe365a6acd46b0a7a14ec1c091e708da356400a80bf04f245bc0768db70ef61fb48cd546b8a7a14ec24d84871b6e3844a34d16f002a11b2a33cd431bd6101c70040f181e200dca338d0e81e338b407894679a8638b4a298e1108fe4f6e6f5886389ce0f8e29c853b188903c66a18deb0a7a14ec68781590932218c6db837b0b0a0a241f180f11c221df48f3886d27b63562431c49902b2350c6f5840d10c6466c6ac87f128c21dfc70880c501d50fe629e853b0a7e0fe41fb80210ada11ca6a1c53d0a76350c708853f28ce0ffc010846ca8cf350c708856d2479350e6a18cdca8cb14ec29f807f0be60ffa6a1c53b0a7e4e242f384190802106c70083ff1b6e3894036807f007611f46a183870fe21db41088091016e3292252c7ed070d128e20b9462885302dc4ef4427894a128c21484272399518e29d853f07f20fdc009855d0fe5518629e853b2885517e20a838ca59b026c966545d881a056453d545b8b2249c2a2cc41b2711513641887e89837306c2fd944c9837516429e853f183638049c48aeb1bd6108c6528dd303d6492c69754598a7214f429f8c39271237ac29c853d0a760f4c626545780ca023ca2ac7670ebd5136700819f0a7214f40c6853f1872314422280bd145d5026026888aa7fb1fc43b191aca52f034c239529599ba15fc94a8cbd281251349fe8cad007e51441c587e910aa4a5c3469454996f14f429d80bf018a030c6688cb70ca211caa2ac03f28a20e2c3f8877f28aa33841438abea8ab163c33786f90c8a191c66c8cd1196e056c062827101dd4ff666e93fd0082514c66894090afe4e843b187f1071611f437c8cd8a7fb514c6688cdd281215fc670804109064ff41c554538a7a14eca23544da89a00d4639544d99ba502466e857f2899514624d848519c23344a27c6452479513613381cb0f2a1d849d0544b82da14baa23c0d308d951163a8838aa8870e048f35295a52a50260fb8c72a52b4a54a0454338512072aa16c6fb19c15026020857f07124ff63f8876327414e769ce8cc4a74314f429f8c73235a01a4662804d273b492c658529588024e2494a86ff19b14e2629d853f2623179c1fb52978afe14f429f937f198a492c8b18cb0a52b102420a8cc8a3db1cdc8f652518dca052418c524580be4a5a905c33d2469481e39d86ce8da31cd43684eeba62216da757c185252939862be939c98eb01540ea479180e210349fe43e380e203140ac840d09ce03bc3bc917910360f8c3c3c55708c11da622787910f0e1da420e92048ed331d43c380c50f2200b400987690aa218fc74b87b91d763abc73084191dad3abe1088e890bd25112730cc750f0e1e4473081591d5d39962d183b69cc301c463a802d0ed2155c3c8840101261d948bc83e309ce3aba3dcc21528591da663a8787018a1e44200802d1cc23b5c03887b91d760a0c10a8157012603bc3bd87688f7331d47328e891cc23b5c3c380c50f2200b400a8013083a3bac777815909ce1ee40774eeb84ce09d474b830504c63ade2b6820a9ccb31d47308ed70f0e1e44200802d04223994757c41d1ddd3996062815909ce4e24230881b0ec9398620c879098eb1e1c0628791005a004c31c8419083a0a24730815918ea465c3bc877b0f6a1e4c41e821504223abc74085e904160bec18282511d1d398614484870c720314076920b0ef2085410887b51d6e3a142f4820b05f60c141288e9498eb121c31c80c502b2139c8cb87b988c2206c3bc47878f2210740218e670f22010c731847f0c7216141c78401005a004c0088379089e106472e8e5b00e2139c63a8e6107c620143dc88210f0e116c2ca849f077239642118bfd180a10dc38c85009cc318e42eb85e11c9e082c17d83051ca209dc06482512812208c3de4c759caa481c928479180863bac73380430b220e4c0168013274211e423f8e611cc60ef41e18e591cca166463a8e4f0dfe395410a8585050a07343c788550bd2082c96c85ff05f6088430e8791248a07b42db4c75808611e473083bd1cb20f0c732859908fe))) (q (q (ReplayFast.packedGroup 6 0x4c5a129d313071105460fa827b153102d605980f10a7e33ec1ce8071016a0544679857f0076102c1c487e70e921ed48bc8cff08460e8c66e83e10016011c67185570bae1784673822110fe077c17d82a904a633a418282b519de33ac10a81f515490f6629c818d032a14eca3541558dfa350a0a8ccff080e108c20e85390a7e307a05ac0b30336063467b80b519e6164420e8151077a049a0a8c53d0a7e4f1c1da40b599f633dc078840b0afe14fc29e924b19c633fc63c80b7281102ce078853d0a7e115c0598d0b19f634542be80b519e600ec24a945f0fe21d8c0a8815519ee492c6718c79009a07c403441559a2a342c67984950afa00eca2f87e722f2103403884c502aa0f7c2118cfe82ab0e7424a857d0076517c3f688510fce1d241bb8c5d0a7a14c429d84e709d2340c1c091e719d218ec0aa868f0d2a1e242ec83d9109a20b444184a70952014c1d148838a7214f429f8c38873b14f429f859b0b32338c9258cf682ab18ec32c41519a2a342c679849501e21c5429c87211a0e1b1c34c8c4a816b345407887150a721c8405a8d070d8e1a6450940b5816a340c273819f031a14ec67f815118f202f4441415199fe067c0c6853b0a7e0ef467b8c79017a2a2205ac07106ee14f429d923d08da159c05f801d23e631e467b8cff005e108c027874b0fea5072059c457033e14e40c6853f073a02cca2980b502a2055461183bd017a389422b839d016602d40a8815518462d4c23f8c1a98471c543908d0f24ad306e702819f031a0ef46eb80bd1952289621180b714492d4e22b839d016a139c0a88c2302ab514c38a87210a761b1c0aa8b5309ce11d46234b538a723854509c48b1895055629d8e211c1211fc6974151873a115c05980b528a605440aa4883816e284a0aac5390a7605547108e1508ea38020aac0f10d32306c70441518d1a514c078819f0a7214f40c6853b0a7e138c09083bd017a054470a8ca91c0a375c2738a8882a314ec29f869b1ae235bc6b4847f09ce108c61940b581e237bc0a880b50d361a646b581211bc5054638a872126dd02d66f794531bbe11fc29c8c4a81670e7422b80f116a6514c94b83730afe00ec20a80b3016a377c6f7847d0c720e343f387890a7a14fc2cd85991a46492c6df40b5882a00ec078857f06e6514c29e853f02a2385405a849511061fc43b181f7235a371c92593591a4d054620a803b08fa1e443ff838c816b514c64b40b3873a115c5a9929701e2514c2a981551bbe385403885d90bba325ca2980b3016e37ca059c415092a02cc01d857f071a1fc43b680b50fd221546368531011e05440fb946727ce1a3c34a804b239902ce2bf8049016505561ce845716a638b494b40b3816607dc9f340b5882a00ec0aa80b5011d519e2bf81f70b714a5e0788da11b764a5c34d81211acd512e29e853f0b361664a1acd1f24963672a09c155016a4f6e6ac808ea52f36eca298dab08fe139c611c7150e42343c6114b53873a115c07887150e421b1c5a98da11b7636bc34c848b1846139c6f5d4531b55308e29d8c4696a71c8422b87150d8e0e74078857f007637aca2f87e70e92308c5a98699252e326c0f8804d27ce02dc6fb529781e234ac6f18c9b283a108c6fb4d2b8a7a14fc695924b1b95308e078803b0afe37aca2f8def0fe21d8c94b8c230ace4f6c65481f723594f6e29e853f2826375a94bc5390a763854700c4e7188937ae24a84891c4136de29e853f1a66492c6eb4b5396a637bc710848928a614ec70a8d2f89ce311a611c53d0a764a5a5a9c539092a312a22cc0d104c50e7622b80391c52514c706863901e215f46f3807116a6516c6d98483081614f429d853f1842308c60c838d08b20f641ce87e696a72d4c7144d0f82421b225a9d4531c1a379c0cf818d0a7e2d4c6d980430b2245a46fd8d0f1c320ef405e8d2e9a1f11e46874b538706107a4f0cd2d2496373a22bc0f113c237ac9ed8e011b66107c22b439da2f20ddc1ce83e088af102c01d80f10afe513c706807106ee14f429d853f16a630846118c19071a115c22c83d90fce0e763a38789008e0e746db4b538816513c7068d950a7a14ec5a9845116a1365610a86fb1b2938069ed8071289e1c6c206841f289615fc01d94351c020e243f8876d28aa024c10a86fb1b1d515629c853b0a1e30aa700c40d1c0150d623e9434a8971034a2785390a7636ac2738c2aa7b7513c6ef8de71b4238b620a847d083e380629c8c249bd7513c7008e2d1bd638346878dfb033e14e429e818d0a7602f465080b727b628c2687cdfb033e14e40c680bd1a1e32826f5d2830802513c078819f0a720634a2a8df31bd602f46878c969bd737cc038819f0a7a063429f8deb0846371c9258d27017a325c02681f1005e02dc033944b0ebe143c3b3808e9bd714e40c681950a7614fc61d850f1bd62a1aa2ac4e710c611d46fb9455016e326aa2ac19f031a02f4a25c5390a7628c2716c19f0a7206346ef8de31bce376c23a80bd1a1e3242700d44f033e14e40c680bd1c5a377c6ed8c911c0202dc51585390a7a4f6e2288a2e9c5b067c0c680bd0b26010c8b483bd289e14fc7168e0d1bf634be6508d2f1b9d38b60cf818d017a164c0219169077a513c29c853f1c02139c712cdf3192e371c05b8e1d8846289a700ce010a7214ec5b24e01833e063405e85390a76) (ReplayFast.packedGroup 6 0x165e5d085970902325c6f981f70066013c034875b0e9250742118ddf0eff1064a314597808e14e429d8e0d194237ec2c081f7009e1dfc3ad87630e922164a0e83a50b6e1144220859718552e861bd853d0a7614fc8f3944f08da48f4010856d07fe318424c8ca91ac237bc702858103ee00cc13a84231742072a630ce29194237ec6f38d5703ee108c9e48ba1a83a1fee3fd8794944b12342408e088eff328401891ac8b2f067c0c68ca11c1a106466c8de71bf602f451240498b6601245d040eb8a7a14fca1a40498a7a14fc7008d2b009203ac69a8487090a12046db85972496347c1de859327de0ed22cbcd9d1b9e0e7620e815481d714f429d944f08da48f46db8015003a159c24c849b23e6373c8b78d9c80930124646803303ee16041ce918e8093031406180eb1a6a1944024439d85120a0c6db86fb073912ae15a82f8873b14f429f8dbe81d31e543be80e881d714f429d80bf018a11cc69a404b890e197a023c59b0b32323402384c50336063492f8d20808f16642cd85b31a56343c71285990b36011c6358db6809314f429f8d42808f16642cd8d2b1a1e04841ce8047289600d463085970a9a1554298944f1a6a1214062838b0fce1fc440d877f0ec6117c23080eb026a07dc03580690346012c02487770955011e02385990b363314673827d1a4316642cd85b3174133162d98e250b2a364402382670b32166c6358db70d7a164c337864704ea353a635c289008f16642cd85b31a1e011c6958c8d1c4a16642cd8cc51b6e16540238d2b18d6512c6c88d211a1e15342aa853d0a7600c468b878d0f2a1ed43be91a51b8634d490c846c9b87031424380ec9b2314f429f83bd0765345e0fb81ca998b1664635944b0b36011c6958d0f0d7a495c1de8dc3191a07dc6624c6b8b32166c7168c6b093612146c88db698d738b42cc859b0a9a14f429f8c6b2496406468b946124fe34d2635ce2d007e153468785990b3631ac6db838b0fce1ed42aa85951a42469480c8d4f0c8e0a3c1309219803a07928d2c2a9056a353c061824e98d738b42a68555007e5112630c53d0a7e31ac9258c609c5b16642cd80471a56343c2d98e2582420f5a6b5d3770395011e2cc859b008e36dc34c84c50e4216cc38a86c71ad62bf40fb8c8c9c0313140708dd38336063409340478b32166c0238d91a89e34d2023cd910b36166464685931ad613142a685950b6600cc0fb81cb0f2a1df43b08069008e002c9ca83d700864fe26dfcd832496346a6c8d44b1ad6343c2a685b3098a49fc1eb829b079e2e426b5c5990b3635ac6c88db69ad716642cd85b308f2124c6b58d349b2316642cd85b3289e34d423d8ba09ad7514c1eb4d439a9e492c68b4cc5877a166c2cc8c8d006215340e58cc50f2a02dc3b0806a9a6b14f429f8d272496371a697c5b31091343e2cd85990b66343c5d0c08f1741343e0709242808f47cc0238068991b14f429f8c8d249631ea673c53d0a7e35a49258d18974314f429f939c910f01049e8484990920f5c047888719b1212604788491741218e431826904f63522431cd6304de3512424c3d728a6163c04780f100864a0c20c8ccd22d233246688863077a31cc6628033009e108c0fb8849274231f63b187fc98db11f4204941690c7335423a886298bb01349ae4c478792138a5d0d29519810f5e0478cac87ab14ec29f83d707aa2e8260dc3bd22d1221e94a93b31981220e109815d01251a5631c865e81670134443408f807203c42c080b328ca14ec29f93890bce100420c83ff00da1a54108821519ce34e469d83890fe21db4441814d011e02dc63e488381e24e2420085810832519469c83890fe21e5c69a853b0a7e179c1ff80210026306c44180fc983714ec29f85e707fe0084009829701f91a5605993890832100401c80f10b02306c3f883890d2a369a60dc53b016614fc2f383ff004201b400993890802516401c80f10b021db43cb8093012207246e980b5029a02c40fa82671836308c650815d1909308e1b392f6983703f467546958a7602cc29f85e707fe01b49c48419007203c434a876b0f2a02d46444695880200e40488c1b0bf61a5260dc5390a7e2d4e2228b5a8d2b14e45b4468f842a0a146e9438d884633720a8c59b009a07c40ea40b58b024692059c0b50166054401c86f9042a1a3c078858128a60e3434a8a138dfe366234ac7ed10a203c434a86ff0fd2215429e853f1426070c5a9937f1b06492c68d859b24312d4e34c8a8982423642509c7f10f2e46e40fb8c848d2b03c42c094530dfe363c34a8d629107099c8dc81f503ee3202347d3b3042a1bfc6bf41518166054405a44578bd2082a0a8d4530df200e40788581276605446dd838d0fe21e5c0e481f71951054601c80f10b02054422b838d0fe21e5c6e9828504ee1bfc6a4445781e216040a893b31b4236aca258d4d06ee032431f82771ba61e343da878904a2175c2f082fb1a7221fc68f81ed08ad0e361c6868f1bbe120c6f7438d9b2e0e342088dda8d2b18e413f93fe8d1f102c1c4415181e2054422b84a783da07dc63d4151a766054422b81f503ee3204146871b032a0ad499686ff0631115e29c8aac82a314fc29e924b0e2a06342f4822110fe4b64182806d0036077c15a825506e208f4058845703ea05445528d871b16108c6c14457807216046b38d6b0816)) (q (ReplayFast.packedGroup 6 0xdf425d4921923e24842bc425784ae4aa2413c08b104d51a609f816ea8cf148c283546380ee0822a2fd2310a114936278880d24995156284818f09854a6e293929aa8970c14103543d810e2922a1ac021003a02baa0fc4cf0a95505e08a82caa81706ec97444a9820612a29ffc2ed0d914ff6027938318fb31f403353f99ee21a6c7b953e786720d0c13150af88a242ba3a5c75d0e954f562838501028648c29adc51f0a0d0ace3e082b280c74d6c03153d38b324b2242bc04f10ae4fd29e8c149028211c29e4c033016a013c8d853a1822a0b229cec04103954e1e020938698eb167463a539581ae11c29c3d2b10f754dfe01c93cd270e07229bbc6c50ba54dbe18282a2a6bb016c0f2535985ee174a9a1d1a105954d0602f91d0a66f478c035531780b64c5a995c361280e1a92993c75b00cd4c5e15d81e4a6271f743e0934ca61f0344130485790ae019a969c03500ce478c435487590ea217a116c22d0c354b060d5816ca57f18ec06182509dd73bac1c4400d81de00340495171803608221b9c37322e1093631f824ca3ef0a048fb42b18a6a0ac2087d23d021d220e0378882a56f09dca0547b980721ee294bc27d27a94a5617493428f8b1b943e2488986b22222949c48f232134be2cf8d2e998b03646624d178b02345a3c3c03d0f0d365e01d8d968da30d5436852858a5a516a93fc0372879497e01d945ea4af06cc9a0524d81364b4a278c13709e11eee2c387ba816b00cc05a52198a26515271dc0411c7506be0d792848a4b149499b51f38a464a4a8f3c1b5256d469605191c28e3b1ce438e51598a7645628c8c5830715463e27983fca033033407e4e2d83564c3a700c3eb014e10e26e1c689265536fe2cf85a10e553646323828f0cdd148629092be9b0f04fc2824d4f8e3e1c6432986089a8717ac1ff4d2f8bc616242bc4d278b4e0eda692c0590341348e0d5809f0341348606184549a1f343c13a828920e9343ea0f8fee99cf48ec8a481e4998b06540c98cb1a59e098a646c1bd06fa16bc8e94c7f8a6a314a635c6110af1318628e83e7264e2efe2a481850312141c38c879e885b0264222860308592e8603e84f907f9296639986c690f31b6c12a833d062e063c1614859835a0dc21eac47b092612441ea8dba904f069496040e58b66039442447bb80820e2224ec28f04c110a606280c31aa9039607080e51ba50f56a278daa81cb16cc424842907aa1604a278dab01ca031401e8cc10f721bec6bf4455807a46440e544299a5e115401880e50852513c24e8df3018a160466687b90df6362a24ec0e50092067c0c680bd0f76108c3bf849d19911eee29c853f18691a8e270866e88ab16cc22a808f18e51156a278c9718e61a8c0aa946308a91a8e20e841918e611566508455192112ae29c8af8893b02dc4f74429885207d435180e5093a03840c6819503ee31cc64083670d7a0a6425586fd18fe05bc650827514b11a8e2d9808f07ae048465c449d81ca16040fb803d289e325c062885887ab0f5424e86a30b66212401a80490afe1eea351c57f0b6631cc04780370f0e0394972449d83ea0f561ea857f085216cc41386a30d7a04841eb80e5018a21e424e8a6303ee09d463f449d8532127243cc5b30d4604841eb803f0afe03941ea80c5104e07dc42ccc850f7231ca351c5b31972023c01b857f01ca1a8c1ea482787aa15fc2d98041104e32e404780e50d4703143dc86a2904f01042bf85b302420f5c072838b0fe21e5c0e58283104e1bec6424827808215fc02485b302420f5c3ddc0e527fa0e2a1eac57f289e10a42d98cd1011e00dc072838b0fe21e5c3dd8d710d7a209c2d9808f006e0f540e54827a89e07dc64b47bb8b66023c01b857f01ca0e2c3f8879703ea00dc3c3c27d03950f56133827507aa3552351c6fb1ac5156613a82831a910f5638d81950c8e0ad4255826104be0d9c00e83d4893b0d9c25544298b66127402480e50852347c2bf804107161fc43b18c7b094e46b2251c4e70f0e1e42214c5591a4e039407080490a7614fc69284291a46108c61984e708a634b2214cd2518f603840cf818d032a128c696816f196202f40ac84288ab3039407085590092066c29e87210a7614fc1c0844f23ce0b2c692923d08da490c2b68021059a0ffc691842318622efc33b810324fa12a22cbc53d0a7648f4236855f002a45a22acc19b031a16cc262925f093b023c6584453883a0f621edc36705f10f560ef839d84420c62072c0e5073a0f5414183db289e125c2428e0d0dfa363a1edd44f1b5635fc24086fd1b650f561ce803d0b02039402483d527a632221ead44f007a160424293d3192d0e962208af4873b00f40728049008e14f429d853f073a36ec14484871b5611b491e80bf004218dc2b683ff1b420e94644439d807a160407280e100920dd4023853d0a7614fc24d8497249a38a4699838123ce11b491e8d61017e008400e85670c6e15b413a83ff1bde0e7412782a903c90e962c08375009e345c3c687490e8e1e241ed941c873b1ef43dd87ef0ab20e241ea86ff05490396024853d0a76165ca3480e5192e121c1ce8ca881cb03848a284a30706013c2858375008e16040fb91ad245e1d6c3b1875d0e9221643c7941d074a16dc68b84c70ce61cb4144828304fa0394351874710f2209c24e84530f120f6c6f786fd1b0d) (ReplayFast.packedGroup 6 0x1a04395864d098555461448454aa9f16940f2554d8c86190439554ad834e1cbca5683649aeb1b6c18d421f834e0c841b1409b8136087a6b9cd751ae60682aa5c5890b95552633d86790af1551e39d92690cf2199436446258c061114312554585de43faaa1c3a72356065c21e5541899e0e9c1e6553f8dfe05baa9ec02307f954ee05181ab017954e63328a58a0b3416413b90beaa6f19f426055358b1a45a2a99c5e707fd51c61d994712a6316ac395552f9b7e172aa96d20f02dd54ae2c891688a8f1cf426f8546aa5303dc0798359014a068409d92a2972f06f41194b8f972e28142228b8eaa4f069c1b1552582120492074c03d01d2072a9a1c64508d544fe89f9100a65f2424485802aa50f21dc123434186820bc442c417b822a370c8c98be5268505e619081fb0e6218140bc821d02f605fc99741798f5a1eac3e687d9060605e4943552381ca03c2a6ec1b509be51de39e9188a8270bdc178866ea7434d64123535b8b1215942f291f10b9908b62f6822ca6831b649ad43618c560d8212dc6e504b54a4e01a92929a2f00cc68b52db8e7a51da12bc68304ad4a6e36c929a9ce71a249d04be58b5e4d02292c6e10a492ef619f92da884f14dc2134bb3805e504a564cac9177a2ecc5f24bbd85aa0b845de4bb385b22eca5ddce7317632eec16c82e117612f7ea6e8c1497772eec16a8bdeaa430a7c37d82a2a9c718aca71551f8b6a304aa8ec6ff0df20a9a81ccf2f042240e2a8dc415081e3cbaa6ed4dd180d54661a1823e939327044e484511371545e0f68f70aa2b3d1c1089046aa27486c20f47eb8a2a210c3f5551188123d7aa87c511188954361089040a75f161c02093aeaa17121c7a85509842a083c78181ed1e3544fe89f84851ffd541e10782151e254ea602093a89e133c240f68f54aa0b160c01f849b24eb49d433143a596120e9457754f18c5a53c2a7ac1b9025d40aea7a81f703d640aaa81d01103d63ad2739cad315ca0b5c5634ad584aa48fa116c5a904592b265798ad505ae2b225e5cee903da39ca530ca6117950a3e147829b241e482aa80c0a1017953fe5698aa1065e28e2a7ed479150d4f1603a93c4a27b11ec246913c9fe7124c24584791fe553ee17e8a449e0708541078f02a0873d0c1089042849b0bf412654f9841e38caa7bd25b284d53d673a81ed1dd953c638e94f09e1f07ac78754f3836e0d0c91954f1a9d608faa77c59128dd38c671881ed1c9153b60f58f8aa9d702848da52e58fa6161c02092e49f6b3eb47de84831f6953a617082d9164d539e062848514c542ee15382b50549403e24191ba9cef403c85d81f503d239da85dd0bb1d51403e0f981f703d6403aa66c5a90452474285dc1ed1cd5425e2cd8ec183da4b2275fcebf0936121485d4ebfa13a121c84b4e579d7e395c72f84831ccd3afe75f849b090a3b9a75fcec1090e3afa743c1eb299939a674381ed1cd1404e31c86609cdb404c75c81ed1cd9404e0f581f72025539614d812697a30c845e854e38b3e53862c485cea9bf07dc03154dd898e3032a6dcadb15c6110456e500d9d4a07ac80654d9a5c6138aa63d4c717ed535e17a86caa03b3b6c0f5901ca9a7535c0f994d2a9af402c0f58ea0a9ab42d480581f11d414bc6a6792f0a9a707a473754d1a44228e2801c1f703d6400aa67c1f703d64082a66c04d00c700cc031533790d600d499b54cb807e126c8dd54a78ca2529a035c03300d52f2e5e58a689793013c026901a94bf297c5328b3706522f228eac7ab25992f2e5e5832916712cc626b91d494bf297c19783231661297e524832114bd1f3e3e787b12599532606b846ca98f452c6094fd59fe6120c7ea54c58f321e348dc54c3884625f2a60c58126fd4e1e398836490eb161c9c3462190ea1882530d47914c20c8452648658e6218844329286a8f30cbc1918b32a6ff08449bf5235a47e51e491a50d3830e065c05e50cda19a103c20290c6a19b434c20190cca97f0df41bd83c6a97b099415254bb89a64622854c40b215102060c781970102456aa5cc3d31ebd46868d09348a96f01540eb54b5810e14447a254b38cce0a923e1c7b10f8552c6286884ea95f110c61e54ada80e4d1aa55c2831fdd52a685a8699216d44b6858912f0d3644b282acfab04ea415298ec4d72639529e06e8470a94b03e491c548f84aa523c18b54a3830a15229ded3bd00d1515638c871f28a9528685b8fb3050e421aa4fc26f20e9527682f827721b5526e2d383baa923028c21c532b8e5e4caa393c05b0e4d51c62d383b284e309c482e52e7a1223eac13c905498db4454878912318da44aa1b0c58928e1057e0d2832d06c24b9c0af47278e4e1c643928713292152662f68208a92f0f241e784d70775525603d81a0a927135c9945491a476079aa3ed15b28fa00aaa47c18f058d52362959368a91717b41035489905a1f82a43c75702a1480e1969202a90b137c9b35483921624242bc5481863e2a72a3fc59f0b9d0d860d2832d06c151f607a812484af0ba412b52ff8ace15b430d484f8a6e13c4369884e84b7096c97f547ba8f6290c1918b18a8f70cb418f8a44a8f30514104547789b64d3aa3ac1bd03820b12427c83b109d51ce2cf85cca8e3167c2e5546f8bc617fa8d8c033236202d2635c61518d551b632b80e7010e3c02089c4bf0976044c1db546b8702)))) (q (q (q (ReplayFast.packedGroup 6 0x1174299853126f21a3c1088d7d1a6e06fc2f494370dfe18b431a86ed1b621cac20985ab0a2a15e423f95551b5111362d98373285e49fc6be821516a2101c6cf85e7089a17fa93fd3e91a6e084493f53e98a6e4fa2a17c37308ba14dc9bc868f042235f469b93e9a86e1bfc30e8db1082611229bcc68f1afa16cc93fcb510dfe104c6d84e2b8a6e14cc03a85e107c936e629b85330a6a31341d38c3a9acb17fc30687350db21cac340942e86e716441b94c41906a13322bdc535287d01ae05b806a86e711741b98c411b72157c2c48db5197e101c6cf86ff1afa1a3c3c687950e9220dc9d393791b3636b47158da90b1236d46be868f0f2a1df43c98851050a15ec31c927f0cb633c434d81211ac9113630e85370f2a205c3f2844c9b7331041b9845d197e1bfc6be85891b6a14dc3478795102e1f942254b518a6e14d45a88b3d16aa36e45a653a983ea4fa29bcc5350d321324249847919e2503c6d44c4186e631042c48db4899720c42654c4186e636c422e8c41242b104c65f4d3f8d3609fc96491b90aaa4de2620cdb10a6614d46208dad0d32122c2648ce599ca20ca620cdb10a6614d46208da90c7211fc22d881f19cb210c28a4c419b62339469f8c4124291fee3fd93a69883157c29b853518824e9c6cd84ad186211aa620c537188148562999579095a366c6f6d3a72b221fe26c0d57917e6133c6124d3f99ca367c65f841f1c2655e440084ad0fea4e9c6cd4ce58abe36c429b849919e24df46cd93a718831fdc409844b197e1f9605b8c8686e7117462087e506e530c61f38c3086e715ec672840f00820dcc6c08d3f1c2d360629a848f0d3236041c54d3f8af6010466f8e0b0abe4df4684849b05120e2c3f887971a2e327a1b9c0411b9a16649d3874906e607dc64f4ce58a6e14cc3dd87e70fd21d248bc8811274e11246f683d11c260f7c1ee800300da01d42ab8cc30af6337c6c68cd3199e157c2ae937d095a11ac944820b1a7e339424a8289275e16d48dd4ded8a6637b4aab8dcc9bdb15ec6c693a92ae6334c6f6804119be333a6f6c44f0af636342af921510d61fc43cb8ded2afb0a2468b55798a6a3082ab9c5331bca555e3dd87eb892a1faa9d4c57b1b1a14dc29a803b19be0e243f687e9108a204422580b7289a4ea490a84ad1bca107c24a8c20a75314cc9d48e0aa89b14cc70b93a9892a145290ac4ad0abe156c29a846b246200741dd83e71842125464f4e2b89e612b42354d8d8a6a123c34c83851b0351342644bf5890637b23f2cc4108ba36043f2840308021bfc5fa4d858f2a1d840354bf5998e15ec0208cdf0abe333c65d84f3050a488ca148cab1966083c24d93a88fcb15ec0208cdf0aba0e243f387f10e9245e43cb93a71b1a1bfc5fa87e5196601fc6c24e27899e47aa6c6c6ff198e14dc29983df00da01d46c2ccbb19660a141048221275e07b46574d818af6010466f841107121f9c3f8874922f21e5c9d3868f1c262fd437f8d8497eb106c37f85370a6614d46c68d8109e62fd460e83a7184d387e37f8c829c2714dc299958c988311742c48c409bdb333c6558cc326fa334a620c57b0a66328c6208e23081e12543f5886a988315ec01a8cdf1c1e157c61992231a1a126c6024c338a6e14cc2798de9080621ac3f3917907be01c466d4c058a6e14cc29a8c05186631046228db9874e133c1e24d138432090266fc48307164854653c5330a6a18e422d4595803a48c222ec59508ba55cc6dc445d8b2a55fc6898ca70b1a337c2098ded1c4e384caab845d1c3d37563a483a0994f329c2c8859508020e4a653cca71c5655fc68995791c26117470f83bd2b1637543fe804f0ec6337c0fb80b72add117629a847b0996117440d882eaaf3164466f8ded8b2a100420384131bda389c6bcc5e7231e004c3f94d318bce463a2cacca70a6e55f42ca8d7903e620643b1957900d51656ac08db90a6e14cc65385951c56563c407874922f24e9c6ea8cdf1a621064ac68dec9a6307dc29b853515b62b9c1d38aea8b2b56046dc858d2afe344c65380310a6e16543fe87f90fee1d8c41a88132b2e112430e85d3249e0efc6988dd503d646b22cacca72b0236e429b85352b0656046dc858d0a6e14d42ca861d0892205441a959724aa174469885a3236e3752acbc5350d1a1b142668e1e8b2b16542e785a31ba94e9e29b8535274d56560fa8786ab2720d42655591908a1452601c4ad1805165629b8535073e16542e7558d80e20f7aac4c1590a2d11762998535018a1172ac1c3bf2b1155feac1957f1bda5634407958f8a6e337c22580b7194d563629b853322f20f7c0388cdeab1714d41de8ca727063752ac4cdd52b0f013c1d0557faafe36e4ac2c0430b2210643f95583880255fca2d8db8aaff329c29b95732afd560665385372aff1eec3f488112afb55e4225557b8c7e118aabcc0b719bd55de2c39575806a4f969f28388aae7104466f55718c7e093aab7c02f00cd55b620c91caaad70efc20b9490aad31364a9b51e58c1a479496c5567888a2e8a9ddd3bb17ed559628f8876aac719943348c6aaabb0d5c33f872aa85301fca1445c580be55722a2c1b50a8916fe2e285bf0af1558633e86c8aabf1d043068549031210f28a4d14903cd50f6044943caabb16bc1db555b8d0a1302aacd2cf04bd555e20e9396aaab1934324872aaaa7) (ReplayFast.packedGroup 6 0x106c26984f3089a0fcc1cc824c87e7113422e8373000613cc22584f918d236d427b85e706fe14c41f98463130a15041bf851522be130c2d1842f230a172a2a0cc6906e614c400b8d6489f349c49cb8e0f090e3432231c3a709aa000c1b9845d0a6e14cc29a8db51b52366c31c8c87009e0e843fc882108c603246a581c10a2a130c0cb947308790e662f3837f00060dcc29b83fb134e30f4009914b088e0e645138db50782145486984c2889b135c22584f909ee13cc2f3800306e611741c98db51b52121c678844d18d20dfc26c811f22e610c4a6c89850a291136634837f0a6e14c44d385152331112e225844c8a2b16843408578889b135c603444b89ee000c1b98531099e150426883931b6a31a46df85d0849b14dc28f8c1e80db12b4279918f0ada11aa02cc22117c9000e2bd806d049a100422e857d0a6e14cc02c841f0a2a1134330844b274e1fdc3a488030fce0e24001803b07be331a330c45d0afa10042418661095a11742be84010906198424d87e508921d3465547e588ba126c67c874d81a6148c2364661999e11246ee4515849a01b402c84010a2a113665f8d9f1c262004408844d190d1456126806d00b2107c2bd840108ba15f42d98535070a1f9c3a4881b274e329c2258515199e12b4602851f188514561c287e910221f9c8bc88128897330c2248dbc80b315ec036824d08ba0164225845d0afa10041c287e91022106c3fd840108ba15f41c287ed108a14cc28a444b88ba0934036857b00b2106c20085b30a6e14d465f8db10896366c643844d101e206c6538da9095a30c4602444b8a6637b202cc401083619846d8847f1b52126467880d3197e14dc29a87e50896203c3a493a71b3612b49be846d0ace0f9c5118c39037202f402c83ba8cc315f424a8cd700760e243f488110ff515ee036824d08021174330841b0af61d346d684951c2d1d362be8d8d091636c2330c4010afa14d433086991b1a32fc6cf8e13188220122bdc06d049a100422e857d083615ec6d683850fda2114a26457b849a106c036840108ba15f42998d8d0af633946d846619b5a334c2248de080db0934200874d083a10640368cd31bc2384c4008811089a3262036c37308ba1984036880f0e9245e43fa8e1319ae126440c47f58a6a37946478499270633e46de8043183501b61b9866108ba1fec24c806d10021fd440c844d18ee010c8b483bd274e322a40cc53518e232ac9c180431836330a036c5370a66204c6638c7119560f7c715804300da32cc8b483bd19864e9c96c94190ffa0864a438cae8ff7335c2268c9e8cc30dcc22e87fb194e207440f88111006210c3308813889a384c64747fb8a6a204c66787fb19864e9c3fc88450cc1204e29a88131c263774647844d101e1d249c187fb1b79204e4028801108a20442268c9f0a6614d428b815918ee010c8b4933909ae310a226c53708991fee1de8c028e9b0934200841d0832117429b874d0916335c6f28e131002204422580b7193d1d3622e85370af620bc41991791026210c22586611c2602dc64746618a66145466b424d88ba15f41b9824d0cc21fec3f9945b005a334c6558c71051207dc34c84930e9a01a400593808ff70934a2d85b3049a19843fd881906e611743f98baf002621b42038a2d17ea02dc0448c9918ee15ec41e879710712fd629a8bf5074e310ca7a8a2897eb14dc61a8a21284e4b6c6f08699186d28b6203801316a202dc51694271bc2124c67c4a2d904a14d41d38a2d23d228ba516c5330a6a53d428f8a2c96a332642498c7690db1174299853516a230a4610886d184d2d4629b8533074e307c60c8c1d10db147c412cd090926385a40cc45d0a6e14d42098baf102e309461095411831205e24584991a091ffe2f385788ff719842d983730d1f0f341c9466186e611743ff87f3175e516c01683bd0d1e209424384990cc11a3e6558c7119861fecabe4661975e0ef41b987f30026516c22e881928b60dcc3f9802d175e0ef4412845d0a6e0a2434793a70cc255f405b8795102e112a347c7fd0f2e1a3c68b8e1f193d209629a8c7719ea07dc05b93fc9033209420393a70ffa1e5c4368d091a0234c467c47ff86e611743ff87f3002600b40218d81175e0ef440c8ca7104a4e9c3fe87630f2e21b46558c77016e013c8d3486daafa20f464f8c71042a387a412cdcd198637142038d311b792066412881d0f2e1fd49d386612afa33d23ffc3730fe6117402187ff1b02104c638957d0f1a2ebc3a483bd274e330a3ffccab08263602330c393077a322a226c0b708950936126844c889300ec70987ff0711093622e857d06e61124208840f080614c46638c5b19ae179c2ff87350dfe1bac65d8819049a1984411c62d0e55198631b86490c96333c65a848304e6329c330882310d9206639a8c5b0a6214d4305872b0b561a1440c843d00f20ff48c7851f199e120c62148198a6e14d41fb88158a3e30e2126c37f179a15e465980230382463c65a8ccf0082083c12644498b660dcc22e85370a6a2d4440a844b089202c430e85ff28de175c2b685e717ea20640428a0f14ee4c3453d4bf58a66488494d8c2a903315f46c685370a66331c1ee880122f21fd43f393a723362fd41c248158afa20443f4838910d600ec638444d997e11344078749274e366c1be8815108a20643cb8c6906e6)) (q (ReplayFast.packedGroup 6 0x11e41d783ad139a383a1f6c373096e14dc4d489a70a6a30e42a083e9049a11745df846517fe15e44e683ed27852ffe29a8537204a30e25dfc541096e0efc29b853518720934a0a49cd88ce1194279857907ea00ac0218817104912de29b83e9049a117461a84b7101f203c247848b08f236c42798da8901f36b424184951c0e13cc70b468185ea04aa25bc24d101e14dc1b983e90a820f3c1e385a30a6a30e44d489a70d0211942bc84b5096e14c42fb8c1f024e062c0d88bbe901f14dc4d48541049a0f1c1e785a3134e0dcc29a8c3907d21a042328579096a12dc2338531101e004c0a3929b0bee2a1c07e8c1f0e3a2f9c4e68bf505d22b3414b8b35241651e46334bf58a6e14c4096922b03162efe5138881088e30f24e6c73329ad203e29a853718720fa43408467134e26a42a0824d078e0ebc01580fb17462d6c0e18af48d0314dc22e8373049a0fa42a083cf078e168c29a8c39075e30d44d389a907e6203c284818f028e050c25f802b0cfa30fc32b80fb1745150629b85411801044e2328681022515061f4824d06e627341c0854108ca26146358a2d096a0ec42bc83f10f3e06440ce80a3142a2efc609844723e62fda5dfc531110128b66358437087a0fc40cb955b0af1273629a8c0d07d2093425d89cd0e3e288e38c842f26ca12fa4e6c10b049a12ec1d8837d07d20dcc25f87170d0211343cf83f1130a15e2226c191086214221f4c24d0a6e14cc29a83e91026313461d844d097712f425d81970e3e10f2436c1b50a9520cea9e85789027093439347e9810e058a1f4c24d07d21c9e39b91ee87d314cc6088533188a14cc29b8c3b1b724cd45bc824d0a6a31346e18bc506e611741f48c2b0fd231542238a312922028c21e871f0bd613041fe872700261fcc58281d11a52123c68e47e99b7214dc2998c3b0c1a470c21b807909ef179c1fe43e98a6614dc61d8db90a6a31344e283811c020fa48af838f078d0fa6aad91ab0e3e1a0421b83e90af1093629b85330a6a093427b87e9189a30ec21d8813095a10dca48860d0481204e12684f70a6e14cc3f48c3b0a6a313422687f4901f203c6d4849b1a01203e24188328feb10dc21c871f032e130a3f4c24d0006117440987f5101e1fa4421c43708721c640c88508901f204c126880f086e0934409880f103e52441c084f706e61834291883d08ca31ac4e688af088e265241ec535107a3142407c7f5101e000c22e83c1077a36d46518583092a30cc711483d8a6a524440f8801945e148c2238c288feb204c12684f70fea20f41c083730a822614400483d8a6a10dc2568c0c8feb204c12687f50f3e064441cc6d90a111fd6409824d09ee206400183730c1a148c1c98bf728fe1fd2419c48719e1207e21b84390e324c6240cc5010a061c64990481582924aaa409c53709ee14d461c84d70a6e3002407c4f70a6a310c27b824d06e6203c60348118a663112407c5370a6630d44da8c45136e0e9c2bd94551003119463547fb8a6a310a27bc4dd09ed1b7639b86dc8feb37a42018db489ef134c3fa851f09ed1fd626985330a6a302c12687f526462efa3fac4d30dc314dc29a8bfe8dbb147ca5193408af710dc3cf84ad076206441f9850889f3515421b43f38dba1b842bc43998c1a1e7a126c4f909a60e64126800308ba0fcc711857b1b6a103c24a8c248af70fcc0018cdb049a000c1f98e2307320dcc22e8413184a1fcc24c80431a190fce1cc8373272e0e642bd824d08ba0fcc3fa85370732307c2998c2b132a13e4126837f06e611742568465184a31ac24a843d19ae028c8fc8c9e8feb309424184951c150fce1bf839909f215ec29b8c1f0a6630ac1f88c690a6e307c2998c2b132a0dcc1f9457b873215ec2078413272632fa2bdc39906e64e5c126880089f30e64126853509f230a42bd87f507861fec400cdb10822335a3fdc40f24291fd60018e230826336a2bdc54109f3093497544d1a9ba303a1ccc39907ce134429a853726a630e2268c39906e614c42bd87f5099e134427c47f58a6e0e641f387f5187e1354600457b8fea0e641f3824d00060dcc22e85370af61fec26a8c3e8af714dc26784d10af630da3fac39907ce0934001837308ba1fd426984d70ff714dc2bd8c348feb135c34685fb0ba513e697487370db2062c2fd952e873313e4269839909f11d36051843c8af7388c24a84991b6a343428ec04322d113e6299853526a63132126c5330a6a093427c851d0a52313228ec5370a6a14741f38c3889f30934001837308ba15ec3a687f509f214d426e8c4289f313cc27c85c90fd21fec8d293350a6a1374629865717561c7411e47fb8a6e14d440a47f58af611741b980030e9a13cc8e584f99c1e1fa46e885370a6a0f2465184f9009e329c9e083a08fd30ef41e08ca31b6a383c01a87e58b06337a3a6c57b049a14cc29a84dd189919861a1823c8af7093429985350a82147c60545418a6a303227bc5330a6a302a231c4d30a6630421ccc533073111366dc8c1088971c7c21784c2849b093429984d30733135c608424d89a6093422e83730006179c1cc841b09ee13cc22584831c1e31bc1bf8531199e10444ca85150dea1cac21792e2889709341b985e70732106c1bf8531184a26d42088c5b1ac90fce2988d64849b11741cc841b09e614dc1268411199e120c28f8c348733) (ReplayFast.packedGroup 6 0xf9c1f88c290c2a2a3c2898d9309fa4d5c5eb832706461ffc5d544fd9b2614cc29a8c4d0db2191423784fd0cde0c5c5eb83230fff1c745f646158db2163c09f91590c8a4b742bc8c6b02e206240c595310879117637d8002886b4f54322881883030e8400185330a6214d421a8c4d137e26f463f845d151e18545d580e70ffe1b64ab186650cd21bf440793d525ba0fc462f8180901f1b64ab186650cd21bf48c593d503260fc40c0c1770e55057e0c08707059a057c05b8c768fff10d429a83a108ba2a3c30a8bab01ce31fc2998c4d000614c43ff8c6719da4b7440b880f036228bc64180b71975205e2998535189a2f0c8ab8d4704962f5c409c1490dca0c5a407c67f1f1e04243238459029220548e084330341200617b84d08fff0cb45f686650cd2504c2684615886a0e8463f866b000513460d9837088bb10d41d085350a66313400181a908b9130e3f1836288bb04fc8ac852725ba1bec0b84435a3fa0e8429a84d08743000c1d08189032e10d422e84c30a871be42a444c38a66315c60884bb8cfa13548d5445d886a0e840cb818900061954385853302fa1c1c346845d18220e9c2618615098a46ac25d8641079a4dc433785b302521c74166854317dd185629983a1086a117460883a7015a2de40ce8189032214c426b90251b8645245e28d2903a22c12261c5930b16135c1e2445d87420624a5d443587420624a5d83a1033a14c400184352a9a0ec4232843706fe130c257845d130a0fb4516445d874210d422e83b1098612bc23284370d0a19f4344819d0a62000caa680030caa1c2c0be87070a82005c2b189d1129e1fcc337871d078a25cc2d982d70a870d94a0386a08a830fbc00144c3886a0e841d887170006064425bc6f90a09119638b84b508990ec60ce81970a621cac232837d07620e9c00189850b1e0fca232c4c309f610da22ec3a1032247ca21ac3a1086a000c21986f9103d0e861f483a10006135c085846508ba10e421e844b0c8a0fba22ec00308ba0e8425684b1096e10bc37c8818896f1b6400185310e561be40c9850488cb11944c2446993e2111c584446589a60e82231c593072511761d084d708c60e821f4c615076210f21d0c00307420fa438f845d0c8a484222ec71f28d6000c232858f18d50fa61d080030a621e7c21e83e907621172232c53323de271222ec37f000611742a1858f0bce106c419445d800614cc4e283ef86fe163c3ff43a1800614c41d0879f087a0dfc1f883a707620fb41f48579130a1be42a143e9aa9a19143208199097d0e86001858f00060fa4322871f28d6184430a83a10af10fb62c7800287d31c7c51184ba87430e841d5c51f0a850e8638f931d1309000e409800286e70efc1c9424d8e261c44aa140d38ace15ac1d88a2c80070fa4126837308ba1c240c085350a820e8400183ed101e10ec1f7838108ca0e9c1d489bd16ee0fcc069879f0e26183462883ab18a6195c5d594f1104a111c6148523251a1c045eb831d263e2d821d5c7130e3e203c21d86cb0c1a47a417b824481a714d41d0854108ca0e9c4de83a907de0e041f6837308ba14c40ce843508d248dc32480d31756195c8fa8c7e81a711a41d080a70a6a150423283a7137a0fbc1c083ab01a603ec0154469849a4a82232c3a108ba09341f4800307da203c2a0843708721c7c3068197235620f21f7c45d049a0fa400183ed101e0e84421845d049a0fa400183ed101e0e8440c854106e614d41be83a7075226f41f9844d0a121e7c3068c511d5e20021f6c3a10a8214d41f683ef0742093429a846887df0e841f4824d06e614d41c084650742150429a83ec80070e842a083e9049a0dcc29a800307de0fb41bd853508cb310c23289b514590fbe29a824d0742150400183ef077e11a625d8c4287df14d41e683ed874e310a001c4b708ba0dcc12683e90742205c1f6837b0a82000c1f789cd077e10dca4884390e3e20940cb80a7015646ac1d0860d06f615041f483730a6a26f46358c5108d200ac223838f1851273670d84931a190fbe40b837b0a6a010c06987f30a46207c1d383ab137a00ac1f983ee904b14d44578a2f074e119451644b788ba0dcc12683e90742205c2a080030a6a273440c9271096e2d4423c8e0f104a32525a8c3a10a82093400185351c363264412c3bf2ad602dc25d8a2e902f0f9c3f98043102e209427989cd939a124c2438e06939b341423c8d00896f333c23c8cd287db0dec1d0854107d209341b985350ace15ac1d48615145a10dc21e83e7014630a45178447079a170462843a18a822ffc25b8541177e0efc29b8373000609341f485351872269c4d483ed186a11741f989cd08ca15e45a88dc91932378402783a10fee200c71585e91a792d4629b837307d2117412684b7186a122c6028b511806327a602c53706e6000c12683e90a8214d461c89a7135212dc1f68c3508ba124c24583f3139a11942bc85d7177e0efc2998c051bca3734412804f0742010c3fb87f3100610041ee4c058a6e0dcc29a83e90a8212dc1f68bbf077e300c6558cf519f2101c709804f22ea0e82601c52324e12efe29b8003049a12dc61a845d1c36122c2498e23276634324e6c509031e12f41df8e1b08f2383a1f6c53707da30d20a1c14300550fb625b85371352269c29a8c390a820fa4126800306e611741f68e1b079a))) (q (q (ReplayFast.packedGroup 6 0x55c22bdc581038d150606492b68a631a6c7ae45258a4a3ca479784031e5914962929095080e424a292c41121511426a99841e89fb15942ae85cc89f315a42b085cc896f15ac2b185cc88cf06fc5cb446585562ad2219c59b0b6d0fb61aa8357051a0972127c59b055607bc2dc88530f321ed40eb800b049d0fa629e853f077e034a007c00f19410de6319936c801f33641bc8e290866379c007877f1b65003ea328d4100de161401c800f07da0fa422fd31510d510ce1bc8e290b0a336429e853f086607ac696924b1b9e33640cf8539031a14fc1f68dfb017a387221ac6330b9d10ce2198039001e07243ca876107da019a1bcc379086714f429f804d009e27821bcccd906f20fa46f384071bf50fa6200938886f3336438d819508be379ca328d4100de10d46d9944f1c1a0de421980bf07d203242328d0a88bf3364007837700e210d46d9843307d2117a232cd57008635dc14a80fd067e0c62219c039001e1d3c3b3843288bf164c66c819f031a14fc685808f008645a41df8dfb017a373c05b842313f910d601c800f0b0e21ac3f8876d086702441f6c0b71bf5003e66c8d95001e35041088cd8801f38a4a328de7086610d466c80710bd20a2401e83e928ca379c1bb83ed0b0a14f429f84650f1a072c2338d2d249621fc6e7845f0f7a003c0278ca088cb51946f383770f6a1d1c22f887f1a5a0134650445f85f60c141288d56886b38a42c284331a1617a421a80f10b1218cc2ff9465037e0fb438d8721083e0deca2992651c1a386423c84650386404c433881b096e355c32980c90af2117c2d184a11b9d12de182887f1a5a119e0f58ca088cb17a42c486330bfe519420f94531c1a499470c84790955112e2c28d6b202510d62d9808f19b110ce38d87150e010fa606280c307d10fb631d863907d3355ca308e0c87631be437d8f448757143c98d417d907620a20afc3590c2e1caa069c5a30765000e001815f09ba134c06986e082bf13f42a28002828f1cdc1d5400381a6000c29b85330a6a30ec61c89a7135205f421a83af02be0f0408583b1097e190433e92ef028e050c07d920e876314d429b80d31872000c1f6843502fa0eb40af83c1021626a44d385310c8a12d42bc83b125de17dc60f8bf50536049c0c58b34876314d429b80d31872000c1f6843502fa0eb40af8533187626a44d383f30a621aec598818b0bc646320afc53701a610d429a8c390762135433e853318760fa4001921108ce057c1e780430cd603f20afc53701a60ec461a85350a6e034c61c810b086a13541f48a870d02049c0958ba3036606c40738be702be289a1d8c17d0a6a14dc0698c39086a0ebc1f689a9134e14cc61d8003028e06140c78143076210cc33780fb26c50ec6322864109ae12fa0a3c53701a60fb42998c3b1352269c29a8c3902fa10d41d683f307621414291814687eb135c908414787da034c29b8533187626a44d38535187205f421a83ad07e60ec428481470026509a1d8c53701a60fb42998c3b1352269c29a8c3902fa10d41d680030c8a13f41d8414787da034c29b8533187626a44d38535187205f421a83ad07e60ebc00181470c8a119c2bc802b07ea50420a3c43502fa14d429b80d318720fb42998c3b1352269c1d683f3096e000a0a1c147028510d629b80d318010a3e2fd936c82fb14dc0698c0101a614dc29a8c39000605f4320949282fb034c29b83e907da26a44d385351872000c0be8433021654dc337828f204a1fcc2fb8578851f14d429b8c3902162a1c1c78043183e049c09581b303622f9c513828f0532021ca7e8cba886714d429b843282fb034c29b85351872135c069853707da14d461c80030caa1c2c0be8707078a370c2d98bc1021654dc57a8c3f0cde0b64350871d10f6500c5f3443389ae30e21f4c0d30a6e14cc61d852707d10fc608583ef8352049a1f4c00301a614dc2998c3b086a04fc1f689a9134e14d461c853107d2307c1d886850df605cc0c581ab144e111c61e86090e6a50921f4c00301a614dc2998c3b07da26a44d38535187214c41f48bd30dca0d5421a85250af21a1437d86f10e56485c3e243e98a6a14dc0698c39134e000c2998c3b086a0fb44d485250af21a1409f87090a621bec0b9818b035a2f9c37886d90bf61cac61e8b5b242e05e45b943b187e60fbc28340d381a61bc4001419d877a118a0c0c437089a1e7a069c003030218543fd80d30c8a06742a087f4833b18540c08533188a000c069864508661fec30a8181033a042c225419d8c82191c298954d23824f2c6318c6517aa0bf437e8c6681a71fec30a81810ffe067406989b507da31ac2bd83f10af21a141d883e881a71fec30a81810006034c2c9858b25ea301a069c7fb0ffe067430a81810a6226d4069419d87020dfc1be84f881a731ac0698a2d07e615e41f8879f033a119439547ff8c2a060440844338c2a06042998c450ff618540c08433103e15061d38c0688671fec30a8181000614c43ff819d086655341d88685136a15023ffc6d90a62000c3fd87ff07d218540c089b507dd1ffe3228505031e064c225954c8ff718540c087fa8c2b4a4427ec6f900050e8628f9290830306049488181074214cc29a851f23fa302a22ec2e723fd10d632186451b0d06061d081810d1a000c22e86f90a6614d462686d9137a26fc29884350b1e) (ReplayFast.packedGroup 6 0x20b62688827122d1ec645a837d0702237a3acc61d0eb10eae7a789c31ed5058619186d306f60e043c087d702c20eac070848721b904ce09987598e1a306c1d8c37b06fe14a420f413393661c3445a891d109626941be837f2442235c09983290bf6264c289808b0762489c32b89410eb20d0c37f883d26d21cbc0b188ac8eb30dec1c08f3b09063d02386c9c70eb21c344cb87b1116a1cbc4db850d0ae615842b78569109626a4278898d107e181c3f189351242087c62d47b1932e26dc28684d1107a24d442589a9249a319c63247598bf61c364e78759138e25b41a688b506fa0e0429986d3186e26dc4bf884d0e1a1f5c3d8894d105a25449a489bf08a22672416c53312da25fc45a8c37109a20b44db83c5095226fc6188986933b0eac4c188da89531144254494d8ae615842b785691842259c49a88b123f607ec49048df8ce619d44a6475991be265c4e7896d069a22d44e385330da630dc4bf88b10e1a111c3ac48df932e259c4d4896d11be271c4c6c34d116a30dca5889b691bf180c4e748b593a622d494e898c916b26ec1bd838113aa31fc641899d2442237c4d788b5088e021c7b58f4f0df2270e2418f72935f13e44e58737190626744ea89bb06fa0dfc1c09491269e26bc22083d3222611444c684cf1385320e2948c7f86f60dfc20f89d51376267439b84f9244248a44e588df116a143404384471edd315e2b980290ade0ce491a8c57246531de7c982771f3d31c61b38fcc98df0d9c7364c69847620f2633c84b113530de1be83810ce619d461b493d8132025c49e48c386fa0e0433986751185319611d88b098c718fc0394c5f86960d442688934878b0f1426294bf130d25fe3018605127b26a46108934878b13141e2893d12fe131ca6e898c98b708e445843c5a53a0dec2b4837d29ba47841e2473d8e7a47f2613c37b06fa4a74613493d927a26fc39b91fd1301315e175826098a70854972493d898a24f2628c32f1241313681e82111e7125f62c38d96927b0df41c0941482c702140b1490b842a083c78b47b7832a1caa3d1c5872739185633f82c484a30aac30a87b722ce1672039c0c905fa09443d1820080a301cc02848ef807201c496145778eca45e43c84435a97e15842b4890b0aee24f421a897d11de310e0f5902892fb07dc477493da97e23bc4be8bca921752fc477893d121625f40fa8ee892fb0dfc768837d1d8a52fc2b085690b9e212ca618eda9217242c1748ea4927b242c17494bf127a23bc1be837f2156428c8069017184246a44be493d83e623ba485d4bf127a23bc0e1890a98831c5c38786ca8b3b1674a5b4c3f86b6091a61ec0250ade08243d4498392ea00941bd852d0a1125d629188c892cf0df41bf949090730dfc1c08838897b042c25e484b86fa0dfc49f44d189a208d441ec9750e6e47f44b344f98a3e2322268c4f91096134411b8983187920ee41e883a930715842b78982987b08dc60d852911b530ce15e81e4930714b42ff44bd86fa0e0426984bc92af0dfc1c08957102a260a4b8c2f123fd134627c884b12e230cc11b84d10ae615842b785691242273c61082f712da26a404c84450c064c9261cc1f71e1d134639c86ff09a130de4a89349137d30ce11b8529183525c62b0856f116208dc29485fe830b06141b8496d93a61cb44e748d5835a0d14919484b909613e2461c8c326922352425c37f06f6107c4254969a9f238e2464c37f070250ea44dc4431351212e2b0856f046e17fa406d299101a212a27cc975113630844b684f912d2110c46444f98bf613e2464c96911360dfc91086dd119225c404394b898630df41c0810b09ae12f227cc96706f60df4a5f83c909c213e2613c4f90789308630c837d06fe02b421f4c1da44226da60dc5610ade17fa49fc60d086d151e2a38171127d26c6056918082e306a407c8170929b25349a489b08a8f099c2b985610a8e19bc60d86db0e021cdc4db4c1b84ce15842b985470cde00a413181a902e2453409091ed136d151e0d48547136d0446176867f06ae0b1c162819b022253343954c19a6de0a9a607c1a9267930360d49468981742dc13d90da980b163c2ff44fb8e5613ec4e64c038dea1bac395454b89a6152a600c2eb24a52ffe878912f09363fa25fac4d323d52fbe2f185e50e552f062c38bc097db433486b90c9082a3cfa5f3c7330d9d2f4e4fc80dd23252f1638f87130d9d2f0e33286690af12f0602092b107152efe8658bbf1f7e123c7e64bbf8922124c8674b978be20c5a5bdc5ab0cfa0eea5bcc41100760e22048c07101212dde2218be696e7110c57a4b51814602741fd4b35807615fc2cd8eea910f161c4434a2d81460e62511c2d916f527f6084935c849f18ec136824e93f31a24a0b474d874e1d324f0c1b32a492746a1e89f88be701fc2f98208939b555423849bd903611824c2c7492839210e2798470907b09dc14282891f4520ee41d82750506419241dcfcd04de3ea2414c67f2a89200639f8800904b46848ce481983ee4f22049c07102ba1034049481781620912408c49524bd203e29e92d48fff4b3c13247fb8116058a3fac639018a49ba3e2c22723a11ef625c83ba8e9f1614a24470b86464a2c09993308e1307840ef856522e11c1e09f852702e51b86056955527291a061028077292919ae27a846a8c2f3afc7da46158192)) (q (ReplayFast.packedGroup 6 0x22405c876f0ee24d046ba880b0fbe23cc47483d3043e1c1421542ad855a0c0494e85750ac615c42b585d10ae60224a4143018e8215c401183fb0ac606f400b9441072a14948c486c525e10ab60e081bd059a0b8416a82c312a6137c0964137838206f40df88a3122225ac0d38089066e0d2c3b787710f961f7c9a08d751346256c29981370da6087c190878506021cbc1ae82ad135a0b3430a894a8c0f181c94e897a8c0f110c94e889c8ae706f42b7cc391c6115a62b88563047217fa268c4d112ed13c62b185710bfd1346268929d133113462b185712861130e056861908cd05f60be888483fb0f4c40641d389e208fc49981d30dfe4c1a0e9c8fd0ad222f426184d1112e021427882430c663d1c2c081bd1e0e166c0e08f1f037e3c442b0861d111a15c491a85b71252214c0fe879903a61e22268c4c311fa158c2b884d10bfe18cc4718561837a158478381ed1e8d15a691089328ac306f40df8211200207b48234547aa1a3cfa261c8fd09e224ac190832b1252130c49344f98db21c02278c71d124e238c0e188fc8637052418d44d1a56a24ca261c1c1037e0cf491f44bd8c2608ca259c019036203dc9aa80bc830b1c5c3888335030a0c5a254c221047d10d635486b50e550f1692c8af88763166c2c081ed0b710eae33d85b08703006436f86e30b7d0dfe79f90d702b23f1218dc1c1037e1b9418d42f385e653ca1bed4ed1cad0dee17b824686c71cec9db434d8cee12a215fc6331ced006600c94dd057e261a19bc08901710afe00c83c509c210d20b1c73327c102be3e3878e80531c6438040258e7e1cec121401f866e216200cc2bf003e00641be837b02c60f242d980250052259c4c188db034a22d461b83c50ae615842b7856911ee0b84628932a805306c4268834d107900960b180af12c500660b180af12c6006400f852d183a0afc0b188b5078a00942b7833f0f5204f410484d111620eac0b889450cae0b74a564019803e25d415f8163116a0f141bf8c5f186e22c446d89c7127a0eac09a81a30a6600644a884a902061dda00cc163116202bc4b188b5078a0d8c41e8019059a0ba44a2865729590066057816312c60d8c41e8019067a0ec200cc163116a15cc014856106f600641c0866f01fa251416e8616876302bc0b1896310f22b54110901686ff058c4db436383660bac39c833906e1007e0b1801f132d0d3638e8c56857f261c0b1c3b1003e25e426e8c26826702dca2b401f857e0d344258401015e0dfc1c08363003e258c40a852f0f5204cc012856f047208220b0c41102c5007e1b1834d02c20dfc1c084b3003e10447b086f902c7120c7b4401f86fe0dec259838121ce48841b182bf02c202bc45a8029003e009400c86f921da121c7e780fd253a1c7441e872f265e255c0b188ca89670d3427c82bf109605841bd837d0702100c2038f4b1ea2108c4d28451097a26821b1c363069a0dec1bf8425a1d23d942018f52875730c44df436382c2142c28683ab1192271a1a6c34d02c20dec1bf838121ca444c1b1847d22361be488b436386f60dfc1c090e50906444a1a6c36309f20d8c0b084250a5612cc37c83d311ae0d3448e44b3857e212c29588d102c21be4489834d81160d32212d307057d0eae15f850b260d0d8e057837f07020d8c40a896286c70afc42589c707a626a21a6c37b07020eaa181c7170e0105860b082bf8802306a0b0c917116a0584397838106fe02bc4ae88151366058c469813d067e151c29589b682c704d4288832f0ff50586057895d07020dfc40a89b3107a08ec453816111a6021c425899f07a6110c7af416189a230f2098c70f0a9102be09880af1d5e20e2098c0af0702456427c88db015e25d427c8131132d04ce44d88b0826302bc27c88b50ae615842b7856902621cbc41e871d124223dc0e18944826304cc41e8323015e23242858839026213e445885730ac215bc2b48163124104ce09980af00320e048ac84f9116a15cc01485610e3a19bc07e88b10e3a51b44a24133815e13e44db40af8e1a1cdc948870d24420ec409981370da622d42858759015e266c467884b131e0584496890f065207ec3e7830282c348841d888cf09a208e439783231142058c48740af8eb2142c38681330da614cc1a688b506fa0dfc1c080af184213443978161135612f41e984f1138227243eb86732206444c212884c82c322d405784d10e5e30843d8850b0e1a488409982390dfe1be40b088d1112222ec22180992571058645a84d10e5e069419181610fc20d8a057c7590a16009417d80290e1a48840a58133057e24dc45f884b125e13c441f8783015e20f441388fe815f02bc8f542bf8eb2142c01282fb00521c34910814b02660d3445a82bf11ba230c42588d10c0e493442784430e5e224441e80af26cd0afe3d887590a16009417d80290e1a48840a581330e6e22d415f883d034a0c8c25984bd09864a744c044c38e5e2214261883e896720f4191872f026e0d341be837f09664d3ca4889ab0c0e213c339898b099e2702259c83d0fd222ca15fc3b10ac215bc8f585ff015f1bfc8ff81bb06a614e42b9801f004a15a4425823b0c5a02bc60181a1057e12cc34547b18eb2142c38683b1244204cc3698533069a22d44dc899111a61ec4425899f09e220fc3eb8783105a24c4303924d109a110c3978c69114d) (q (ReplayFast.packedGroup 6 0xd2e0018e028683000c6e042b1800637d2052c0190432008c05242ad83ee46c2125c34f0561087e289950e83a7124c89e4183834a480a0b0c02302c2060ca4681d303f6247a0e9c183291a07045de8960830703fc1a2860682c303fc1a28023043208f40e08bbd01fe0d1c1a2948d2a76250c07f831d004625844b989a705b64b343d687ab0f9a1f641a5835d0e064a7a07fc02302c20ab407f818303f61dbc0e940ff8ad20ab40b080ff004607040de81bf0e720d041a881fb200240c40e8824b043d0d461a082ad02c2008c0e081bd11c20744802824b0e3a24021a0c4f1055a05840118563037a15ac0df890311ce07ec3c19000855b0d440e081bf247e03fc15688e90e6a24141a084c2855b181c1568351838206fc91f81610ac615ac47485690eee2412156c1c1037e48fc07f948d12c105860b085630ae20f4c156818303a606fc0de83510ad10f4e07f81610a5a38b20c1c18301fd0e8610a820f1e290d4631995088147028c3cf41d383a603fa0b0c02302c217420c1d221123d058607f87890e6a05840c188e1064a087e1a088e483a7488447a418381fe1e2439a8161004606f40df880103060744781802303a215d40e08563037a0d04480824b050a19bc80441838f0a0c941a084f11271058630381c1037e48fc01181bd09e22414474894903a23c0a07fc1610eb2008c10c8183256a03fa0c1c1830ac615c4a0040ff848203fc44781c1037e48fc4628023117207ec371418382c203fc0de8e6d116d05860e081bf247e074c0e081bf247e03fc38e821f118d03fe00c8759038206fc91f80230aea009c2b185710ad6005c0c192b501fe241448687b106a215a49b489150fe6142c28f8833123611c4516816112210d4695a85630ae20ab207fc75903064ad407f81c1037e48fc01181bd06a20e840e9821f1e0625540e8845d12910e862b185710bfe18cc2b043518046158c2b881fb06521dbc2ff41618df20f4c92690c702c2434207fc35101fe1d640e081bf247e008c47588e911c2224c10f81fb256a1dc21a8c7590ac615c40c192b5055b08ec2ff418381fe07040df923f00462254369889881ff02c438680ff03060ab447086d300450ab60118219055a09020c1c70d016207040df923f004608644828241038206fc91f86330ac223a207fc0190e1a07040df923f0aea158c2b8856b002e1f1c1d084e501fe241404285fb12b220cc79f94b51e7a45bc2018f3a81ff1f1c1d087cf0e1a1d643d281350a66008c0d18097038206fc91f835101fe1d4c0c187e90fb21ecc3e889032a4e0d748e38705055621f207fc1c1037a03fc2a5890305860b341ae87e105d21e0448a92031201152e0818919036a152a1d0c7cf0eb21cdc3fd87a50742246a3d2c1a30046025c04287a48ff71cdc0e081bf247e0e844af47e98046025c1a881c1037a1d4c0c187d90f66549c1ae87050e5e0b3410e861512ca07ec49247cf816207040df923f12aa008c48386d383f61b4a386c70d0f9e0c8c19489068f9f07040df923f0e1a087c4aa47cb800635423e3c0230432205a3d8c1c1037e48fc0e9821f0e3a241a3acc759123d1e2668980228eb31d640e081bf247e008c0fd89608eef1ddc2b0478589e2240a386c1c1037e48fc3864759923e07040df923f12c22364194802304321d6411f876f11e91dc6478808b1e211dbe0df81bd200207b431990468eb32364194875904761dbc0df81bd2002158c2b587710f0707b48238777900217323b8c4f111cd1dbe0df8329038240c40de900100460744125871d11c91d6636988d88e1b1c740e946e3837e3c442fd808911991b4e0118219037e0ca478880850116227c2fd82408cef000c6c4461790064f12303c0230ba3086411e434b838206f41af82cd069623d22b4c023043208fa290c18706e113c60e081bd180113460fd88e8855b18cc15644c3838624ea1a5c2d524a6253a180d25311cd0ab60de8c6f1ced074e0e982ad120a0cc446242ad864a0c9c45c41d3920224ec19488c0834f0ba40e081bd24a502ee0859568804702ec01188f48177008c0e984c3038206f40df82ad0c1e08cc11b8191032e0c041a589a7123e25cc0d380bb0ee21f7c6ba896106420d7416682d50586253a05dc1bd017618cca67442baa2e3c2a1a5c1d3055a08e401188ae8603074c156823900460c044574337868e05c2180c1d309860ab401189a7088617ec4ca42ad855a0c0419b842b0696134440084b689a306f49784467836648ca1a5c34b060110ae01188af0046074c2618445134d0d2e011891f0686070c0118942866f0c0449181c30e3a251a180c247055b008c48f802303a6028423394f10386250a04ac9c511b2143c4da402380464ad404a421f843e22e41918904843f0c8419788c48173069c9c340958172074c3a28094826f14a494340b983a6008c8fe80b8812b008c04a8246817302542b1856b0b9e130c04a81bd12f623b444e8989088a4bc204ac1bd037e183c119818925d1008e0e984c30aea009c0118571037a06fc1fd84d10ad213c411b860f046602540c88189032e181c09b80b9112a087c045888f055a2274a0f8521115211cc88988a508a222aa156c3d30a4222aa10fcf5f07a64d0445540b98ae2008c1fd8607026e02e448380891ebe0f4c9a0896e817315c401183fb038206fc0d382ad11c2) (ReplayFast.packedGroup 6 0x378c6fb84231b951c2e240847d09d211d4416859700921c2c3bf808f07d2212467f8cfb084633da424c19b031a010c93280fd053604b23bfccd5195a4994424470b890211f427480490df620b429d8d7f1b42139c660821502ba292a274c0490df620b438d819528ca1dfc18c8d391afe33cc6608d7704260574a7d8d4c809314f429d853f009254cc3bf802108da13a43858e1508fa36ea385c47f110913a619b85fb0092519429f819f0a72063461a8b5d09d21e2444f44e99a7608446664049905a0cdc29c853b009213a4449850f0bf62a4a2cbc70b0a1e14e429d853f187513a602484e90a7214ec29f85970a1e30ec222889d1461165e02484e9105a14e429e853b0e162a3c5488a7508a221942118def1bbe514c2cb486590ca122c24a859728a638246e383bd1b55219670a8ca51bad1c2e29c853f150d13a62748df328a638142cbc4990b2d13a623f8e04809320b429c88a115161c6c38a850b0e0214e419b85fb18922d7429d8c4509d201240bcc89b0a7222545ae40498a7e14e461a8603063a1c940cf8343067a2fa45ea81a502f24a9c385886516ea108c0fc8048914320b4664819f0a7206345458b5d010a227e05e8a2a913b067c0c680bc913714e45d348938bf631522cbc597112522661eb847f08ea11f468a8d07072e33ca44bc03d1d8120b62858195031a20b40b7459787ae345423f84951a0633cc1e185969127122c68344298a7a14ec05f846d0851212e31b86390c7648f46aa482d8a72224c416884b068e2e9c29c889583862be2449d453105a0384449808f19a211fca164893905a224c23a847f08fa225493286fb1b75225637d8e209127514c41688951c12122c4494895a8a649946d5849511271bec70a4885892a36aa425c82d110a0d1c42548858a1606340ca816e90972214416853901c2514c1a2884b164a2ce4668808f112635c416d8aac912714e429e8b6111262dac35d86c51c2a122c7044893898e048470448918d72023a442c53916b9212e29c853d0a762d845b2845116b920b60ca850b031a05ca039c20f00e50cde29c884b110a2e742858195066e20b2442c539109622145aa488f9bc6139c704488d81c2023a024c233039e0122442c1c315dd21e61448e1490e321c468a827719d121c614482751ac1213e2b6855f0bfd212e9c4884b081a1014666484b9bb6104c664483f809a013c02448338c7218ec6d594611a9920b629c853b105a2a2c53e850d152120b629c853b2432087c61246cf85de19fc41486cf0b4a474409591532329208e16482cb05d2098a370c6190a7e0d6437045218a3e48a2173cf0320020844783418585ce0614a4782c70e1e14823fac63510451e262228c488c0f4a9441491568aef17842bb809289a30a043fa43018b0e01042419444830705243729251062e17cc8de8814803f009c00f818311c9007e3c4801f004e0b34416830105a623ec31986cd09c223b200fc83f004e1e2441680ff00461cd43038367003e23842688832907f009c4168023043203fc0e0889311c222dc11e808506ce20f679c82771e3920e61448fa08cfb19f43654301838206f41804833838206fc8178277207920b637d80fe904f009c470482580ba349240bc7cd02dd20460d4924702d92036131914c9017073c91d85a52a451fee055802a82e30d1c09f852702e11fa60d4818f02d91f8622289f0885f10642f385910b460efc1ca801100260edc1dc83fd085e14541f991990e561ccc2e54461818a11823ecc8250b8a39ca2dec71f0e261b222ddc27b038d12ce07984b28a9b16f42a685ba8fa300c403445a78b4e54c20bec17d0699006600c8bc28f9f006441943f380320fca28ac0190a29050e00c81428f9b006496f47c78032551a3e0c0192a911ef600c95288f6f006495645bf803216fa040c01901011ece00c947c8f63006463547ad8032353a3d2c0191a5d1e0e00c93548f03006495147778032485a3a6c01924d1182600c86088cc300644384579803247d20bbc01902ed0d7600c91d2863700648ae42f38032456a16cc01922bd00ae00c802a849b00642bc41a7849a47f20b0c41b2621009e0b08027030703fc01182190cc1058601381830ae6058416c82d5124a0bcc483416182c21c7401341618ae60c6c013818301fe0c740118219047e241c0b088b929e206941ae87dd0fb21f043d5934d01362464488874d1211060e2b981c1037a240c0d3818286371ddc18d41a78ae6069a18dc02303a215cc0e081bd1206060e9298573120203fc18e802304320b341b382ef047e241c49281610e5e0d2445c835f06361f8448d8781030624523bbc573004607440d3c1a7120515ce01387830eee08442b940278046086407f81c1037e009c1b3823f047a05841a48eaf1ae91e1637d86cc804f008c10c80ff004e158c0de856b002e39dc319823f0b9e17341a284e101fa04aa3c1c023043203fc31995188eef06f40df8771a00639a23b7c1930f6d044639f81108893102c22441138ace044a3acc58127511d4e2d587bc8cd71934335474f8db2519a386c0390e9d1b8e2c188108da70bac4f045d18b0256522bac10724550dce2c683728ae319e4a9c43ed81a20fb22b4c00319f915860018da48a97000c64944f1800637fa261c0031bf111760018d6c87a7000c6654351800637621a7c0031be1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23c0908c7886f30124007897d28b23242101c49b090a32a4a278c96833733fc07694e71be6513ca308e05094e354a0bcc5a5070d05560768c89107e537a072c5890d8a18cc27e85fe80e7067c0c680e5017a01cc0bc8daf1bee326c024800f19aa0554a2c8de282ab02dc0cd80ed0092003c29f841d02aa286471084230b0a3a1c695419b99aa0124007853b0a7e101c0b08de282f337dc64d80ed0706161c1e3839b1a563a1c05b8cd480e7326c03980f10a7214fc6fb889d06f101ce07685390a7e011c41f81f71a2e1604031878f016221542db861d00e5039604780e5040632a40bc80ed0d1a1aec0789523012a011c9648897008231e41f48c8882f3066c0c694e502f1080e0cd818d0406049a1f4c0492766003a165c04107d1080e024800f28a6325c31c80ed06024ecc64440e5811e080c07282cb02f20124007819b0a72063429d812701f20a6c2cb852f03ee07ac2fd85fd01e2493c699417981da18a40bc80ed0a7214f41eac4c717550b2e16584770caa0f540bc4477811e080c0728049001e14e429d8dd301f214bc9d985fb0bfa49e41e385a30b990b262af85cc81cb1a3407680e50d7600cc16583d50592161423b88330cbe21bc3cb81cb03d64a3c07544778d1a1aec1648585006603b493a42c981da36ec97282c9095636621eac3d508f236ec68a847728a6385223cc3d5091e11e46f58cf289d303b46db8dbb0b0e1c92165c049001e4ecc6e940e58d1a03b438a872101e21b1c02380e50596117e01992c88407023c07685390a7a2f7c17a8b94832b03b4024800f18a61bfc6c1408f8336063404780e10249023e6408033033e066c0c6819519d613a46b9870b011e359c38d8d7b0406034c6b48d6f009e117c03280b71971117e076875d0f1e117c3d14725806607ac62e420381da03c4a9182031a2d023e6759265011e32e238dd4531ae218e407683008e1733aca298d71006603b4346870b0d7249946bd8d670c72403a385c03301da03c402381f72591129e2c184a68ccf32a464b8483191118fe0cd818d025913a60cd818d098a04b2099c53f0a76012400781611b4201c420081331b4d12862d183c68853159c33743e981da32248dd8ca8873b14e429e86c50786138a076c4ab01d90cde019934b23c610a2101d1af085103b62ac8049001e03b41ce8d99050634541f48e21059232a41018337276636ea19bc47717810b2610a8ce084070e746cc84a10506345419b8d610406099c38d819503d60b2469944a18506023c67043e99a2a0484101439d84060a141448cef151203b423c8285073a067c29e818d190a13a46bf83e91b0632f46c580bd094202dc51444e9850a0a24677839d190a4a4c3f88763066e352410182670e36065421482c91a3510a6019804d03d601a21cec289011e32f2164c2b5244a0e7499640ed81da38541428d8e81db113ca27945301d9080e27482031af612ac1428d62840713a419b8d450092003c0cd87210406548c0e782c922ae10a2101d2430b1613a419b8d450c8e07041338049001e1ca438d819b0e2a065439086fd22ae35dc10182c8866f09242558559066d165e29c853d078b0f145854203a54a202c12683190d72080c36744e98ab213a2214c6fd0851156602486f9001d13a6024800f04fe09ec50944ab80921bfc00744a784f24f5a251d1791036128a22fc58903d618cc9278d18885310a4675827b19dd10a613e82831ac50cde19b8d9904de35821ffc345048d0f8e2d285ce870f18cc8f0433784ee0a146a44299816e117a076c53b0a7a21c4a2188791a05034e29e853f0782034a039d36d1bed01261f1804900e60256a9181ed01e101ce1f18095066e142c03981cf083e0cdc2fd8725033e0634a328233017a0902039c049066e1ca438d871500e631ec40580ed0092162c19b82990bf6493a14cc049033606349f540738092066c0c6807327d601cc024858b0532493c2fd8336853307cc68c407380921aec19b871b0e2a162c14c866f0bf60a6c39491e1101601cc671429980920cdc2b380ed8bf6473a039c0490b161aec6c8803100e61bec2ac40738092162c35d8d91085202540398337080203b43bd87ed0bf60e1c9278d1e812b066c0c680950532049a1f1c07309550f5e3c48c3485330254024944f053214fc29d882d0086066c0c6812d053603f4010859307ae19bc2b683ff111e01cc44d85390a7a312c1e281c316b90f5e03980490a721aec078952315f20b2e0e784a6853301cc1f1409580e6012429c83970786548c0e78095024239dc57c409589d201241cb83bd0e4a0f0c3909523039e16c419b859300e614e429d882d012a066c0c683d7024a364414c85f7049a199c2ac889a853301240c683970786066c2c984e9024a3644024818d0336049414c9523039e1c8416583da89d3012427083978b26066c29c853d031a45a427180430d7a0492039c82d0b2e0124a278337033e14e40c6853f0bf601cc1cb8dab083233446ef8df30846371c1f4808f017a28941de936c872f012437d944f00e6363c2c7882d0e361c540c68195092e12246818e0902420dc41cb8317254a224466843978a722982039c3370bee012437d882d0b2e1c6c0ca848108ea11f4274870b002a008444c80d1062e082c1cb8d7f1b4236bc6a68d390242218c31f8072872f1dfc04783e9072e) (ReplayFast.packedGroup 6 0x49b4364867f03cd24362f8890c921f030406a8824921b0c2c103490987b248c225cc6ed076d10c625c8431018105ee39f817a920f003c1dc490580b6077a481c60f0432008c1ac89018bea1cd447fc5f90dda23f61f980d291f753c41a448f789ae0fc2344c35901a61a2446b48f38c1e086401183590e761f0406948f185d24aa2475c14f03c923a6069814f07e60792473c2bd01a5239624b86d091c71b4424d8a6a8dbf1b7c12648e1901e1a14126486390c62fc246fc3ad0b612376307821900460d642fc889091b700642de48d786b2169c8ef4485890a126c7bd48d381ae48c2468cef71e02120c77d48cf9e661a6479b48cd919a125c24c909c919b426424d90c2919712547dc43b78b4e0eda1f9c6870d0609320a1c3f30286141a464c4b12495231e105856d04c91ade2f780d28d571aac35b80d2918b1a2c06948c38bd20932460c2771e4122fe0ca8acc917b0c2445dc07b08ad22e618480c0916f1bb437b80d28d871ac436180d2916b06240cb875d024912e602e84b89167169c3a648b1835205b2457c7c10d9122b6045808913b522ae08c811f018122a69fc8f2e849f1a6c2be824e914f16c41ae48a58d1614ea451c5ad186522868208407207d227e9ba819505821564126431b83ca1f3418d80c08e1f1c5c38786c8913b1d8c3e8489b8c3a4fd2318c5890d8218c492748998b16191c5e64897818a554244ac1a922e5224e84882891f5520b641690da91231f04078488f8de20e72446c57f1dd5222e1448f48910b01342cd93fa91034bfc3d248798c161f1a438d2070d9a163c3e0486f8f9a0302432c0d10055037e0c8819701bd218e1698bb490971bb40cf400d806e1df43b5800c838b4eac0e248498b0a00f4a19420da6ae083241fc5e92895024601c8090906720d4264482d85123f12412c19504c1202e317947e8fff448c838904d21aa318c88a47798db2052a1c0c3550702034a077c0c502b200dc251877901dd1fd631985d2897312e498447d380fa0ff23dec78301791e8e0d58789a1a6049a3bfc189255d1b3e1ab81090181184e177867f09c21ccc5f386cb0b86171c00c80f10c261b3a3bdd251294d1d7607a80fb01491d2e0d880a101810cd617494a4830b095419a8184870b161c1c2472b814a08ca394c2210be5016e02d8057018118460c891dd22a2184421e472183ee221a14cc03508220a62239c57d22c504369a8810d08e51c6e739846e8e2b11045ad470b8b064a0226ad2dd0c8a135433746d18da21c2c7fb84951fa51c2e23e847f1fb11b467ea8ffc8d771b6c19c87008d0318343cf843b28c5199e03d80c082f719fc9ff41458b0a09d401e937323ee21bc3cb8786822b1a2408a817b17a600ac3c18145018118fe5628ab50c520b5c55b400f801e20922d3c00f0b4d10be007842e8b2f003c3fa4435801e10d22bcc00f2ab115660078bee89f7003c27d453f801e273229ec00f181d14ee0078c028a73003c8c344e9801e508a255c00f0d01129e00787fe82bf003c0af4479801e532223bc00f2aa5114e0078cb087f3003ca9743e9801e1ef21ecc00f2aa90e76007954c872f003ca384379801e4522180c00f26b50b2e007955c8463003c80c4203801e339a0d0c00f1a45067e0078dbe8337003c3684195801e4b3a0c6c00f2679035e00780d682f3003c9684161801e08c20aac00f1101053e007923a8267003c8f840f1801e15e2076c00f231903ae00791c481c7003c8c140cd801e0332069c00f0e55030600781a0812b10ec9854073801e06f437386f10bee48ec12640658182053c07740498aa60f82023d33f185d003e039800f18e6011c078800f0092019404a81e902f231ea04ac00f01a632242ac80ed275e221c200840b0cce0fe46484047812a003c2ac8ca900ca03b4023869b03ea4b22069c049001e019416685390a7a138c63983c3111a490a04ac00f007231ca024c55900921a340078065059a03b438a872119521b241e18c89012a514ca308c791096532a04ac00f1952025464b40498d1a003c03282cd2486514c64b80490d72499465480959912199c31c82ca80931a340078065059a03b438a872101e21b2404a8047072e4b240208c88801f01941668049001e14e429d80e30a5e034c942924281a7156403281f3006603b406987a30f2a1d8407591ad09d103ae076806503e6221c047849b01da1e8c3ca87610b0e00cc39291ad1a6a514c6528cf681a701cc2ac806503e600cc0768dbb106616140e587950f261d84428865b0d36034a071c06503e603b420093af01c6369c03281f301da10049d780e30ab236ec2c280eb016e3302075c0ed00c63a1c02780ea81a703c406991ad1b39038e024841d001d023e31c830080e70194166863e80cb01cc04780ed0092003c101806501c6048409980f103ee4ebc20083d8826704842c380d30266013c0cd80b70822222a099c19519ee126c2428dd7289e371a071c08f00e601940908cad196e51442c380ed14c50196039808f00ca38941ce812119e5019603980e104060de4660853f0a76012400781611b4201c41bb8033033e06341ec8da7017a02dc0aa80f101a636740278423144204cc03280e30e9505562c0815484070fa4070820319120de60248453001d080e1f48c7301da0124007820306f21fc43cb87d3042a1bfc64243e980e6)) (q (ReplayFast.packedGroup 6 0x26a49ac3491cd90ad631982b481f739540f58f8881eb2d745b584c716c100ae0d890d31d5e02f4093800f013a03ec07a802a856b25041a48239126a39b49ba81b102424a7449e917d056a0d2411c83211d5e016c8e8855b0ace19bc41d8b24927b4dd47368eaf127904561ab811481372d2c59b8b11167e1cbc04d91db06bd25061909485128213845a34941a90a0c844a085c9168d25061a4823906422d1c49ac3cd17ca39b2387c6e70e1d0e06a748b3b05aa2cb21a4c63307020d22494d0bd03ee3a9246fc4dd26cd1f0e1f985b0869317ec1a487c304720c8446f834904720c840d8929d12522ab23e1c32106921f0c5508239126a06e44944935869208e41908aad036224a673b9375120f3abc48247c3869208e419083c917ca4a743e148df926a39dc55047c39cee2ab2358d0d3024912ce3e1809a82c71f1c33d816287030c8441388fe86930c8441383490476237c1c083210dfe4da45a3414fa6ea053a1c0c633253a0e0419e82e9024212cc39a85fb0bea1bfc376895486930e04259823b05ea1ac41a4862d03350e062598321104e08ec1c088df0c660cf41748297064212cc9b387350bf617d437f86ed168e4d9c4aa438185ea0d241aa83810c5a17d437d8928916715c439a88b3079912ce190882704760d1c25988df91fe0be2259c4b309c252343d1c321168d12ce190882709661e8a075c5650ada1a2c07546af8b4e241a1c0c73b0c5e1abc1c048a1879a251c09343af8afa22121d6c89124c10c862fd832082870eb41d781428c97084473e4573842a083c78c40ef890203ba202d08b042a3cca1b1c4b325810c863258baf1d5e192c2c8832106ae18d43168633047215cc11d80ff035617d449583f312ca066c2cb853b257a1b9c36c9369262210141b1945b21762284195832506622972450cb8712ea0ca61948a5286c7103c2d888df077a0d8c1e2890a880b10144b1895e835706ac71693b302d9192e2b98633047218b42fa832101fe17e41f9819b257a0d5c29d93690b2e1b6411d8eaf0c962b842078be5234a4c445fb8bed26c2297a325c5730c6608e431685f5064203fc2fc83f303364af41ab853b26d2165c36c86351256187405883c912ca2f94988840f05ce2bbc5f69507042a083c2c389411e35103ea848e6c864306c42fa840f047215cc11d91d91d5e02f4482926716a20b9c90f864b12722b3c5698ab103f60c844508f108c97103c3198573047639b452f922117a22f72207d1d912de25742b9896f253a18cc11c83c917ca39dc32586db0db21bac1e784c503622cc4207464b81fe18d431680d30b4e1d34325839d229a0a84560496f8bf215cc11d80ff12f225ec17c896f0dce1e0c09082a50fe60054931496f8ae608ec07f897912f60be42fc85f5253a06c431a862d0c66034c470897d024225bc3f98eaf017a159c00a92c116a21e2ca2f852f12a925f62b9823b01fe1e0a4bdc1b109c2516c3c44979a53a18d43168633047215cc11d8959079e0f2493c82f9098a135c5f2896f0b56169c0cd853b0db2103a4bbc31101b209924bac321065e29424b9c5f90bea18d431987c1115e1b9c2cb414186320504412831492bf41141088f44881f38b44af902b081e258a4b7c5f90c6a18b407f835d0e9a034c32594b28dcb1b94a2f490b9216410a202c8a11e7e3cf42028f4491430844450496d8042509a4b5c4031ecd0cee152833b04c9259e75381f7218125961d491a492b313841e7440fa5e240ac209840f1e1124ce2098405081e3d322b9c6ff26d21bb42fc85f5126647642cb85730f8124ce2fd893291e309544784933847624cc37f936911fe15ce2b988f492671bfc9b486ed0bea1cd4319893312b2257417c833d068e0a5c4aac1b123b2434c75780bd024e080c5a884c509ae141c4af92f1205625544b1cc2b184a143c53e495f92be25864a98aee92bf2b2c57c8b0515fe05f4568495da1a6256ea2d925c92b32ebc49949558826101461c8e3e926718cc39a82390dfe4da437685f50362476475780bd025e080c04f8b510a0e255c49982f9068e2b848158c1114ea14445fb4933926625524abc3c90b4e525a4aacbbb0a4a2b6a4a9cb050a2228f249ccadb12722dc24a8c4772ab609324a7d03b04223cda342c68511bd2536a8d90b308223cd247fc3570c6a18b42fa88fe92973dcc108904e92930d54060463f958a18fa4a3c05d02160eea4a2c5811109250ea3191b48f07434c17c81b1024e1e0c05e49419c66250478944d18b0213424a0c0351109134601984d0910b07c4442493d836224123c1c0f500861e0a268c1f710ad00c601884d09277161ca0440758bc201d421193f1071924e60e88bb8926f4fbc732490f86aa0c3448740cd837e045c06680430182018403d802a926b07840ef855b278d18fe31f862905c2288a187c30f054124ce73b9375029e0782498c5a10d1524be03087cc925b0e740ca82a4925717d42fc835d11f924a639d86ed0bf21b0c36349278786107a492c27d04fe3fba163c3f3058d248e1f992a89243010ca954379a48e54941bc491f80f6082a48ec5890bfd212e42591e09237067c8e746a58e5a1a9248cc39d0cdd0de62d283788f6703ec3d949178bd21bec3e086f70d95245638f87130d951b7e1aa80d301d61b7a45cc8b90955244e84a869b21ed1b1e3e086c69223) (ReplayFast.packedGroup 6 0x186425949c9a77631b24e3cea521623ccc4d9c0b713d524a649481f513652716015801f079a16bc4958bb6840f0d24015861d13d628e40428f7d1e1a081c72244b3815a08ca103c5811a2e166c963418584421c2411e8185040e12cc102465d8d3a1a7c32e470984421c224e1c0d30b4e1a2a4e0c01b0296016a4dfc23d048e028411949bba66a0902250c4a123c1267638d938e9067253c0fb899c8cc70354132465d83e63bc2312c7ed0d3220ca2a8c6630aa21972216c62522f610b24dcc0d127cd233e4678f38936f42d40fb8ea0936b0a1484349b383e63ba20c3c1872466091a4d7c8d5048d26b62c7884f0cdd268e27e891c867342fc4d1905905120ce49968fb68f630894a4c46b384ee42da051c7b101451a9e9818e7684734dd42c586b30d4e51fc11c49ab8b12173c4d4c5a1116d269e06c8318934b1d0c42c49a3a1160a1485f49a181aa098a4cfc90b23ca4eec7b6894d842a435219ac335129a42524cece99042a38da4cdc4471411265e3d88436847f0d6411ec23f0479265663b8275051240d2078c67f01e1264e90d843a81e31ddc078499182b200324c7d05f04ea3f124bcc2852955212e22394ae8a572ddc5064425884a14ac4258978931b44c40f6901e843f087c545498788822e8a2e1c5890b8622424c1cef5080e3f0a3e7cf8d03da3fb2078c98701e11ade35b87cf0752260a11fc02b047d25ae208896a8193032401c92b6931750a421d484b882a5442368c43b24950d9637b884a81ab03541b2460b8d0a0d72290c60b0b610c8e19186d1093214824c4caa1169616d45a4498783b60eaa4c1c6b707ed210e8c7856d10852526399819e8bdf036406a894904bd17ae2f585ef026613f24c0c7330d91250639c894092ff4bfc1ce46b78bd61ada4bed1cf0e721b9c0cf497b89e611b24bccf4f081a43924bbcae715e211144f64975975a559c504440ba1ea102c88c42cb859623aa2b8c5710eee08ea4b7c0f1116e03fa4a8cb9912a1259649985f292bb1ccc4574935926a24724adc7330e0123f61ab88fc92ab435c7b781571fd5102e2058f70927b0c0448e49358aca15742e74933a66a1d52492ca1d183e111461646538e3e1c6432987b08593159c164423b8e6608ea3f0cb090fc22bd2477c7b10879239656d8bfb0b6a2fe2471ca7f0b6a2a02470c58f0de215642ff48df91be0a0c1378fa691bf418c13a8fca90470a149d8461386ae184a039c5fd00e5117e0fb845e8063121c01845778212208a109c2130aed0dd60c4920080a30dd402843e983520fa246ed47b065625d2459c5f511b92206315888080cb00dc032449d8c8e127235dc7390d7520ae020934a834f133c0d347538c9e25da02ec05d0ea5209e27984170aba0ff4010855f08e1203e2fc85f50056007c12647dd86ee23ba30fc72d0c3d1ede0d4952c8603178c1804075a0a2443c813912b00ea447a3d1c283050a3ef23c1c92526d51d3684a8fb3093642da3a5c0ff0f0222c2163c2c7037a0b0a295c425222e3dbc20590f2884b24cc21245218902239487e44b38aca006c8e84381a8ea1eda19ac94d066a104c794436581b203021b1c73b0d910d3608593290e46254219ac94d21310b6616c84be84ab0954908432394d6238c87c86d081af035c29f43218bf21cd43a6835d101d0c7e47080d2856b27f40d8805b0e96474212ac71711c108ee3e086c704731b9c069411585be251c59d409b80b64742015c321047208ec04d831d00562a7c12a82b5146e0c8c1968a9d153217d408a42b5863a209c0d58363153204f4a404255864208ec0158a9f15361cd4556936926ce5214290852b098a134c5578aa7155628dc554872f05ae06941a6948906c900ae190823b00564d9c26e8b3700564d9c26e809b063a0c8441382b5116600ac190882711be095215aceaf06c50956015936709a61314a4284dd0e820c8411d82390702523429082550e5e29240d283650fba20ac5a08b2916860d345a24255962a2d7c5b18b2d16ce074493e834c8357042419a402b84760c8459c86330055058e1ce92ee822b095491a402b8f46026c190802b127a058c0158947022a026c19082392a7606ac26b8b13164a2dac5ae8b6116b60c7c32b872f16664d1c3d4887303f24752015c1630642209c11d82390bf617e42fa82b509660e0401584d7162629345b58b2b16c2069439789348967042417483f321fe256c5f283c880574dd401583cc856b058c0d8809b063a0c8411d82392a760ad407c84d722fa0e04259411586422d1c0b18955098a06c41908827047608e41e783cd17ca39dc3c182f90212049c02180fd01ea007408a47838642209c11d82e90f052556262832103562d1a4a3c2db05c218a20d5c1ab079d0ad60d880f90fd2049a0b1c6330642026c4a3882702c60ad4459cb1d065a29220b1c2f502c50ad64a38321104e0ad417a8b2509c2026c1908827065a0c7c52293750db622ca4a3c321168e25640d5c09b063a06aa4a0c6d901a524f6592832d149912ce5898b6116562d6c0e884b3269924d60e8931306c9237e3a0936906ae53c449586870a750d265e581f7188506ae75781aa8137026c1908aa101360c8446f8aac813718cc1a4809b039d0ad69ba8972839f073c0fa81f31d71073e84781f71d31026e31982b512820b3411d8239064224d40e78be5234a))) (q (q (ReplayFast.packedGroup 6 0x41dc01c82128eab0a14a4f46e58dca0a14137907c8dcb438413b90608da72a4c4f18445150d1ace38b871f0e460c7a2f7c5e70fa5171e2f782608b634cd45db89ca890b272c5db89b087571dec9c7430f861e2e721d4c97910590c3e4cd8bac822b045449542598f0248e211fc1e1029e1b6c9ba81e103be24140a7801b003a1de20bcc02b003e05e439d863310f21f1c2fc85f5075622bc37d86a7100208fa101d13f21f63fd42418fd68317062c101417982f200ac00f88d5061e17e42fa88150c7e17ec3198e770b6205e41d4808111aa4dd412c43a982f206a4923953f10210c3e0bc834701f2204212dc035009a4f9212cc1990479080e46884852a163d5a0ccc0f301ee059c05288aa82f3080c0cc81790056007c2fc85f5102a2eea101c5fb0bf20964101802b003e17d440a819902f218b456484250c7e0cf490d891684b300ac00f85f90bea20540cc81790c7e080c015801f0bf217d440a85fb033205e456484250c660f24316873526ea08f435388b50e020c3c90d42038056007c2fc85f5102a06640bc863f0dfe4a742fd81990c6614bc101860d07920ea411e880f116a10ec12d921a84074a742fd80810a5e066426b86eb0dfe1cd4319814926ea08f431688b512ae006c22b4149a4a2096c3aa814910260964372419982f218cc096871d1cee171c101929d0331171e92990ff0d0626e436942bf809a166c2e34179857e25cc3199375047a17ec359860f0e6a16c44a785250bf217d429d8889174225942d5817892e718cc0968e770bf6253a359c02b0c3a1aca4a7c6ff0b61252650e808514f9062e0c58aa08d672a8c44a86b290c74dd445542d790c618a45c582d7170111de085847685032524140826d1f4525267e6826b20c924ae54f8aaf05ba2a62431c863059e0b745e3492997722f6416b8bfa902b0fcc87f466786aa242440a407780ee199a48bc23d116b22d41194915810a27ba456c8ad141d00c634d857d006123fe00a8908919b12c44e148cba43e297c79348ad915a274227dc4af09f51ba6374843490f300ac00f88788b630cd42d84895939a28ec04289ec911b1ae40404833919a3eb44658fbc8d671acc79b47f580f20ff22d8c02b0c3a16c44f687f50d6602dc74d8b351cd51ace71b8f29006a1acc78247f59d5202dc79b478580f20302359c59b1e6e223479446a7911e1b9c2d3880e8b63535485a909520162cd479742878b621b7a139c273050e3e82118c23115dd197684d81f71d35171e91685b68aeb3aac1448e528a571fcc00a853e880b0f6423543d5945628bc2638a3486eb09fc1348e9686cb0a849ee82a6867314ac5f142558c520f545d3423196e627c2103c01d138105e65e68179243502be17280af039506e60dc808b0112277a0dcca79010a286a0c5c9eb010a28e204dc14f0135044e0dc950081031c9c040410781aa0982040c10701021e1408985750056041c04086cd0b1e484c5e28231031603fc11d87330bd22752089c10701021b342c78bc50462062c00f823b0bea091a040c081155a171c118824702261bdc376801f0462041c0c58081025617d42fc85fb28b623fc00f862d063e0952089c23103160dd4040812b241a044c8a9889501f20f1431f8404822708c412382070212007c083818b010204ac2fa85f90bf60fcc163945b21fe4a9408983c5079e242c110899e840f08c41238207003e08c4083818b010204ac2fd945b022609561e283cf1776271a089c5fb28b61cd42fc85f504aa1c6430686090e020f3c089852e84ab0c7c12a86d50db2488a103c231020e062c040812b048e163c37386f1003e17d42fd945b0c5a0e7418f866f101e0f144e18267029e0f2c10342cb8d66415a118c8d508ce041c3c2812b08ce475c8e481b3020e062c1ba80810e3a1bec1e2823100860f3c5728ac715720b4c19c4239808608c20cccacb16160b4c560412d83661d0c1b841078c6608e41ba91b50b120dd400f8247048206cc8e48801025a1bec48b8107122a553c119418b8316066409642398c660d94353420395ca2b1c1698ab8810319749ba820301022f149098e770472091c2ba8733059508e601389728103197404093750b1218cc11c85cf18822522101c65d26ea48340d991c90e7e1fd490982031ced1fd69ba80810cba200431994e3135519764e2823d0fea08a401393750cba04240ed922b048e1b2e31a892a8cbb02045a3920d26ea020436589c5047a1fd4113892913b608a4110894f00560ad42ad85650ace16b42ff88b700e6487c0e788330cba293a4a7d20d26ea020436589c5047a1fd4113892913b608845d889d71066253c37d8c4d0d322a524edc89517bd27169ba920d0366472409687f5120a4d7411485ad128f22dc91947f59cee1b2e3fa8081928e1b2c9ba920d01020ad42d783cc8103020411e894704521b2c9ba82470c6a27124ebc9db1c6d251e3658e76822b251c08a8b1a8d97020431986a7848e171e869922a814718cc12340818d4e04ac0d9812d0146010c4eb85c70b92009c400956d122e0202051c9d70b8e06cc09681072392553c2e480270e7e20040cb93750df6245c48a86cb0466170c33c82410bce028c02e83c693b707dc79b49d786ca1a9e8e486a686cb06cc9ba863306ca48ca4eac2cb137d274e0cf824c939f50dca378232939b022c04489d69397) (ReplayFast.packedGroup 6 0x23f4365819b0daa1b64646810d0aee1adc06d8322830f037c31983cf0242048c94e83c9102a4dd439a82f9176e08dc115880f032a0f6441d8187174d08ae1e483cf0e6a159c2d5822b0a8e17b406c84050da10a2e3e98b2481bf18cc06f83ce82e34dd418f40df8c6618b49ba85fb0bea1cd41e4929d09ae048417882e9047a2edc0b8833d0dda0a2c45b804514be270c32480de82e30f241748bb70242046c09184d702e21e14416832302ea24b411543238a5e0c8c2128c2482e30ba436c817113861c0446b89c1046622ec2744a5f917a2b64274468787b2270a0afc68702bd25f6396842c91a30d4c4be440b91a2102a529c5590ff5006600c87c102bd28c61de84389457294c7a1496b9456110c61a421384264352468c96b11a126de4db81f303ea3b7a438c1f303ea3bb206fc23301be1caa239c63310e10d562398a31229a0d540ca407980f223ba52ecfcb1f2e395477a85810c9d294e7918f171eea318c7b14a51a37216049634a4b8ec250824a0c7c905c524de1de89368d970d5c3654473a6661e8a0f7c1ef08e506661ac8198815702ac98245ed86a62502117c5ed045d21960e08864918706fc4614999803e00ac4cc48f9803e00ac47c43ada9c60eb218dc1bd06350de69cc8378913f070444f44318e4610c2236c4dd025211b420e83bd083200a421b824708ce0484178817514960ea4527c37f14b5292e51783d70da631644ba86570662039c7e6446d89ae13741238353148a048417882eb06de11b401483030d76250420285790da30c8c41d8ba688db091c52282f106de0bac090824103660d4c26b84dd0252106c29686eb0a4610ec36888ab12ae20541e4801b003a003c236814b1496293c186883b12ea061c1e58abe949f0e8420787e0949728bc1d48b24948b119c1234a3394663d2251cd2cb02e604ec22b43d787ae28aa51bc6bb257928ce108904894631e8c987914c8da346cc3684a2f96d22d4c500415b93fa05740ad8ef2945b3bf47c184871eed28a672081f71ee1071601c81c4944f054401994c4941b39dc3f047cd8f9a05ca4ffc33111ba0c9452e49a784c2269c12f495586a617dc01487390c150dfe1bf895493fb3eac84681591e4d262e4c58331065a2ce24c5ca4d065629a2094c12911a71c7412344b3a85212ca466c08713fd22862f49235257912160438aa2879727f41e4433b81b60cea188c98b139508ae37a86eb119a14ea094c1291346091ca2d927908cd04a611583110252091c0d982eb04821c9c4d193df079616442ff94370bce121445043cb93460f2c9b18bb7116b09541a48ac08623213c41d87a3048e0d4c0d982eb0482036411181068457268c9ef884f09ba135c188824706a61ce40d9846704820bac34585590bfe16445608ba7040611ac469822b1281080e10181f71cad0c469ef884f10761e8c506811b048e1ce4175868b0621061e45a8e568253061c09481b3048d0c461a9824106da186405683108a8f17a495e9463020e48d206cc26104be036490f43a18742151a194c8dd17060ca458d49d98e6e147c27c495f810a2c7a497c08913b108be11794628f0b17bc3c284f68ae715cc4af4893a29e4554497817288e71a6c23944b3a62213dc30c88930965197632e89669127006c0f247a394421e8c44946b38e221aca4dac9b504fe302a32ec65d082a275a512d12d144a52a24dac9b51815289634e869f2269288e4258782944309f413d827f1f99244e48990f485030a049734a1d9fca101c780462181aa09722dac5b50c41286e72087691db11dd60d18447010e1dd250cceb3016e3d02509c015008652f2122c43b048905062f2835522fe05041ab82b90ab1283e2638c2893bf277c24c847f1fcd283642583a893fb2edc97849f1807a00e477c437f938e0dfa4f7c1b509ba049a4f0c9df224a121c7f549df9fde44a4240913293b73fe48a08487226d2756895912f08fe448a476c02711d927461aa825c939b16ac97041c7a736071a327c0b726fd145628a9328863309743278318938f056c0ae8ef8938b1b9c378891a87f31b9c37883f89103220429d49c186aa1bd429781951025263e4c7828304de3e924dccbf71826111c50a460b8c160c7a4d8c6f9249107660ec82f88da31b441e4410d8ace510c08649ab88de1934152477b8de225fc337421f8ef6087a492c4ad08dd212e4258924933f06440c4816c93370adc15c831186221dbc060494f929e0a1477881eb2059253e14281f703da39e2425c84b144e1104519446988d22bba10ed3a504391fee4a780d2814f029c3fd497980ae10f222cc3a908b205aa4b9c43d014e13da014c713005125b606a84a686071c441814963a9ee4c424a8c46b246225b49ea47d38fa639b225fc6b3097d1d568c8858324e505ae3aa949c82cf05ac0b380c0929f053c30d492b8b4214ea310c72d0c421a92250c4a1079d245e5db81e311f9234687584071ea922d63928f8a9157067c8f048798c9e4cea188c0c106222682416c4ad080920562c385850b024402305c7190c151f4e13782851d2e07dc840464d87b248da260c1f71d61087e10f8962862b2edc9ba84c10e222542189d251294e0c54189864d27a11dee4b1850d0a262a423a9d3cf0ea504165668261020a049a3a9c1e1120a1d4c0a7477984be4bfc2bc421384de3c8c819906d20f6)) (q (ReplayFast.packedGroup 6 0x94e01d8253258912de11e86d111a9071e2c281c6896b31c47de44b18b122244aa544618522201a0e4c03903910f1e01993bc85e706fc179820b0412029429e43c58bba13b4230916b07c90eae38d83aa84f309e495f434da77225e40f343299dc61da47234327857a078218cc969042a192a15bc05b11450a2e3728b1c84b3222c77a41d993162c943e18b8a83832f6c1978a7083631bdc37685f7063d06864ef89e0817b0adc46880c0814323743b883270651027e2cd81d6813b12d42d586490d1501d69ba802b0142070425880750362434c05e8eaf0342027404f937704b107060508075036200ac86980bd1d5e06840e0809f096e009c96d88f4838301d475781b1017a02743a590d30056138425b831904b1027e03a809d013e1e04950412f85924bba093c1d9047902860508075036202f4869809d013e049c4768258824f01d40d880bd013a3abc04f83190e95044e2078ae08143028403a84e1022603cc07b92db0362049c3de411383621e22050c0750226028407b80f30362434c3de926b024f009c47a40a18142044e03a811301f2048408b80f701e60f3403a81b1025e02f475787bd013a027c3a581bd03820d9c27f82f8822701d40d880bd0632267a082c84f27be2292050c1b10d6101d69ba94eb014202040898075005606c49ac854680eb02840408113014206c4015828b078e16341df823d06de1b4417582f723d603fc91282c909fa51cc1a692ef020a434c093823924e219340c8850308024eccac2807501ea09540e183c480eb242c3728075155a28ac521815d2a050f1e05083c70226168c11e82f7070d158e48f823285170bc411e4113814202040d887790ac60a2c05081b10a8e02f417591eb046a027c0ef81128ac706c418cc3670a8d0a2e05083cf036200ac2a3812f017a434c75782f105d60bdc11a836706de4a8448283190a0622ec1e780ff23d60a2c485840f078a516c9d9859112a90a2e1458aac8a07518c5cb84aa8773169c1dc44ff93f24d441dd4319a5420414068856d28c60c6221fcfaf214e121c850407d887e01f427f876e896315ac2b185ce8627264c2d842c788fe449a161cb4717ba0cbc53a411395c2044c736424f849e39ba0bec5930a39044e38a8b94814306c40be8113017a028411e82b5a3fe1bfc43b417d82fa06c405e80a1025e4764089802b0b120ad411e91e128e626a491942b58b121ab435f8559056a167c11e88b710010ad630d896e82fb06c405e80a1013a4b640d880bd0142027c04e811321a6497409791d91d5e08f415a84d70e3a0b0c2c8804302fa219416342c38792525ca4d85ab128d05f6869925d1cee135c27081b1017a027c04e95852766010c43282c3036202f4869925d0142476475784c50d6e458428186bb15f22bfc51e8acb160a2b44287817c856b044c0d880bd014208f404f82b509c617b439f891110490ad608990d324ba06c405e80a1047a027c04e812f23b23abc2588ae1004e39dc3d98905056a46749a487d90ace03449f383128963349c2588946858f06c448282b50aca0b1a2f8c07d07f517b62c793750d6a1aa437d86e70ab203fc40080190479156e438896689ff13fc1fe42db8dee1bb445b82290ff50b4616d82d1164d10a62ad842889bf1b649ea41138362048408d93750bda134c26f80bd0a8e044c175836f0ef6518c11785650ada17c4462477b8362151c1b380ff05d621dc17889ef1d5e00ac9c280450f7a4ad4427851f01b24f8a2f6c1b10bda1de61788546861b01ec06a830d118d17b62f686f90bda239c1b3823505d64dd408d81b10ef212ac0c1852f0dd617dc3c580bc8ef317b4473836f06ce08d417b82eb26ea04840d8802b1d5e04bc482921f0ef220ec07f8b2515822e5420784d7059224c444045ed91ce08d417b93750bda1ade015858f23d21dea2f6c8e7046a0bac9ba81b1120e239c11a81b10bda02f404e92d88bdb239c1b7836705ee0bac9ba8121036200ac05e812f013a00a44a8897d10762e5435b895909ae4e7c16489310bda14224bec0290d7615e24accac1081e2c924a8c3a106fe0ea452148e78362151a46bc22911cd234603d830d1d6e268245dc97f25ad20b69788ae08983130486c432b865629241968b3686570cac1988a64904b39dc57045778aee2b82280c6ed0a01205658f8abb16de2dfc0e882e6864f2cbc1938a468f870cbc52d47518b061d423b8c9ff06511c5653a8331168d1b461b3823c8d6f2e744c38bac8b93343c5ca45478a8e02f22bbd51f1829151e050823c86330c6408244a18b2250da1e5cb550e2a2da2083c10728c6269a15cd1c10572204a191c5f90bea1f0c365422b92a2258a0c3cf7305123be2091c9d1104904365908b1f161e2c8c9268b1881b7036c08685c9048e0bdc06d410d92b2036e08680db024623441234123821a163c06d84a11b2204844d886fb26ea091c12082f105d619bc4478619044a048c0c387e1131d061e1e48bb71cda0f2c3b8820f145d048e1e4839b0c5225d41e58ac313d225f455e410d81b61284123836708d9037e178824681b718b4319863526ea036c35383c881b718b406d86ed01be17e42fa8735003e23f41ed40db803e036c31685f50bf21acc39a93750c66165c1e48c8d0c15036e31685fb0bf217d439a801f26ea18cc1e783c9253a048c090818707e6) (q (ReplayFast.packedGroup 6 0x72673382cd03923ffc0eb8f00839304447ec8fef03c61c2c7c841118392044473381ed077e3fbc7f0804f055a0c7c0f18f911e0202dcab7875b0e921ab218fc11103da0c261e18080855b04440f683c30102044473381eb03c63e420f8d34f15c107b67f7807503da3c044d98e6683db0444733858d039207ac1f18f908223399c0e4811103fe3f92088cfff022202d43ca876b1e020f440f68fee82233ffc0f88f01039208447cf822102210126038802f016e012499341d78b0207c40e481d71fc20c2410882151f3e12d425441c99e0218cc7ff8e670c3a07c47f780b709a23f842d781c883c718cc15691b30b4a078a156c2290b4a08640118d110579078e18f81e083af16bc7f781c983ae07247ff41d79a2218cc33091b303c614e409980808393075c0e481f71ccd075e10880591f3d07262c081c90f2a1dac3f78b791fb2075c0f6cfe5143a024405b8e6683af16440de835d0bce07fc31a891680ab07b42c0805503ae0e320f8cf911fde07c43858fd90b0200cc7808a1d016e221430e81fe83e300cc7f78f9103e2166c2c0804d1e0202dc44294c1055a019c30e8f9f042a1d6c2f48fcd0f32075410c944b066d1c2e1698f00886701340fb858100661e743cc87610fde214c033886b088e10ca372c26901191ab60ff83bf1fca0e347f045cb8b120d8449585ca8d27166c528434d829e0d321d7c0b7075d198e8ce889f1ce50e8e18e89c702ea14f2024d1790e92013c211804907450b1692582c484e71c4438b871f04e517ae2ef8859134a1c4c35645df848e08f4307823287f3163c2b583f88bb7196431b87a48bab200412345cf96aa28042218b5a8b7301d412145b7872605e2117c437045e10e20c9cfdb090e442a0c7c18f032622e20dbc739036d150675582771d150dc61558540836f06dc1b845b58ce616d22d1c1950b9d09be10a826f276113f601c8211279907fe2f381fe864f07942b38662839b1c5c388814f064d012e31c804a8127104c10a8039084601c404987650ed645e43ca83e10a9e0732258cec903e64292246c973262111ee20c8bae885f23fc3f943c790da2f7a1d2c49b0e150e2e0fb8d850ba10dce2c2803304fe07cc0e541118222090219bc337114228ca19bc581011a09040588e8704d204443688c4c822317a44a1408d811a402483a8111210216040f680751d2e00cc0268f25016e55bc15688850eb6084410a861d0f3240d483281510dfe0864185ca37048507fe2c884190bfd044608881ff20d50b4e20880b71275044604690091d2e01340f58033022241d416990690616019c3ad8749071a5614837430b9d2e41d405b8f2485a70c2c74b41ff811a402474b804d03d607fc169906883ff04442c683bf0a39044674b808d201207ac0268111080207fcabb906883ff04440ff841d20fd07fe7d48111083241bc200808d201201340f5803d20ea3c9405b807102b24f6a088c1111f5207fc837830b20d216349c887f30786004c00a907d091a11ec83f884320f10c2e0469009009a07ac169d0752aee104479241ff811a402402681eb20ea07fc83484032aed07fe0469009009a07ac7d4907506e641ac1c6889d0ff904467d49075011a4024088830b20de3a5c0f5804d05a641a42c683371e4a02dc20381ff042250e481a4337877e41bc2d18f2508020234804804d03d641d46ae80b703fe084481a8633037e17a425887b1002654aa185ce9706160b4c20c9068861704446ae8e9705a641a42c683bf072a005c21742d3811a0cdc80441ff807a356404841118c6641ac088906903fe41ac7d48e9705a64174151827d15720f0c09542d3a0ea023480480551f52357416987d10eb61d241c68cdd20de10842f5841907ee051c1d242d38d8a4e7a0ffc08d05a64022088cfa9007a0234804858707161fc43cb811120ba07fc169c1eb1d2d07fe01e858707161f9c3cc8c75110e0864368883a822307a43c3408d811a42042d28111045206f46ae81ff057b18cc2c484fd070d07fe04690810b4a04441148d5d01020e1c3308538811b04441109035011a0844792408d9d2e04441109035043202d43c687a10f1e21543ca8761011a41740fb85811abe356c79282d303fe154c2ef85db0b7216dc396869300d61752046cf251d2e07dc01985810222088481a822904323574169821103921e343ca878f0f421dac42a81ff0aa62a842dc85b70d1a1874185906b176e0af445b853b20ca41fc0ae8883011a1004058812886171604184c1f7009e0f1a088ce97022242045f2906b061202d440c878f01621b92184c23d1e4a357410a82110e2a419481a830906160da41b5809a8dcb2154372471584224af481a46e5822242040fb858117ca41ac44d82408d6f19fc4c043b994961e521d8c07504810c7e176823c822316940f083870cc2044411e42d380e201bc83787292069075e2cd87fd0e921d5c3cb885303ae072c16983b085030c7c1dc427381a610d497d817684e30a0413982711f791ad60d484788d63007c00a801d102d1ab639582408d5303fc449468b80724eb40e4464b8b0a09fc9cd81ca8c930db4060461b919a2d3a2f6c2112075158e0c8813d0ac5173e4cd85c68ad71cd42c586e70bea18ac44789d28a8f01d4123453d949a1cdc8fe8a488a07179c60244ff96121cb458544fd86022242276d2d9081d) (ReplayFast.packedGroup 6 0x4dd435345d5a6ea1c6a2e1d3751211081e9ba820681ab4dd406a45bfa6ea170a2d3d37511c10c869ba83208b2f4dd445b40cda6ea033211dd375047515e69ba892c8ab34dd4357453fa6ea255a25cd37509710ede9ba83b68a774dd44754539a6ea1aaa274d3750d8512ae9ba8904894f4dd44474491a6ea224202dd37500b50c6e9ba831a80e74dd4039400fa6ea003a23cd3750b4d114e9ba8596886b4dd421a4403a6ea15e21fcd3750ab10f669ba853e875b4dd429d439da6ea14e21cbd37509d10df69ba84aa86f74dd42534379a6ea11e21b5d37508a50d8e9ba83d886034dd41ce42efa6ea0e5a176d3750601067e9ba819e832b4dd40ca4133a6ea04ca076d37501d9038e9ba80e281a74dd406940c1a6ea0302169d37511d10af65fe8a1108862fca14acc8d0e510a4e14a880684af021425441c984fe04420aac07502aa0dec4c0415580ea0dec9ba807517ce05540bdc075003e19a433287770761055637485d481e30bbc33f8155130219a47c7864700ea007c0bd861310522f9c26c924501e20724400823c82ab4dd403a801f02f6184c414867f0b4a095c0aa83ac84af0724400854683934dd40bd867f00ea007c37d88b70c26538c17786b682f74dd44148f8f05de19fc12b81b310024a54149829102f60de411b81c884af20a412b81db0479095e15e8f8f0a8e20a416990bb0e7601d400f82570cda182444f42d3a6ea19fc17785470e763e3c478825700ea007c6bb86c90ab216fa15ecf8f052619fc1778075048e18cc1b1425ba98e00ac9dd41a58346069403a8a0a845f4dd40d4886e83e311145ab4163891e124408840fba66a17cc11740b3a6ea058a02cce551dea07c42c880fb1f9607dc2c08fc5016e01647cb8a5d0422104c3b2881901663f242f381ff1f823e2431a86eb0e51016612d811101f607c4017805908021d9425085f30c3a08843b7405980ea0d5c12d81111f8a02dc07d8fcb03e216440fb82bd1f8601247e08059286e107401493531f921e7c9b683d7077a122c7e3405981f600bc30e80590edd0af603a841913d9096e7e280b701f63f2c0f8859103ee160401782bd14ba096c7e08857009218740ff8fc2857b3f14209870a84b74dd437382ed0de2169c46141f181f63f2c0fb85811f7e3f1405b82d308224b4c7c48a5d009e01647e040fb9f8a18cc07d8fbf03e239542018fab03e6096c9d78f89144222348d941f188020daa07dd3751caa07c41df8fc1009e3bd41be811126be3eac7e2863301fe07fc49e8fc3130610740148049057a169407d437da6ea07c47e283bf1f820f0c72a863303fe1b9c7e18983009203ec0408631123507c67e280ff0c6607c41fc8e551dea02dc03a837d142907c672a85910c660f8c7c4804d01f63bd4088861b26be3eac2e986c11f8a07c44d9461b822239542c8863307c63e24026937726be3eaa1fcd3750d720fe212dc58704b63952201d3750eb6162431983e326ee27145df80fb15bd0dae20191cb1f850cae03a88ac831f0cac58e8b89065e295204dd3750442243411e836906d6063c04d4511a6ea1c220dcc1b90c3614f20fec51103f9012e3c988510095120628e855f26f9105e20b874a88e7163c2398609086907b60ff91c3284d029e053843880db12b44bd802100d906b60d6816c83a707b40e98499090244e23a8c49b0c761d423b8d375015a13a23a8c75123211dbe77a8fcb1f8a0ebc7c4476593063f123adc07501b51d5ea14881324350ace15987ae8093013c024474b904e35e239fc04f26bd0f2e1e5802b0b9d0ee601e884907724e02391c2a912810fb61f688be85db1bec176418f8322063a15bc723056d15c62c6893680af015c3e243578bd2499a078c35701e10d661ac8570819b047406643ad8b120eb2396c1ad147105062f181408e5306f448b4315837a0c5227dc4fb1211116613384588e37164c48c46a78e6a1a9a38ac07513cd1c2e37d86f91f911c2603b82088d5b03fc0d487cc8c93010c8b042ad855a2c72242c8950a7a12144f3407987fa01e41fb459b8c6622aa25ac07525ed12a651684a9022212047bd44a988fe126477d443388fe397a1c6cf3f1e8e3c1c79d8e39086605421bed1eb0a8d0d4e29c91b282b7056c4fe8f3502ae3ee2176d38d111e191c173c225114106de39b84cf118906be2c481af0c6624744d1946f0bca4dd429c8080835f18cc072d3751279035e06b893515b601d407281b7244206ba0dbc07501ae039449a8adb13724bc2072c0d7167a01d4173824104420bb40db89711719035e173835317ee21dc8ff82370c5a035c0e6853a81af0b9c5fb91ff23d601d456d80e501ae06be456856e81af0b9c5fb91ff23d62b6c316835310ee1be40dd8743035e2ebc5f98121133e035c1be41b785ce06dc198832514da1ea45e742e786862e3459e81c315b506de1a981b705da47fc49e82e72a290bb64dc83a085cf200447241b786a64f7c0db8235127a5454472838d05da0784173438d92720bb4472433784f64eba15dd37524ce0884a0c8709047a01ec15d8648863f16042c390f4855b28140428a5483db074c4ed41d7854630649c741c986861bdc3768347067a091c47d8539115504460888fd91fde161c73381c91f7a07cc0eb93af0f4609a40468f01016e0b4c9bf8f911f3e078e110883e83af04447ec84111e01))))) (q (q (q (ReplayFast.packedGroup 6 0xac00f85e70bf21bb437f819d02e2094c99a843d0da206440c481970fea462c1b192370249094e2fc802b003e179c37681710dfe0fec4b180210b8506ae31983cc833b17e4015801f0bce1bb43558bb708f206ac259819c83571bfc37685f90056007c2f385970f8205c4355868712c64d5c1898bb7033b1b44015801f010205e41de839500220a020a3c6e708e5050e22986790cf6203a076c5a3107502fe1de92ba816b06cc9b1406d8dce03b201dc6b9006f1bc4373859a8013163c37885f708f20932001c03700da000c37d867680070024261800307060d141e9853302ba145c42287ed0709002603686fb0cee130c1e9815d000611f41a78489056200ec2b4806d0c8a4df41a08383068a000c1e985370a6a161c10a87bb04a61f9c0048dd4807701b437c83d3000600ec1c18533068a130c24b81590a2e21142524003817e0f4c03685610ad2000c01b84c302b202d423183d30986056405a85370a6614d40a1819d150a2a0c2678146833b0f4c261815900da14cc29a81a728ba2a341a88147033a557c0ff414382b201b42c985370a6a29f454388d9151e10341a885e70d664c7205ac06d0b2614dc2998535016a0e3c9a98a8711b22a4454783e70286207a05ac5370a6629bc53a8c6114e500de37c806c800705341e98569006e01b429b81ab0562152c00184c30526118c0ce83c3068213c418681f70ffa1fe40978797108a02d4044833e852710041a540038a5a01b42a585930ad2000c9c9819d09e20d042c093a7009e1ff494b879708ba345c37e86bd1b22263a0d5c06d03561be426141ab898a142c3db40bf87a601b40d58561250605f420083bf077a152c27882b1005e4ecc2618293017e05341a5c33f108245e41f2429383ee01b429a8267053646e422e87950d3e20dc26640bf8a6a192405f834f103a11d426541ab868206ac2b040bf808601b429985350c920a4c07e834f0f9602fcabd41ab80da4a0c2a581ab0fee200c1f2433f8a661462186d3a70356328a159c3bd090101b61a583db074e15842c183d308920d44036841b072101b62c1844906a2179c01d87e5069e0e94278806d0562123c186406d80761f941a7858308920d442f383a509e20acc2b4833f092a130c279940f00da0fdc3fa91c3109d0e9648e85c10e6a203c3158362856700ec3f2834f0b0611241a883a509361f9c3a4833f09e20f04159433f80760cfc1a0806d07230e4426143a787b60d2c1d383c3077a0f4c278854b06824e9c3fe87f70f2e200c1f2945b2afa15a21f2c4010832384c1a843a7869614d41e982b1074e100420c841d06a2130c709848b2b2620121d3c2b107a60d2c1d3835100e211ec1f2868d0d3213c431989a287cb14dc2998535099220bc418917910d20f942a785570cb111ee249945b0ad10e9e15883d30b220f6c1a585330a6a179c0ff802b0c661cd400f84f10d8e1a6423d8611028e0fdc1d38c4e8c232dac6178089146911ee2c881ff0c661a3a20ac3630c9a488c25784f501a50f6e20a856107b60f4c1a5858308910f6e1ed8350887319f491b430d8a6a0c3220ac3db069616441e98351082a4e1426144158a6610347098805108a14742b484992b110f6e1a583d307b611ec2b043db8bce0f6c27883910986106c37a86ff0cee10542418439069e213c27983630c1a0fda20ac41b00760cfc1a084150f261c3221cc49b090615a4a07834e882b14d44108835194e0d3c036943f05610f6e2f383910986106c319891c872314cc37184150fd50de62aa916c868b0f4c26184150ac10cfe8c891a3274d0c36312919085670d042a581ab8a6e14d4ac3416f856621f2095c5a7130104265d7816f276605bc91081a9021204ac27083bd067e267c0b6927b102204ec3088a310df206ac18683a9164a0c9e22b83a0861b01d400f823110960f2c18685f90bea1bac1f98452861b0be411b86eb08a6073427641ab835249ec0b6899f00ea1c7415281ab06760c342af87f300220c9c2ef433f8dfe05ba095c16f241e1bfc458410983524e4c2c688f706f2483c1f792a11162042437e8345068e0cfc310812b00ea007c1c887ad048d0e46377813307b505be5d7862f244206a403a93b500860e440b781750f6e23dc0c88347077a1ad430884390df6007c0d084330952212c1e58211016e1cd42fa86ed117a18b43848995141118be0d4807501e61ac21bcd44725420de2104d2fb0042082406c412fa83a013c63e40b3825e18bc097873501651b267d78fb300923ec20e9c6c903a63fcc088470991fa048a13ac709022209d4046470984ee20e2374cc4d05123e541088ef28867481408884331cc51b260e989db022211fc7f846c39a2e00cc9df444593ba29dc2228a7e89f3109428184f909ed06de9ba81b68b374dd42cd4353a6ea0d4a239d37508e50c9e9ba832684e74dd413945cba6ea172a217d375085d01de9ba80768d6b4dd435a4281a6ea0a022b5d3750ad506c69ba81b08a574dd429540bda6ea02f22d1d3750b451b069ba8a52820b4dd408242dba6ea0b6a186d375061908e69ba82388d5f4dd446b4621a6ea1882083d375020d1a1e9ba86868d574dd448046a7a6ea1e12336d375115519969ba89c48c9b4dd43264631a6ea26aa0b3d37502cd186e9ba896c89f74dd427d460ba6ea182a23bd37508ed10169ba84048c27) (ReplayFast.packedGroup 6 0x4a201fcf390b7a558420a846f006a3c74138803f0ea106069c28157011e060403a89b91e5d060637f91ff03023c9c2928b3d01720cbc5ec41818dfe47fc37c89d90bce2e84a1488ca82af023c0cf86ff0dea1be40ab956103021be437a819f02ae558403a88d52442023c37f86f9025226e41219385180e06643a64157811e1bfc37c81570d1a0704910807509c20ec44dc938503320f920e0c15700ea13844564157811e1bfc37c8157030301d409488ac82af1bfc37c83f5013b01d4236408f813a488404785f50bf21bfc07f86eb08a60fcc31686f90bf600ac37a822f0301027604781c10bea17e437f80ff0dd6114c35983f30df2067c0a385fb0dea02740ab82a705424ecc4e683c882af18b401581570e4e06061aa8a09173a022459241578c5a00ac0ab93b3232a47f408c811f0a5e0f2429f844d03022e840604157806a1e8c0ec81572122422424381b883b302e4497853c813b07042fa85f90dfe03fc37584530d660fcc316819f028e17ec37a809d085e0f22047c5f50bf21bfc07f86eb08a61acc31686f90dea02040ec808f1e621054137408f84ce3ce404782a727663ca20ecc6ff07ce3c9c0e086f508ce47f40ec43e78bea17e437f80ff0dd6114c359862d0df217ec37a92210a4e101479c8f271e6208bc142808f174e0424794422f8df203e411741c1810217d42fc86ff01fe1bac22986b30c5a1be40cf81470bf600ac37a938507ce0fd445681c087eb488427141c19e723c9c7948f310906138c91091ff03822d021f3c363080a4f6436e84e2833f18cc37a86eb033e478404084e10dea1bac0cf863329c10f9601a90b7212a5284a824245848a4db21edc67f0b4e1ada1eac8d50a8d05a60b2816901810dae0ff94ef086d098612e887904c100c67f590b3224a3b74898803122650c1e069830706d503b613380ed0f450f4e03a884a87a33b5c2118eca877708c449f8468875f0ef45d743a78dce1bc41808008874b09fc37243918582171a1c4c26710190c2e870901121be3d0c1d78eb485c31be437f812885331a1435986de84df11bc15241eb840e0792037c4d9246100d67d98ef31ca601bc7dd8633016e00d47d681ff1f62101c18486330b1a0f8c7c3804d03d655bc3af876709fa3e5403a943726a62852048c43b061501be04880351f5a02dc017859100de3ec40fb84d1128a179c47c8faf1f0e2edc2d783f305c1024601a8fad0c3a01bc0ff8fb080df00d47d681f7016e0f4420386c900ea02ec4f540359de6394c01a8f9500de161c1088298806b394c05b83891f7610441c1893b0f7600d47c387f11f5616943b6821504de208c0488fa1022222647d843899ca607dc2bf80b708224cda0b9c6f70dda14ec0b982c10452165a1c2c6e70de2034a1a8c6f9083d00d63198fad006a10048e586ff1f6210247dc40358c661bec0888fad0b0e00d41c487ed10a20d4401381eb01023e1c37f86ed236620cc1a9868d0bb50d467d683510df621d437493ae86a318cc37d8fad01363e1c0f58589286e1bfc2009513275e0c1413a434f8c6a04921a5d3f70846185c3fb4341824220ea18dc17d0ae90bce2d7805f06350b862c881ff06ba114a162d19d077616ac162415f85e60c0a085c60f0e6a057c36540bb877a020205cc341017629ec1a582e106961a3451d88e314fe042c05d8a7b0ce61a9443d87e30172299c53e930114d902e608580b9069d0b862638a7882170b84533810b06950b86170834a817729b453e8e2701750d3e03a89dc828f1f1c2fa85f90ace051c4ae434b9502537453e43458f820eb2085ca3b05be1c7452b40bb94ce042c54083450175042e0858a66868b4a7453e410b94fa134c436810a85c30b8451d410ba3ce042c0d38a6c821701d44ee8a7f059a02e43ef885b14ee111430f8a3a817729fc05d839b00ea2774085834514ee12ec53643458e6210b21a0ca7d253a29b2192cc25141e30ba186c699007a0a2442492c90f2615544288e6083cf11fc34a41618ace190c0b081e6859f1c4c38f83f91239088e1348250842711dc27141c9807a0722102d29109c50726144844a82fb09f40e4411580e21a2c9d1854f27e50356167836b0042045406a417b82f205ce0a791d0822b088c10240f5858216b40f2801d06f5018637386f105e6034c22983b10c3208a437d807503521c1c37c833f0b1e51bc1fc80ff02f648840ba9155229e48749a2817326e204546bb813b1a860c340be83f500c20ef407a8a2f07ae31644ba890b0ae6131c1ea847517ae0c9450c40f5874203d410987fe861b06a40b9813b0a110bce18682f3067f01d4469430d8c82163c0bd866e85e7190438f86fb01fe163c2fa86130d6608ae37d80ff0ad617d42fd858f0dce1be40bd922105aa0c341e6822b078e0bca115c0ff25361c1c115818911dd0bce0158079268624fc179430d85aa488462342f3879a27220bdc6690dce1bec07f817b0bea1f04229417b80ea05ea16ad45b02e905ee373817b0a7226ba168d165002a4fb2158c01f0561008e10c80230eed0b3e112948a856318241214293822e0464040428f822e0fa2001c00323990a06001862684ef000c4264077835201dc179422f868e0a9a08ac0f7045d03c608a827701e20b4454f82cf153509de54c8b1b022a0b540788b1684a70a3c9dd419da18609dc82d41258c5a)) (q (ReplayFast.packedGroup 6 0x21c04589f6825b2b9458581972aca2c2c0cb940b15e604b45598237161a08d44fa844724422abc520808b15fa06ec3a28b07039a2bdc37081a703423daa0e6c4470c0602640fe87030ee904b60968b0b233e4a745864197832e151a0d0c4511605065e585929d15c9056e112820b0dae034a096c07513e9020e06d804783e218744cc8baf008e18b431985910bea138411d4047832e07c45d780830286011c30e89990c6a18b4319859128b639dc2fa83230c16068418086f9045602e40ad812d159106863d182a71575065e041945b0b221fcc00a804703e200ac30e89990c6a18b40e686eb0db61b6436a86e705aa0e2429582a70172281c5cd8257163d050e1d78080810707c430e89990c6a16440a180830b5e2f945db835d0d5d020e5d78143075e1c9c0f8802b008e18744cc86350c5a18cc2c885f50c26182c5aa8325069227b40418e451e863df47868f7f00660a14349414383e218cc2c881430d1d055e3168633114e114a0a1c047034207c40158baf0c5a16443f980110026050c451941908a60eb416a86d9091a24fc94e821f0ae6173a0a1c1f1175e4a742c887f3002a004ca2d804703e218744cc86350c5a18cc0a189650bce0ff427d888903da0c8c928823d0322065c1bd918b24ae1be41a08814828716440d087f3002a004c02381f1005618744cc86350c5a18cc49f83bb03ca173c736840f09da17a40ab8457046e1acc3338339065e042405c4047834207c40158baf0c3a266431686330b2208bc1388143008e0ebc49f824d06ce085c94e83bb0b9e0a642b7424d927e00ac3198e77253a08c2023c081175e050c0f8861d13320684138802b0b221bb422986350c5a18cc023421786460be2023c22f0da210ec1b386ed079a11e402382f90d060fcc34488c30979011e393831d008e0d9c19c872f059a0d7c3ed87a70b9e09340fc821705330d1c4a4424d852e0d9c126414383e21bb40a142718dda073631a862d0b2217d49e182d2834307c45d7861d133218b43198591034217d40e686ed06ce1b4437f85970d5623cc17c929d052e0d1c57780b904e24f0c45142718f9e10ac0ac898c839b07c431981cd0e4e09c40e681f10bea2ebc31a86330b220a541e641cd83e217d430e89990c6616441d7945b039a1c5c1ae86db0dd6148443f828786fe05d41d0853c839b07c40d0863308a60a1c11b81cd04de0d5c96c807b072d0a1e0d081f10c5a13a42c886350c3a26642fa88fd28b62ebc31982f90af21374407814f04e34bc457741a183e22ebc30e89990c6a18b4319859128b61fcc0098015010226dc1d78aa315d217d40a381a107420c9ca0c92d912ca0a643338323046e2bac2e18aed159242ba0d0c6ed0dfe1bec0b885c3034109be1d092f11545093695085de848b0b845d741f180ea07fc2508241048e10ec0f88aa312ee0e841b382b515dd07c612381ff048210ec00e81f106ce0ad442594d283e31644120824703fe10ec00e89cf031217fc250923305da103c97889fb03e22d3200cc6690031090e1d282ca8083010401c8f4e833b0e940ce422f8bce0d3c2ff420780ea25d20f2c96b184907064dc893f2775067e307860d28690606a8a820f042a3c6a053c437014e0344329414b88ce4bda025c04b109104a602c827d20a9009e13f869b27a5007603a8739025200742ae85f707f2052c45193c3004d052e39c8129003a0fe42fb85e5048208a404083531192119c37d83430296516c15a884b144605ce4db8ac082530604120401d803a24742ff858f0b22009c0a5805f176e171416283db02e604a20a5c241109e089c114822102960d0c37f859706d20e441e482b51096035c4db8335074a2ae20a5d1ff109626dc1d083c91541009e120822106ce036c01394db07422a8202dd22115c100761208229044206f439c85fd00e60a54248824d06ba17340ca82d3003600740cf836706da1c0491f814b00b5067e39c824104520d8c039940b0102235401f86bb0e020da4103943b03fe0f241094073860201ca0c0c5a90b5a159416d8385046a0eb443b85a50b5e06049b683cd09c211b20c0c71d0442159c2d6856505b616a41c28739029e1b6c22c83ad10ee0e845924027848253841b6873906ce088411480270aba17942f385f707f2228c0088395033d009e114822106da4c5c02b80c10e720d9c01381810bfa0d7412680d305a6129c0ca83030036007491f814b8a4614b40a54181845208841b6931700ae0304a7083670bfe17c42c881810e2e067e06b840b03ee0c644c484e928ee2d1a0c0c2290e720d9c1d682eb03ca006c27c80d682af18d4316863328320a1c10540838106253410a830a813b01d4a2d80da810f021c044853c811f18b4365403f8dfe119c25a4005833e001420e803f079e1bfc37c86f5033e00142fb80ff0bfa22bc047809d007f01d400286ff0a5a106c294808f08ce0b0c1229086800b023c0cf86f9000a1b3401f815700ea22b44678a17182e2fec2238f2e82af1be40cf80050d9a023c37f8198807f023c1ea400580ea001446a808f048d001637f8157033e3cdc37c800527660ebc71b87a313ae1b0c79540058df2055c79c819f1e6e15f40c0808f0dfe3ca401f8f310c72120c03a81290d1a136c32c87550a5e219c00284e5137900fe0ab8f290302023c0cf86ff0dea1be401f819980ea) (ReplayFast.packedGroup 6 0x1cd4030862d014a33142e440a5868e0ba4152857904c9003e0478045047a18d431685f90bea0a542b1800f0ee20292007c1a9001e12e41db86eb024d02960d492a104c20fc41cc843d086215641d686ed2481023e090863300ea01dc08b80450c3a007c39a85fb0bf217d445691bf047a18b41ac808f0eba099c174829b051a0a5c0718097030a0c542d8863104d617c44858a2a812f15bca7f8096811f08f410c818f05f2023c48181db0719025e71d8e391e8e3cec7838587057d011617582f1046e011403b80970c66011409080ab10da0bac3a1862d07da0bc404e823706ce02944508112814b029458e40ab808a048443682eb0e8618b41f68633013a08dc1b381b3016a2d1a052c7d31541025e8ca81de808b025c0558045013a08dc1b3874305d606cc05285b3016b1be403088a1047e152408940a5808a08dc1b382f105d60bdc24e86470411025e17b804505e208dc1b382eb0366025c9c5864725f61b6c0834097812e0d9c31988de812f02741788ab905ee0bc431480ab008a195404e823706ce0bac1668075140a2df45b68675012e074405286a110e61eac3df821b055e07e40fd8249247e2e12052c2eb05e202745be823716da074417b86290cea01d45028045059a1c140b78103014a2e4a055c04501561d0c0d98542815702745a340458156046c04e804505e20d9c17581b3172a1d0c41d819f046e18b40a081950a220362055c04505e202741b38743036618b495080ed1729011605a863305e2011404e823706ce1d0c17582f70366039c4368bf510ee046c8b780ab15722e44207820303c219ac0a740e78c6606cc11b874310761d4c07384ed004218b409140e7836608dc3a1883b0ea6534403a833101d6016412c80e7122902d691082f1013a08dc1b3874305d606cc166853d163a20ec124819f0ea6060c31980eb0e2a2a6c0798aab034604d41258aa909a602d2075c94f1cd9011611b82eb0022077c009809d06ce011409082370c664b644368113168d011604e80450bf62eba052c62d05e20bdc03a801f08520c8204ec5fb013a02943ad40ab86fa03ac28840a58bf64a7411b836705e20bac0d9807505ba02ac0d681750fd2267c93d83bd027e04ec28580a5238604240f28327131e043216ec6330bf64a7411b83670e860bc417582f7036601d400f85910c5a0b64008801503be048c16e83bd02ae09cc41d8ac102ca15ba16ed29d26c60f34309883b11690b669da875a859f108c1ef4293807e0a3e17085ca851739cc87f87110cfe0812142c5f90bea1f042cb419f833e100a0b3c167147e4884584416782ce2c04145812d0ce62bec263807513e6068c19f8ac30cae2c241428ad7065a0b74a06428ba9ba2c220b3c16716110a168f584dd15c509d62ae856d0bce265a12ec3ab21dd067e12e819f0c41098603b83ee8093101c024425189c20202046c2510119097e0fa812c846b0d9412f4233957e2ea45d285b50c51083620f81ae83fb0ecc1da85670b29077626b846e83b307d40f98e48834307f4351419781a201dc07e418d96d21cdc8fe8b4882cf134c393416583b2065c0d0415f84ea09fc11a415b83fe10ec1d840f98026008407e8a4e81ef03dc91080f915f1049e03b92f881f303dc910850b0a1a2c1403b8c0c81ef03dc2898af901ee144c56f850b249103de9768a3c81e7025c11b8a9681e31e941ce40db841a50a2060c0c1225e0a1486a40c1a03a3b6c89789d5224600cc22540ab8fd20fba054c15b046502960c6862080fb28940964077852603cc07b81a900ee01f40b280c1014a12da03bc29301e603dc2f4807680fb0a4c07c80f301ee48840d48075003e02ac0788121024e2004175826106de018438380db0762029414780e302ce057c014870107f21cac054805f003a0d742fe807c81b7007c31685fb0bea17e41ec945b097e036c5ef828a824f049c078c0ab052603cc07b80f9035201d400f82d92a56119c078823d048e02941f482cf0182059c00d82f3027e0cd499a8509167902ae05581dd05b30a4c07980f7035201d400f8467047a091c05283e90c660b3c00d82f307924bdca2d40ab83ba03cc07b8075024e036c9d9958505aa1ab405585fb00c200a400e872b0761077691081a903ba119c1758311076218cc16c81910956044a16cc1dd08ce03dc18883b10c5a0dbc0908801052603cc9108075003e038c0b3813b027e242c1ec8bdf02be0b62188c801244208dc2e985770301077611e812701ee54ac14980f3244206a403a801f014a0fa40608167003604fc2f583a105e64cd4284825a824f03cc07b80f900ea007c11e8247051e0b3c09381dd11650c2e20f8425079e2fda183c8d509690b3e307872a859714c47ad42c5a10e3a648429037211e0d2c84140198e6600620fec55f03f901ce3788072839311fc0e440f58e2203d215dc5e905750b0e31582ce833f00ac0cf42c180ea007a0dbc4db036d0a6628583a280fb064403e4289921e186a135c4c5078d095e31e83c4836317f40d841418bd20502051c075014507c631a862d06c611c40f885c2849b048c1608306847700d414490c4846b0444046826b04e908ae03a8a44841707d496385d083fb15b4323892283e313d42578452839b17e42db41bb852a0c420d3c3a5107906864af8a06832f065c0ec4087810e280c04589e4832f))) (q (q (ReplayFast.packedGroup 6 0x212a083c58103ee00cc0848107021600d485390a1087e3cac44b814d0371042e0fb85b3006605f48dc878f10aa1534165869b016e0e2c08841098b021e0c8dc878f10aa4fd42a6909f0d36442a083d3f510ae214c2218984820b040c2c887f3002e005439a85f50c5a14ac2e186d902e1040e5d785910fe6005442784d7246103e60fb80f7008d03ce0768f811ff6414c89d942b228503b6076840d1ef23bfc0e48f8481db44847f181c92239036e0ec89d68167064c882408f97fe023c87b84931fa1028e3b0806880db24cc06d40378146162c405806d006d028e05180ed0e3a02ca076c00f04a103ae0c881890262141203cc99711de4acc03c4069979201a2073c1f3066d03960728beb00ea30fa072cc492602302206fc07507fd03660078080819b38bc72181c91c95030e71a82111cf5030622a889701863a4a05ec177070902d608e8238815b01dc23040ab80ee1922054d023226a289c770409d895a07f204bc8c11ee5023e0b18bfe810743d480a81511d79011603883e107be154c27381d51ce1003e02292210e6e003c0418075059a06d404b8935109e2ebca6e91890a921314269811b02421be428f86ff08d61a9c123824112e20bac21d81050c0222b404782bd030e08ca04bc075008a04dc007c083001d023e101818a81074bf4022405d883a0912022c05d0576011403a8241048e0bac2d8801c80bb0114041805d00ea4bc404780970b1e50dc12085030dce1bec4e786f900c20644242850704de254c7b7409780ba011404192f1011e02744278097158201d4022824706ce0db41b7805d08b205ac0a086db159a1e2c05e83a11559027603a8045048e0d9c02e83a91582025e03a804501bd023e04b808f00ba011404192f100ea1d6c1c783bd083a091c1b683670d5228f4090837e811f023c04bc08300ba20b2047c08300ba1d6c04b92f1008a059c1cd81ff00ea0174120843b048e0d9c1b6836f083a007c17b808f05d60bc427f809d07421c542168aa4813b10742f4822524ce0a240548239131e03e204bc0830799022e26083a1053101162fd862d008a08f400786350116025c03b81a9013a0eb43ad859100ea007c2fa80610dd60fcc05a85790675027603b8174812f022c007805d008a08f43ad8635012e0274a2d821f06fe4bcc29e409d8bea18b42c88075003e1b6422981710e02184c32082d109be4cd492d83fa812f01d4007808b0bea18b4022823d0eb6164431a801f075a1bac05586f924e20fcc35980b5054a15e44e693350fe614bc0a48a128117020c007805d01161bb422980750dfe025c97888a300220b62045c75b0b221bb4022823d00ea007c2fa83470169020e319808b01060bb403a801f0b7e4e82045c05d0106022c33280e505da162403a801f0ba6173492782c90eb60f0c1df85a10a2a07fc20e824709be1aec178810f08b20954060408b8dee1bb4099866c81071994072807529c61d6c20e824706ce00a202ec075015a1d6c02e863301ca10743328083184600a2041c075015a0174319875b077e19940ad859107860bb4072841d011e1b4c1eb8a2f03fe007c2df85cd249e0b242d085970a2a137c08781d30106499c06640838ae6242c287914680bb01d4056805d0482027411e405d80ea02b43ad859101ce03ac02e83bd266a1fcc1e582310026509c06c808301da0aec0c081f70631020e041875b003e09c404540d980ea03ac06c80ad0eb601741de80e70c1e007c07986ed04e213a41a3821681e702b43ad805d077a4cd407585910fe6004ca13801100ea039c30780ed05aa228c1d6405d81d6039c05683cd020603cc31a860f0eb6164411786ed0876034c02e8260820702b403a80eb0106039c3ad8591003e03cc117827108760f2c118808b8ade022c04489e281e702b41e6807501d6039c31a860f0eb6164400f85f506b20a5430580ed1112486ca14875703360ae44e640ed88760f2c1188e6d042a15ba075c5fb01cf151c06cc075015a1d6c1b3823703fe10ec3f08a2f01b2007420740d98eb608dc0ff843b109610741b382bb0e5a1b4c06c856f02ba39b2071c50f1c2102b605685fb01c502b603a936d24ee01d407184190159038e03a800f1371036615d902a815b1d6c00f936d0482091c21d80ad266a18641b783670836179c1f580a98bfa0e9c14a83030d7602a2055c5f90bea0d12052cbf315d202945f0871d1736070c5a740a580ea0d6c612929d048d023e03b87b6801f003c0228075003e1cd42fd85f90bea18cc05582f5011e049437686ff25220294129862d02e20bbc04b92f1029e0b4c4078011072a084c1854097890a2bbc07b8f6e811f1cd431980ab05d2023c022823d0c5a15e44078097266a0c4c36d8478812f1cd42fd86330156023c03a8045001e18b42bc880f0bf2187404b82bb029e1bac948825307422d1a04bc0750726025a055c5f50bf217ec39a804500ea007c11e862d016a02ac06c86d903764cd206cc5f50bf217ec39a800f008a01d400f823d016a1b6437586db2522028412990d70982258205ac10b11e60be2055c2850d560be204bc8ad012d029621d823c801f003c052808f03520184055834702d902ae319862d008a08f42fa85f900ea007c055832302ae1f0417c40ab844e0adc367839714b20be2052c5fb001e48840478075027204f409f85ef0382) (ReplayFast.packedGroup 6 0xc01781cb0f2a1d8400984010092193c02283c32a6a00449bd8f9900ea00c40064045802e3f7c7ce80310089004e93282b300d600bc8d69108800f000c017858503961e4c428878d103645e40388017083a10042c8800724ca14741de80131bfa44c4893910909ce128c3c881e70c72013c1ef845b018e177434b8bb3084d004e3ca87610f1a00bc02480b7221a4444033800b0945001e0018585002e10040038ff51fce01243278fdd1f3600c42b84007800600bc2254003802e107420c8401001e001c016831b228a000c009858503961e5402880551d0208440294055a28a16140e5878d22f20ef402a8aa104223a140ac849901de348474189251cf501567318e4f278a17842108791008a397a029ced31cb612644c8405180ea005c0169145001e0c6c0038003002616140e5878f10aa1e4c42883bd083a00c42e280450866404c76c8ea31ce200340f78ee4808b0ef404e40318bd201d420e84190d020242009c3bd002e107420c84011dde044476b815901de01c40e28ee7042212b4744952b03fa0d5c00980948007005c0169145001e0c6c003841d083210040018eab1dde3b2c770811107a23b5c0ac80ef012604547738ebb04223a240df807501f622f40068ef10b02166410580550c3a39e4116874f0dee06c4202400d878618cc9a9936c8007005c0169145000e107420c8003001a3b4c24c8e5a801b10cc007831b0b0a072c3c691790f6a1004038800d09323b1c76e808b08464f141f083df1d0a175c272887f294e0bec13c8e94801b01c4219800f063616140e5878d22f2100472e8e5908464f141ef8e4f09ca03eca5382a31579000e00b802d228a003c18d858503961e348bc8007083a1064200803100b201c40018e631cbe397472c84e7059d000e03883770b0a072c3ca877d0f1a45e43cc800f00ca00347538c9d1d8e3b747718423018a465c025825707c21d1c02881530d221a5c2ec8053000500362c2815901de115400680c11db23b0c00582150422108c7598e83107e0864110804480b33b4c72d81c91d9d00c600b802d228a003c18d858503961e54003841d083210040188ed31cb60564690800d1d1e0844a538e81251217a443f899c80634514007831b0b0a072c3c691790f3201c402e807b011600c401a8e5d1c9a108c0498c750b3a4f1402c82190556393c41f8e50811745e43cc8ea71dba39d4211859d07be0aac27294a71d2901ee7638e5902b20714690821504223a347568e7f060a267202ec0710b0a003c18d805d1d8e39640ac81c51a4208541088e8d1d5a078c73f405d80e2113c8a2831b0b0a072c3c988510f2a1df43c6917900ba3a9c64e8e631dba019421183e107be155c2ec85dd09de197c3eb86910d2e09da02ed145063616140e5878d22f200c472e842301264f1402c809b1c9d00c60389145063616140e58795108e05640e28d210062529c272851a80630c6c1518e910186108c07d8b9e805b164428e83bd24ca001c00b841d083210040078039005a3a747548ea71d3e3a842cc8071084600c48dc878d0e9245e41cf83df093e139427394471d4500c60218267032e1502016c0070072164428e83bd24ca010c00b841d083210040168ef11d963b8476b80551cf200c440487972372099c0cb83748063005c20c8ed70b2214741de8ee107a210049e28e8928320d5c03d8862805b00e42c2827f03961e4c428802d1d921a6c96485550cb500b601c827f0b0a072c3c691790e92009c76a8eed1dbe01c421183e107be154c27284e7073e3b9424f9446800f005c20c8591001e39047258e371c7e161401692650a3a39241de869b1c7a108c0038026805b003c00b8e37083a392c20c9145005a54ac49383bd016500b600b8e4b0b0a003c71b827f228a072c3c988510f1a45e420e8e47019a38bc24c84191c7e39042008011071e00b4724937b1c7a108c9e28e3300621a3493083610b4a10dc14581d7173d00c613f8585028a197c71a8557294e13941ee402d8b0a34fa00bc00f075e516c00b805d22de4e4c009802d0116041450d80eb0026011c018840701d9022e023800f01b626dc01884071d3e07d476a405d81160172076c7691d9d022e00b945b008e0ebc0079393228a01b4045841301d7392c71b80b39c92009c71e408b8b221fcc00b8105065101b62ad841301b5017600b945b008e0ebc2c88edd1c8210347668baf078608bc4b2808b01ed00c603a8591001e105c27b822f2a3a45643d18164802f4e4ca2d800f002e07cc01a8031075e164473b80db096208ec862804f0b0a017485c8487018a1ee40e7809b045e17b43ee90ac80bb003c06d80470b221fcc0818015136e07c420990c0802f0414018945b008e0ebc2c893930fe6004c00b80eb045e13dc4ec8aac802f0ebca2d8031272616443f98013002e0174059806d045e0602075c075154e279c07584470886063449f8aa481d744d489384871fd902ce00784a108ae50643d892d9028e306419182370c7e0014860406da8b600c49c9804701e61bfc0c0405d8b221fcc0098047001e142c076822f00da07b427b82a70f4606040758b24806307dc07c81050066516c02383af001e2ebc03a81070c3a056c0598031088e110409740318b660414a2d800f0f0600c49e9868d00b902ce00781090f06442c88280b30895042603a861d09ba)) (q (ReplayFast.packedGroup 6 0x601992fd004e02ac0198075003e010c000859101b2005c1de8419014e17ec4ba40339242009e024800f00660a8c0008027175e012603a804901b200cc0ad800f0546005c9a9800112ea0e0c00d8ac08093003c01985fb002e050c0d54035801e1dfa019c04d006600d40ff80750002003c21d95210df21bec450804b050e0c3c1c7804913750136019803500ea007c0008591001e548437c86fb009625d414385e905ce02f2025c73d26a626b201ac075003e1644316800f2a4217d405e40338df6003c14f8baf0002009e9a98b948003003c000815f006a1bec0944001804e00cc1338591001e010c00092830802106403a801f0dce1bec03093530bee03f40bb815508ce248c01080cf05ae0c5c0508457058a012605f80808003099c05593b3006616441c1800f229a067406c80170a3a106403a800102b6069c2809353145e0f5c1ff804581c61b4a013c027001e00dc0af403584f60a0c01a40338056007c0078633008a051c0194045801e090c2fd800f02be4ecc0ce80470826069a019c6350c5a099c2ea40318cae029200cc019005b000c014c59124e2004e03a800f0295001e490801880070064490800180320004013800302420f342d7829700ae4c5c01440038032006c0008027008600c41de8045005a01dc2308243009256149d980e10b0a00cc0e587950ec2001c85a8f71226244640018013058d001e2c2803303961e3c42a80071152506c7ac40499dc2442c3619134808b138414e8593037a09cc02181a125ae1bcc03b811f023203f48ca80cf02c100c637d80190036009c01840398b1a4952018c6cd00f9000600c801b004e010c000800f01b200c4810900b2046164c05f86071cde406c80382690d8500c649080d9077a003c0138031226a42d48848593053a13543039127044641ca018c0d9077a003c01385810df63b84885804d006600c413380a900c6467c3494031a16e010c05581972252090c0464001801e0002017c043032d000600c8043015a195400c801b004e0004121802f20e6401c82b8f210d3600e484b402f8caa090c0558031005e3cba018c027015609b4022869b0c5218540188f0b005f00e40178920808b40847b8912705560322018c26d08c9000600c801b04ce009c018800100723cbc7858f211ee20aac8bb879b013d00c62c28267004e072c3c78855006241cc80381ef20ad00c61338921006200be2c281cb0f2a1d840178081077a01a2018c02701020acc0188edf049e3a82018c2670b0a072c0518794805f3a847378e9106e23b62013c00f004d00a60b480b4804f4994040401b8032003ca6989b70b1a18cc06c83c307c50066018800f0032244c014904b0bd201d400d887f02f2009637d8a44803700940079095006200a48258027005e1e343cc801b04320884041401b80ea003c96c823d0482006c3a1817a8033006401890f5001e097c84a402f806243d468b8ebc804f00a4825827b04d243241829066804b006401890f5001e42540fa802f0e321c5c1c240198062003c014904b004a1c3c00c4025801e1c7c3d8862d0b7a169c03f8350803300c487a800f212a07d4014904b06ae17a403a81bf0032009496c85f301a6010400d879f0f822dec2c790e3004e43da00cc029209617a40df8045003243da022c0292096088410c800f212a00c487a80410eb21e343cc8082806300dc014904b001e01d42f486330b1217fc01f95130d76091a014c029219200c40228387005243240188633008a003c12894e0808b16842cf85968063003c84a90f503ea00c4346804521ee09fc0248fd10ba21e4c3e4805300a2003c84a90f500923f440fa80310d1a0c7c02290f704fe012c877803d237a419c31d864a80a70aa41714051808a003c02482a3212a43d40fa80310d1a0c7c87b827f1fa2012c87780dd0d9a194403740498062003c02280292192014437b804880a343d40079095008a43dc01880410eb21e4c428827f0d1a0c7c01490c921de079c37f90f2809316f4ab0864c808b00a437d90c8806300a486486fb001e425487a81f5005f244c0964029801e4254107827b006243dc2c2802921ea244c0fa857b038e0de43c74029806243dc007909504f6083c18e81f90c66162401780290c52493c150901503d2071c31c825c805300c418e800f212a09ec07f802f008a00a431981f91002256c33089be808b18cc87b800f212a01d401f86f50dd60a3c75e803303e60dcc32587930c6e18e442880f121de154421c808e805f18cc007868d005e43cc03a8292805f083c01890f70b0a003c84a85890c661a34927901503d216ec3ca876b0f1a1e846d1818d005e43948e58f4f00821004441402f8402218417f8605005d00c61078f4f0062003c84a827b006e43d40fa857b0f261f5437c833302ba43ca018c2fb05fa419c6bb831d03f21be4143402f8d221a5c34d8280801b0f244f54007800e00bc34d845f0aaa192a003c02f0b0a072c3ca8591001e00d428e83bd000e1d840354007805e072c3ca8761001e46b484f4003800600bc2c281cb0f262144003869b0aa1001e00b840100e2000c017858503961e543b0878d22f21e641bb841d0b22001c2278013001a3fac7f683c32a6a18cc00883e301ca4dec5e48f8d0c463f6c3a38c750b3a217c42e81010c0a0aac06587ab02fe13ac10e400d802e) (q (ReplayFast.packedGroup 6 0xec499a82951395001e000815a800b004c00840038006000419f4003800603640008005040e13740224005800a003c15a800a800b0004001802303860092001c0050002037c00280070dfe000c01e92eb01b2138400286ed0dee0004007866d02e5001e00680050df6003c3c1801901b2034400a86ff0dda1bdc0008017080217dc019871f05b6047c00394d3001e002443a40178002003c008946f10ee152401a8189139e16e200ac0050dfe1bdc2fe92910021002681c827f129500160078005136a00240089221002d00260078005001a000401f85fd0606002436a801f0db608d4131801500420e040ed83b08013001400087010e72151a002c00d0c8e1b9c004802708020012004c009004d00360068001003a151a006c00d003500162c78004804f163c06c8001005a169a00dc00f29a600041218547056a2b0200bc0390005004606c80010056213c9ef80110b120f0c8e5801f0082010c1064011801a036401584e1005600040cc80df000200ac01b819901b2005c013803b001e151c35d83430052006c01c802f05be39dc32e80f50a8200c400840298002003c06d8029000500ee000800f0256169c2cb8198804f000401593df001e1c7c2f182c3004e169c0cc803b076208a430c8e7707a600bc001403b8002037a015c00100560004001800f07aa0caa00dc03b01722d64042801a808b01d45c7404380ea0a3a020c2c101e100f603a82ac807701d4043403980ea059201bc07505c100ce160870880130b04004402f80ea1212016c2c104e500ae03a89b8805301d423440278582236a012c0750fc1008e03a8a2e803f0b041ae401b80ea287a008c1f72189002e03a8001048d001e18280d48007000406c800b0d1a000c36280068007002c34680111c823cbc00d8f7304fe000a00dcf2f0d1a3904001827b0df63cfa001c1f30006161c1c180410e4a072c78587930e462eda008cf5900161a34008803b0d8a3dcc797873f1c8100467ac8f711452000c2c38383008248bc720400b801600442e98a29025a000c720800f1e5e22a437d8f3f01ce03dc37c8f6e80230f04514812d001e01d401288a880173d64005801100763dcc720804f26be007a008c00307060f22005c5d31452000c1c18f711eb2161c0208e41245e46b402786c30ec655d413387f1080220ac32b89ad1ee5001e0018e411ee228a40908ef9000e3dcc0c3849b0e41001e35e812c8007000c77c80071eda002c7b9801b1092061c249879310a2003c797869d0aa1002e01b8f710b02000c77c803d000e3db400d800f000201d4797869f04fa30fc0574007800e000e00180291e9d001e77c800700763dc42c08f4f1c82006c0078f2f0df609f400586c301d23d641bf83bd2709001e7b9801b1e9e00447b5800724ca3be44f8818724122122003cf4f1ee2001c0138267005e061a003c01b1e9e025c0158ef9000e0ef472086c31eb100467a780111ee2008c13380ab030d009e7b88f4f004700ac0168ef880233d3c7b9801b24ca0f0ca9a8ef9002221249bd878d1eb21d24013846f093e008c01c91b71e15008e7a7926507863dcc00d8ef9109254d400a81870f26009c23784af0ca2529c720801126f63d6402787c90b1a161434686bf0d8a3cbc03182e305ca02c4154835b04ca470401182b0804f4994013402b9ee6006c7a7830d1eda00ac24c8f6f083a005a015cf73003639042c083b8803f003c797400b807a006c0058e41003e46e48d787d0803f00dc7b8400d8002003c37d822a800b012c37c80050a8a2fdc0d783cc800b018405c86e70df21bc432a8001001e131401d946f27be169c21a8671008a2fec06b8205034a2f64331892928090006319800500660f24002929d0c6600cc1e680430b1e00ac00f86350c5a0c042fa800d00661be400285fb0dce05c416880790001011602383c8808718cc00285fb00660f3400b83c8800b17ec021874125221bac00780050bea17e4015801f29ba0ad431688fd1775010e006803304b6183401581c1091a003c39a81cd00664cd4015801f04ea18342fc86d911fa0d32006c5fb00660034306843d03124cd449f800f0e6a0494919823c801b00cc007800d070602042fd8633008e005ca2d801b01ee1be48598feb2262441c76e827d0d850036319800c806b099c3c18243136a0344126400d801e26dc01983c9005600342fd8add01322a84015801f001e2b6c044803515a6051c096872f0ee6016ca7f4035856a2b82019c0d90056007c00785f90bf61cd42fa83af006618340bc805f191a0b4a019c0d90bf60ebc007817901b217e44648c8d08a5000603a80010c66003c2fd8047002e1be403682308003003c184800113760ef406c4001800200cc38c87130e3e003c50682290d8100060218033003e003c00083a700e626ec5064001808617dc007801f0b2200d420e81ff0066011400082a10dda1bdc2cb81b1068e0cf447e864d287602ec1e68437023e28342d681ea808b003c01a8081008617dc007801f0b2225741c78197052211b201ac043083a07fc0198049006a0114025c6fb002501163cf83d701b2012c517800f03ba50ec25480450ab61f82025c00f060d010e019800f1096050c1b540338b22003c9a982b50e6e00cc393946f109e17fc9ef943728b6005c37c85e5036e01242a4889f0312177a019d353175d) (ReplayFast.packedGroup 1 0xf00160ad40008547000a000c37d800700221bdc2fe85f7001e00fc00086bb2a26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32086 : (runProg 6 (evenMask 217) (s32086,get4 s32086 0) p32086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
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
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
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
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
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
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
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
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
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
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h36 h48 h68 h70 h76 h82 h84 h86 h88 h104 h106 h118 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s32086 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,Z7296,(R u1 Z3 1)⟩,⟨(R Z1048 u17 17),(R (R Z4795 u48 48) u86 86),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1924,(R (R Z5764 u36 36) u48 48),Z1924,Z1924⟩,⟨Z2806,(R Z6644 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R Z244 u70 70),Z3875,Z7631,(R Z244 u70 70)⟩,⟨Z1304,Z5163,Z1304,Z1304⟩,⟨Z2143,(R Z5984 u68 68),Z2143,Z2143⟩,⟨(R u127 Z3056 127),(R Z6785 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4258 u86 86),Z7767,(R u15 Z524 15)⟩,⟨Z1470,(R Z5300 u84 84),Z1470,Z1470⟩,⟨Z2342,Z6147,Z2342,Z2342⟩,⟨(R u126 Z3226 126),(R Z6900 u70 70),(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4568 u36 36),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5517 u48 48),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6499,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3456,(R Z7031 u70 70),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3703,(R Z7380 u104 104),(R u65 Z28 65)⟩,⟨(R u88 Z1156 88),(R Z4876 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1977,(R Z5796 u106 106),Z1977,Z1977⟩,⟨(R (R Z2881 u24 24) u54 54),Z6688,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u79 Z334 79),Z4016,Z7654,(R u79 Z334 79)⟩,⟨(R Z1336 u82 82),(R (R (R Z5198 u36 36) u84 84) u86 86),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2191,(R Z6016 u68 68),Z2191,Z2191⟩,⟨Z3093,(R (R Z6822 u68 68) u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4300 u48 48) u86 86),Z7816,(R u76 Z607 76)⟩,⟨Z1502,(R Z5332 u86 86),Z1502,Z1502⟩,⟨Z2378,Z6260,Z2378,Z2378⟩,⟨(R u127 Z3258 127),(R (R Z6964 u70 70) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4628,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1787 u36 36),Z5561,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2622 113),Z6540,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3517,Z7095,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3742,(R Z7437 u104 104),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5071 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2033,(R Z5838 u106 106),Z2033,Z2033⟩,⟨(R u113 Z2940 113),(R (R (R Z6724 u68 68) u70 70) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z411 1),Z4134,Z7682,(R u1 Z411 1)⟩,⟨Z1382,(R (R Z5231 u48 48) u84 84),Z1382,Z1382⟩,⟨Z2240,(R Z6064 u70 70),Z2240,Z2240⟩,⟨Z3115,(R Z6847 u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z656 79),Z4404,Z7845,(R u79 Z656 79)⟩,⟨Z1538,(R (R (R Z5375 u36 36) u86 86) u106 106),Z1538,Z1538⟩,⟨Z2492,Z6336,Z2492,Z2492⟩,⟨(R u127 Z3298 127),(R Z6986 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4684,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1852,(R Z5628 u48 48),Z1852,Z1852⟩,⟨Z2679,(R Z6575 u104 104),Z2679,Z2679⟩,⟨Z3575,Z7119,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3829,Z7583,(R Z139 u68 68)⟩,⟨Z1285,(R Z5134 u48 48),Z1285,Z1285⟩,⟨Z2108,Z5890,Z2108,Z2108⟩,⟨(R Z2990 u62 62),(R Z6743 u68 68),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨Z459,(R (R Z4190 u84 84) u86 86),Z7726,Z459⟩,⟨Z1412,(R (R (R Z5273 u36 36) u48 48) u84 84),Z1412,Z1412⟩,⟨(R u76 Z2288 76),(R Z6100 u70 70),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 Z3164 127),(R (R Z6868 u68 68) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z694,(R Z4498 u48 48),Z694,Z694⟩,⟨Z1629,(R (R Z5404 u48 48) u86 86),Z1629,Z1629⟩,⟨(R u113 Z2528 113),Z6448,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3357,(R Z7010 u70 70),Z3357,Z3357⟩⟩,⟨⟨(R Z965 u84 84),Z4763,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1894,(R Z5718 u106 106),Z1894,Z1894⟩,⟨(R u49 Z2719 49),Z6611,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3618,Z7144,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3670,Z7331,(R u1 Z8 1)⟩,⟨(R Z1072 u86 86),(R Z4822 u48 48),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1929,(R (R Z5771 u36 36) u106 106),Z1929,Z1929⟩,⟨(R u127 Z2834 127),Z6656,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z263,Z3884,Z7637,Z263⟩,⟨(R u18 Z1308 18),(R Z5173 u106 106),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2147,(R Z5992 u68 68),Z2147,Z2147⟩,⟨(R u127 Z3063 127),(R Z6792 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4274 u36 36) u86 86),(R Z7779 u104 104),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1481,(R (R Z5307 u48 48) u84 84),Z1481,Z1481⟩,⟨Z2347,Z6155,Z2347,Z2347⟩,⟨(R u63 Z3239 63),(R Z6922 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4578 u36 36),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1735 u36 36),(R Z5532 u36 36),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6507 u104 104),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3464,Z7057,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,Z7389,(R u65 Z32 65)⟩,⟨(R u88 Z1162 88),(R Z4883 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1990,(R Z5803 u48 48),Z1990,Z1990⟩,⟨(R (R Z2885 u24 24) u54 54),Z6700,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R u79 Z343 79),Z4026,(R Z7660 u104 104),(R u79 Z343 79)⟩,⟨Z1341,(R (R Z5202 u84 84) u86 86),Z1341,Z1341⟩,⟨Z2212,(R Z6028 u68 68),Z2212,Z2212⟩,⟨Z3100,(R Z6826 u68 68),Z3100,Z3100⟩⟩,⟨⟨(R u76 Z614 76),Z4322,(R Z7822 u104 104),(R u76 Z614 76)⟩,⟨Z1508,(R (R Z5342 u36 36) u86 86),Z1508,Z1508⟩,⟨(R u126 Z2388 126),Z6275,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u127 Z3262 127),(R Z6972 u70 70),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4636 u48 48),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1797,(R Z5569 u106 106),Z1797,Z1797⟩,⟨(R u113 Z2633 113),Z6547,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3531,Z7106,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,Z7443,(R u1 Z89 1)⟩,⟨Z1235,(R (R Z5078 u36 36) u86 86),Z1235,Z1235⟩,⟨(R (R Z2051 u36 36) u48 48),(R (R Z5847 u48 48) u106 106),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R u113 Z2952 113),(R (R Z6728 u68 68) u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4148,(R Z7690 u104 104),(R u1 Z426 1)⟩,⟨Z1392,(R Z5238 u84 84),Z1392,Z1392⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z6072 u70 70),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3119,(R Z6853 u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z660 79),Z4422,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1547 u86 86),(R (R Z5379 u36 36) u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R Z2504 u104 104),Z6408,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3318,(R Z6991 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R u18 (R Z887 u17 17) 18),Z4700,(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5653 u36 36),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2690,Z6583,Z2690,Z2690⟩,⟨Z3585,Z7124,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3843,Z7596,(R (R Z165 u12 12) u36 36)⟩,⟨(R u18 Z1290 18),(R Z5144 u48 48),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2128,Z5915,Z2128,Z2128⟩,⟨(R u126 Z3002 126),(R Z6764 u68 68),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4206 u84 84),Z7744,(R Z480 u12 12)⟩,⟨(R u76 Z1423 76),(R (R Z5278 u84 84) u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2303,Z6120,Z2303,Z2303⟩,⟨(R u126 Z3210 126),(R Z6875 u68 68),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z709,Z4520,Z709,Z709⟩,⟨(R u88 Z1646 88),(R (R Z5412 u48 48) u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2532 113),Z6460,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3376,(R Z7015 u70 70),Z3376,Z3376⟩⟩,⟨⟨(R u18 Z972 18),(R Z4770 u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1900,(R (R Z5734 u48 48) u106 106),Z1900,Z1900⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6619,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3633,(R Z7153 u104 104),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,Z7348,(R u65 Z19 65)⟩,⟨(R u18 Z1082 18),(R (R Z4861 u36 36) u106 106),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z1937,(R (R Z5779 u36 36) u48 48),Z1937,Z1937⟩,⟨(R u127 Z2846 127),Z6664,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z270,Z3980,Z7642,Z270⟩,⟨Z1320,(R Z5183 u48 48),Z1320,Z1320⟩,⟨Z2151,(R Z6000 u68 68),Z2151,Z2151⟩,⟨Z3075,(R (R Z6811 u68 68) u104 104),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z555 79),(R Z4282 u86 86),Z7791,(R u79 Z555 79)⟩,⟨Z1492,(R (R Z5317 u36 36) u86 86),Z1492,Z1492⟩,⟨Z2357,Z6166,Z2357,Z2357⟩,⟨(R u127 Z3249 127),(R Z6935 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4596 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1754,(R (R Z5544 u36 36) u106 106),Z1754,Z1754⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6516,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3491,Z7067,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3726,Z7412,(R u1 Z37 1)⟩,⟨Z1174,(R Z4894 u48 48),Z1174,Z1174⟩,⟨Z2016,(R Z5817 u106 106),Z2016,Z2016⟩,⟨(R u118 Z2896 118),(R (R Z6715 u68 68) u70 70),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z353,(R Z4036 u48 48),(R Z7668 u104 104),Z353⟩,⟨Z1364,(R (R Z5212 u36 36) u84 84),Z1364,Z1364⟩,⟨Z2223,(R Z6040 u70 70),Z2223,Z2223⟩,⟨Z3107,(R (R Z6832 u68 68) u104 104),Z3107,Z3107⟩⟩,⟨⟨Z618,(R Z4344 u106 106),(R Z7827 u104 104),Z618⟩,⟨Z1517,(R (R Z5353 u36 36) u86 86),Z1517,Z1517⟩,⟨Z2401,Z6291,Z2401,Z2401⟩,⟨(R u63 Z3273 63),(R Z6976 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4652 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1808,(R Z5598 u36 36),Z1808,Z1808⟩,⟨Z2645,Z6555,Z2645,Z2645⟩,⟨Z3540,Z7110,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3773,Z7479,(R u1 Z101 1)⟩,⟨(R Z1260 u17 17),Z5103,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2084,(R Z5857 u48 48),Z2084,Z2084⟩,⟨(R u113 Z2958 113),(R Z6735 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4160,Z7706,(R u65 Z440 65)⟩,⟨Z1396,(R (R Z5254 u48 48) u84 84),Z1396,Z1396⟩,⟨Z2274,(R Z6080 u70 70),Z2274,Z2274⟩,⟨Z3123,(R Z6858 u68 68),Z3123,Z3123⟩⟩,⟨⟨Z680,(R Z4456 u48 48),Z680,Z680⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5384 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),(R Z6423 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,(R Z6995 u70 70),Z3324,Z3324⟩⟩,⟨⟨Z922,(R Z4714 u48 48),Z922,Z922⟩,⟨Z1871,(R (R Z5668 u36 36) u48 48),Z1871,Z1871⟩,⟨(R Z2697 u84 84),Z6591,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3595,(R Z7130 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3854,(R Z7613 u104 104),(R u1 Z201 1)⟩,⟨Z1294,(R (R Z5150 u36 36) u106 106),Z1294,Z1294⟩,⟨(R Z2134 u106 106),(R (R Z5955 u68 68) u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3018,(R Z6773 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R Z485 u12 12),(R Z4218 u84 84),(R Z7749 u104 104),(R Z485 u12 12)⟩,⟨(R u76 Z1432 76),(R Z5282 u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2319,Z6131,Z2319,Z2319⟩,⟨(R u126 (R u118 Z3214 118) 126),(R Z6882 u68 68),(R u126 (R u118 Z3214 118) 126),(R u126 (R u118 Z3214 118) 126)⟩⟩,⟨⟨Z720,Z4536,Z720,Z720⟩,⟨Z1655,(R Z5464 u36 36),Z1655,Z1655⟩,⟨(R u113 Z2536 113),Z6472,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3395,(R (R Z7019 u70 70) u104 104),Z3395,Z3395⟩⟩,⟨⟨Z980,(R (R Z4780 u48 48) u84 84),Z980,Z980⟩,⟨Z1911,(R Z5748 u48 48),Z1911,Z1911⟩,⟨(R u113 Z2744 113),(R Z6631 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3641,Z7158,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,Z7361,(R u65 Z23 65)⟩,⟨Z1129,Z4868,Z1129,Z1129⟩,⟨(R u118 Z1956 118),(R Z5789 u106 106),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u127 Z2852 127),Z6676,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4002,Z7648,(R u15 Z309 15)⟩,⟨Z1327,(R (R Z5194 u84 84) u86 86),Z1327,Z1327⟩,⟨Z2155,(R Z6011 u68 68),Z2155,Z2155⟩,⟨Z3085,(R Z6818 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z595 76),(R Z4290 u86 86),(R Z7800 u104 104),(R u76 Z595 76)⟩,⟨Z1497,(R Z5328 u86 86),Z1497,Z1497⟩,⟨(R (R Z2372 u48 48) u62 62),Z6248,(R (R Z2372 u48 48) u62 62),(R (R Z2372 u48 48) u62 62)⟩,⟨(R u127 Z3254 127),(R Z6942 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4610,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1763 u106 106),(R Z5549 u36 36),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2597 49),Z6532,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,Z7073,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3732,(R Z7427 u104 104),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u88 Z1218 88),(R (R Z5063 u36 36) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2025 u104 104),(R Z5824 u48 48),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2920 49),(R (R Z6720 u68 68) u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4126 u86 86),Z7675,(R Z377 u24 24)⟩,⟨Z1371,(R (R Z5225 u36 36) u84 84),Z1371,Z1371⟩,⟨Z2235,(R Z6056 u70 70),Z2235,Z2235⟩,⟨Z3111,(R Z6836 u68 68),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z645 79),Z4370,Z7836,(R u79 Z645 79)⟩,⟨(R u126 Z1530 126),(R (R Z5369 u48 48) u86 86),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6312,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z6981 u70 70),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4664 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1815,(R Z5608 u36 36),Z1815,Z1815⟩,⟨(R Z2671 u36 36),Z6567,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3557,Z7114,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,Z7573,(R u65 Z127 65)⟩,⟨Z1267,(R Z5108 u106 106),Z1267,Z1267⟩,⟨Z2096,(R Z5869 u48 48),Z2096,Z2096⟩,⟨(R Z2986 u62 62),(R Z6739 u68 68),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4174 u48 48),(R Z7715 u104 104),(R u65 Z449 65)⟩,⟨Z1403,(R Z5266 u84 84),Z1403,Z1403⟩,⟨(R u76 Z2278 76),(R Z6088 u70 70),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 (R u126 Z3153 126) 127),(R (R Z6863 u68 68) u104 104),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z689,Z4478,Z689,Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5388 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6440,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3335,(R (R Z7002 u70 70) u104 104),Z3335,Z3335⟩⟩,⟨⟨Z960,Z4754,Z960,Z960⟩,⟨Z1885,(R Z5708 u36 36),Z1885,Z1885⟩,⟨(R u49 Z2712 49),(R Z6603 u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3614,Z7136,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3863,Z7622,(R u65 Z233 65)⟩,⟨Z1298,(R Z5158 u106 106),Z1298,Z1298⟩,⟨Z2139,(R Z5960 u68 68),Z2139,Z2139⟩,⟨(R u127 Z3045 127),(R Z6778 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4242 u84 84),Z7755,(R u76 Z497 76)⟩,⟨(R Z1442 u84 84),(R (R (R Z5294 u48 48) u84 84) u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2330,Z6139,Z2330,Z2330⟩,⟨(R u126 (R u118 Z3220 118) 126),(R (R Z6894 u70 70) u104 104),(R u126 (R u118 Z3220 118) 126),(R u126 (R u118 Z3220 118) 126)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4556 u36 36),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5499 u48 48),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2540 113),Z6491,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3412,(R Z7024 u70 70),Z3412,Z3412⟩⟩,⟨⟨Z1023,(R (R Z4789 u36 36) u86 86),Z1023,Z1023⟩,⟨Z1919,(R Z5758 u36 36),Z1919,Z1919⟩,⟨(R u126 (R u118 Z2790 118) 126),(R Z6639 u104 104),(R u126 (R u118 Z2790 118) 126),(R u126 (R u118 Z2790 118) 126)⟩,⟨Z3647,Z7163,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,Z7304,(R u1 Z4 1)⟩,⟨Z1064,(R Z4797 u86 86),Z1064,Z1064⟩,⟨Z1925,(R (R Z5768 u36 36) u106 106),Z1925,Z1925⟩,⟨(R u63 Z2814 63),(R Z6651 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z259,Z3880,Z7634,Z259⟩,⟨(R u18 Z1305 18),Z5166,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2144,(R Z5987 u68 68),Z2144,Z2144⟩,⟨(R u127 Z3057 127),(R Z6787 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4262 u86 86),Z7770,(R u15 Z531 15)⟩,⟨Z1471,(R Z5301 u84 84),Z1471,Z1471⟩,⟨Z2343,Z6148,Z2343,Z2343⟩,⟨(R u63 Z3232 63),(R Z6917 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4572 u36 36),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1712,Z5521,Z1712,Z1712⟩,⟨(R u49 Z2549 49),Z6500,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3458,(R Z7033 u70 70),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3704,(R Z7382 u104 104),(R u65 Z29 65)⟩,⟨(R u88 Z1158 88),Z4877,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1978,(R Z5797 u106 106),Z1978,Z1978⟩,⟨(R (R Z2882 u24 24) u54 54),Z6691,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u79 Z335 79),Z4018,Z7655,(R u79 Z335 79)⟩,⟨(R Z1338 u82 82),(R (R Z5199 u84 84) u86 86),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2203,(R Z6019 u68 68),Z2203,Z2203⟩,⟨Z3094,(R Z6823 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z610 76),(R Z4302 u86 86),(R Z7818 u104 104),(R u76 Z610 76)⟩,⟨Z1503,(R Z5335 u86 86),Z1503,Z1503⟩,⟨(R u126 Z2382 126),Z6264,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u127 Z3259 127),(R Z6966 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4630,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1788 u36 36),(R Z5562 u48 48),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2623 113),(R Z6541 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3521,Z7096,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3745,Z7439,(R u65 Z70 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5074 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2034,(R (R Z5839 u48 48) u106 106),Z2034,Z2034⟩,⟨(R u113 Z2943 113),(R (R Z6725 u68 68) u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4140,Z7684,(R u1 Z414 1)⟩,⟨Z1388,(R Z5232 u84 84),Z1388,Z1388⟩,⟨Z2241,(R Z6067 u70 70),Z2241,Z2241⟩,⟨Z3116,(R Z6850 u68 68),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z657 79),(R Z4406 u48 48),Z7850,(R u79 Z657 79)⟩,⟨(R u126 Z1539 126),(R (R Z5376 u36 36) u86 86),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2501 u104 104),Z6340,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3299 127),(R Z6987 u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u18 Z875 18),Z4688,(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1858,(R Z5639 u48 48),Z1858,Z1858⟩,⟨Z2681,(R Z6576 u104 104),Z2681,Z2681⟩,⟨Z3577,Z7120,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3830,Z7585,(R Z162 u12 12)⟩,⟨Z1286,Z5136,Z1286,Z1286⟩,⟨Z2109,Z5895,Z2109,Z2109⟩,⟨(R Z2991 u62 62),(R Z6744 u68 68),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨Z466,(R Z4194 u84 84),(R Z7734 u104 104),Z466⟩,⟨(R Z1418 u12 12),(R (R Z5274 u36 36) u84 84),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R Z2289 u106 106),Z6108,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3165 127),(R Z6870 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z695,(R Z4500 u48 48),Z695,Z695⟩,⟨(R Z1630 u24 24),(R Z5406 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2529 113),Z6452,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3359,(R Z7011 u70 70),Z3359,Z3359⟩⟩,⟨⟨(R Z966 u84 84),(R Z4764 u48 48),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1896,(R Z5721 u48 48),Z1896,Z1896⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6612,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3619,Z7149,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3680,(R Z7336 u104 104),(R u1 Z9 1)⟩,⟨(R Z1074 u86 86),Z4850,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1931,(R Z5774 u36 36),Z1931,Z1931⟩,⟨(R u127 Z2837 127),Z6659,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z267,Z3885,Z7638,Z267⟩,⟨Z1315,(R (R Z5174 u48 48) u106 106),Z1315,Z1315⟩,⟨Z2148,(R Z5995 u68 68),Z2148,Z2148⟩,⟨Z3068,(R Z6806 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4276 u36 36) u86 86),(R Z7781 u104 104),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1482,(R (R Z5308 u48 48) u84 84),Z1482,Z1482⟩,⟨Z2348,Z6156,Z2348,Z2348⟩,⟨(R u63 Z3242 63),(R (R Z6925 u70 70) u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4580 u36 36),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1736 u36 36),(R Z5538 u48 48),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2569 113),(R Z6508 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3465,Z7058,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,Z7392,(R u65 Z34 65)⟩,⟨(R u88 Z1165 88),(R (R Z4885 u48 48) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2001,(R Z5807 u48 48),Z2001,Z2001⟩,⟨(R u118 Z2886 118),Z6707,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u79 Z344 79),Z4030,Z7662,(R u79 Z344 79)⟩,⟨Z1343,(R (R Z5203 u84 84) u86 86),Z1343,Z1343⟩,⟨Z2214,(R Z6031 u70 70),Z2214,Z2214⟩,⟨Z3101,(R Z6828 u68 68),Z3101,Z3101⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),Z4326,(R Z7823 u104 104),(R u76 (R Z615 u68 68) 76)⟩,⟨Z1511,(R (R Z5348 u48 48) u86 86),Z1511,Z1511⟩,⟨(R u126 Z2390 126),Z6276,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u127 Z3263 127),(R Z6973 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4640,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1798,(R Z5573 u48 48),Z1798,Z1798⟩,⟨(R u113 Z2634 113),Z6548,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3536,Z7107,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R Z7446 u104 104),(R u1 Z90 1)⟩,⟨Z1236,(R Z5083 u86 86),Z1236,Z1236⟩,⟨(R (R Z2052 u36 36) u48 48),(R (R Z5848 u48 48) u106 106),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u113 Z2953 113),(R (R Z6730 u68 68) u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z429,(R Z4152 u36 36),Z7692,Z429⟩,⟨Z1393,(R (R Z5243 u48 48) u84 84),Z1393,Z1393⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R Z6075 u70 70) u104 104),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨Z3120,(R Z6855 u68 68),Z3120,Z3120⟩⟩,⟨⟨Z669,Z4438,Z669,Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5380 u36 36) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2505 u104 104),Z6411,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3319,(R Z6992 u70 70),Z3319,Z3319⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z4704,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R Z1868 u68 68),(R Z5659 u48 48),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2694,Z6584,Z2694,Z2694⟩,⟨Z3589,Z7125,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3847,Z7604,(R (R Z167 u12 12) u36 36)⟩,⟨Z1291,Z5146,Z1291,Z1291⟩,⟨(R Z2130 u106 106),Z5918,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u126 Z3004 126),(R Z6767 u68 68),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4210 u84 84),Z7745,(R Z481 u12 12)⟩,⟨(R u76 Z1426 76),(R Z5279 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2304,Z6124,Z2304,Z2304⟩,⟨(R u126 (R u118 Z3211 118) 126),(R Z6877 u68 68),(R u126 (R u118 Z3211 118) 126),(R u126 (R u118 Z3211 118) 126)⟩⟩,⟨⟨Z710,Z4522,Z710,Z710⟩,⟨(R u88 Z1647 88),(R (R Z5413 u48 48) u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2533 113),Z6464,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3378,(R (R Z7016 u70 70) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u18 Z973 18),(R (R Z4774 u36 36) u84 84),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1901,(R Z5735 u106 106),Z1901,Z1901⟩,⟨(R u113 Z2738 113),Z6620,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3635,(R Z7154 u104 104),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,Z7350,(R u65 Z20 65)⟩,⟨Z1084,(R Z4863 u36 36),Z1084,Z1084⟩,⟨Z1939,(R (R Z5783 u36 36) u48 48),Z1939,Z1939⟩,⟨(R u127 Z2847 127),Z6671,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z272,(R Z3982 u84 84),Z7644,Z272⟩,⟨Z1321,(R Z5187 u48 48),Z1321,Z1321⟩,⟨Z2152,(R (R Z6003 u68 68) u104 104),Z2152,Z2152⟩,⟨Z3080,(R Z6812 u68 68),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z556 79),(R Z4284 u86 86),(R Z7797 u104 104),(R u79 Z556 79)⟩,⟨Z1494,(R (R Z5323 u48 48) u86 86),Z1494,Z1494⟩,⟨Z2366,Z6167,Z2366,Z2366⟩,⟨(R u127 Z3250 127),(R Z6936 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4604,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1759 u106 106),(R Z5545 u36 36),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2575 113),Z6519,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3493,Z7069,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3727,Z7418,(R u18 (R u1 Z38 1) 18)⟩,⟨Z1181,(R Z4898 u48 48),Z1181,Z1181⟩,⟨Z2019,(R Z5818 u106 106),Z2019,Z2019⟩,⟨(R u118 (R u88 Z2898 88) 118),(R (R Z6716 u68 68) u70 70),(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨Z354,Z4040,(R Z7669 u104 104),Z354⟩,⟨Z1366,(R Z5220 u84 84),Z1366,Z1366⟩,⟨Z2225,(R Z6043 u70 70),Z2225,Z2225⟩,⟨Z3108,(R Z6833 u68 68),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z621 15),(R Z4354 u48 48),(R Z7829 u104 104),(R u15 Z621 15)⟩,⟨(R Z1525 u62 62),(R (R Z5359 u48 48) u86 86),(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6292,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6977 u70 70),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4656 u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1812,Z5599,Z1812,Z1812⟩,⟨Z2647,Z6556,Z2647,Z2647⟩,⟨Z3542,(R Z7111 u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3793,Z7483,(R u1 Z103 1)⟩,⟨(R Z1261 u17 17),Z5104,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2086,(R Z5858 u48 48),Z2086,Z2086⟩,⟨Z2961,(R Z6736 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z441 65),(R Z4164 u106 106),Z7708,(R u65 Z441 65)⟩,⟨Z1398,(R (R Z5258 u36 36) u84 84),Z1398,Z1398⟩,⟨(R u76 Z2275 76),(R Z6083 u70 70),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3140 63),(R Z6859 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z682,Z4462,Z682,Z682⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5385 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2514 49),(R Z6424 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,(R Z6997 u70 70),Z3325,Z3325⟩⟩,⟨⟨(R Z939 u17 17),(R Z4716 u48 48),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1873,(R Z5683 u48 48),Z1873,Z1873⟩,⟨(R Z2698 u84 84),Z6592,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3601,Z7131,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3858,(R Z7615 u104 104),(R u1 Z207 1)⟩,⟨Z1295,(R Z5152 u36 36),Z1295,Z1295⟩,⟨Z2135,(R (R Z5956 u68 68) u70 70),Z2135,Z2135⟩,⟨(R u63 Z3024 63),(R Z6774 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4234 u84 84),(R Z7750 u104 104),(R u76 Z486 76)⟩,⟨Z1433,(R Z5283 u84 84),Z1433,Z1433⟩,⟨Z2326,Z6132,Z2326,Z2326⟩,⟨(R u126 Z3216 126),(R Z6889 u70 70),(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R Z721 u70 70),(R Z4538 u48 48),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5484 u48 48),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2537 113),Z6474,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,(R (R Z7021 u70 70) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u18 Z984 18),(R Z4781 u84 84),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1912,(R (R Z5754 u36 36) u106 106),Z1912,Z1912⟩,⟨(R u113 Z2745 113),(R Z6632 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3642,Z7159,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3697,(R Z7363 u104 104),(R u65 Z24 65)⟩,⟨(R Z1150 u24 24),(R Z4869 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u118 Z1958 118),Z5790,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2855,Z6679,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z320 15),Z4008,Z7649,(R u15 Z320 15)⟩,⟨Z1330,(R (R Z5195 u84 84) u86 86),Z1330,Z1330⟩,⟨Z2156,(R Z6012 u68 68),Z2156,Z2156⟩,⟨Z3086,(R Z6819 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u76 Z601 76),(R Z4294 u86 86),(R Z7802 u104 104),(R u76 Z601 76)⟩,⟨Z1499,(R Z5329 u86 86),Z1499,Z1499⟩,⟨(R Z2373 u62 62),Z6252,(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨(R u127 Z3255 127),(R Z6943 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4612,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,(R Z5552 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2598 49),Z6535,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,Z7076,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,Z7431,(R u1 Z42 1)⟩,⟨(R u88 Z1228 88),(R Z5064 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2027 u104 104),(R Z5828 u48 48),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2921 49),(R (R Z6721 u68 68) u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4128 u86 86),Z7677,(R Z378 u24 24)⟩,⟨Z1375,(R Z5226 u84 84),Z1375,Z1375⟩,⟨Z2236,(R Z6059 u70 70),Z2236,Z2236⟩,⟨Z3112,(R Z6838 u68 68),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z646 79),Z4374,Z7837,(R u79 Z646 79)⟩,⟨Z1532,(R Z5371 u86 86),Z1532,Z1532⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6324 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3295 127),(R Z6982 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4668 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1817,(R Z5615 u36 36),Z1817,Z1817⟩,⟨(R Z2672 u36 36),Z6568,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3559,Z7115,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,Z7574,(R u65 Z128 65)⟩,⟨Z1268,(R Z5111 u48 48),Z1268,Z1268⟩,⟨Z2104,(R Z5879 u70 70),Z2104,Z2104⟩,⟨(R Z2987 u62 62),(R Z6740 u68 68),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4176 u48 48),(R Z7717 u104 104),(R u65 Z450 65)⟩,⟨Z1405,(R (R Z5268 u36 36) u84 84),Z1405,Z1405⟩,⟨Z2285,(R Z6091 u70 70),Z2285,Z2285⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z6864 u68 68) u104 104),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨Z690,Z4482,Z690,Z690⟩,⟨Z1606,(R (R Z5393 u48 48) u86 86),Z1606,Z1606⟩,⟨(R u113 Z2525 113),Z6445,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3351,(R Z7006 u70 70),Z3351,Z3351⟩⟩,⟨⟨Z961,(R Z4758 u36 36),Z961,Z961⟩,⟨Z1887,(R (R Z5710 u36 36) u106 106),Z1887,Z1887⟩,⟨(R u49 Z2713 49),(R Z6604 u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3615,(R Z7138 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3864,Z7623,(R u65 Z237 65)⟩,⟨(R u18 Z1299 18),Z5159,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2140,(R Z5968 u68 68),Z2140,Z2140⟩,⟨(R u127 Z3049 127),(R Z6780 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4246 u84 84),Z7756,(R u76 Z499 76)⟩,⟨Z1447,(R (R Z5295 u84 84) u106 106),Z1447,Z1447⟩,⟨Z2338,Z6140,Z2338,Z2338⟩,⟨(R u126 (R u118 Z3221 118) 126),(R Z6895 u70 70),(R u126 (R u118 Z3221 118) 126),(R u126 (R u118 Z3221 118) 126)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4558 u36 36),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5510,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2541,Z6492,Z2541,Z2541⟩,⟨Z3417,(R Z7026 u70 70),Z3417,Z3417⟩⟩,⟨⟨Z1025,(R Z4790 u86 86),Z1025,Z1025⟩,⟨Z1920,(R Z5759 u36 36),Z1920,Z1920⟩,⟨(R u126 (R u118 Z2793 118) 126),(R Z6640 u104 104),(R u126 (R u118 Z2793 118) 126),(R u126 (R u118 Z2793 118) 126)⟩,⟨Z3649,Z7167,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3666,Z7321,(R u1 Z5 1)⟩,⟨(R Z1070 u86 86),(R Z4816 u36 36),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1926,(R (R Z5769 u36 36) u106 106),Z1926,Z1926⟩,⟨(R u63 Z2815 63),(R Z6652 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z261,Z3881,Z7635,Z261⟩,⟨(R u18 Z1306 18),Z5167,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2145,(R Z5988 u68 68),Z2145,Z2145⟩,⟨(R u127 Z3061 127),(R Z6789 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4266 u86 86),(R Z7776 u104 104),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1478,(R (R Z5303 u48 48) u84 84),Z1478,Z1478⟩,⟨Z2344,Z6151,Z2344,Z2344⟩,⟨(R u63 Z3234 63),(R Z6920 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4574 u36 36) u48 48),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1733 u36 36),(R Z5522 u36 36),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6503,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3460,(R Z7035 u70 70),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3706,Z7387,(R u65 Z30 65)⟩,⟨(R u88 Z1159 88),Z4878,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1983,(R (R Z5798 u48 48) u106 106),Z1983,Z1983⟩,⟨(R (R Z2883 u24 24) u54 54),Z6692,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4022 u106 106),Z7657,(R u79 Z340 79)⟩,⟨(R Z1339 u82 82),(R (R Z5200 u84 84) u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2204,(R Z6020 u68 68),Z2204,Z2204⟩,⟨Z3096,(R Z6824 u68 68),Z3096,Z3096⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z4306 u86 86),(R Z7819 u104 104),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1505,(R (R Z5336 u48 48) u86 86),Z1505,Z1505⟩,⟨Z2383,(R Z6268 u104 104),Z2383,Z2383⟩,⟨(R u127 Z3260 127),(R Z6970 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4632,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1789 u36 36),(R Z5566 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2624 113),(R Z6543 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3527,(R Z7100 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u82 82),Z3746,Z7440,(R (R (R Z87 u68 68) u70 70) u82 82)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5076 u86 86),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2040,(R (R Z5843 u48 48) u106 106),Z2040,Z2040⟩,⟨(R u113 Z2946 113),(R (R Z6726 u68 68) u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4142,Z7686,(R u1 Z415 1)⟩,⟨Z1389,(R Z5236 u84 84),Z1389,Z1389⟩,⟨Z2242,(R Z6068 u70 70),Z2242,Z2242⟩,⟨Z3117,(R Z6851 u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u79 Z658 79),(R Z4408 u48 48),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u126 Z1542 126),(R (R Z5377 u36 36) u86 86),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2502 u104 104),Z6404,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3300 127),(R Z6988 u70 70),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u18 (R Z885 u17 17) 18),(R Z4694 u48 48),(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨(R Z1865 u104 104),(R Z5643 u48 48),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2684,Z6579,Z2684,Z2684⟩,⟨Z3578,(R Z7121 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3832,Z7587,(R (R Z163 u12 12) u36 36)⟩,⟨Z1287,(R Z5138 u36 36),Z1287,Z1287⟩,⟨Z2121,Z5903,Z2121,Z2121⟩,⟨(R u126 Z2992 126),(R Z6745 u68 68),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨Z469,(R Z4198 u84 84),(R Z7741 u104 104),Z469⟩,⟨(R Z1420 u12 12),(R (R Z5275 u36 36) u84 84),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2295,Z6111,Z2295,Z2295⟩,⟨(R u127 Z3166 127),(R Z6871 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z703,Z4506,Z703,Z703⟩,⟨(R Z1631 u24 24),(R (R Z5408 u48 48) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2530 113),Z6455,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3372,(R Z7012 u70 70),Z3372,Z3372⟩⟩,⟨⟨(R Z967 u84 84),Z4766,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,Z5723,Z1897,Z1897⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6615,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3620,Z7151,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3682,Z7338,(R u1 Z12 1)⟩,⟨Z1075,(R Z4855 u48 48),Z1075,Z1075⟩,⟨Z1933,(R (R Z5775 u36 36) u48 48),Z1933,Z1933⟩,⟨(R u127 Z2840 127),Z6660,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z268,Z3915,Z7639,Z268⟩,⟨Z1317,Z5178,Z1317,Z1317⟩,⟨Z2149,(R Z5996 u68 68),Z2149,Z2149⟩,⟨Z3071,(R Z6809 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z550 79),(R Z4278 u86 86),Z7784,(R u79 Z550 79)⟩,⟨Z1490,(R Z5310 u84 84),Z1490,Z1490⟩,⟨Z2353,Z6159,Z2353,Z2353⟩,⟨(R u63 Z3247 63),(R Z6927 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4584 u36 36),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1737,(R Z5542 u36 36),Z1737,Z1737⟩,⟨(R u113 Z2570 113),Z6511,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3488,(R Z7061 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3722,Z7396,Z35⟩,⟨Z1168,Z4889,Z1168,Z1168⟩,⟨Z2002,(R Z5811 u48 48),Z2002,Z2002⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6708,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u79 Z346 79),Z4032,Z7664,(R u79 Z346 79)⟩,⟨Z1344,(R (R (R Z5204 u48 48) u84 84) u86 86),Z1344,Z1344⟩,⟨Z2217,(R Z6032 u70 70),Z2217,Z2217⟩,⟨Z3105,(R Z6830 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u76 (R Z616 u68 68) 76),Z4336,(R Z7824 u104 104),(R u76 (R Z616 u68 68) 76)⟩,⟨Z1512,(R Z5350 u86 86),Z1512,Z1512⟩,⟨(R u126 Z2394 126),Z6280,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u63 Z3269 63),(R Z6974 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4642,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1799,(R Z5581 u48 48),Z1799,Z1799⟩,⟨(R u113 Z2635 113),Z6551,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3538,Z7108,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R Z7469 u104 104),(R u1 Z91 1)⟩,⟨Z1248,(R (R Z5084 u48 48) u86 86),Z1248,Z1248⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z5853 u48 48),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u113 Z2955 113),(R Z6732 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4154,Z7693,(R u65 Z434 65)⟩,⟨Z1394,(R Z5245 u84 84),Z1394,Z1394⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R Z6076 u70 70) u104 104),(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨Z3121,(R (R Z6856 u68 68) u104 104),Z3121,Z3121⟩⟩,⟨⟨Z671,(R Z4444 u106 106),Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5382 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2509 49),Z6412,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,(R Z6993 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R Z4710 u48 48),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R (R Z1869 u68 68) u104 104),Z5661,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R Z2695 u84 84),Z6587,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3591,Z7127,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z194,Z3848,Z7607,Z194⟩,⟨Z1292,(R Z5148 u36 36),Z1292,Z1292⟩,⟨(R Z2131 u106 106),Z5930,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3006,(R Z6768 u68 68),Z3006,Z3006⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4214 u36 36) u84 84),Z7747,(R Z483 u12 12)⟩,⟨Z1427,(R Z5280 u84 84),Z1427,Z1427⟩,⟨Z2312,Z6127,Z2312,Z2312⟩,⟨(R u126 (R u118 Z3212 118) 126),(R Z6878 u68 68),(R u126 (R u118 Z3212 118) 126),(R u126 (R u118 Z3212 118) 126)⟩⟩,⟨⟨(R Z718 u70 70),Z4524,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u88 Z1649 88),(R Z5421 u36 36),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2534 113),(R Z6467 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,(R (R Z7017 u70 70) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u18 Z974 18),(R Z4775 u84 84),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1905,(R Z5739 u48 48),Z1905,Z1905⟩,⟨(R u113 Z2739 113),Z6627,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3637,(R Z7155 u104 104),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3692,(R Z7355 u104 104),(R u65 Z21 65)⟩,⟨(R u18 Z1093 18),(R (R Z4864 u36 36) u48 48),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z1942,(R (R Z5784 u36 36) u48 48),Z1942,Z1942⟩,⟨(R u127 Z2849 127),Z6672,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z300,(R Z3986 u86 86),(R Z7645 u104 104),Z300⟩,⟨Z1324,(R Z5188 u48 48),Z1324,Z1324⟩,⟨Z2153,(R Z6007 u68 68),Z2153,Z2153⟩,⟨Z3082,(R Z6814 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4286 u86 86) u106 106),(R Z7798 u104 104),(R u79 Z557 79)⟩,⟨Z1495,(R Z5325 u86 86),Z1495,Z1495⟩,⟨(R (R Z2369 u48 48) u62 62),Z6168,(R (R Z2369 u48 48) u62 62),(R (R Z2369 u48 48) u62 62)⟩,⟨(R u127 Z3251 127),(R (R Z6939 u70 70) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4606 u48 48),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1761,(R (R Z5547 u36 36) u48 48),Z1761,Z1761⟩,⟨Z2594,Z6520,Z2594,Z2594⟩,⟨Z3495,Z7070,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3729,Z7422,(R u1 Z39 1)⟩,⟨(R u88 Z1216 88),(R Z4899 u48 48),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2022,(R (R Z5819 u48 48) u106 106),Z2022,Z2022⟩,⟨(R u118 (R u88 Z2900 88) 118),(R (R Z6718 u68 68) u70 70),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨Z364,Z4044,(R Z7670 u104 104),Z364⟩,⟨Z1369,(R Z5222 u84 84),Z1369,Z1369⟩,⟨Z2229,(R Z6051 u70 70),Z2229,Z2229⟩,⟨Z3109,(R Z6834 u68 68),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z622 15),(R Z4356 u48 48),(R Z7831 u104 104),(R u15 Z622 15)⟩,⟨Z1527,(R Z5361 u86 86),Z1527,Z1527⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6308,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z6978 u70 70),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4658 u48 48) u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1813,(R Z5604 u48 48),Z1813,Z1813⟩,⟨Z2665,Z6559,Z2665,Z2665⟩,⟨Z3553,Z7112,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,Z7567,(R u1 Z104 1)⟩,⟨Z1262,(R Z5105 u36 36),Z1262,Z1262⟩,⟨Z2087,(R Z5863 u48 48),Z2087,Z2087⟩,⟨Z2965,(R Z6737 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),Z4168,(R Z7713 u104 104),(R u65 Z446 65)⟩,⟨Z1399,(R Z5259 u84 84),Z1399,Z1399⟩,⟨Z2276,(R Z6084 u70 70),Z2276,Z2276⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z6860 u68 68),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z686,Z4470,Z686,Z686⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5386 u48 48) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2515 49),Z6428,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3326,(R Z6998 u70 70),Z3326,Z3326⟩⟩,⟨⟨(R Z940 u17 17),Z4724,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1874,(R (R Z5689 u48 48) u106 106),Z1874,Z1874⟩,⟨(R Z2699 u84 84),Z6599,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3602,Z7133,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3860,(R Z7617 u104 104),(R u1 Z213 1)⟩,⟨(R u18 Z1296 18),(R (R Z5153 u36 36) u48 48),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2137,(R Z5958 u68 68),Z2137,Z2137⟩,⟨(R u63 Z3025 63),(R Z6775 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4238 u48 48) u84 84),(R Z7751 u104 104),(R u76 Z488 76)⟩,⟨(R u76 Z1436 76),(R (R Z5288 u48 48) u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2327,Z6135,Z2327,Z2327⟩,⟨(R u126 (R u118 Z3217 118) 126),(R Z6890 u70 70),(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4540 u48 48),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5490 u48 48) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2538 113),Z6476,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3399,(R Z7022 u70 70),Z3399,Z3399⟩⟩,⟨⟨(R u18 Z985 18),(R Z4782 u84 84),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1917,(R Z5756 u36 36),Z1917,Z1917⟩,⟨(R u126 (R u118 Z2781 118) 126),(R Z6635 u104 104),(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩,⟨Z3644,Z7160,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3699,(R Z7378 u104 104),(R u65 Z25 65)⟩,⟨(R Z1153 u24 24),(R Z4872 u48 48),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u118 Z1967 118),Z5791,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2859,Z6680,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z328 79),(R Z4010 u36 36),Z7651,(R u79 Z328 79)⟩,⟨Z1333,(R (R Z5196 u84 84) u86 86),Z1333,Z1333⟩,⟨Z2157,(R Z6013 u68 68),Z2157,Z2157⟩,⟨Z3087,(R Z6820 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z603 76),(R Z4296 u86 86),Z7805,(R u76 Z603 76)⟩,⟨Z1500,(R (R Z5330 u36 36) u86 86),Z1500,Z1500⟩,⟨Z2376,Z6255,Z2376,Z2376⟩,⟨(R u127 Z3256 127),(R Z6959 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4616,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1783,(R Z5555 u48 48),Z1783,Z1783⟩,⟨(R u49 Z2610 49),Z6536,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,Z7079,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3739,Z7433,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5069 u48 48) u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2028 u104 104),(R Z5832 u48 48),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2929 49),(R (R Z6722 u68 68) u70 70),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),Z4130,Z7679,(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨Z1376,(R Z5227 u84 84),Z1376,Z1376⟩,⟨Z2237,(R Z6060 u70 70),Z2237,Z2237⟩,⟨Z3113,(R (R Z6841 u68 68) u104 104),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z647 79),(R Z4384 u36 36),Z7839,(R u79 Z647 79)⟩,⟨(R u126 Z1533 126),(R (R Z5373 u36 36) u86 86),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6331,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3296 127),(R Z6984 u70 70),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4678 u48 48),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1846,Z5623,Z1846,Z1846⟩,⟨(R Z2673 u36 36),Z6571,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3560,Z7117,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,Z7577,(R u65 Z129 65)⟩,⟨Z1282,Z5127,Z1282,Z1282⟩,⟨Z2105,Z5882,Z2105,Z2105⟩,⟨(R Z2988 u62 62),(R (R Z6741 u68 68) u104 104),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R u65 Z452 65),Z4180,Z7722,(R u65 Z452 65)⟩,⟨Z1407,(R (R Z5269 u36 36) u84 84),Z1407,Z1407⟩,⟨(R u76 Z2286 76),(R Z6092 u70 70),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u127 Z3162 127),(R (R Z6865 u68 68) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z691,(R Z4488 u106 106),Z691,Z691⟩,⟨(R Z1627 u24 24),(R (R (R Z5399 u48 48) u86 86) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2526 113),Z6446,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,(R Z7008 u70 70),Z3352,Z3352⟩⟩,⟨⟨Z962,Z4759,Z962,Z962⟩,⟨Z1892,(R (R Z5713 u36 36) u48 48),Z1892,Z1892⟩,⟨(R u49 Z2717 49),Z6607,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3616,Z7139,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3866,Z7626,(R u65 Z238 65)⟩,⟨(R u18 Z1302 18),(R Z5161 u48 48),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2141,(R Z5972 u68 68),Z2141,Z2141⟩,⟨(R u127 Z3050 127),(R Z6782 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4254 u86 86),Z7758,(R Z510 u106 106)⟩,⟨Z1452,(R (R Z5296 u84 84) u106 106),Z1452,Z1452⟩,⟨Z2339,(R Z6143 u104 104),Z2339,Z2339⟩,⟨(R u126 Z3222 126),(R Z6897 u70 70),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4560 u36 36),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5511 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2543 49),Z6495,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3418,(R Z7028 u70 70),Z3418,Z3418⟩⟩,⟨⟨Z1032,(R Z4791 u86 86),Z1032,Z1032⟩,⟨Z1922,(R (R Z5761 u36 36) u106 106),Z1922,Z1922⟩,⟨(R u126 (R u118 Z2796 118) 126),(R Z6641 u104 104),(R u126 (R u118 Z2796 118) 126),(R u126 (R u118 Z2796 118) 126)⟩,⟨Z3651,Z7169,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3668,(R Z7325 u104 104),(R u1 Z7 1)⟩,⟨(R Z1071 u86 86),Z4817,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1928,(R (R (R Z5770 u36 36) u48 48) u106 106),Z1928,Z1928⟩,⟨(R u63 Z2826 63),Z6655,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z262,Z3882,(R Z7636 u104 104),Z262⟩,⟨Z1307,(R Z5168 u48 48),Z1307,Z1307⟩,⟨Z2146,(R Z5991 u68 68),Z2146,Z2146⟩,⟨(R u127 Z3062 127),(R Z6790 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4270 u86 86),(R Z7778 u104 104),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1480,(R Z5305 u84 84),Z1480,Z1480⟩,⟨Z2345,Z6152,Z2345,Z2345⟩,⟨(R u63 Z3235 63),(R Z6921 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4576 u36 36) u48 48),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1734 u36 36),(R Z5528 u48 48),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6504,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3463,Z7056,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,Z7388,(R u65 Z31 65)⟩,⟨(R u88 Z1161 88),(R Z4879 u48 48),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1989,Z5802,Z1989,Z1989⟩,⟨(R Z2884 u24 24),Z6699,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4024 u106 106),Z7659,(R u79 Z341 79)⟩,⟨(R Z1340 u82 82),(R (R (R Z5201 u84 84) u86 86) u106 106),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2210,(R Z6027 u68 68),Z2210,Z2210⟩,⟨Z3099,(R Z6825 u68 68),Z3099,Z3099⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z4314,(R Z7820 u104 104),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1506,(R Z5341 u86 86),Z1506,Z1506⟩,⟨(R u126 Z2384 126),Z6272,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 Z3261 127),(R Z6971 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4634 u48 48),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1796,(R (R Z5568 u48 48) u106 106),Z1796,Z1796⟩,⟨(R u113 Z2632 113),(R Z6544 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3528,Z7104,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3747,Z7441,Z88⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5077 u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2046,(R Z5845 u106 106),Z2046,Z2046⟩,⟨(R u113 Z2947 113),(R (R Z6727 u68 68) u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4146,Z7689,(R u1 Z424 1)⟩,⟨Z1390,(R (R Z5237 u36 36) u84 84),Z1390,Z1390⟩,⟨Z2245,(R Z6071 u70 70),Z2245,Z2245⟩,⟨Z3118,(R Z6852 u68 68),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z659 79),Z4410,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u126 Z1545 126),(R (R (R Z5378 u36 36) u48 48) u86 86),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2503,Z6407,Z2503,Z2503⟩,⟨Z3317,(R Z6989 u70 70),Z3317,Z3317⟩⟩,⟨⟨(R u18 (R Z886 u17 17) 18),(R Z4696 u48 48),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5648 u48 48),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2687,Z6580,Z2687,Z2687⟩,⟨Z3582,Z7123,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3842,(R Z7590 u104 104),(R Z164 u36 36)⟩,⟨Z1288,Z5139,Z1288,Z1288⟩,⟨Z2122,Z5911,Z2122,Z2122⟩,⟨(R u126 Z2998 126),(R Z6747 u68 68),(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨Z478,(R Z4202 u84 84),Z7742,Z478⟩,⟨Z1421,(R Z5277 u84 84),Z1421,Z1421⟩,⟨Z2300,Z6112,Z2300,Z2300⟩,⟨(R u126 (R u118 Z3208 118) 126),(R Z6873 u68 68),(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩,⟨⟨Z704,(R Z4516 u36 36),Z704,Z704⟩,⟨(R u88 Z1643 88),(R Z5410 u86 86),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2531 113),Z6456,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3375,(R Z7013 u70 70),Z3375,Z3375⟩⟩,⟨⟨Z969,(R (R Z4768 u84 84) u86 86),Z969,Z969⟩,⟨Z1899,(R Z5728 u48 48),Z1899,Z1899⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6616,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3632,(R Z7152 u104 104),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3689,Z7340,(R (R u1 Z18 1) u17 17)⟩,⟨(R u18 Z1081 18),(R Z4859 u36 36),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1935,(R Z5777 u36 36),Z1935,Z1935⟩,⟨(R u127 Z2841 127),Z6663,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z269,Z3978,Z7640,Z269⟩,⟨Z1318,(R Z5179 u48 48),Z1318,Z1318⟩,⟨Z2150,(R Z5999 u68 68),Z2150,Z2150⟩,⟨Z3073,(R Z6810 u68 68),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z551 79),(R Z4280 u86 86),Z7787,(R u79 Z551 79)⟩,⟨Z1491,(R Z5313 u86 86),Z1491,Z1491⟩,⟨Z2355,Z6160,Z2355,Z2355⟩,⟨(R u127 Z3248 127),(R Z6929 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4592,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1751,(R Z5543 u36 36),Z1751,Z1751⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6512,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3489,Z7062,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3725,Z7411,(R u1 Z36 1)⟩,⟨Z1171,(R Z4890 u48 48),Z1171,Z1171⟩,⟨Z2015,(R Z5812 u48 48),Z2015,Z2015⟩,⟨(R u88 Z2892 88),(R (R Z6713 u68 68) u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z349,(R Z4034 u48 48),(R Z7667 u104 104),Z349⟩,⟨Z1363,(R (R Z5206 u84 84) u86 86),Z1363,Z1363⟩,⟨Z2218,(R Z6039 u70 70),Z2218,Z2218⟩,⟨Z3106,(R Z6831 u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u76 (R Z617 u68 68) 76),Z4340,(R Z7826 u104 104),(R u76 (R Z617 u68 68) 76)⟩,⟨Z1514,(R Z5352 u86 86),Z1514,Z1514⟩,⟨(R Z2396 u106 106),Z6284,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3271 63),(R (R Z6975 u70 70) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4644,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1800,(R Z5582 u48 48),Z1800,Z1800⟩,⟨(R u113 Z2636 113),Z6552,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3539,Z7109,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3771,(R Z7473 u104 104),(R u1 Z92 1)⟩,⟨(R Z1259 u17 17),(R Z5086 u86 86),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2083,Z5855,Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R Z6733 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4156,Z7696,(R u65 Z437 65)⟩,⟨Z1395,(R (R Z5248 u36 36) u84 84),Z1395,Z1395⟩,⟨Z2273,(R Z6079 u70 70),Z2273,Z2273⟩,⟨Z3122,(R Z6857 u68 68),Z3122,Z3122⟩⟩,⟨⟨Z676,(R Z4454 u48 48),Z676,Z676⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5383 u86 86) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2510 49),Z6416,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3321,(R (R Z6994 u70 70) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z917,(R Z4712 u48 48),Z917,Z917⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5663 u36 36),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R Z2696 u84 84),Z6588,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3594,Z7129,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3849,Z7611,(R u1 Z200 1)⟩,⟨(R u18 Z1293 18),(R Z5149 u36 36),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R Z2133 u106 106),Z5931,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3015 u106 106),(R (R Z6772 u68 68) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z484,(R (R Z4216 u36 36) u84 84),(R Z7748 u104 104),Z484⟩,⟨(R u76 Z1430 76),(R (R Z5281 u48 48) u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2318,Z6128,Z2318,Z2318⟩,⟨(R u126 Z3213 126),(R Z6880 u68 68),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨(R Z719 u70 70),Z4534,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u88 Z1650 88),Z5422,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2535 113),(R Z6468 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3392,(R (R Z7018 u70 70) u104 104),Z3392,Z3392⟩⟩,⟨⟨Z979,(R (R Z4777 u84 84) u106 106),Z979,Z979⟩,⟨Z1906,(R Z5743 u48 48),Z1906,Z1906⟩,⟨(R u113 Z2743 113),Z6628,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3639,(R Z7157 u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3694,Z7356,(R u65 Z22 65)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z4866 u36 36),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1955,(R Z5786 u36 36),Z1955,Z1955⟩,⟨(R u127 Z2850 127),Z6675,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3990,Z7646,(R u15 Z308 15)⟩,⟨Z1326,(R (R Z5193 u84 84) u86 86),Z1326,Z1326⟩,⟨Z2154,(R Z6008 u68 68),Z2154,Z2154⟩,⟨Z3084,(R Z6817 u68 68),Z3084,Z3084⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4288 u86 86) u106 106),(R Z7799 u104 104),(R u76 Z594 76)⟩,⟨Z1496,(R Z5327 u86 86),Z1496,Z1496⟩,⟨(R Z2370 u48 48),Z6244,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3253 127),(R Z6941 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4608 u48 48),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1762 u106 106),(R Z5548 u36 36),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2596 49),Z6524,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3496,Z7071,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3730,Z7423,(R u1 Z40 1)⟩,⟨(R u88 Z1217 88),(R (R Z5057 u84 84) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2024 u104 104),(R Z5821 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2912,(R (R Z6719 u68 68) u70 70),Z2912,Z2912⟩⟩,⟨⟨Z366,(R Z4122 u84 84),(R Z7672 u104 104),Z366⟩,⟨Z1370,(R Z5224 u84 84),Z1370,Z1370⟩,⟨Z2230,(R Z6052 u70 70),Z2230,Z2230⟩,⟨Z3110,(R Z6835 u68 68),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z634 15),Z4360,Z7833,(R u15 Z634 15)⟩,⟨Z1529,(R (R Z5363 u36 36) u86 86),Z1529,Z1529⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6311,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z6979 u70 70),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4660 u48 48) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1814,Z5606,Z1814,Z1814⟩,⟨(R Z2670 u36 36),Z6560,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3555,Z7113,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R Z7571 u104 104),(R u65 Z126 65)⟩,⟨Z1265,Z5106,Z1265,Z1265⟩,⟨Z2095,(R Z5864 u48 48),Z2095,Z2095⟩,⟨Z2981,(R Z6738 u68 68),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z447 65),Z4172,(R Z7714 u104 104),(R u65 Z447 65)⟩,⟨Z1401,(R Z5265 u84 84),Z1401,Z1401⟩,⟨(R u76 Z2277 76),(R Z6087 u70 70),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z6862 u68 68),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z688,(R Z4476 u36 36),Z688,Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5387 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2518 49),Z6436,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,(R Z7000 u70 70),Z3328,Z3328⟩⟩,⟨⟨(R Z941 u17 17),(R Z4751 u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1879,(R Z5694 u48 48),Z1879,Z1879⟩,⟨Z2700,Z6600,Z2700,Z2700⟩,⟨Z3613,Z7134,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3861,Z7618,(R u65 Z232 65)⟩,⟨(R u18 Z1297 18),Z5157,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2138,(R Z5959 u68 68),Z2138,Z2138⟩,⟨(R u63 Z3037 63),(R Z6776 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4240 u48 48) u84 84),(R Z7753 u104 104),(R u76 Z496 76)⟩,⟨(R u76 Z1439 76),(R Z5290 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2329,Z6136,Z2329,Z2329⟩,⟨(R u126 (R u118 Z3218 118) 126),(R Z6891 u70 70),(R u126 (R u118 Z3218 118) 126),(R u126 (R u118 Z3218 118) 126)⟩⟩,⟨⟨(R Z723 u70 70),(R Z4554 u36 36),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5495 u48 48),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2539 113),Z6484,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3405,(R Z7023 u70 70),Z3405,Z3405⟩⟩,⟨⟨(R u18 Z986 18),(R Z4785 u86 86),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1918,(R (R Z5757 u36 36) u48 48),Z1918,Z1918⟩,⟨(R u126 (R u118 Z2787 118) 126),(R Z6636 u104 104),(R u126 (R u118 Z2787 118) 126),(R u126 (R u118 Z2787 118) 126)⟩,⟨Z3645,Z7162,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3701,(R Z7379 u104 104),(R u65 Z27 65)⟩,⟨(R Z1154 u24 24),Z4874,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5792 u48 48),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R Z2880 u54 54),Z6687,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u79 Z331 79),Z4014,(R Z7653 u104 104),(R u79 Z331 79)⟩,⟨(R Z1335 u82 82),(R (R Z5197 u84 84) u86 86),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2189,(R Z6015 u68 68),Z2189,Z2189⟩,⟨Z3091,(R Z6821 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u76 Z604 76),(R (R Z4298 u48 48) u86 86),Z7808,(R u76 Z604 76)⟩,⟨Z1501,(R Z5331 u86 86),Z1501,Z1501⟩,⟨(R u126 Z2377 126),Z6256,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 Z3257 127),(R Z6960 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4624 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1786 u36 36),(R Z5559 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2621 113),Z6539,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3506,Z7081,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,Z7436,(R u1 Z44 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5070 u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2029,(R Z5833 u48 48),Z2029,Z2029⟩,⟨(R u49 Z2932 49),(R (R Z6723 u68 68) u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z406,Z4132,Z7681,Z406⟩,⟨Z1377,(R (R Z5228 u84 84) u106 106),Z1377,Z1377⟩,⟨Z2238,(R Z6063 u70 70),Z2238,Z2238⟩,⟨Z3114,(R Z6842 u68 68),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z648 79),(R Z4396 u106 106),Z7841,(R u79 Z648 79)⟩,⟨(R u126 Z1536 126),(R (R Z5374 u36 36) u86 86),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6335,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3297 127),(R (R Z6985 u70 70) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4680 u48 48),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1847,(R Z5625 u106 106),Z1847,Z1847⟩,⟨Z2678,Z6572,Z2678,Z2678⟩,⟨Z3572,Z7118,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3828,(R Z7581 u104 104),(R u65 Z130 65)⟩,⟨Z1283,(R Z5128 u36 36),Z1283,Z1283⟩,⟨Z2107,Z5883,Z2107,Z2107⟩,⟨Z2989,(R Z6742 u68 68),Z2989,Z2989⟩⟩,⟨⟨Z455,Z4184,Z7724,Z455⟩,⟨Z1409,(R (R (R Z5270 u36 36) u84 84) u106 106),Z1409,Z1409⟩,⟨(R u76 Z2287 76),(R Z6099 u70 70),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3163 127),(R (R Z6866 u68 68) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z692,Z4494,Z692,Z692⟩,⟨(R Z1628 u24 24),(R (R Z5401 u86 86) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2527 113),Z6447,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3353,(R (R Z7009 u70 70) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R Z964 u84 84),(R Z4761 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1893,(R Z5715 u36 36),Z1893,Z1893⟩,⟨(R u49 Z2718 49),Z6608,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3617,Z7142,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3868,Z7629,(R u65 Z239 65)⟩,⟨(R u18 Z1303 18),Z5162,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2142,(R Z5980 u68 68),Z2142,Z2142⟩,⟨(R u127 Z3051 127),(R Z6784 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z512,(R Z4256 u86 86),Z7765,Z512⟩,⟨Z1456,(R (R Z5299 u48 48) u84 84),Z1456,Z1456⟩,⟨Z2341,(R Z6144 u104 104),Z2341,Z2341⟩,⟨(R u126 (R u118 Z3223 118) 126),(R Z6898 u70 70),(R u126 (R u118 Z3223 118) 126),(R u126 (R u118 Z3223 118) 126)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4564 u36 36) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5512,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2544 49),Z6496,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3420,(R Z7030 u70 70),Z3420,Z3420⟩⟩,⟨⟨(R Z1046 u17 17),(R (R Z4792 u86 86) u106 106),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1923,(R Z5762 u36 36),Z1923,Z1923⟩,⟨(R u118 (R Z2802 u86 86) 118),(R Z6643 u104 104),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩,⟨Z3661,Z7171,Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32086 ok32086)
