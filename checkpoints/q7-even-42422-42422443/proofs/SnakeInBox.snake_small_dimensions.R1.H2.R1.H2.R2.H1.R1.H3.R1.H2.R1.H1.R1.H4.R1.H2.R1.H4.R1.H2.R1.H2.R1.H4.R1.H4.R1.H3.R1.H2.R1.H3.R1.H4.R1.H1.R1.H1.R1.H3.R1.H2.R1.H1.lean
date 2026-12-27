import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s12952 : Store4 := (node (node (node (node (node (lf 155655) (lf 35737953558553) (lf 8658067569) (lf 860288695038050342)) (node (lf 1204243) (lf 1504262753983479822) (lf 3318163) (lf 828739304229896204)) (node (lf 103914386186389) (lf 1990887) (lf 100066027552796) (lf 103914386186389)) (node (lf 12282355879) (lf 2023543) (lf 105014500835336) (lf 12282355879))) (node (node (lf 11208417415) (lf 102816351084699) (lf 3219847) (lf 909832140437930040)) (node (lf 702645114753925252) (lf 958547) (lf 3285391) (lf 801722105317441556)) (node (lf 8117414157133615939724) (lf 7315742763) (lf 2064508) (lf 8117414157133615939724)) (node (lf 128654538793098) (lf 140754200477880) (lf 860280996711710732) (lf 128654538793098))) (node (node (lf 7453250302387237781643) (lf 138551150198940) (lf 3490079) (lf 14966227014)) (node (lf 12282159239) (lf 121510733439179) (lf 7084234350616960499728) (lf 828752499174735908)) (node (lf 1564823) (lf 139104396091621) (lf 102266258800686) (lf 1564823)) (node (lf 8781505959233624260750) (lf 14020102025499227553852) (lf 860285395295158292) (lf 8781505959233624260750))) (node (node (lf 13892722831) (lf 1468229558850871302) (lf 3277117) (lf 129757338304620)) (node (lf 10537361547) (lf 138553297944732) (lf 105563317338136) (lf 120958628036664)) (node (lf 10805813393) (lf 16175194349) (lf 131953878499386) (lf 10805813393)) (node (lf 1499191) (lf 14093889000144529899582) (lf 105013293514772) (lf 1499191)))) (node (node (node (lf 1204357) (lf 1405158271937331224) (lf 1056889) (lf 105014501376038)) (node (lf 12013707411) (lf 131405532717199) (lf 3473761) (lf 990895281510252556)) (node (lf 121508719730843) (lf 15839568036) (lf 1425454) (lf 121508719730843)) (node (lf 15503646887) (lf 16712130791) (lf 105015977410568) (lf 15503646887))) (node (node (lf 145137145552902) (lf 9224227824150619963546) (lf 3211529) (lf 1062954527768805432)) (node (lf 85772108734596) (lf 1540295949585891350) (lf 3506545) (lf 7748461254658811691028)) (node (lf 221199) (lf 16040960235) (lf 131953610063926) (lf 221199)) (node (lf 25841409253391) (lf 8255135803) (lf 945860934504169484) (lf 25841409253391))) (node (node (lf 86321394720907) (lf 516151) (lf 3260709) (lf 122610312167506)) (node (lf 1253401) (lf 138003407855819) (lf 100065222246416) (lf 945847188998209574)) (node (lf 1318945) (lf 138554573168868) (lf 7600878309163263246382) (lf 1318945)) (node (lf 1581201) (lf 139105067049149) (lf 1004406080929234964) (lf 1581201))) (node (node (lf 13892706439) (lf 7181295691) (lf 3547567) (lf 120958627545096)) (node (lf 14698111123) (lf 1827023) (lf 100065759117336) (lf 1062970470955843644)) (node (lf 12953329809) (lf 1974509) (lf 131954281152576) (lf 12953329809)) (node (lf 93696104730989123407757334) (lf 2105567) (lf 860285396368900132) (lf 93696104730989123407757334)))) (node (node (node (lf 80273610948740) (lf 16711622839) (lf 17249050873) (lf 105014769811498)) (node (lf 12013756563) (lf 16107815056) (lf 3162467) (lf 945832895347048460)) (node (lf 121506840682637) (lf 7047274535) (lf 1490998) (lf 121506840682637)) (node (lf 1515685) (lf 16577781943) (lf 12818645000) (lf 1515685))) (node (node (lf 10403029131) (lf 68723839311931) (lf 3244301) (lf 105015977771068)) (node (lf 3691175955) (lf 135804116164759) (lf 3187075) (lf 8707709960891962720276)) (node (lf 1319055) (lf 16040943819) (lf 113262583201856) (lf 1319055)) (node (lf 91277957943849737030778894) (lf 16980598971) (lf 1062954524816015372) (lf 91277957943849737030778894))) (node (node (lf 79174300680324) (lf 1564855) (lf 3162411) (lf 14765514856)) (node (lf 12416393367) (lf 9224371956933029675210) (lf 100065222246416) (lf 120958627659832)) (node (lf 270365) (lf 7449731119) (lf 102266795671606) (lf 270365)) (node (lf 1378164161762451474) (lf 139104127525053) (lf 1004413777510744084) (lf 1378164161762451474))) (node (node (lf 1224996691971784716) (lf 128656686538890) (lf 3359055) (lf 7748299120674179547148)) (node (lf 8043618171440365453450) (lf 23623368736) (lf 131951596797976) (lf 120960372867154)) (node (lf 2392101) (lf 16577880275) (lf 138552290541646) (lf 2392101)) (node (lf 135801968418983) (lf 2056415) (lf 120959098191908) (lf 135801968418983)))) (node (node (node (lf 90169886736517) (lf 1116998273120780440) (lf 17249018049) (lf 122610311905330)) (node (lf 1946361877) (lf 119861130453138) (lf 3211625) (lf 738671710534139924)) (node (lf 121508719730837) (lf 197920146923622) (lf 1753174) (lf 121508719730837)) (node (lf 1342130966160039946) (lf 70926621122665) (lf 860268902083624972) (lf 1342130966160039946))) (node (node (lf 13624270987) (lf 139100906021021) (lf 3424537) (lf 122609640030278)) (node (lf 12282175639) (lf 2039961) (lf 3359103) (lf 1062970468271489044)) (node (lf 1269903) (lf 1941613) (lf 136352327729216) (lf 1269903)) (node (lf 11745419407) (lf 16846119099) (lf 1004392886789505044) (lf 11745419407))) (node (node (lf 3154255887) (lf 11806492703664705568800) (lf 3162419) (lf 129755190755432)) (node (lf 828750302635278484) (lf 9224371956382669815962) (lf 85772107743256) (lf 990907379091128376)) (node (lf 4362346513) (lf 16040714415) (lf 131953610063926) (lf 4362346513)) (node (lf 102266796662930) (lf 9445872513899808129212) (lf 122610311659540) (lf 102266796662930))) (node (node (lf 10805715085) (lf 7315480589) (lf 3408215) (lf 6936804511016068513804)) (node (lf 10478020867438799962124) (lf 1892581) (lf 105563585773596) (lf 10478020867438799962124)) (node (lf 1368103) (lf 16309182643) (lf 122604941836296) (lf 1368103)) (node (lf 9076653869361651925142) (lf 2023615) (lf 105014367256612) (lf 9076653869361651925142))))) (node (node (node (node (lf 141838208024582) (lf 66524816023607) (lf 1056893) (lf 860290894061338662)) (node (lf 3422773267) (lf 16040714443) (lf 3375457) (lf 8707691942095406694412)) (node (lf 121506572230805) (lf 1990891) (lf 105563585773596) (lf 121506572230805)) (node (lf 11745419399) (lf 8121147447) (lf 105014769303560) (lf 11745419399))) (node (node (lf 91269532598407) (lf 7010609527555859234970) (lf 3482023) (lf 1004418177973239864)) (node (lf 85772108734610) (lf 679957) (lf 3375473) (lf 6936804515414115024916)) (node (lf 8117414155484147122316) (lf 7449960491) (lf 102266795671606) (lf 8117414155484147122316)) (node (lf 128655344099466) (lf 2056315) (lf 860285394758287372) (lf 128655344099466))) (node (node (lf 1155085) (lf 138551351550108) (lf 3178789) (lf 1004418179181199434)) (node (lf 14429642887) (lf 138003542139091) (lf 85771570872336) (lf 990907377748951076)) (node (lf 1826967) (lf 1135039063399416036) (lf 105564793733166) (lf 1826967)) (node (lf 1581231) (lf 14020102025498824900668) (lf 1004400583371014164) (lf 1581231))) (node (node (lf 11745222795) (lf 1468229559387742214) (lf 3350935) (lf 828743699054886920)) (node (lf 12550643867) (lf 16913244316) (lf 113259898847256) (lf 1062950674377801784)) (node (lf 12953329821) (lf 1974511) (lf 138550948364346) (lf 12953329821)) (node (lf 31339772796967) (lf 2105595) (lf 122605479559188) (lf 31339772796967)))) (node (node (node (lf 1138823) (lf 12953526455) (lf 1056881) (lf 1062954526560845862)) (node (lf 14161191059) (lf 1071978770998050958) (lf 3490145) (lf 8707709956493916209164)) (node (lf 88521223348365) (lf 1892455) (lf 100067235512366) (lf 88521223348365)) (node (lf 1035927981531652230) (lf 16712130775) (lf 122609103093768) (lf 1035927981531652230))) (node (node (lf 145137145610249) (lf 9224227823600260169882) (lf 3227913) (lf 105015709433912)) (node (lf 1677910035) (lf 16577650899) (lf 3539313) (lf 990893083023835156)) (node (lf 10551816850932691550222) (lf 16846266603) (lf 113262180548666) (lf 10551816850932691550222)) (node (lf 61026049810471) (lf 16980599027) (lf 1004418175020449804) (lf 61026049810471))) (node (node (lf 86321394720901) (lf 516143) (lf 3309861) (lf 122609640210514)) (node (lf 31337759285257) (lf 120410684874907) (lf 105562780467216) (lf 945853786067976242)) (node (lf 2214830105) (lf 1957999) (lf 7600896323561772761134) (lf 2214830105)) (node (lf 1974465) (lf 141304224653533) (lf 105013293137940) (lf 1974465))) (node (node (lf 13892968591) (lf 7181393995) (lf 3162439) (lf 101162854842376)) (node (lf 12550627467) (lf 2883712) (lf 105563317338136) (lf 1062952873937961020)) (node (lf 864779649611399312) (lf 2105585) (lf 136352327729216) (lf 864779649611399312)) (node (lf 101717107957911) (lf 2105535) (lf 860288694903832612) (lf 101717107957911)))) (node (node (node (lf 10000375941) (lf 12953526425) (lf 17249050865) (lf 1062954526829281322)) (node (lf 14161240211) (lf 1728595) (lf 3195235) (lf 1062970467734618124)) (node (lf 121508719763613) (lf 16040911015) (lf 1523770) (lf 121508719763613)) (node (lf 12349391012) (lf 16577650871) (lf 129755190755336) (lf 12349391012))) (node (node (lf 11476770955) (lf 68723839311901) (lf 3293453) (lf 1062954528037240892)) (node (lf 5838921751) (lf 1108007568553951382) (lf 3219847) (lf 990907376675209236)) (node (lf 1564833) (lf 16846250187) (lf 117660629778496) (lf 1564833)) (node (lf 11745452199) (lf 16846315739) (lf 105012756643852) (lf 11745452199))) (node (node (lf 85771571798154) (lf 1564847) (lf 3359023) (lf 129757339156588)) (node (lf 10805780629) (lf 8191345281055680184474) (lf 102264245534736) (lf 101162854957112)) (node (lf 2214797329) (lf 16175194287) (lf 105565330604086) (lf 2214797329)) (node (lf 1378164162030886930) (lf 1153060609606910172) (lf 945860935041040404) (lf 1378164162030886930))) (node (node (lf 1224996691971768328) (lf 128657491845258) (lf 3408207) (lf 666609718449569804)) (node (lf 1286173) (lf 23623368736) (lf 136349643374616) (lf 115456506396754)) (node (lf 2392101) (lf 16577880243) (lf 9298276005921082507318) (lf 2392101)) (node (lf 135801968320663) (lf 2056383) (lf 105014367158308) (lf 135801968320663)))) (node (node (node (lf 2617319431) (lf 33539064487979) (lf 1157563659344281792) (lf 1062954527366152242)) (node (lf 86321931657363) (lf 133055269986450) (lf 3309929) (lf 7748380189865518874644)) (node (lf 121508719730829) (lf 197920146980969) (lf 1785946) (lf 121508719730829)) (node (lf 1342130966965346314) (lf 66528306077753) (lf 1004384090159480844) (lf 1342130966965346314))) (node (node (lf 11476885643) (lf 139101174472861) (lf 3391773) (lf 12818645062)) (node (lf 14429659287) (lf 16644751512) (lf 3383707) (lf 120956212117524)) (node (lf 1564827) (lf 8389533805) (lf 138551351017536) (lf 1564827)) (node (lf 16040452263) (lf 68727329366077) (lf 860278798225293332) (lf 16040452263))) (node (node (lf 5301739535) (lf 12953559225) (lf 3326259) (lf 12818743400)) (node (lf 1269787) (lf 139103053766813) (lf 7084252369413516525592) (lf 945857084602859576)) (node (lf 270353) (lf 8855513644349823500462) (lf 136351656640566) (lf 270353)) (node (lf 133053122240658) (lf 1139548160517701820) (lf 105013293416468) (lf 133053122240658))) (node (node (lf 10805715085) (lf 892941) (lf 3424599) (lf 7453313345080875483148)) (node (lf 10478020865789331144716) (lf 1925349) (lf 113260167282716) (lf 10478020865789331144716)) (node (lf 56628540203047) (lf 1126035163082014898) (lf 105013292728328) (lf 56628540203047)) (node (lf 9076653869361651826838) (lf 1958111) (lf 122606553301028) (lf 9076653869361651826838))))) (node (node (node (node (lf 1106053) (lf 66524279136281) (lf 8658067521) (lf 105014501097510)) (node (lf 10134659219) (lf 13893197967) (lf 3408225) (lf 828739305035202572)) (node (lf 103914386186381) (lf 133056612319460) (lf 131951865233436) (lf 103914386186381)) (node (lf 15503581351) (lf 7986667575) (lf 105015306240008) (lf 15503581351))) (node (node (lf 1188963496839159814) (lf 9224227824150620029098) (lf 3383707) (lf 122610311954488)) (node (lf 83572884127876) (lf 958485) (lf 3457393) (lf 828743699994705940)) (node (lf 8117414157133615890572) (lf 8255266859) (lf 113261912113206) (lf 8117414157133615890572)) (node (lf 1053944579064422538) (lf 8389615707) (lf 860288693293219852) (lf 1053944579064422538))) (node (node (lf 1946296333) (lf 1564735) (lf 3195173) (lf 111063493050442)) (node (lf 14429905047) (lf 121510733439131) (lf 95667175669776) (lf 945846089486581796)) (node (lf 1564815) (lf 131957302051044) (lf 113261375242286) (lf 1564815)) (node (lf 1433745) (lf 139105067180253) (lf 1004403881905946644) (lf 1433745))) (node (node (lf 13892706443) (lf 1663051) (lf 3506497) (lf 945837291111350280)) (node (lf 14698127515) (lf 1827035) (lf 131951596797976) (lf 1062950674914705464)) (node (lf 10805780625) (lf 17248952557) (lf 117660629778496) (lf 10805780625)) (node (lf 30239992635415) (lf 2105591) (lf 860278799299035172) (lf 30239992635415)))) (node (node (node (lf 1204359) (lf 106115288719513) (lf 8657969217) (lf 105014501474342)) (node (lf 12013723795) (lf 1974479) (lf 3514795) (lf 990902978091761676)) (node (lf 121506840682645) (lf 7449944167) (lf 105564793733166) (lf 121506840682645)) (node (lf 1368229) (lf 16712130743) (lf 122609640030216) (lf 1368229))) (node (node (lf 2885787659) (lf 1548349) (lf 3293449) (lf 122607895478328)) (node (lf 3691192343) (lf 14430134423) (lf 3252619) (lf 8707691946493453205524)) (node (lf 1319067) (lf 15906726091) (lf 131953878499386) (lf 1319067)) (node (lf 11142328850567594852366) (lf 16980599019) (lf 122610311593996) (lf 11142328850567594852366))) (node (node (lf 702640716170477700) (lf 1581247) (lf 3326245) (lf 1062972121699680338)) (node (lf 10330428900450345598996) (lf 138003407855771) (lf 113259361976336) (lf 7453331383668640809016)) (node (lf 2214830097) (lf 7584211023) (lf 7896134300734210031662) (lf 2214830097)) (node (lf 1974417) (lf 141304224653501) (lf 122605479182356) (lf 1974417))) (node (node (lf 7600842263877932630150) (lf 128657491869899) (lf 3342663) (lf 115456506216456)) (node (lf 14698111115) (lf 2883616) (lf 117657945423896) (lf 1062970471895367754)) (node (lf 1351717) (lf 7852679251) (lf 138551351017536) (lf 1351717)) (node (lf 135802102669491) (lf 2056439) (lf 860290893927120932) (lf 135802102669491)))) (node (node (node (lf 11074117765) (lf 16711688377) (lf 17249050817) (lf 105014769909802)) (node (lf 14161436819) (lf 6107619411) (lf 3342691) (lf 120955675246604)) (node (lf 103914386137229) (lf 16577781927) (lf 1572928) (lf 103914386137229)) (node (lf 1400875) (lf 9150697582724241866934) (lf 12818743304) (lf 1400875))) (node (node (lf 13624254603) (lf 1423205656265465914) (lf 3457297) (lf 105015977869372)) (node (lf 10268893331) (lf 2040023) (lf 3391869) (lf 945837292588253204)) (node (lf 1826977) (lf 16846250155) (lf 119859653066816) (lf 1826977)) (node (lf 11745452175) (lf 16846250203) (lf 122604942688268) (lf 11745452175))) (node (node (lf 85771370446980) (lf 1581121) (lf 3457327) (lf 14765514868)) (node (lf 12416393365) (lf 9224371956933029675162) (lf 105562780467216) (lf 990902981044551736)) (node (lf 4362346521) (lf 16040943791) (lf 117659958689846) (lf 4362346521)) (node (lf 102816619585683) (lf 1153060609606910140) (lf 1004418175557320724) (lf 102816619585683))) (node (node (lf 9731956877) (lf 893003) (lf 3457359) (lf 738667311682322444)) (node (lf 33537051025421) (lf 876647) (lf 95667980976156) (lf 14764900456)) (node (lf 2392101) (lf 16846315731) (lf 9298276011418640646208) (lf 2392101)) (node (lf 7010591510958326464662) (lf 2023663) (lf 1062954526426628132) (lf 7010591510958326464662)))) (node (node (node (lf 4764803079) (lf 103916399648939) (lf 3162371) (lf 105015306780722)) (node (lf 86321931657349) (lf 133055538421906) (lf 3342697) (lf 747678909788897300)) (node (lf 6936696433977169445004) (lf 1925227) (lf 1966192) (lf 6936696433977169445004)) (node (lf 102266259726474) (lf 16712130745) (lf 860277698176778252) (lf 102266259726474))) (node (node (lf 13624369291) (lf 105565801365660) (lf 3440927) (lf 129757338239046)) (node (lf 12282159251) (lf 1558312547387064346) (lf 5756068777307456864272) (lf 81371645935636)) (node (lf 1826971) (lf 1639378441600868458) (lf 136353267253326) (lf 1826971)) (node (lf 96218744414351) (lf 14020102025499227619436) (lf 860280997248581652) (lf 96218744414351))) (node (node (lf 5301985295) (lf 12953559201) (lf 3506487) (lf 14966227048)) (node (lf 6107389979) (lf 16913244378) (lf 95667712540696) (lf 120958627938360)) (node (lf 532513) (lf 1974385) (lf 138550679928886) (lf 532513)) (node (lf 133053390676114) (lf 1153060608667254972) (lf 122605479460884) (lf 133053390676114))) (node (node (lf 1187981) (lf 182526178574348) (lf 3359067) (lf 7748461250260765179916)) (node (lf 10478020867438799912972) (lf 1990885) (lf 136349911810076) (lf 10478020867438799912972)) (node (lf 1324114368627269638) (lf 8121131123) (lf 122605478772744) (lf 1324114368627269638)) (node (lf 9076653868811560468630) (lf 1958079) (lf 860280998456541222) (lf 9076653868811560468630))))) (node (node (node (node (lf 1138821) (lf 66524816023577) (lf 8658034801) (lf 122610311807014)) (node (lf 10403094675) (lf 16040714383) (lf 3440993) (lf 7453331359479384997900)) (node (lf 121506572230797) (lf 15906676901) (lf 138548935098396) (lf 121506572230797)) (node (lf 12282290311) (lf 16712130803) (lf 105015708942344) (lf 12282290311))) (node (node (lf 145136608681990) (lf 9224227824150620029082) (lf 3178761) (lf 105015709335608)) (node (lf 85771907383428) (lf 1761367) (lf 3482023) (lf 7453313349478921994260)) (node (lf 270363) (lf 7181262891) (lf 117659958689846) (lf 270363)) (node (lf 1433647) (lf 8389615675) (lf 909832137485139980) (lf 1433647))) (node (node (lf 1206980094371930122) (lf 532543) (lf 3227941) (lf 122609103437898)) (node (lf 7896026202252887867526) (lf 121510733373595) (lf 1179664) (lf 120957285859364)) (node (lf 8191210140627507527822) (lf 138554573168874) (lf 138550143057966) (lf 8191210140627507527822)) (node (lf 1974447) (lf 139105067180221) (lf 860290892853379092) (lf 1974447))) (node (node (lf 11745222791) (lf 6107553867) (lf 3522881) (lf 81371645247496)) (node (lf 12550627475) (lf 1827031) (lf 95667712540696) (lf 8707773033276978577468)) (node (lf 12953329817) (lf 17248952557) (lf 119859653066816) (lf 12953329817)) (node (lf 65424633258023) (lf 2105583) (lf 860280998322323492) (lf 65424633258023)))) (node (node (node (lf 1204363) (lf 12416639129) (lf 1056833) (lf 860290894329774122)) (node (lf 14161207443) (lf 1695889) (lf 3539297) (lf 909804098328018956)) (node (lf 103914654638221) (lf 7047274567) (lf 113261375242286) (lf 103914654638221)) (node (lf 1515687) (lf 16577880247) (lf 14765514760) (lf 1515687))) (node (node (lf 9597722763) (lf 35738222026781) (lf 3326217) (lf 122610311987260)) (node (lf 5838675991) (lf 16577650839) (lf 3449251) (lf 828743703081713684)) (node (lf 1319063) (lf 15906726059) (lf 136351925076026) (lf 1319063)) (node (lf 11142328850567594819598) (lf 16980599003) (lf 105012756545548) (lf 11142328850567594819598))) (node (node (lf 702640716170477700) (lf 1564859) (lf 3162407) (lf 115461539659858)) (node (lf 10268893333) (lf 138003407790235) (lf 138548129792016) (lf 8707709980683172020280)) (node (lf 4362346525) (lf 7584210991) (lf 8043708253324154880046) (lf 4362346525)) (node (lf 131954281660560) (lf 141304224522429) (lf 909832138022010900) (lf 131954281660560))) (node (node (lf 1187857) (lf 119860593516682) (lf 3391821) (lf 6789068428839538032652)) (node (lf 14698373275) (lf 23623368736) (lf 119856968712216) (lf 120960372768850)) (node (lf 2392101) (lf 7852679219) (lf 119860592590926) (lf 2392101)) (node (lf 100617327796375) (lf 2056431) (lf 1004418176631062564) (lf 100617327796375)))) (node (node (node (lf 11074183301) (lf 136902151184537) (lf 17249018097) (lf 860290894866645042)) (node (lf 1220629) (lf 133055538446547) (lf 3178857) (lf 7748371182666264117268)) (node (lf 121506572181645) (lf 197919610052710) (lf 1687630) (lf 121506572181645)) (node (lf 1342104577880973322) (lf 2039929) (lf 14966226952) (lf 1342104577880973322))) (node (node (lf 11476787339) (lf 139101174472891) (lf 3522833) (lf 115461539381318)) (node (lf 10268893319) (lf 1761433) (lf 3416479) (lf 8707809040083765051412)) (node (lf 1269911) (lf 15772246187) (lf 131954281152576) (lf 1269911)) (node (lf 16040452267) (lf 16846250171) (lf 860277698713649172) (lf 16040452267))) (node (node (lf 85771571798148) (lf 11806492703664705601568) (lf 3506479) (lf 14967079028)) (node (lf 12416458905) (lf 9224371956933029609626) (lf 138548129792016) (lf 8707773031077955321912)) (node (lf 270361) (lf 16040911023) (lf 119858981978166) (lf 270361)) (node (lf 133603213631667) (lf 1153060609606779068) (lf 120959098060820) (lf 133603213631667))) (node (node (lf 1187983) (lf 614413) (lf 3490127) (lf 738667312487628812)) (node (lf 33537050976269) (lf 194621209395302) (lf 1277980) (lf 33537050976269)) (node (lf 15302172804) (lf 16846315699) (lf 105012755791880) (lf 15302172804)) (node (lf 9076653869361651925158) (lf 2023647) (lf 1062972118612672548) (lf 9076653869361651925158)))) (node (node (node (lf 11208351879) (lf 103916399583387) (lf 3187075) (lf 105015709057080)) (node (lf 702645114753925252) (lf 1089990970954113170) (lf 3244397) (lf 7748434233061047418900)) (node (lf 8117288054694580748428) (lf 7315742795) (lf 2031736) (lf 8117288054694580748428)) (node (lf 128655344124075) (lf 17249018041) (lf 1004392886252634124) (lf 128655344124075))) (node (node (lf 13624500363) (lf 138551351550138) (lf 3473695) (lf 12818743366)) (node (lf 14429642899) (lf 1558312547386998810) (lf 83572547584016) (lf 990893084097576996)) (node (lf 1237135) (lf 139104396091627) (lf 100067235512366) (lf 1237135)) (node (lf 131403384971407) (lf 14020102025499227619388) (lf 1004396185324437524) (lf 131403384971407))) (node (node (lf 9731956871) (lf 9445602264933595545760) (lf 3277113) (lf 129755190820972)) (node (lf 10537361555) (lf 14832844956) (lf 1245208) (lf 1062970470687408184)) (node (lf 10805813401) (lf 1657395039200723052) (lf 105565599039546) (lf 10805813401)) (node (lf 1089973376620322962) (lf 1007727) (lf 1062972117538930708) (lf 1089973376620322962))) (node (node (lf 1319057) (lf 1695823) (lf 3391835) (lf 990893082486964236)) (node (lf 86322065875085) (lf 1925351) (lf 95667980976156) (lf 86322065875085)) (node (lf 1324114369164140550) (lf 8389599349) (lf 105014366601224) (lf 1324114369164140550)) (node (lf 1515577) (lf 9445859000902036996286) (lf 860285396503117862) (lf 1515577))))))
set_option maxRecDepth 524288 in
private def p12952 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb0438741df849e094404a837903bd0d0e1968342867b127c19e45e5849e094c3be45bb849e094c25d416d82da16ea2b1c3070e29141e117851282db05b42f280170a0e1d7430545078bfa183412783f307d6093419c86050c060f541dd856d0a0e08bc2b146058bfa17fe127824d047917f6128824f087217fc0b685e5002e0fcc1f58253049a05dc17d8307033e182c2fe860502320f4c11f4605867218341f9824f07d6180c1ea83bb0436158a2c0c431088d05b60b6817308961114216842104a20934304821901921604014801d0c09182630483970ef218123bec03303391dee1cb821882db05b42ddc5bb054a18323bcc30f06311806129824d039d05b60b6873f0c021dde128824d0eeb13cc3a8c3eb07f20e821bbc34f06bd0dce1bb837287830e9c1e042f380ba1d42140c15b00b60a041794773805210a621481748ee303bc1dc82d4877f100c1df4757881e11c43ab475982b61d62376c44d087d07a610280ad070607a2159c0c50565149e05680af0a4d156e2ad827704f61bb2047c093011e051a3b7c24f01c6051a3aac0e30451075e0eb87548edb06040e0476b865e06823a9c2390ea5095e0ae82568ed3038c38c473f81aa064a251c1390e7e08a21f0c3e109450d1e1a38070887b10f40384767803605fa3b2c15108d112661f6849903f10a06140847588ea122221cc08903b10efe1778477077d107621c841c8ec711dc1774761874608a23afc1cd01811d7618381768eb70654114475980b601c23abc48305e5037e06f80e100211d560f781da887b030c21e447388fe11ca251c4a306bd1d4e071868c8753056c179427981ba0ea413c426784ce1d461a8828086e70dcc1ff474f802e05da3a6c3190e971084222443780b20d3c21b469380b201c225ac233096912ee197819e81770b9c05d44b9813a026c0084495892a0d7a25bc13f01b10afe1d48267057d12d60a7872a89630ee416c44af85fa076a256c013009d12ae05c81fa894f039416b44a581de0ee416b448b89160bca12bc40f04ad0eb6245845681f303e41d682ee8943119c255449585de123624584a889030d440d7447789221212039c0730e8d10de038835f086e12aa234c40305dd096604a837903b9092e20482ee8493092c3494247848e09620f4c24903d106be12581ae8363092c0d8446788d2119a21bc469086d04ae246812a88c7123423b444d88c61132217c463085d116e231845a886712042194493894e129223ac4a708e91156253845488f712bc23d4491896e12d223fc4b708fd11be25b846e87c312ec1f04471897611c2230c4a108c1117e250845e886312b4218444189621102001c4b100050f8625c83e085ef124c17b444189220bda21fc49505ed04ae220812a887b10fc095441d887a04aa001c41d000502a617280a88e93057439e4733849e1cca38bc24d0e2d1c6612787188e8f056c178471386f21c4a211c2db0845070612981c085170ba414542d185ca0b420fbc25103ed07ee12881fa83fb09440fe422b849e08aa112c24f0449088e127822285670b9c15941f584a207d20fcc25103f1097e126825e85b30b9416c42d585ca0b52169c2e505a50b5e17282d68e07094438147458232028a3a1c0cd090e10e625784388e8304040a3469d803e051a34dc69b0d391cfe0da80ed806e0682054c0ed0151018e033806300211cbe1d6872e8e7b103c177473b845e1cda39cc3af05b60f5a34dc2a1054a1a6a39bc15d0e550af606e83a9052a0af239ac16501b11cce1d882248e63094405c81f48e5f0544177472d8366067a378c6bb05461bc2364c3e507da0f4a297c3790e5913f629784fc8d3b1a7415186c88e5b025414d472b881e0bbc23282568a5f14e4117852e844f093c1134729825a04dc06c4727826a050c06c472581160a72391c2e705751c8617282e7052d1c7e18a831307fd1c760af80d88e37022c14d47198762089a38bc41504bd126e24d842d890210b2349c059035d08a612782288d1b093c1d882288ad70cdc01f81a286ab0d5c1aa83048ab71a3413a869289e713cc2b58553040e156a2b5c201040a15aa279c4f309d2080c2754715802a05da0d6c34f049601640d642f188160bc222cc4b108b11c4e04a829e88a700d4137443b8976114a1d6c485075712dc21d4057875a0eac182405380a6001c02b4711806a09c21ecc3af05b60f62387c03504e51196232848b891a122a386c2e5049e0ee41ff412586f202540ed4123824604b409244b382e2009c214c445096610a2385c07d00a11c2620983d28e0f0da4382c3d10181127e256849e8e070e4c06281f88e03110c0b8449986ee0ee40ee40a9875e0b52051c0a90012028a23ec033009911ae19b803f04e102160438085028d0f76174835905150f6e1ed83e307b9107e20f846a88a312c422840bb8176051a210c4210931113e04480a6886b12c422743498116029a039c073068f1224061c4a7086902fe05f80c3002103061a482fb068d02f606080bd0021109605b80b50021108e1d780e505a9095e123825684f30d3c205805902b60bc42418489084a108c23e8435094a0afc038827906bd1bfe04481da8dfb04bc09b81208df709dc36a46d784ee09ec36b46f987d60fa4081810d028d1ba6098813902411a26374827b0d11075e18081d703151bde00f8021028d) (ReplayFast.packedGroup 6 0x174c16f464d80b2143a323c30106060d6a283c50709ed191607581a08c7b0ca41a245bf8b7e1b9a31dc1830045028600980a080ab041c02a45df8bbe137a31bc0e505390bae20182ea8c5f039408f461984720f52239c29b05b1037606e847304cd026604c84fe815b055c05686188c4b145410384de8c3b026407d44a785b6129a30cc74305d9181e06281fc87871d8c1e140b381660aa22f1c0990a09177e04c84f688530a54154406182c20182168c00f01c210a2074c2d705a203a414d41e98812055c0f4445d88160baa0f4c45d03d110761fe83fb07ea07f4110c221028d033620e80cc8baf080428845d58dae1a0c13a867a888f03bc073829c867b03140fd41278c76110a07ec33d088d03ee07d812701f9081628f8559040a13c22e8c0ef0455027e009809e8b9f0cec29045c98236014a24dc49b004d027e08a8637013d108e0c084228b8709d434345bf84ee1a2a019c03300a109a600d817d04d2009a2dac161023916b6141871088a705543ab41d78042075a15fc15b08a5099e02e826681bb037415f45ab82b61caa211c0b90b9d022604b808885cb0b94211459b847e090c071822a8b2b0b041394573802e0464053407b810a029a027c00f001201ec088804e8853029408f402588520092030c2e900c2051a2b7c503095f0264275447d866e00fc16d827288a701641a3874687e3058c12f426b87d20b9c1fb872704d50bde1f882f686db1d2c0ba430f861e0db41f8c2a50c810db618782f78102022c31c82a10c8109ae1d082ba84d310d42134241802602920e9c033034104d600d87728103178c2f0859b0482177c2ee808105fa0a8439085d48103178c09a82e50c06174432282e7054217642ea85d70e260a642e485c3010209a417b81d30842086c1b6426985ca0ba413582690add0db62df86450b2909062f0859b04ea114c2e8413585ce0b941b6836f0baa1c4c2e14089811204d40a1c1170c3904d62f0859b0b6a022c15085aa80e7056c039408987e20fa431e83d30bb218f42f08089032216b40a183f7031a07ec1f481350e9e0bf423e8017048111f612f86570b5a194c1dd862f022a090a044c5d90bba0fa41fb81910742195c312839b031a18940a183f703f6181c2b981e30c320224257874e84830fc409e8115048609040e484ad08fa003c321c1db045518f62f085e90ac6166a2fbc3690181178632185e104f6190c2ef863d0bee0b94174826d05f61d3a31ec6430bba191c13d85df0c7a1954045864c8c7b0c3c31e465585ca0ba43808655063a09b232ac44106da1982327c01b0965192e0e7818f0381191e2f086438c86192a2f7c08b0bdd068e19781a28c87022c13b86430542191a2f7c5fb054217ba232c15d081e091c23287488c9709dc2e84645861e173224ac40b09291236246835e8c0b02240ee445385ca0ba422945dd8cba0a9415086050bb918fe17382e505d209bc136800f06060a7a30ec2e505bd1816045864a8bff087411e45f9811202922f8c11700a5022e17382e501160a622f4c3070e9d178617282e90bb70cb413645d785ca0f4416e43c388060f0a2e9c3b901de08a22e7c20f03f5165619785948b8f0ebc16845c1865e0d122dec1b30ed516562ca83168b3b0da41a2445b865a09c221fc0d701a2051a193c0e505b105f6188801b02f90986187801d04c10ace188876683cb0e4c159417b82f6020c0ef845b087e0794193859d0bb50c9e0b683110b3a175c2f0836f054205d42e9844308820c74193849f0b9d167615285ff023619522ccc07d00a505ee0bd85c7054a18d20bdc17b08b7166415285b282f7077c0bd843f8b820a9430e417b82f607960f282a50c0910f6118851483cb17942de417b849e086c289408383be17a4041836f0bf1020e2f885ed03be17a42ce85e50bce086c0b68253049e1504128855103ca05ec0d4824d0abe167412285fd00fa17d4269832102b210f404181d383a6116c21f45f18b3a093c12685f1023608f231dc43502f918de007804e8c3f003c00480508bd7093c128843883bf093c128843903bd054e0a98407086d077e0ef85eb0ba60a842f0461582f2064a2f5c2a50bd518162f286148bd7077c151864e8b970024007807d009d169e03e86008b4301bc300431f804e126c18b41a586420c7c30881a50c8913262d081a50b4d098e10084c882db05b40c682628b6f093c1288253033e18140ce426384c605b22cac35d0689164617c82ff0689107e1ae831686170cb4388426384c60c2a1fcc36905210c2e2f98251049a17e420f851f073617ac10c80d5054a16da131c3eb04a20fe412982630c7618fc2c88397074205d4222842106320a84152830b0c6e172c0c5808b01aa0014052459184a2093428f839b0c3e086406a82a50b95098e131841f0b2a05d4225842d01920a9c2c8459584a2093427982190c4d107e1f583f9031e0e82131c263083e0e5c3a68174883f09441268219019205d4225842d054e165415280d50af50a9e00e802884c70c3c1f583f90742147c3bd801d02ea110c225841f085a098c01482a70efb032415d477b8b2a0e6c2c3477981921dea3a6c44508421de2306c27b0b5d182e2268170834b093c1298337007e0692245c32108811176245845c8c131d340b9460585fe002c0c54603865a1c3a2fec253049a0da403e81ce893f)) (q (ReplayFast.packedGroup 6 0x18b6047829a8c4719cc15086708c1b0f3c0a14391822605aa1c7c2a50dc10c161c8838f06090cce1998142873b0ec41ce45fb801e031a10fc21f0076068a1cfc3c7079a050a1cec39d073e050a01bc03700d917be0af811c8bc31b8c1d0439b819e034c07b4001873600022eec68d03ba07d202ac03100a9173620883d487c70fb41f183a08b8b044408380f683e70abc18a81f3018e16e615c8394863f006c188831e8b3f0c3c02845978cea0e6c33b407981be03da03ac07900ea03da2aac05707a50d4628885150406147a140c351050113b62b284ed04021552153c2a703b50b36166813c8b1b0ed416b458b81d600422c0c03d04e511d623a8764896f04c425b457d84a202e407b457982c209aa272c021003e03da22cc6b1054a1baa21fc00f014910b607f80f685ab1acc35d4237876208dc1eb422184e209bc19982d48103020411042c981020b2220fc0810cd90ffe040862e87ef020430641ef810207ba1f4c0810b010f0e040843e86e70204272429981020a621b8c0810d890c3e040866085ef02041b842e981021bca173c0810e0101ee040807a854f02041b9426b81021dba047c081011d051e040871e810b0204042414381020ffa07bc081028d022e10986a0811303dc22c40818102022404082770b1a18fc2c54089828615e2040c081011207fc0b7844b085a022c13580c9054e1902135c3e907ee09aa045c081011207fc1f483f705420a9404580c904d70e84391408b82de112c21682a70c72022c2e640898112107c04485b9011217ba040c081011209ac2cf841f0bc109ae13582e90bb909ae13580810bc215e2040c0810287050c2be826b854a165a040c0890bba0c3c173826b0286020420f82bb072e18220a1c143078509ae17b826b0112032406a80810ee6107e15285fa85d30bdc259806f05d20c3c0b984450842107c148426b84d60a94316426b8b8a18b404582a10c450226044819104d516362cb82a10b190e1618182fd06890bde00e82f681670e14059412581de0ee42e98227007e0494258402982e2110c2258445086a10b421082b303c200a21dbc3b7043100a618c8779005118ee0af8729023901a60348010880b0ebc1ea43fb87ea0f9c1d042bd857a0a5209ec13b02790cae202832a866f158c324406780ce18ea106c20d066d0c4e18983fa8dcf01a40114479840e11920b3c1670e2d0cd6373823c848f057424a415982b2091a15ec4790579074e1138223066a074a169c2d905a60ebc1714295870a0a52399c417074106be1a781ae8e570fbc1eb41fb845a095a0d7c179035d078e1c681fa8333078c0cc46fb8df619fa23bc3ed07ad0cae19584770e9108c61d3815d04610a5614a80b284ff09fc14843bd877a121209ec13d07fd07de1c681f68e4f0e84385c3ed07a901c60ad8070868f056c1a382ee8db70d3c24646cb869e1252350c16304761c5a34fc34d09290f7603583dc8d070cec24a462f82be1dba1dfc15f0c5d08c611883be85930ffc164866c8c1b0f2c1e283fe85c30b842ad43c18c1a1962195c23107810886194832b07fd07be0f782208bc7178c27846078ab213c410085688497056c125400186de00021dbc3930c0d0cde0b386a884570edc115403f807e0cdc0d0466d86e20a7221bc039050a09ba163c2c702060b7a0a6c14d008a10da333c2010941085e20c82168cbb1a0c3814657806a1c2a22bc32d08ae0d12324c24f026604ec126823d0db608fa2ecc0c5072606040fe4581810a029405380cf0e8113960ce80370cb9125e333866c83cb02540f2447f865a09ca22cc1750b02011a0e8c0df023905fe10084e480030c440f18319092e10d422c817f00020742001c02d00050f0e32b82a505421764045864885eb100c1e1419983321a84150869e83330a9415186ca824f05c4093844305ea11440cc4127824e05c223cc47f08f103e60a880f8842f085c0b3825e896303bc25843b587660ed41824721839a014a389c0150099115e01a84568e2300d40284457839a014202ec05d08ad1c06128838d07fd1bde1c583a08de71bdc0c5437f86fe147a1b8c37506e20ffa361c2a10d851b9e1d8822a8903017424046e387120e1c18246db87a2047a36bc3af07a51b1604e809b04a6018c0a380e109711af62b581c08d5f063c06c445786a20bcc22b81ae8d5302e406c443d8a2610f42904463866609b222bc46308ad075e04681d6894f0ebc253433d87260cf22d6c3310b591a7611c87688d331bcc15186bc8d2f1a5c36286988d2f0a841528696891b102c246845c89431284123467b8cf618f2250c4a10d3902a6054845a8cdb1abc15086a88ccf0a9415186da8ccb19b433282a10ccd19b615282a30cd91b1615186c4804b006c012409586f2025223ac47505e50a6604782988d670a843594247881a091a366c3110c11191639986450e311a76206835e8d170cc4141826c8d0f056c34343bf86fe0efa343c04501f11a0e12c81e489231b3c13a86cc877b12441de43fb87fa0fec341869d0315025604a829c897f147c26a8207097d134626a851f04061342261c4d70466130a340c6e304f61a022b0c5610ad1017e02f80228d07008432a44db82ba05440ab84da8cf70be417d835a8ac3141411785608cab0ff41f783fb07ce1952330c031005e051a32ec03b028d195638f818a8ca7) (ReplayFast.packedGroup 6 0x2e41f283f50442156a063c24f032605dc1b5836305f20bf43208395018e156a14fc15f0dfa01b2140c26d05020044006815f013a073407f8051005e15f40e9428180220034136809d006a07341b387110c4109b600680110e3a057c01a8729016a04cc25b80bb06d60d8c32082d4849717a40c9403586d200d2083c563032500d60e5800d0326041c01a874f05f60bf4067801102060464006809b02be0b741a887310afa126425181dc806b0d8c1b58035038e072c006801102be1ca425b81330e3a18ec35480bb016a08fc19b864101c60b72114c2a30c45041e006801102be0dac1b181070232042425b81330e3a02ec05a8641092d041e0068035038e064c0e5801102be18ec04e81030e9e124417d82dd04da067c076857d024900d60e5800d0022057c08b86a9006a010c0e381cd051a13440ad82ed0912030c3ac86930a89021e1808472806b003400881170e3a064c00a8425006a02d4099815f020e12dc05d836b06c60b74320832707660baa011c09b013a040c031839a80230da4008822d039600c2008c01107b6004420986ce80230da40e581c70486064c390800d039a0b8c2ad828d04ca00fc008822900460a0427e824b0906122423880c30c9a011427d82f309e9008e1718688802304dc09c8729010e00f4011801700210a0626184ca84db174c21e422181ee190401c822080db01b4090426780ae0f52115c3050955074e0e5835081cf033c18784ac81c70ee401f84b0818f093c3b8826c80e30aac164406d8dd219b202dc38d074100360e5800d045a00c639b8514801b074c036836903a601c40e9800d0326072c0e38031082e1bdc1d0875107c60e041b18417051a031c073843d0e6e016c29d40c7833a00fc09286488063105c0e68715002a0bf437b875107c619c430f8051006200d42fd8473061e0a7c085811105a900360e9800d00db0e34399400d83a6105c1338193001a0d8405b8307067e05dc0e381cb048608fc003800901c61dac153822b0bc100361338193045a074c20b81cd018e17541b387450722071c0e586f707421d441f18387001a01b416d8109086e03dc14685fb04dd01b60e686e5050211aa006c03f047e166c33a8643001a01b4046439184ba0e42175c29b092d099e0e9826306d2064c0e98417039a1c040e581c7018e0d9c21e812505b9031e029861f002a014437b8751001600d406383990c41098e19f807187c6198202dc1cd0a6a149c13182eb0e6e121c24184890a621434299847b08e2030c02d82a905e6099c038829304ca0c9c23146718e3e17ec38945358e6e1382131c263099512460e6849089f30cc43874475871e1aaa1ccc111061d074e1b481d2808304fc02042e1807203da140c73708c5074e0e981cb0d65074e0e582e103a6071c14043678cfe09ec36f4281839a1754132828d0d0208b4372836707321cdc140446b854a19ba170c1cb0d660b82133c5310a1a099c29a446389f2011426542e1839611ac1b5828d03a617540e382e108ea0f64231866088eb17541708475087a19c223ac7550ba6118a170c5d504ca19c40e682e108ea13f42328409050314c426582810a1911d634685d30d610b862ea826508e908a62e982e1045111ae14681d308d6072c35985d48c530cf415d447588ca13e4298853b08ea14320e9c1cb03a618a40c98015039a014401a85c90c41074e0e581d30c5318a415d46d589121d22326c0710eb21932314c33d09e5074e0e982ba8c431b5436f41d3832600540e581c7039a0cf41b5836300a6187c0288035092218840e983d9083e029424b41d38062074c21e46218c5209d431041d3849e0a9c0e9471f82d61c7a372c6e504f61a1225ec15b02a212f238fc30f0e251c0624880150ce1124624887110ce11bce17b829680db0a1403640fd81fa05c2078c00d01e10ac6158862c8de302340ed46bd86b20f7403586bc8ccf199c07b46eb8b8218f40e044e586b201ac0e040f1801603c42724419811a07721f8c41907e11b5e232853686ab0d540e046bb85be0b520f9c1a30381043e09b81f2820b043c08280f6811b0234375445b88b61bea136c33104d9199e16686ba8ba30cc4139453988220e82199c4150a710cc6198833283e704bc08e4021804207ca0aac1550ccd0dc60af8370866f05042e84237882a08da05bc5e9066d019e05b8066828f05e40a34667869e199a123c34d048d07be12881ee8aeb0b6c36b44038812100c2ba40bd817a07e21bcc379088e096236ac2750da91bae04880f68dc718a413d85a48c87003c07586428d9f101416f46c589d602b42a946bb811e107a1dec403077a0bba359c6250a3d08ce29082330a291ac601e826e8af3090c2bc823e846708cc27b46918762198229cc3af02850cd619a824286cf1cdc29c414782da051a1a0c4650a29010609b804101790cfe1a0833f06ce1782073c22901ce0a9c1124677801e116a33ac1db0b3519ce1c982ba85c3118c17045c384f6170a338c6cf04f619e2336c02301bd198620983d48c730cfc1a080570c7104ce099814101b1026604c84e68ba3023415343b987721742062c0c501ed192616e855a8bf7002c2fd464185ee0a6a0cec19d033e001c17d81768c7f058408f460d828e0ba21e4c3c90c1918e6182814285ab0b5415286f08983055c26042a385460a94348462f85ee))) (q (q (ReplayFast.packedGroup 6 0x125a018c2b9032605e40b6808b073604b41ed8030825b0b1c16f812d058a12c2045c6a9011503ae15b828f02ca073411e824f01d60edc11e824f04861aa439483350a5e02341e782d481d708f4127828f032605541cd80eb01de09bc16f855a82ab08f439a872903ae0cd2096c033025900c6119803082a71cdc2b4414d842604860ff8340811b02340904149823604142bc83eb07e60f4a090c6f10c8e04820a3c3510ba904b62e185be82530fcc1ea411782ba04a2088c0530222167a054c0e9015100be1b481170bee08540e7860105220d641ce802e822f0da408b802307f2073c300818f005e1394035821d043e0f0c151412982b61302090c363054d037628b85090a360374289411986b20a4208bc25b004504561e8802281ff06f401b40e181460b52062c2510189035e1268332818b104c31c40bb8d961a7c2874051830a0702020c18f09ca073a01ac04103f100be0e7818f0d79008e0608023006a008c02880d5005d0146028808b86a20d02028c02f0bd2014201ac21302cd008e0178023014500be01a8191005e0adc01a821301ae03241c281cf031e094c045862d036a0462045c6970496199201ac02f056e16441c280c1026600d41ca816701160c1c0bb863d00120fdc14d82d4811700d401781330e52008c15b83850b220e5406081cf00a6064c0d981bb0d1a0fdc1a886bf071e1a8c331866f0d4a141c00e84b3008a140a01ac02f0e52008c15b8591070a03041068051060e05dc1a2805700120cb414d84730d7500be0118591070a0304017824d082a00d404540ad865e12ec07686f10c89022e060802f00460ce405d808b03fe070c04882250772147405686cb013102ee10581c30e2e052428e86cb0a11029609483468123055c25e408b8a3e1c5c0a481c3044a0ee430a81e8806b0c1c0bb83450b82015c004832d01020f5c0458191072a0c1c38b812d05be0aac01a408b84161c5c096812f031a1772028c1930302073a017c023005d00ce2838514805f0ce40b5803309e608640aa849704a60aec156829100d60f7407b82cb005d00ce0b5838501820944019810d05aa073c0c080510bb207f409f862c80a3094408b852f06f206d4062403389b60ce4019805103fe0c140c082c880a31c0c15d403382d603041c28051006618a2028c25109b60ce40f8818107ee05341a58398806707b40f5825105be0f2c1fb83b30066045c2e981dd0832003c04882d3051209c2019c2510066107420c4033837e03b2017c11505c211fa011c0c10046022c00987110066129c3a980a5056e03fc085801300a200bc2be8122814b008c04580130c3e0292045c0230c3e0e14060808b02be0adc04b81db0d3a0a6c1728122812f083c354408b8046187c2b18043070a030419c851f036e1a8420a818f0e720a7434b866501761a6c0ba8311026a193c2218445086a10840be8153062d008e04b8147013602740af83850182022c0e7806303461a7401186fd052e04841b880e1030607ca011c097028e094c01141a38c0a1bfc05c83fe828f051c04b810f07fe17bc07081a302be030404586af0232073a04bc0c1036e1a8410581c3012d048e28985190a360af428840978182048c35081ff012e0ce416c86db060106de28f84df08f21452091c14702460c1c0608191031a1a8437581ce824706dc0918219031e043c00c81d10dce0a42091c1b70182048c35084f3039e064c1298385018206140dd83f7072a0aac24b41b7887e082c12880c10246073c0c78119036e0fdc0f682a2887f030435081cf030218a2212c06505210f661ec851e860b11941828542882f056c26a422589e21b2c273414d829a12fa0aac4f302aa11942578224877314fc3658558876f005c03d414d8a3e0edc20383b9029a0f662a1820709cd0ee6281820709b10ede2b4820709e10ed604681d8876709440f68080875b1d543294399892a1b5a1c8c55f0ace154c15e856486eb0ab4155866686c7093c0ec41558a0a13fc28184d902aa14021afc5490a96153c15e854c86b70f7c24a43378a0207a426c41d182c60742193c40706bd065e10d8196860b1b2c2b440b38166154a180c4f1015a156216cc4e7015a14fa164c20f04220a8e1db82ba85170a2c1484147827204c408e4069828e050a032c06500d10a5e1f3872a821b0f9423b40a98152176a074c297053619dc0744103821a040c07b429f8cca02ec159869a8503001c21f4147828e0d6a136c02d00de022212cc5a9054216ca125c1350d35089623286c484470bdc38d42218d861b1a0e9c6f505421bba04ac5d3012a08941118375088d04662728290822f02542e98258822b0cb42c04101875a120205dc699054a0a8435a4035876a0b62008c1190d91003600682b90022092c05d4011802200d400680bb0136031c0c981150ae61c2408083f3075e0e6c21b855a822b003401a8413022a0f541f684ab03a5045600880350176031c110803507b6004401a841307b2003405d80c702060f541f9839b086e1752063c117022a0f6a05dc035002200340af8729096e04cc35480bb018e047c16d829903a6125a063c0c7001a004438e80b50266057c39484b70176064c38a82fd05d5088608c8366818f0034008815f0d52074a01ac36900220034136809d013600d40af82b7051a0a040e5829f020208fc12780c70956) (ReplayFast.packedGroup 6 0xc41cb84f300fa1692000c16d04a2093400d81df010605ec04f85af0b66168c00081350d9a1de42d2401b82da000c0bc8251049a006c012806f005600c41cb821903250096001801b004a05b40bc825302a900960b6831106ba0c5c13d849d089a05c41b485f48037006c02180e30781006e0e6804307821c14328400382da05e407f819301be03fc2dd810b02da006c1fe8145048a09340ff8111004e18c430885f3005a05c41b481270886112c0d480030866192c0378089004a011c0a580ab0199009e06f833901fe16ec088810b02da006c1fe8145048a093401485ed0bce00b41b4864b00de00ac013826900620c7c213842b035206ac21a800308620c9c15980b1008e12a40a780f5025500a60b6831100360934014411181be03fc085816d0036020c25983690b41042e06f85bb01fe0ce40b6824f048a09442c4857f0b0605c4221844908a21184085809f0bd615dc2c2802d0436065c291819b03560da40f383250a5a05d41f0410b81fe15fc2c480df0b76160c0bd857b04da038a07fc0df032203ac300806f005603fa018c01b062200c207fc30704a2093407f810b0eea189a085c16d003609441268311004e109c2178345093a0c7418c8441072e0df4279862a81ff0944126811081bf094412680ff01be064407586010056042c088c7750b0d042e015806f02da0c44126801b004e10bc24e8319072e01f409040df82da03fc18880df03be020c0bd8171013e110c2d985a30b620dbc13a848b0991037e13d85f501fe05b41888171088610d4222842101be110418c837d0cbd037e0b680ff0622093c1228253063a067c3098323064a164c1598319062e0e0c06f40ff821619641e0827b01fd042e128824d032203ac313860100561dd207fc09f02f503b6196859c80ab015403a811081cf027c073407f825e01fa026c01f01fd002e0e6800a8027004c026810b013e10b2038c0710c8101fe09f82b080170714005403b892a181a005c0c100760cbc0d0800b0b821644183818b016a064a034c75d032500ee01580b502a619cc25d832f034200ec05a80070eba064c076806900fe07ba034c719079a0a3c034404f893e0b041818437053a013c047417d802a195a0bbc07d005e064a0b9c32d05821654345800f053a107c17e83cb06ca0d0a07ec6e105421b6204fc5a7013e05b40bc800c813f17940e6835d008606442f585fd01aa027c0b9808302de05fc0bb865902fa03f20bfc16d06221114210831682e705b431a85ed0c62185c319860f02e60c441b783210dd905f632d83bb0cb105de0d286588267073409941758802103411a41698a3e1574101856c82cf062411541658366064a0abc41502d2097a066c0f50199053e0a5814f09c105560e7825b0325039e06980e682a70e3429c40e78056039a075c19101d505362e483d10ebd04a61ed81030df204a20a4c3e50e15051e0e781b9032503de0e7818d06a901ee03d80f682830f8c1e9413d839e0854350413b85b60ebc20a823b07ad04ce29b802b039a05fc29441258a4a0bcc285412184a213cc37140eb831a0032071c3690c01037e20383e0814f1a7c05340d98056028a068c15702ba13aa05ac1c9024102360e4802b036d01ee156862c80db0fdc16f82ab05a500c624d8318805701f4018802b02da05e439f802b006217a43a782fd0322093c1288439056e1c6c12c816d0dc609ec32c865f0002186a018c031005604ec03685ef0086050439a819102f501b6036802b0282051412680310292010c2b1817a80db00c415b802b028a0504127813b04a2093431f857905b6048a02fc3e707de0f52015c2b900be0adc0188077005601b40c9809d019e0e6c1ff80e501be061c091406d8062027403b807d02ca06341f480cf020601b2015c05f038a072403e828f02ca0adc01881cd0e52025c31d863f0056064c0408313062a0f2420d82dd0e1a08fa015c03100fa18ec394863f02ca025c0e281c900ee06340188165039a00ac1da808d0472106a015c16501b202d401880c9039a01bc03d8299005501ee16d841b047e01ec071405f80620354068807d00ee063c0c883c300be006406f403d807a03ac09e40f983ca1c0a077c37f0a4100c603e8030810f102c07c403f879a01a2018c031039a021c01f8085860e170201fc031038a0adc147803f01de021c0c681c5006201dc0b28125019e005c0424125810e063401881c5039201dc0a681650d5200fc0ce81330bfe049416f83da82670ec40b280d9016a04cc39480c9039a01bc113802b053201ec1e784a4810b017c042824f0339021606780850736162c1b94087829a01dc01881c5032607340b280870b7a1644005803b0afa062a043c03f02ca021c077c2e30ab5021e15b85b7007e051c16f83af01de03643948081016a021a0a3c03f0ab503be067839b01de0dca040c17902da1aa439482e880d305e40b6808100d104b6183834481d70b3c13940a78a6213ec117852a80d30f341e3839f037601a203dc62d0c8e1902018c1c90062073419c828f00f5022e1d685130a2a1cec27b407b8a2e1454123851c806307140e48077029a00c2015c69b092e19940158427086a066414f403185720a3c0b281cd01d600c404580170e9e01ec05382fb04a2003c138814681171aa4045823308b2173c0a9408b87b60b7c0a382c106a2)) (q (ReplayFast.packedGroup 6 0x7c015801b00fa1bea00fc1cd0182001c20880b50dee002c1f18385051e03a401580e0800f073406080b5001600ac14781c901ce0734060802b0036058403e800708b5007612e81ce8027099c08d85548023035400881c30056004c04e8011019e072c04d801d084a027a00ec1390cd9004e00881cb0056063428e84c700421422008c2b9005a004c06780670a3e00440bc802b003a135420b854306fe11a402c82f5077a120c11683a307be0e941d3843b0ace157c0d880e50eb50076232815d02f2026c04e802b0406007409c8065003e00dc012837f04620bd41de84d3045a1d82012c15d06fe08c423482f5077a120c11683a307be10ec3aa82490a810076067809d02be0094135818706561542008c0110a3e10240678067005a05e404d809d005615b401c806508ca00940c38168802700b4025801301920dfc369866b003a06343b986c0809700442b68465002700b40bc80110136027401583510302061c0378065002601b401cc57109ae01342a34013805a0d440c384b9013a01bc01c801304f6012a026c1010751012e1bf82750d1d00b60c980eb0136027401581cf00c6019c09b809e8023014c05c8011030e00b40824011813a01a400884aa805b00ac04d809d00ca018c029804b009a073c3a98413005a15d406e4053856e00ac0678075032601e40e78369039e104c0298575024501d6067815f0136027401580eb031a01a40e7806300f604a2033c06706e101b6207840280c308440a940138056004a01ec0b10079014e11c869080370734030400f801e006a025c20f016500a60858028809300ec263402180b21d1c241843b035e064a00ac369002a0c2c060838500fa16640bb85ad050a187c05b80210155005618380148077011427b402d86c20312005c02b039a000403083d102ae002c1e2833909b60a3c1d6802d02a6181c0e2803b069a0d3c287402d805600041e88157057619742794001805a0da4029806d026a01d40258049000101d61e88369070a014c016806d00ee04d2036c0bb00a700b416d806d06d20e141e883cb00460fec37b80ff00a6187c2f882ea80a701d4342402d80da014c342802d00eb0a8433e402d80a601b41b483d1079600b403a8022805b1a141fd802d054a02b203ac3d100da014c33c8369067200ac005815709b602542b0828f014d014e1b4838500a6172c041829b053a0b1415680748107014c01585cb0142125a036c3d106d20f2c08486f70106008c0ab802b06720b7c26d80d9015a125c08882c500da0d2c08984a10bc5020e1e581090dee010c1b4838507a2045403bc1c5012601dc14781030cf60abc04140938b6a024c24b411586d20452084c1090d420d02084c141057204220a0c369026b0f4415d802b0045044e051856f015902ee05d83fb01060e2c20883c505ce0f440ab83c500160eb4089813385b6045e2328390822700ac08440bb87a207341fd8411078a0b9c0ab802b0672018427b81c5029e04cc14780ba8213177c05180ac81cf028c2ef86b30159005600a84568127024c31b40e3868a0a4419683dc817f045406040ad817e19bc05682770d4d02b635580ad0d5a044424b40bf815a1ab41b480bf015a1ab4355814d00fa1664060802305b60fc41fd8603028e0a2a05fc0ad0ac61ab2000c0bf0001034e15b85b881670be417f8166815b125c23a827b04ea19bc02786a6811314f427182070a6101fe0ff808900fe098c0a98539067e0e2409a81c70212044c023800c80ff01fc044806103fe1a8408b85390702104437b81530c0e102c177848708f602b427680b309d2155c05784288167080414a84ee815b13b42a982950acd01fe0ff86a100c2045c04484110dee054c1728739052608b430382f10e6e121c23d80b309d9018604481ff0a720e1c1f184110dee02b416d82e5094e039409a807f00c202a2056c089082207fc0a98539070e05840e280ad0dee1a8414780d2815b08e43a980ad0255034e30380d30672052411687370721034e246834f069a0d7a044c1ff0d421aca00cc0190282028a038c07101c602242c682ab059901e60c183708027033c069807901ce004c00f84b88283027c00c4007800e0b4208fc15f0e52047a09ac411028104ae1d88618802300440a44105813a0092037c0b90049009e1628026805b01bc082872505560b0c0164127860e03b2090c60b08d9046629c80c081f3173c28e40d781ae03e202ac1bb039d01460e7835700a100060008054809f00040274111800205ca030c00100c101b6000806c815b0004056410b80020dd2082c0010445040e000810280e3000403840ff80021bca07ac00109f103c600085c480ff000403f40e38002190206fc0010831033600080f0817b00042e840b780020412058c001066102ae000839e813f00041cd408f8002183203ac00100e90226000841e810700041fb407b80020fa203cc001061d01be00082f6808f000417440318002023a016c001028500a6000862e804f000403d40258002057c03c401b8012075405e400386a60462000c01b0002000c012827b0b250096383858e803703fc000817b013e15da000c00302da09441268001032203ac300806f0056006c021802500620e5c27980b70dc50096300802b03221ddc313401b800203ac300801b00fa16ba00dc02b00de06440b68251049a) (q (ReplayFast.packedGroup 6 0x19c000822d0b560032000c0070a12003401a80670e8e123c23380070a12000c27b82550b5605640ff80050a3e002c15c843d09be175c1c68181006e00440ff800f09be148401a806702b60004021824100e600cc065802b05421ada002c397000a1892003c003006a102c22e8483091210ec24984f700ce06b41bb819500661d4c003851304f2146a001c03501e6000c0d3806700920142001c0130a3e00d420580150006085c116802300cd000e07980350002028c00482e3000602642a3833b0d710026009851f01e600d4005822d0092009c26f400380ce054401a82f1090a11bc2908045067609f4014800304ca002200ac5150026147c07980150a2a004c28f8151006a0bc42478467002e01b40fd800a802f12d428a4015804a16aa009c0130a2a11940098515002a0e5c0a8803505e2123c233800104ae08b40db8351005a0524211401581e60e5c1718014802703cc0094015809216640778694802700d4033804903860142003c007094d00460f181f70326005c087400d83861452004c06b0061001e0038009002200a42d6802d050a1db403b817d0ea600040ec830900190046003875300260adc00d801102be025c0914013801200640db4009847604ec20a81630002052402f801f007a02f408e80090501001e23e80070ad5003634e856b000200a4142801f001a015c009851507ca00541168736802b16b400f8029050a1a742b5802d0eda00bc00e812f002a00041ed804f05b6048c1bd82b700fe008200fc0010476105409d814901e90036006801e806b003428e4033801a03e2018c00d010500be0068040805b003403a4029801a00c2012c22d005100360e58515051a071c0e5802508ca07fc0068179057200b4002c15f00220012016c15d005e018c02c848108aa00b2017c15d005a030c01d864c804b0a340e386d508aa00940318059090205e400681ff08c9009636a80c3051a071c326846504ee07fc0068179051a071c1b581cb00660094100845300b60492016c4890e7900a60058232804b138c02e84dc80470114052868680370b6c02540198822006410a83a10702002c11d82b9056a146426f82b900f20bb4243847b014602bc15482930b32012411440198572002c1168019012603441768737090a019428183ab008a03ea00cc2b9056a104400c807f0002018409983d3075e045a005c411003607fc0058215042210142e683b1056a045a00dc0010035007600080248033000409540158002031a004c0110bdd001e000804c800b1acc04b8350800317dc002801507da0f941b4859100320ae4000807500fa002400e83d7000a001c1b480a3009208a40888082803b0da41e8801d00520382004c00b02a604e409880470e2e064c03483d101460c1c004807105a900061b4838503860004183808500f601ac0184001838617dc00580190572001400a83ed07ca001c1b4808902ca0004011808b07ad008e00285f7002a0f9400c82b9000e0004037802907a200641cb83390442074c3048039061a1232000c00b00fe000401640198bee001c1b4800b011a0064017802c80330da404685f7000a00542c883850016006418385e901da008c03a818d046e1d7400481dd010604fc0fa839505560b52011c1c3060e024200cc369011a17dc0028015000e16441c2800b032600640e1818101a613cc016401980160da40468007005a17dc1b4802300ea00640038005002a002c0c9801d045a147c0bc83ed07ca16441c2859702de112422f803f011e034c06d8035066d00fe12a81e100a61df4104401980160da404685f7000a00542c8838500320da419c84f70a3a0544365804500c500660c981c30302034c1ca84f3055603f200ac369001604640558022800b17dc1b48329025a0fd42c8800b07f6008c00a822d011a0fbc0038385032605e402a81bb007e08dc12e872d05060a1c06f801905ae171c06d813703f2062c00283490102012428f8337005a00d6043820480330a1c1fa80cd012a07e401a8137003100561b4800b0d420052003c5f706d2002c2cc86a10ac6001c00ac0550325001e2fb859901360cb400a870f05b6001a04dc3690bee002c2cc86a100ea026c0dc80828137002c083409186d2024403a409586b21952049c7370add014615f8508803f007c028401d803e0072024c01f0091024600f80e2811b007c05f4055803e0152001c01f0005022600f81468107007c145407d803e04f203dc01f01ed010600f80408047007c0114079803e024203bc01f0c3d01d600f81ce80df007c0b5406d803e133a033c01f098d019600f84ca80c7007c2624059803e1332018c01f0521009e205872f0c39008623a84970062009a00bc0170041014e1c980d6809b08e41ed400786d2002c003810d0a72008a025c011077d00e60e9822106da0c6a017c02f023e01fa01bc33d0a5e07da015c35b0779007e00f84650071007e01c80370392001c015807f011a1cdc116801f0b9900e60e48514806f072401580d1039a14742908683069e07142844027804e0a72019c3d900ba0222017c01100fd008601085f8805b0d9c1b4802d04fe0d9c37d81270da21b7435f866902420982016c00706cd009605b80f107b50086008844e803f00cc1d8823280371044393400b805e001e0e680c1016a001c005841107c61bdc1c2828f0152) (ReplayFast.packedGroup 0 0x70a12)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12952 : (runProg 5 (evenMask 217) (s12952,get4 s12952 0) p12952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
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
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h26 h34 h44 h84 h86 h88 h90 h102 h104 h106 h108 h112 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u98 := (R u34 Z1712 34)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4257 u22 22) u26 26) u86 86) u90 90)
  have u81 := (R (R (R (R Z4258 u22 22) u26 26) u86 86) u90 90)
  have u33 := (R (R (R (R Z4259 u22 22) u26 26) u86 86) u90 90)
  have u97 := (R (R (R (R Z4260 u22 22) u26 26) u86 86) u90 90)
  have u38 := (R (R (R (R (R Z5331 u22 22) u26 26) u86 86) u90 90) u102 102)
  have u42 := (R (R (R (R (R Z5333 u22 22) u26 26) u86 86) u90 90) u106 106)
  have u48 := (R (R (R (R (R Z5336 u22 22) u26 26) u86 86) u90 90) u112 112)
  have u36 := (R u42 (R u38 (R u34 Z1723 34) 38) 42)
  have u50 := (R u42 (R u38 (R u34 Z1729 34) 38) 42)
  have u2 := (R u42 (R u38 (R u34 Z1730 34) 38) 42)
  have u46 := (R u48 (R u42 (R u38 Z2359 38) 42) 48)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u100 := (R (R (R (R (R Z5330 u22 22) u26 26) u36 36) u86 86) u90 90)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have good : Claims4 f s12952 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1400,(R u63 Z3266 63),Z6246⟩,⟨Z406,(R (R Z2001 u40 40) u47 47),Z3756,(R Z6979 u116 116)⟩,⟨Z703,(R u113 Z2531 113),(R (R Z5102 u26 26) u90 90),Z703⟩,⟨(R u84 Z948 84),Z3018,(R Z5966 u68 68),(R u84 Z948 84)⟩⟩,⟨⟨(R u65 Z128 65),Z1490,Z3320,Z6462⟩,⟨(R Z507 u106 106),(R u42 (R u34 Z2144 34) 42),Z3823,(R Z7106 u122 122)⟩,⟨Z721,(R u49 Z2707 49),(R (R (R (R Z5339 u22 22) u26 26) u86 86) u90 90),Z721⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z3119 u116 116) u122 122),Z6042,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨Z244,(R (R Z1551 u86 86) u90 90),Z3465,(R (R Z6600 u99 99) u122 122)⟩,⟨(R u79 Z555 79),Z2326,Z4740,(R Z7237 u122 122)⟩,⟨(R u79 Z752 79),Z2790,(R (R Z5419 u26 26) u90 90),(R u79 Z752 79)⟩,⟨Z1181,(R Z3201 u46 46),Z6118,Z1181⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1788 u33 33) u36 36),Z3602,(R Z6712 u122 122)⟩,⟨(R u79 Z646 79),(R (R Z2398 u102 102) u112 112),(R (R Z4941 u22 22) u86 86),(R (R Z7684 u46 46) u122 122)⟩,⟨(R u79 Z786 79),(R u88 Z2889 88),(R (R Z5529 u26 26) u90 90),(R u79 Z786 79)⟩,⟨Z1341,(R u63 (R Z3247 u47 47) 63),(R Z6166 u122 122),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1415 u20 20) u26 26),(R u63 (R u48 Z3270 48) 63),(R Z6282 u116 116)⟩,⟨(R u65 Z440 65),Z2019,Z3761,(R Z6988 u46 46)⟩,⟨Z707,(R (R (R Z2593 u98 98) u116 116) u122 122),(R (R (R (R Z5313 u22 22) u26 26) u86 86) u90 90),Z707⟩,⟨(R u84 Z952 84),(R u127 Z3049 127),(R Z5986 u68 68),(R u84 Z952 84)⟩⟩,⟨⟨(R (R (R Z165 u2 2) u20 20) u36 36),Z1497,Z3352,Z6486⟩,⟨(R (R Z511 u90 90) u106 106),(R (R Z2212 u44 44) u47 47),Z3831,Z7112⟩,⟨(R u15 Z732 15),(R u113 Z2727 113),(R (R Z5349 u22 22) u86 86),(R u15 Z732 15)⟩,⟨Z1141,(R u63 Z3140 63),Z6078,Z1141⟩⟩,⟨⟨Z275,(R u63 (R u15 Z1572 15) 63),Z3493,(R Z6660 u46 46)⟩,⟨Z565,Z2338,(R (R Z4786 u22 22) u86 86),(R Z7387 u122 122)⟩,⟨Z758,(R (R Z2805 u86 86) u102 102),Z5435,Z758⟩,⟨(R u88 (R u84 Z1225 84) 88),Z3213,Z6128,(R u88 (R u84 Z1225 84) 88)⟩⟩,⟨⟨(R u79 Z344 79),(R u38 Z1874 38),Z3620,(R (R Z6825 u46 46) u68 68)⟩,⟨(R u79 Z657 79),(R u127 (R u79 Z2447 79) 127),(R (R Z4966 u26 26) u90 90),(R Z7728 u46 46)⟩,⟨(R u79 Z792 79),(R u104 (R u88 Z2901 88) 104),(R (R Z5539 u26 26) u90 90),(R u79 Z792 79)⟩,⟨Z1366,(R u127 Z3251 127),Z6182,Z1366⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u84 Z1429 84),(R u127 Z3291 127),(R Z6338 u116 116)⟩,⟨(R u65 Z449 65),(R (R u104 (R Z2080 u102 102) 104) u112 112),Z3765,(R Z7026 u122 122)⟩,⟨Z712,(R u49 Z2598 49),(R (R (R (R Z5327 u22 22) u26 26) u86 86) u90 90),Z712⟩,⟨(R u88 (R u84 Z1007 84) 88),(R u127 Z3062 127),(R (R Z6018 u68 68) u116 116),(R u88 (R u84 Z1007 84) 88)⟩⟩,⟨⟨(R u65 Z225 65),Z1504,Z3375,(R Z6522 u116 116)⟩,⟨(R u15 Z524 15),Z2231,Z3866,Z7126⟩,⟨(R u79 Z744 79),(R u113 Z2738 113),(R (R Z5365 u22 22) u86 86),(R u79 Z744 79)⟩,⟨Z1155,(R u127 Z3154 127),Z6094,Z1155⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R u127 (R u79 Z1598 79) 127),Z3517,(R (R Z6690 u46 46) u116 116)⟩,⟨(R u108 Z601 108),Z2342,(R (R Z4813 u26 26) u90 90),(R (R Z7656 u46 46) u99 99)⟩,⟨(R u48 (R u15 Z762 15) 48),(R u63 Z2826 63),(R (R Z5509 u26 26) u90 90),(R u48 (R u15 Z762 15) 48)⟩,⟨(R (R Z1259 u17 17) u26 26),Z3223,Z6140,(R (R Z1259 u17 17) u26 26)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z1920 u97 97) u102 102),Z3680,Z6895⟩,⟨Z669,(R u48 (R (R (R Z2478 u40 40) u46 46) u47 47) 48),(R (R Z4976 u26 26) u90 90),(R (R Z7839 u46 46) u122 122)⟩,⟨(R (R (R (R (R Z887 u2 2) u17 17) u20 20) u22 22) u50 50),(R u113 Z2952 113),(R (R Z5565 u26 26) u90 90),(R (R (R (R (R Z887 u2 2) u17 17) u20 20) u22 22) u50 50)⟩,⟨Z1382,(R u127 Z3255 127),(R Z6218 u46 46),Z1382⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z1443 u90 90),(R u127 Z3297 127),(R Z6436 u46 46)⟩,⟨(R u42 Z472 42),(R (R Z2131 u97 97) u106 106),Z3794,(R Z7052 u122 122)⟩,⟨Z716,(R (R (R Z2671 u20 20) u36 36) u50 50),(R (R (R (R Z5334 u22 22) u26 26) u86 86) u90 90),Z716⟩,⟨(R (R Z1046 u17 17) u22 22),Z3082,Z6030,(R (R Z1046 u17 17) u22 22)⟩⟩,⟨⟨(R u65 Z233 65),Z1536,Z3434,(R Z6580 u99 99)⟩,⟨(R u79 Z544 79),(R u108 (R u100 Z2288 100) 108),Z3880,(R Z7168 u46 46)⟩,⟨(R u79 Z748 79),Z2753,(R (R Z5371 u22 22) u86 86),(R u79 Z748 79)⟩,⟨(R u88 Z1161 88),(R u127 Z3166 127),Z6104,(R u88 Z1161 88)⟩⟩,⟨⟨(R u15 Z308 15),(R Z1631 u24 24),Z3553,(R Z6702 u116 116)⟩,⟨(R Z612 u68 68),Z2347,(R (R Z4907 u26 26) u90 90),(R Z7674 u46 46)⟩,⟨(R u15 Z766 15),(R u127 Z2852 127),(R (R Z5518 u26 26) u90 90),(R u15 Z766 15)⟩,⟨(R (R Z1282 u81 81) u90 90),Z3227,(R Z6156 u46 46),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R u88 Z393 88),(R u38 Z1934 38),Z3718,Z6971⟩,⟨(R Z695 u46 46),(R u113 Z2525 113),(R (R Z5077 u22 22) u86 86),(R Z695 u46 46)⟩,⟨Z917,(R u113 Z2958 113),(R Z5956 u68 68),Z917⟩,⟨Z1390,(R u127 Z3259 127),(R Z6230 u122 122),Z1390⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1401,(R u63 (R u48 Z3267 48) 63),Z6250⟩,⟨(R u1 Z423 1),(R u104 Z2006 104),Z3758,Z6980⟩,⟨Z704,(R u113 Z2534 113),(R (R Z5104 u26 26) u90 90),Z704⟩,⟨(R u84 Z949 84),(R u63 Z3025 63),(R Z5970 u68 68),(R u84 Z949 84)⟩⟩,⟨⟨(R (R Z139 u68 68) u99 99),Z1494,Z3335,Z6472⟩,⟨(R (R Z508 u90 90) u106 106),(R u42 (R u34 Z2145 34) 42),Z3826,Z7107⟩,⟨Z722,(R u49 Z2713 49),(R (R Z5340 u22 22) u86 86),Z722⟩,⟨(R (R Z1074 u81 81) u86 86),Z3124,Z6050,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨Z247,(R (R Z1552 u86 86) u90 90),Z3488,Z6608⟩,⟨(R u79 Z556 79),Z2327,(R (R Z4754 u26 26) u90 90),(R Z7279 u46 46)⟩,⟨(R u79 Z753 79),(R Z2800 u102 102),(R (R Z5420 u26 26) u90 90),(R u79 Z753 79)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z3203 u46 46),Z6120,(R u88 (R u84 Z1213 84) 88)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z1789 u33 33) u36 36),Z3613,(R Z6736 u68 68)⟩,⟨(R u79 Z647 79),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R Z4944 u22 22) u86 86),(R Z7685 u116 116)⟩,⟨(R u79 Z787 79),(R u104 (R u88 Z2895 88) 104),(R (R Z5531 u26 26) u90 90),(R u79 Z787 79)⟩,⟨Z1343,(R u127 Z3248 127),(R Z6168 u122 122),Z1343⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u84 Z1425 84),(R u63 (R u48 Z3272 48) 63),Z6286⟩,⟨(R u65 Z441 65),(R Z2029 u99 99),Z3762,Z6990⟩,⟨Z708,Z2594,(R (R Z5314 u22 22) u86 86),Z708⟩,⟨(R Z969 u81 81),(R u127 Z3050 127),(R Z6000 u68 68),(R Z969 u81 81)⟩⟩,⟨⟨(R (R (R Z167 u2 2) u20 20) u36 36),Z1499,Z3353,(R Z6490 u122 122)⟩,⟨(R u15 Z513 15),(R u108 Z2218 108),Z3832,(R Z7114 u46 46)⟩,⟨(R (R u15 Z741 15) u47 47),(R u113 Z2731 113),(R (R Z5355 u22 22) u86 86),(R (R u15 Z741 15) u47 47)⟩,⟨Z1142,(R u127 Z3151 127),Z6080,Z1142⟩⟩,⟨⟨Z284,(R u63 (R u15 Z1573 15) 63),Z3495,(R Z6664 u116 116)⟩,⟨Z579,Z2339,(R (R Z4788 u22 22) u86 86),(R Z7622 u122 122)⟩,⟨(R u15 Z759 15),Z2806,Z5446,(R u15 Z759 15)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z3217,(R Z6134 u99 99),(R u88 (R u84 Z1226 84) 88)⟩⟩,⟨⟨(R u79 Z346 79),(R u38 Z1879 38),Z3642,(R (R Z6828 u68 68) u122 122)⟩,⟨(R u79 Z658 79),(R u48 (R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47) 48),(R (R Z4968 u26 26) u90 90),(R Z7732 u122 122)⟩,⟨(R Z810 u112 112),(R u104 (R u88 Z2905 88) 104),(R (R Z5540 u26 26) u90 90),(R Z810 u112 112)⟩,⟨Z1370,(R u127 Z3252 127),Z6186,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u84 Z1437 84),(R u127 Z3292 127),Z6342⟩,⟨(R u65 Z450 65),Z2083,Z3767,(R Z7032 u46 46)⟩,⟨Z713,(R u113 Z2633 113),(R (R (R (R Z5328 u22 22) u26 26) u86 86) u90 90),Z713⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R u127 Z3063 127),(R Z6022 u68 68),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩⟩,⟨⟨(R u65 Z226 65),Z1516,Z3378,Z6526⟩,⟨(R u15 Z531 15),(R Z2241 u99 99),Z3868,(R Z7159 u46 46)⟩,⟨(R u79 Z745 79),(R u113 Z2743 113),(R (R Z5367 u22 22) u86 86),(R u79 Z745 79)⟩,⟨(R u88 Z1156 88),(R u127 Z3162 127),(R Z6098 u122 122),(R u88 Z1156 88)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R u127 (R u79 Z1599 79) 127),Z3536,(R Z6696 u46 46)⟩,⟨(R u108 Z604 108),Z2343,(R (R Z4814 u26 26) u90 90),(R (R Z7659 u99 99) u122 122)⟩,⟨(R u15 Z763 15),(R u127 Z2841 127),(R (R Z5510 u26 26) u90 90),(R u15 Z763 15)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z3224 u122 122),Z6146,(R (R Z1260 u17 17) u26 26)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z1922 u97 97) u102 102),Z3682,(R Z6900 u122 122)⟩,⟨Z671,(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R (R Z4977 u26 26) u90 90),(R (R Z7841 u116 116) u122 122)⟩,⟨(R (R (R (R (R Z888 u2 2) u17 17) u20 20) u26 26) u50 50),(R u113 Z2953 113),Z5652,(R (R (R (R (R Z888 u2 2) u17 17) u20 20) u26 26) u50 50)⟩,⟨Z1387,(R u127 Z3256 127),(R Z6222 u116 116),Z1387⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1452,(R Z3316 u112 112),Z6442⟩,⟨Z486,(R (R Z2133 u97 97) u106 106),Z3799,Z7062⟩,⟨Z717,(R (R (R Z2673 u20 20) u36 36) u50 50),(R (R (R (R Z5335 u22 22) u26 26) u86 86) u90 90),Z717⟩,⟨(R (R Z1048 u17 17) u22 22),Z3086,Z6032,(R (R Z1048 u17 17) u22 22)⟩⟩,⟨⟨(R u65 Z237 65),Z1542,Z3452,(R (R Z6590 u99 99) u116 116)⟩,⟨(R u79 Z545 79),(R (R u108 (R Z2291 u106 106) 108) u112 112),Z3881,(R (R Z7169 u46 46) u122 122)⟩,⟨(R u79 Z749 79),(R u38 Z2767 38),(R (R Z5372 u22 22) u86 86),(R u79 Z749 79)⟩,⟨(R u88 Z1162 88),Z3195,Z6106,(R u88 Z1162 88)⟩⟩,⟨⟨(R u15 Z309 15),(R u88 Z1643 88),Z3561,(R (R Z6706 u116 116) u122 122)⟩,⟨Z618,Z2384,Z4910,(R Z7677 u122 122)⟩,⟨(R u48 (R u15 Z767 15) 48),Z2855,(R (R Z5519 u26 26) u90 90),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z3228 u122 122),(R Z6158 u116 116),(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R u104 Z394 104),(R u38 (R u34 Z1943 34) 38),Z3719,Z6974⟩,⟨(R Z696 u46 46),(R u113 Z2526 113),(R (R Z5080 u22 22) u86 86),(R Z696 u46 46)⟩,⟨Z935,(R Z2961 u122 122),(R Z5958 u68 68),Z935⟩,⟨Z1392,(R u127 Z3260 127),(R Z6232 u122 122),Z1392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1404,(R u63 Z3268 63),(R Z6258 u99 99)⟩,⟨(R u65 Z434 65),(R u104 Z2007 104),Z3759,(R Z6981 u122 122)⟩,⟨Z705,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R (R Z5112 u26 26) u90 90),Z705⟩,⟨(R u84 Z950 84),(R u63 Z3037 63),(R Z5978 u68 68),(R u84 Z950 84)⟩⟩,⟨⟨(R (R Z162 u2 2) u20 20),Z1495,Z3341,(R Z6480 u46 46)⟩,⟨(R (R Z509 u90 90) u106 106),(R u42 (R u34 Z2156 34) 42),Z3829,(R Z7109 u99 99)⟩,⟨Z723,(R u49 Z2718 49),(R (R Z5344 u22 22) u86 86),Z723⟩,⟨(R Z1075 u81 81),(R u63 Z3127 63),Z6054,(R Z1075 u81 81)⟩⟩,⟨⟨(R u38 Z262 38),Z1553,Z3489,(R Z6618 u116 116)⟩,⟨(R u79 Z557 79),Z2328,(R (R Z4784 u22 22) u86 86),(R Z7282 u122 122)⟩,⟨(R u79 Z754 79),(R (R Z2802 u86 86) u102 102),(R (R Z5423 u26 26) u90 90),(R u79 Z754 79)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z3211,Z6124,(R u88 (R u84 Z1214 84) 88)⟩⟩,⟨⟨(R u79 Z341 79),Z1871,Z3618,(R Z6742 u68 68)⟩,⟨(R u79 Z648 79),(R u127 (R u79 Z2443 79) 127),(R (R Z4949 u22 22) u86 86),(R Z7687 u122 122)⟩,⟨(R u79 Z789 79),(R u104 Z2899 104),(R (R Z5536 u26 26) u90 90),(R u79 Z789 79)⟩,⟨Z1355,(R u127 Z3249 127),Z6170,Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1426,(R u63 Z3273 63),(R Z6290 u122 122)⟩,⟨(R u65 Z446 65),(R u104 (R u100 Z2062 100) 104),Z3763,(R Z7012 u46 46)⟩,⟨Z710,(R u49 Z2595 49),(R (R Z5316 u22 22) u86 86),Z710⟩,⟨(R u88 (R u84 Z997 84) 88),(R u127 Z3051 127),(R Z6008 u68 68),(R u88 (R u84 Z997 84) 88)⟩⟩,⟨⟨(R u1 Z200 1),Z1500,Z3357,(R Z6492 u122 122)⟩,⟨(R u15 Z518 15),(R u108 Z2219 108),Z3854,Z7116⟩,⟨(R u79 Z742 79),(R u113 Z2732 113),(R (R Z5360 u22 22) u86 86),(R u79 Z742 79)⟩,⟨(R Z1153 u24 24),(R u127 Z3152 127),(R Z6088 u46 46),(R Z1153 u24 24)⟩⟩,⟨⟨(R Z294 u86 86),(R u127 (R u79 Z1589 79) 127),Z3496,Z6668⟩,⟨(R Z588 u44 44),Z2340,(R (R Z4791 u22 22) u86 86),Z7635⟩,⟨(R u15 Z760 15),(R u63 Z2814 63),Z5482,(R u15 Z760 15)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z3218,(R Z6136 u99 99),(R u88 (R u84 Z1227 84) 88)⟩⟩,⟨⟨Z349,(R (R Z1918 u97 97) u102 102),Z3651,(R (R Z6873 u68 68) u122 122)⟩,⟨(R u79 Z659 79),(R u48 (R (R (R (R Z2476 u40 40) u44 44) u46 46) u47 47) 48),(R (R Z4973 u26 26) u90 90),(R Z7813 u46 46)⟩,⟨Z864,(R u49 Z2920 49),(R (R Z5541 u26 26) u90 90),Z864⟩,⟨Z1371,(R u127 Z3253 127),Z6190,Z1371⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u84 Z1438 84),(R u127 Z3294 127),(R Z6346 u122 122)⟩,⟨(R u65 Z452 65),(R u42 Z2084 42),Z3774,(R (R Z7033 u46 46) u122 122)⟩,⟨Z714,(R u113 Z2635 113),(R (R (R (R Z5329 u22 22) u26 26) u86 86) u90 90),Z714⟩,⟨Z1023,Z3068,(R (R Z6026 u68 68) u122 122),Z1023⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1522 u22 22) u26 26),Z3395,(R Z6530 u122 122)⟩,⟨(R u79 Z539 79),(R u108 (R u100 Z2276 100) 108),Z3874,(R Z7160 u116 116)⟩,⟨(R u79 Z746 79),(R u113 Z2744 113),(R (R Z5368 u22 22) u86 86),(R u79 Z746 79)⟩,⟨(R u88 Z1158 88),(R u127 Z3164 127),(R Z6100 u122 122),(R u88 Z1158 88)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z1606,Z3540,(R (R Z6698 u46 46) u122 122)⟩,⟨(R u108 Z607 108),Z2344,(R (R Z4815 u26 26) u90 90),(R Z7663 u46 46)⟩,⟨(R u15 Z764 15),(R u127 Z2847 127),(R (R Z5515 u26 26) u90 90),(R u15 Z764 15)⟩,⟨Z1273,(R Z3225 u122 122),Z6148,Z1273⟩⟩,⟨⟨(R u88 Z382 88),(R u38 (R u34 Z1930 34) 38),Z3684,(R Z6914 u116 116)⟩,⟨Z679,(R u49 Z2514 49),(R (R Z5073 u22 22) u86 86),(R (R (R Z7850 u46 46) u116 116) u122 122)⟩,⟨(R (R (R (R (R Z889 u2 2) u17 17) u22 22) u26 26) u50 50),(R u113 Z2955 113),Z5752,(R (R (R (R (R Z889 u2 2) u17 17) u22 22) u26 26) u50 50)⟩,⟨Z1388,(R u127 Z3257 127),Z6226,Z1388⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1478,Z3317,(R Z6446 u122 122)⟩,⟨Z496,(R (R Z2134 u97 97) u106 106),Z3800,(R Z7067 u122 122)⟩,⟨Z718,Z2700,(R (R (R (R Z5337 u22 22) u26 26) u86 86) u90 90),Z718⟩,⟨(R (R Z1070 u81 81) u86 86),(R u108 Z3107 108),Z6034,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1547 u86 86) u90 90),Z3463,(R Z6596 u99 99)⟩,⟨(R u79 Z550 79),(R (R Z2318 u46 46) u47 47),Z4733,(R (R Z7171 u116 116) u122 122)⟩,⟨(R u79 Z750 79),(R (R Z2775 u22 22) u50 50),(R (R Z5395 u22 22) u86 86),(R u79 Z750 79)⟩,⟨Z1167,(R Z3198 u46 46),Z6110,Z1167⟩⟩,⟨⟨(R u15 Z320 15),(R u88 Z1646 88),Z3578,(R (R Z6708 u116 116) u122 122)⟩,⟨(R u15 Z634 15),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R Z4937 u22 22) u86 86),(R (R Z7682 u46 46) u116 116)⟩,⟨(R u48 (R u15 Z768 15) 48),Z2859,(R (R Z5520 u26 26) u90 90),(R u48 (R u15 Z768 15) 48)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z3229 u122 122),(R Z6160 u116 116),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R (R u38 Z1948 38) u40 40) u46 46),Z3733,Z6976⟩,⟨(R Z697 u46 46),(R u113 Z2527 113),(R (R Z5086 u22 22) u86 86),(R Z697 u46 46)⟩,⟨(R (R Z940 u17 17) u20 20),(R u42 Z2968 42),(R Z5960 u68 68),(R (R Z940 u17 17) u20 20)⟩,⟨Z1393,(R u127 Z3261 127),Z6234,Z1393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1413,(R u63 Z3269 63),(R Z6280 u46 46)⟩,⟨(R u65 Z437 65),(R u104 Z2013 104),Z3760,Z6984⟩,⟨Z706,(R u113 Z2574 113),(R (R Z5114 u26 26) u90 90),Z706⟩,⟨(R u84 Z951 84),(R u127 Z3045 127),(R Z5982 u68 68),(R u84 Z951 84)⟩⟩,⟨⟨(R (R (R Z164 u2 2) u20 20) u36 36),Z1496,Z3351,(R Z6482 u116 116)⟩,⟨(R (R Z510 u90 90) u106 106),Z2189,Z3830,Z7110⟩,⟨(R u15 Z726 15),(R u49 Z2719 49),(R (R Z5346 u22 22) u86 86),(R u15 Z726 15)⟩,⟨Z1129,(R u63 Z3128 63),Z6070,Z1129⟩⟩,⟨⟨(R (R Z268 u2 2) u22 22),(R u63 (R u15 Z1563 15) 63),Z3491,(R Z6628 u122 122)⟩,⟨Z562,Z2330,(R (R (R (R Z4785 u22 22) u26 26) u86 86) u90 90),(R (R Z7289 u46 46) u122 122)⟩,⟨(R u79 Z757 79),(R (R Z2803 u86 86) u102 102),(R (R Z5430 u26 26) u90 90),(R u79 Z757 79)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z3212,Z6126,(R u88 (R u84 Z1215 84) 88)⟩⟩,⟨⟨(R u79 Z343 79),(R u38 Z1873 38),Z3619,(R (R Z6747 u68 68) u122 122)⟩,⟨(R u79 Z656 79),(R u127 (R u79 Z2446 79) 127),(R (R Z4952 u26 26) u90 90),Z7710⟩,⟨(R u79 Z790 79),(R u88 Z2900 88),(R (R Z5537 u26 26) u90 90),(R u79 Z790 79)⟩,⟨Z1356,(R u127 Z3250 127),Z6174,Z1356⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u84 Z1428 84),(R u63 (R u48 Z3274 48) 63),Z6306⟩,⟨(R u65 Z447 65),(R u104 (R u100 Z2063 100) 104),Z3764,(R Z7015 u122 122)⟩,⟨Z711,(R u49 Z2597 49),(R (R Z5319 u22 22) u86 86),Z711⟩,⟨(R u88 (R u84 Z1001 84) 88),(R u127 Z3057 127),(R (R Z6014 u46 46) u68 68),(R u88 (R u84 Z1001 84) 88)⟩⟩,⟨⟨(R u65 Z221 65),Z1503,Z3359,(R Z6520 u46 46)⟩,⟨(R u15 Z519 15),(R u108 Z2225 108),Z3861,(R Z7117 u122 122)⟩,⟨(R u79 Z743 79),(R u113 Z2733 113),(R (R Z5361 u22 22) u86 86),(R u79 Z743 79)⟩,⟨(R Z1154 u24 24),(R u127 Z3153 127),(R Z6090 u116 116),(R Z1154 u24 24)⟩⟩,⟨⟨(R Z295 u102 102),(R u127 (R u79 Z1595 79) 127),Z3498,(R Z6670 u122 122)⟩,⟨(R u108 Z595 108),Z2341,(R (R Z4798 u22 22) u86 86),Z7641⟩,⟨(R u15 Z761 15),(R u63 Z2815 63),Z5483,(R u15 Z761 15)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z3219,Z6138,(R u88 (R Z1232 u86 86) 88)⟩⟩,⟨⟨Z353,(R (R Z1919 u97 97) u102 102),Z3672,Z6889⟩,⟨(R u79 Z660 79),(R u48 (R (R (R Z2477 u44 44) u46 46) u47 47) 48),(R (R Z4974 u26 26) u90 90),(R (R Z7837 u46 46) u116 116)⟩,⟨(R (R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26) u50 50),(R u49 Z2921 49),(R (R Z5561 u26 26) u90 90),(R (R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26) u50 50)⟩,⟨Z1381,(R u127 Z3254 127),Z6212,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1439,(R u127 Z3295 127),Z6406⟩,⟨Z459,(R (R Z2130 u97 97) u106 106),Z3793,Z7047⟩,⟨Z715,(R (R (R Z2670 u20 20) u36 36) u50 50),(R (R (R (R Z5332 u22 22) u26 26) u86 86) u90 90),Z715⟩,⟨(R (R Z1044 u17 17) u22 22),Z3071,(R (R Z6028 u68 68) u122 122),(R (R Z1044 u17 17) u22 22)⟩⟩,⟨⟨(R u65 Z232 65),Z1530,Z3399,(R Z6578 u99 99)⟩,⟨(R u79 Z543 79),(R u108 (R u100 Z2277 100) 108),Z3875,Z7161⟩,⟨(R u79 Z747 79),(R u113 Z2745 113),(R (R Z5370 u22 22) u86 86),(R u79 Z747 79)⟩,⟨(R u88 Z1159 88),(R u127 Z3165 127),Z6102,(R u88 Z1159 88)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z1630 u24 24),Z3542,(R (R Z6700 u46 46) u122 122)⟩,⟨(R u108 Z610 108),Z2345,(R (R Z4825 u26 26) u90 90),Z7665⟩,⟨(R u48 (R u15 Z765 15) 48),(R u127 Z2850 127),(R (R Z5516 u26 26) u90 90),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1274,(R Z3226 u122 122),(R Z6154 u46 46),Z1274⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R u38 (R u34 Z1931 34) 38),Z3686,(R Z6916 u122 122)⟩,⟨Z688,(R (R u49 (R (R Z2524 u17 17) u33 33) 49) u50 50),(R (R (R (R Z5074 u22 22) u26 26) u86 86) u90 90),Z688⟩,⟨(R (R (R Z915 u81 81) u86 86) u90 90),(R u113 Z2956 113),(R Z5954 u68 68),(R (R (R Z915 u81 81) u86 86) u90 90)⟩,⟨Z1389,(R u127 Z3258 127),Z6228,Z1389⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1481,Z3318,(R Z6458 u99 99)⟩,⟨(R Z506 u90 90),(R Z2135 u97 97),Z3813,Z7101⟩,⟨Z719,(R u49 Z2706 49),(R (R (R (R Z5338 u22 22) u26 26) u86 86) u90 90),Z719⟩,⟨(R (R Z1071 u81 81) u86 86),(R u108 Z3116 108),Z6036,(R (R Z1071 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1548 u86 86) u90 90),Z3464,(R (R Z6598 u99 99) u122 122)⟩,⟨(R u79 Z551 79),(R (R Z2319 u46 46) u47 47),(R (R Z4737 u26 26) u90 90),(R Z7234 u46 46)⟩,⟨(R u79 Z751 79),Z2781,(R (R Z5418 u26 26) u90 90),(R u79 Z751 79)⟩,⟨Z1171,(R Z3200 u46 46),Z6112,Z1171⟩⟩,⟨⟨(R u79 Z331 79),Z1655,Z3585,(R Z6710 u122 122)⟩,⟨(R u79 Z645 79),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R (R Z4938 u22 22) u26 26) u86 86) u90 90),(R Z7683 u46 46)⟩,⟨(R u79 Z785 79),(R (R Z2883 u24 24) u40 40),(R (R Z5521 u26 26) u90 90),(R u79 Z785 79)⟩,⟨(R Z1287 u81 81),(R u63 Z3238 63),Z6164,(R Z1287 u81 81)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z1977,Z3735,(R Z6978 u46 46)⟩,⟨Z702,(R u113 Z2530 113),(R (R Z5088 u26 26) u90 90),Z702⟩,⟨(R (R Z941 u17 17) u20 20),(R u42 Z2977 42),(R Z5962 u68 68),(R (R Z941 u17 17) u20 20)⟩,⟨Z1394,(R u127 Z3263 127),Z6242,Z1394⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12952 ok12952)
