import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s26437 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14631067738) (lf 57349) (lf 57349)) (node (lf 1315106069256880132) (lf 9298239996915272777818) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1761481) (lf 11408850982) (lf 1761481) (lf 1761481)) (lf 139105067180221)) (node (node (lf 13624500363) (lf 927825091356885016) (lf 13624500363) (lf 13624500363)) (node (lf 8929061900174174208146) (lf 105015306584114) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1876131) (lf 14093533240) (lf 1876131) (lf 1876131)) (lf 3424537)) (node (node (lf 12013756563) (lf 112162266251308) (lf 12013756563) (lf 12013756563)) (node (lf 1564855) (lf 666609717644263436) (lf 1564855) (lf 1564855)) (lf 139104396091627) (lf 3293515)) (node (node (lf 14698111115) (lf 109963377180726) (lf 14698111115) (lf 14698111115)) (node (lf 59928551710789) (lf 1062930883167944724) (lf 59928551710789) (lf 59928551710789)) (lf 16980549875) (lf 3539321))) (node (node (node (lf 1597575) (lf 1080983768276009050) (lf 1597575) (lf 1597575)) (node (lf 837765199679471754) (lf 945860934504169484) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51133398278219) (lf 1062960569982205990) (lf 51133398278219) (lf 51133398278219)) (lf 115457138689183988937637950)) (node (node (lf 112710479126669) (lf 136349643374616) (lf 112710479126669) (lf 112710479126669)) (node (lf 93696104730989123407855638) (lf 1062954528037240892) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852630117) (lf 129754989428796) (lf 7852630117) (lf 7852630117)) (lf 3260709)) (node (node (lf 86321931657349) (lf 16107044908) (lf 86321931657349) (lf 86321931657349)) (node (lf 125907840344261) (lf 1062926485121449996) (lf 125907840344261) (lf 125907840344261)) (lf 7584211023) (lf 3539287)) (node (node (lf 6936696433977169445004) (lf 113263120072776) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 129756131049612) (lf 134150351650836) (lf 129756131049612) (lf 129756131049612)) (lf 7986667575) (lf 89619861700624))) (node (node (node (lf 10000375941) (lf 1134986279256424464) (lf 10000375941) (lf 10000375941)) (node (lf 11068532865973856010252) (lf 105013293416468) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 68725987057693) (lf 8707746001783609655338) (lf 68725987057693) (lf 68725987057693)) (lf 2105473)) (node (node (lf 11745239183) (lf 112160655638556) (lf 11745239183) (lf 11745239183)) (node (lf 103916399648923) (lf 14966931530) (lf 103916399648923) (lf 103916399648923)) (node (lf 135255904018630) (lf 13288308806) (lf 135255904018630) (lf 135255904018630)) (lf 3162419)) (node (node (lf 10268893319) (lf 1117024657037197356) (lf 10268893319) (lf 10268893319)) (node (lf 8486466154191170060422) (lf 1062926485121597452) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1657395039200723052) (lf 3539297)) (node (node (lf 1319055) (lf 131955220676686) (lf 1319055) (lf 1319055)) (node (lf 12470404365078690807826) (lf 6979780644) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 13872528070710259515448) (lf 102265520603180))) (node (node (node (lf 1646737) (lf 8043699229632225706000) (lf 1646737) (lf 1646737)) (node (lf 16107552912) (lf 778278) (lf 16107552912) (lf 16107552912)) (node (lf 12987084341976450695200) (lf 108863597101106) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3219847)) (node (node (lf 10805715085) (lf 9150566931048665137180) (lf 10805715085) (lf 10805715085)) (node (lf 68723570745373) (lf 115461539463250) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040943819) (lf 1062960569982451786) (lf 16040943819) (lf 16040943819)) (lf 3547567)) (node (node (lf 1253527) (lf 13691682892) (lf 1253527) (lf 1253527)) (node (lf 99740291179273090748661770) (lf 9396092940) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16577880275) (lf 3408241)) (node (node (lf 6509830161) (lf 9150593976835685220424) (lf 6509830161) (lf 6509830161)) (node (lf 16443285653) (lf 111057654333476) (lf 16443285653) (lf 16443285653)) (lf 16846315707) (lf 123157383241824)))) (node (node (node (node (lf 90119) (lf 16107044899) (lf 90119) (lf 90119)) (node (lf 10847144907794593103878) (lf 9298276037806919712880) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15101255833) (lf 458790) (lf 15101255833) (lf 15101255833)) (lf 139104664527037)) (node (node (lf 42333143965709) (lf 95667712540696) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702322573461) (lf 107764957872184) (lf 134702322573461) (lf 134702322573461)) (node (lf 1892515) (lf 16375513144) (lf 1892515) (lf 1892515)) (lf 3391773)) (node (node (lf 1220629) (lf 131953475846188) (lf 1220629) (lf 1220629)) (node (lf 614467) (lf 846753699786424332) (lf 614467) (lf 614467)) (lf 132507057823949) (lf 3457359)) (node (node (lf 51129237020685) (lf 123157516910646) (lf 51129237020685) (lf 51129237020685)) (node (lf 59928551710733) (lf 765693307493105684) (lf 59928551710733) (lf 59928551710733)) (lf 16980582645) (lf 3391869))) (node (node (node (lf 1335443) (lf 85771570872336) (lf 1335443) (lf 1335443)) (node (lf 8633913991695749628042) (lf 1062954524816015372) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 999919527894007962) (lf 16375513126) (lf 999919527894007962) (lf 999919527894007962)) (lf 2105567)) (node (node (lf 918813498284261508) (lf 9150593950447406153752) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135252682399894) (lf 13153894463) (lf 135252682399894) (lf 135252682399894)) (node (lf 7852564517) (lf 108864805060676) (lf 7852564517) (lf 7852564517)) (lf 3211559)) (node (node (lf 10268876933) (lf 1008916274136809516) (lf 10268876933) (lf 10268876933)) (node (lf 8412634141899923931268) (lf 93467883945996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16175194343) (lf 3539291)) (node (node (lf 846763051944411276) (lf 131954818023496) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12322920488879339946054) (lf 6979633188) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 16712130743) (lf 1008895936393117712))) (node (node (node (lf 1171591) (lf 100065222246416) (lf 1171591) (lf 1171591)) (node (lf 11142328850567594852366) (lf 105015977410596) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12839492374438441861148) (lf 11409260586) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8658034801)) (node (node (lf 11745222791) (lf 131951865233436) (lf 11745222791) (lf 11745222791)) (node (lf 102816351084699) (lf 1564764) (lf 102816351084699) (lf 102816351084699)) (node (lf 13282160193960349040712) (lf 945864780378947654) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3424567)) (node (node (lf 14429642899) (lf 900818893198131246) (lf 14429642899) (lf 14429642899)) (node (lf 180324806475844) (lf 8707709956493916209164) (lf 180324806475844) (lf 180324806475844)) (lf 17248952557) (lf 3178857)) (node (node (lf 1564827) (lf 136353804124246) (lf 1564827) (lf 1564827)) (node (lf 16309215443) (lf 1062952873400696868) (lf 16309215443) (lf 16309215443)) (lf 140754200477940) (lf 117658683621420))) (node (node (node (lf 2885787659) (lf 8043708236831480463376) (lf 2885787659) (lf 2885787659)) (node (lf 11289920815357025861650) (lf 882810541734133802) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 140752589668512) (lf 882808885621522488) (lf 140752589668512) (lf 140752589668512)) (lf 3244301)) (node (node (lf 1204243) (lf 9298167905236374257692) (lf 1204243) (lf 1204243)) (node (lf 139100906021045) (lf 12818645084) (lf 139100906021045) (lf 139100906021045)) (node (lf 15772246187) (lf 129756465823826) (lf 15772246187) (lf 15772246187)) (lf 3260741)) (node (node (lf 1319065) (lf 15033860192) (lf 1319065) (lf 1319065)) (node (lf 129206509478091) (lf 945832894541742092) (lf 129206509478091) (lf 129206509478091)) (lf 16309182643) (lf 3506545)) (node (node (lf 15100813465) (lf 8265123241897275113548) (lf 15100813465) (lf 15100813465)) (node (lf 12617996332616565440534) (lf 753700) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 9298289549712696230074) (lf 12483584058)))) (node (node (node (node (lf 1106053) (lf 16644333688) (lf 1106053) (lf 1106053)) (node (lf 58827026571307) (lf 860285394758287372) (lf 58827026571307) (lf 58827026571307)) (node (lf 1843353) (lf 103360267517990) (lf 1843353) (lf 1843353)) (lf 1139548161054703804)) (node (node (lf 81000833945388945089052676) (lf 102264782405656) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134152566751380) (lf 1826872) (lf 134152566751380) (lf 134152566751380)) (node (lf 1990851) (lf 107764756545596) (lf 1990851) (lf 1990851)) (lf 3359007)) (node (node (lf 1243006692703223812) (lf 1116992771199516716) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1663171) (lf 945832893064970252) (lf 1663171) (lf 1663171)) (lf 1135039063399416036) (lf 3227987)) (node (node (lf 85837127663781805736280076) (lf 109963645616186) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 59929625468941) (lf 103364025614356) (lf 59929625468941) (lf 59929625468941)) (lf 16980549861) (lf 3359103))) (node (node (node (lf 2483134469) (lf 9150287701274697891856) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898317) (lf 105013293023252) (lf 33538124898317) (lf 33538124898317)) (node (lf 53332555817037) (lf 93464662835242) (lf 53332555817037) (lf 53332555817037)) (lf 2056415)) (node (node (lf 1171471) (lf 900805692213264412) (lf 1171471) (lf 1171471)) (node (lf 1405189058262908952) (lf 945863686705791044) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 16443547845) (lf 13154189380) (lf 16443547845) (lf 16443547845)) (lf 3309867)) (node (node (lf 12147990677) (lf 963882476215304236) (lf 12147990677) (lf 12147990677)) (node (lf 118211393167559) (lf 97865930522636) (lf 118211393167559) (lf 118211393167559)) (lf 16040943791) (lf 3342685)) (node (node (lf 516129) (lf 117661435084876) (lf 516129) (lf 516129)) (node (lf 113813078204559) (lf 11408850980) (lf 113813078204559) (lf 113813078204559)) (lf 16577781943) (lf 89620667007004))) (node (node (node (lf 13355901063) (lf 119856431841296) (lf 13355901063) (lf 13355901063)) (node (lf 16040452267) (lf 778276) (lf 16040452267) (lf 16040452267)) (node (lf 778319) (lf 945849387216158762) (lf 778319) (lf 778319)) (lf 17249050865)) (node (node (lf 1187857) (lf 9150485866255372320796) (lf 1187857) (lf 1187857)) (node (lf 9224227824150620029098) (lf 852063) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925227) (lf 13556842570) (lf 1925227) (lf 1925227)) (lf 3440955)) (node (node (lf 7896026202252887867526) (lf 112161863598126) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 13490512069) (lf 108861046964236) (lf 13490512069) (lf 13490512069)) (lf 8255348851) (lf 3309929)) (node (node (lf 1826967) (lf 131956428636256) (lf 1826967) (lf 1826967)) (node (lf 1728709) (lf 107758314094628) (lf 1728709) (lf 1728709)) (lf 8255332411) (lf 136350381572140))) (node (node (node (lf 9597722763) (lf 9298275985030361579536) (lf 9597722763) (lf 9597722763)) (node (lf 102816485367955) (lf 945860936517435434) (lf 102816485367955) (lf 102816485367955)) (node (lf 876647) (lf 909834881834975288) (lf 876647) (lf 876647)) (lf 3408145)) (node (node (lf 5570207763) (lf 11677319212) (lf 5570207763) (lf 5570207763)) (node (lf 138551150198964) (lf 1099008064269221996) (lf 138551150198964) (lf 138551150198964)) (node (lf 68727060930637) (lf 16375513180) (lf 68727060930637) (lf 68727060930637)) (lf 3293511)) (node (node (lf 6107389979) (lf 918844287226576968) (lf 6107389979) (lf 6107389979)) (node (lf 120410416439435) (lf 1098955282677727244) (lf 120410416439435) (lf 120410416439435)) (lf 13724936103172250681444) (lf 3277173)) (node (node (lf 319523) (lf 9298276018015710412876) (lf 319523) (lf 319523)) (node (lf 14430134423) (lf 115455700910116) (lf 14430134423) (lf 14430134423)) (lf 68727329366077) (lf 13423108168)))) (node (node (node (node (lf 1597573) (lf 1080973872671359048) (lf 1597573) (lf 1597573)) (node (lf 90068884532266470469812234) (lf 882810539720867852) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16711950537) (lf 1062957271447273510) (lf 16711950537) (lf 16711950537)) (lf 1056863)) (node (node (lf 112709673787531) (lf 117657945423896) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339772796967) (lf 882810542942093372) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315726437) (lf 909830484996472892) (lf 7315726437) (lf 7315726437)) (lf 3522847)) (node (node (lf 99516071190675) (lf 13690830892) (lf 99516071190675) (lf 99516071190675)) (node (lf 97926681079912863791333380) (lf 765688905285812236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1135039063399366860) (lf 3359063)) (node (node (lf 88521223348365) (lf 136351925076026) (lf 88521223348365) (lf 88521223348365)) (node (lf 130305886822541) (lf 115458653700116) (lf 130305886822541) (lf 130305886822541)) (lf 9298276040563618513076) (lf 3473791))) (node (node (node (lf 4630814725) (lf 9664036880) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723173) (lf 9932890132) (lf 59927477723173) (lf 59927477723173)) (node (lf 51133398229021) (lf 846770195413827626) (lf 51133398229021) (lf 51133398229021)) (lf 2023615)) (node (node (lf 5301739535) (lf 100066027552796) (lf 5301739535) (lf 5301739535)) (node (lf 94902964506261946789871642) (lf 1062957277017636932) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7047274535) (lf 1098986069003403332) (lf 7047274535) (lf 7047274535)) (lf 3408175)) (node (node (lf 3691192343) (lf 1117005965339246636) (lf 3691192343) (lf 3691192343)) (node (lf 127007486173319) (lf 9395699724) (lf 127007486173319) (lf 127007486173319)) (lf 8855513644349823500462) (lf 3440993)) (node (node (lf 778255) (lf 136353133035596) (lf 778255) (lf 778255)) (node (lf 1071978770998018190) (lf 103358120001572) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 66528440393785) (lf 981874339434151964))) (node (node (node (lf 1187973) (lf 138548129792016) (lf 1187973) (lf 1187973)) (node (lf 1433745) (lf 129755190755364) (lf 1433745) (lf 1433745)) (node (lf 1827023) (lf 1098971775352242218) (lf 1827023) (lf 1827023)) (lf 17248952545)) (node (node (lf 149535729000462) (lf 8855364982673246896156) (lf 149535729000462) (lf 149535729000462)) (node (lf 1548349) (lf 15839518828) (lf 1548349) (lf 1548349)) (node (lf 16040960235) (lf 9002956974950468698186) (lf 16040960235) (lf 16040960235)) (lf 3178813)) (node (node (lf 10330428900450345598996) (lf 12215287862) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 50033081294923) (lf 909804096717406220) (lf 50033081294923) (lf 50033081294923)) (lf 16577896691) (lf 3244397)) (node (node (lf 2214830097) (lf 138554572243056) (lf 2214830097) (lf 2214830097)) (node (lf 16443400341) (lf 13288128548) (lf 16443400341) (lf 16443400341)) (lf 16980599019) (lf 1474595))) (node (node (node (lf 11476787339) (lf 98966247407640) (lf 11476787339) (lf 11476787339)) (node (lf 133602945163411) (lf 882810542271004722) (lf 133602945163411) (lf 133602945163411)) (node (lf 1892581) (lf 1098986069003108408) (lf 1892581) (lf 1892581)) (lf 3178773)) (node (node (lf 12013707411) (lf 100067638165548) (lf 12013707411) (lf 12013707411)) (node (lf 516155) (lf 7453151215494289850380) (lf 516155) (lf 516155)) (node (lf 110016824881924623630630988) (lf 1098993765584797778) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3490121)) (node (node (lf 14698127515) (lf 927853685504589900) (lf 14698127515) (lf 14698127515)) (node (lf 8634058123378647646346) (lf 81367618846740) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1675407238955417700) (lf 3375481)) (node (node (lf 1466531) (lf 9298276019115222040654) (lf 1466531) (lf 1466531)) (node (lf 135804116164807) (lf 134148203970596) (lf 135804116164807) (lf 135804116164807)) (lf 114852675792889672658419772) (lf 13825761358))))) (node (node (node (node (node (lf 90117) (lf 14631329882) (lf 90117) (lf 90117)) (node (lf 10773348923200854310916) (lf 9298276025712291807322) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 2040023) (lf 1062942977795899430) (lf 2040023) (lf 2040023)) (lf 141304224719085)) (node (node (lf 7453250302387237781643) (lf 981868287690637336) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929061901273685835922) (lf 1062972119552196658) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1925351) (lf 753720) (lf 1925351) (lf 1925351)) (lf 3490073)) (node (node (lf 14161240211) (lf 113261777895468) (lf 14161240211) (lf 14161240211)) (node (lf 1564847) (lf 76968364376076) (lf 1564847) (lf 1564847)) (lf 132507057873101) (lf 3359055)) (node (node (lf 14698373275) (lf 112162400469046) (lf 14698373275) (lf 14698373275)) (node (lf 42336231399437) (lf 81367618863124) (lf 42336231399437) (lf 42336231399437)) (lf 139104664576181) (lf 3187075))) (node (node (node (lf 1204363) (lf 1080987066810892384) (lf 1204363) (lf 1204363)) (node (lf 1053944579064422562) (lf 1004418175020449804) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 104576584825608357357895706) (lf 753702) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105595)) (node (node (lf 112710479093893) (lf 138548666662936) (lf 112710479093893) (lf 112710479093893)) (node (lf 104465887019158) (lf 1098983325056270396) (lf 104465887019158) (lf 104465887019158)) (node (lf 7315693637) (lf 134153036005436) (lf 7315693637) (lf 7315693637)) (lf 3309861)) (node (node (lf 99516339658901) (lf 16643981356) (lf 99516339658901) (lf 99516339658901)) (node (lf 15369576645) (lf 6567806579146423091212) (lf 15369576645) (lf 15369576645)) (lf 7584210991) (lf 3359067)) (node (node (lf 720662262378037388) (lf 117661166649416) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1062962225558880396) (lf 1062930883168501780) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16712130803) (lf 10939924496))) (node (node (node (lf 13221601413) (lf 12080775184) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 1062954525352886292) (lf 1433647) (lf 1433647)) (node (lf 68725718491165) (lf 108863060230186) (lf 68725718491165) (lf 68725718491165)) (lf 8658067577)) (node (node (lf 13892722831) (lf 113260167282716) (lf 13892722831) (lf 13892722831)) (node (lf 138001394393267) (lf 1098989372571549770) (lf 138001394393267) (lf 138001394393267)) (node (lf 66528037642313) (lf 13288407110) (lf 66528037642313) (lf 66528037642313)) (lf 3195187)) (node (node (lf 12282175639) (lf 1135039055815114796) (lf 12282175639) (lf 12282175639)) (node (lf 8486466157489704943750) (lf 1098955282677432332) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1657395039200723048) (lf 3162467)) (node (node (lf 1564833) (lf 136353267253326) (lf 1564833) (lf 1564833)) (node (lf 12470512451469747699730) (lf 129749620293668) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 13872528070710259417144) (lf 1335340))) (node (node (node (lf 1646745) (lf 8265060158517142978576) (lf 1646745) (lf 1646745)) (node (lf 1466419) (lf 1826854) (lf 1466419) (lf 1466419)) (node (lf 12987084341976450695200) (lf 11946229810) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3285391)) (node (node (lf 1187981) (lf 9298140883638609985564) (lf 1187981) (lf 1187981)) (node (lf 1423171021246398492) (lf 115461539561554) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 16040943787) (lf 1098989367538286666) (lf 16040943787) (lf 16040943787)) (lf 3178821)) (node (node (lf 10805780629) (lf 13825900622) (lf 10805780629) (lf 10805780629)) (node (lf 99740291233316286277107722) (lf 129751768203276) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16577880243) (lf 3441009)) (node (node (lf 10805813401) (lf 9150666034429723279432) (lf 10805813401) (lf 10805813401)) (node (lf 134154513055892) (lf 1062960569982205988) (lf 134154513055892) (lf 134154513055892)) (lf 16846250203) (lf 131953476264048)))) (node (node (node (node (lf 155655) (lf 16107462768) (lf 155655) (lf 155655)) (node (lf 10847144912192639614982) (lf 860268902083624972) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16711868569) (lf 115454224302118) (lf 16711868569) (lf 16711868569)) (lf 1153060609606975724)) (node (node (lf 42334217707533) (lf 12080840728) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702859460757) (lf 122608700391480) (lf 134702859460757) (lf 134702859460757)) (node (lf 1990891) (lf 129749620588600) (lf 1990891) (lf 1990891)) (lf 3473693)) (node (node (lf 10182728842672787832836) (lf 138550545711148) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 680003) (lf 882782497342259212) (lf 680003) (lf 680003)) (lf 139104396091597) (lf 3490127)) (node (node (lf 51131384569877) (lf 131953610063926) (lf 51131384569877) (lf 51131384569877)) (node (lf 59929625468997) (lf 846758097833099284) (lf 59929625468997) (lf 59929625468997)) (lf 139104933028021) (lf 3416479))) (node (node (node (lf 1597587) (lf 7379400270195359711248) (lf 1597587) (lf 1597587)) (node (lf 33538124898341) (lf 1098983321835044876) (lf 33538124898341) (lf 33538124898341)) (node (lf 1126021967331868826) (lf 97867943788586) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 2105535)) (node (node (lf 918820095555379338) (lf 9298275989428408090648) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 66524279136281) (lf 13154902084) (lf 66524279136281) (lf 66524279136281)) (node (lf 6778560549) (lf 111063828348996) (lf 6778560549) (lf 6778560549)) (lf 3309863)) (node (node (lf 12147957909) (lf 1117002666804314156) (lf 12147957909) (lf 12147957909)) (node (lf 1630279) (lf 765688909446594572) (lf 1630279) (lf 1630279)) (lf 16175194319) (lf 3178845)) (node (node (lf 846764701413179532) (lf 136352864600136) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12322920488879339945998) (lf 129749620146212) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16577880279) (lf 89620398571544))) (node (node (node (lf 1237127) (lf 109960827043856) (lf 1237127) (lf 1237127)) (node (lf 11142328850567594819598) (lf 122608700391460) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 794719) (lf 11409358890) (lf 794719) (lf 794719)) (lf 8658034785)) (node (node (lf 13892706439) (lf 136349911810076) (lf 13892706439) (lf 13892706439)) (node (lf 138001260109995) (lf 778332) (lf 138001260109995) (lf 138001260109995)) (node (lf 13282196222757368004680) (lf 108858631225414) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3277113)) (node (node (lf 12282159239) (lf 918833291707645998) (lf 12282159239) (lf 12282159239)) (node (lf 180326886875206) (lf 9002857861673805905932) (lf 180326886875206) (lf 180326886875206)) (lf 140753663541484) (lf 3211625)) (node (node (lf 1826971) (lf 123159932829786) (lf 1826971) (lf 1826971)) (node (lf 16309248211) (lf 1098981670956531748) (lf 16309248211) (lf 16309248211)) (lf 2056315) (lf 119857706909740))) (node (node (node (lf 5033271307) (lf 8265069165716397735952) (lf 5033271307) (lf 5033271307)) (node (lf 102816619602099) (lf 11409023018) (lf 102816619602099) (lf 102816619602099)) (node (lf 843877) (lf 12616958008) (lf 843877) (lf 843877)) (lf 3293453)) (node (node (lf 1543675923) (lf 9298239962830412316700) (lf 1543675923) (lf 1543675923)) (node (lf 139100906021021) (lf 134153237332060) (lf 139100906021021) (lf 139100906021021)) (node (lf 9224444023324234301610) (lf 134154512400466) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293509)) (node (node (lf 1269787) (lf 16107602032) (lf 1269787) (lf 1269787)) (node (lf 113813212455051) (lf 9002956940865608237068) (lf 113813212455051) (lf 113813212455051)) (lf 9224480056519836713138) (lf 3539313)) (node (node (lf 15100813457) (lf 9298140910026889052236) (lf 15100813457) (lf 15100813457)) (node (lf 12618104422856248672278) (lf 852004) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2072701) (lf 13087752250)))) (node (node (node (node (lf 1138821) (lf 16644595832) (lf 1138821) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 1004400582834143244) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 2040009) (lf 1062952873400696870) (lf 2040009) (lf 2040009)) (lf 1153060609204256956)) (node (node (lf 81000834017446539126980612) (lf 109961363914776) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1098981675319574676) (lf 115461539381304) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1990819) (lf 882808887232200764) (lf 1990819) (lf 1990819)) (lf 3408159)) (node (node (lf 1243008891726479364) (lf 1135007169977434156) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1728707) (lf 76971988254732) (lf 1728707) (lf 1728707)) (lf 1080994218402152652) (lf 3277139)) (node (node (lf 86322065875085) (lf 112162668904506) (lf 86322065875085) (lf 86322065875085)) (node (lf 130305886871749) (lf 107762072190996) (lf 130305886871749) (lf 130305886871749)) (lf 139104664461493) (lf 3383707))) (node (node (node (lf 4630618117) (lf 9297861653864642740240) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723179) (lf 882810540257738772) (lf 59927477723179) (lf 59927477723179)) (node (lf 68725987057755) (lf 1062942977796014122) (lf 68725987057755) (lf 68725987057755)) (lf 2056383)) (node (node (lf 1140973579) (lf 8855220867485170778140) (lf 1140973579) (lf 1140973579)) (node (lf 1531963) (lf 1004418178778546244) (lf 1531963) (lf 1531963)) (node (lf 134156258156740) (lf 129755526299716) (lf 134156258156740) (lf 134156258156740)) (lf 3391789)) (node (node (lf 12147925125) (lf 1080976068271767596) (lf 12147925125) (lf 12147925125)) (node (lf 127007486189767) (lf 846753699786588172) (lf 127007486189767) (lf 127007486189767)) (lf 16040911055) (lf 3318163)) (node (node (lf 778273) (lf 119860458373196) (lf 778273) (lf 778273)) (node (lf 1071978770998051014) (lf 93464662720548) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16577650871) (lf 98966986522652))) (node (node (node (lf 1187975) (lf 123154966773776) (lf 1187975) (lf 1187975)) (node (lf 16040452239) (lf 1826852) (lf 16040452239) (lf 16040452239)) (node (lf 1843423) (lf 93465468436522) (lf 1843423) (lf 1843423)) (lf 17249050849)) (node (node (lf 1224996691971784716) (lf 8043699236229295472668) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9224227824150620029082) (lf 1826920) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315742795) (lf 129755928952906) (lf 7315742795) (lf 7315742795)) (lf 3473723)) (node (node (lf 1253401) (lf 123156980039726) (lf 1253401) (lf 1253401)) (node (lf 1646791) (lf 891789699013197836) (lf 1646791) (lf 1646791)) (lf 7852679251) (lf 3342697)) (node (node (lf 1564815) (lf 136354475212896) (lf 1564815) (lf 1564815)) (node (lf 2007251) (lf 107759119400996) (lf 2007251) (lf 2007251)) (lf 8255266875) (lf 136352529055788))) (node (node (node (lf 10403029131) (lf 85772107743256) (lf 10403029131) (lf 10403029131)) (node (lf 133603213615283) (lf 105014769713194) (lf 133603213615283) (lf 133603213615283)) (node (lf 942183) (lf 13153894456) (lf 942183) (lf 942183)) (lf 3457297)) (node (node (lf 5570453523) (lf 927837185984806956) (lf 5570453523) (lf 5570453523)) (node (lf 138551150198940) (lf 666609713080860684) (lf 138551150198940) (lf 138551150198940)) (node (lf 68727060930605) (lf 15838576744) (lf 68727060930605) (lf 68727060930605)) (lf 3375433)) (node (node (lf 10537361555) (lf 927851486481334344) (lf 10537361555) (lf 10537361555)) (node (lf 8634058124478226456770) (lf 1062926485121990668) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 13724936103172250681444) (lf 3309941)) (node (node (lf 352291) (lf 8265105228598277226574) (lf 352291) (lf 352291)) (node (lf 16577650887) (lf 1098993765584617508) (lf 16577650887) (lf 16577650887)) (lf 68727329235005) (lf 13423370312)))) (node (node (node (node (lf 1138823) (lf 1080976071694614604) (lf 1138823) (lf 1138823)) (node (lf 102816082649227) (lf 12818939916) (lf 102816082649227) (lf 102816082649227)) (node (lf 16711950489) (lf 13288128550) (lf 16711950489) (lf 16711950489)) (lf 1007727)) (node (node (lf 112710479093899) (lf 119856968712216) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424767508519) (lf 12819333180) (lf 65424767508519) (lf 65424767508519)) (node (lf 7852597349) (lf 115461338054716) (lf 7852597349) (lf 7852597349)) (lf 3178789)) (node (node (lf 10268876947) (lf 13825065004) (lf 10268876947) (lf 10268876947)) (node (lf 11953940559313576148996) (lf 76969572352012) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1957999) (lf 3408215)) (node (node (lf 103914654638229) (lf 138550948364346) (lf 103914654638229) (lf 103914654638229)) (node (lf 129756131049668) (lf 9932865556) (lf 129756131049668) (lf 129756131049668)) (lf 2023543) (lf 3506559))) (node (node (node (lf 1155205) (lf 900799095143497744) (lf 1155205) (lf 1155205)) (node (lf 59926403915789) (lf 14966489108) (lf 59926403915789) (lf 59926403915789)) (node (lf 68725718605853) (lf 8707709972986590625834) (lf 68725718605853) (lf 68725718605853)) (lf 1958111)) (node (node (lf 5301985295) (lf 8855256896282189807644) (lf 5301985295) (lf 5301985295)) (node (lf 94905178124558541550665754) (lf 1098986074036666436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6912794663) (lf 111063962566726) (lf 6912794663) (lf 6912794663)) (lf 3457327)) (node (node (lf 5838675991) (lf 1135020364117164076) (lf 5838675991) (lf 5838675991)) (node (lf 8486466157489772093634) (lf 945832893065134092) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1974385) (lf 3473761)) (node (node (lf 86441664369572614215221262) (lf 138552156323916) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8781650092016033906830) (lf 107756703383588) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 70926621122617) (lf 1008895937198424092))) (node (node (node (lf 1253509) (lf 7527172381168909221904) (lf 1253509) (lf 1253509)) (node (lf 1974447) (lf 134155384815652) (lf 1974447) (lf 1974447)) (node (lf 1843297) (lf 11945836594) (lf 1843297) (lf 1843297)) (lf 1157563659344281824)) (node (node (lf 149535729000460) (lf 8855401011470265925660) (lf 149535729000460) (lf 149535729000460)) (node (lf 33539064438813) (lf 16376127604) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846266603) (lf 111057654480970) (lf 16846266603) (lf 16846266603)) (lf 3244349)) (node (node (lf 1261038684137005078) (lf 12483723322) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 58829979623499) (lf 9002920912068589207564) (lf 58829979623499) (lf 58829979623499)) (lf 16846332147) (lf 3342701)) (node (node (lf 6509830173) (lf 138555109113976) (lf 6509830173) (lf 6509830173)) (node (lf 2007237) (lf 1062958370958917668) (lf 2007237) (lf 2007237)) (lf 16980599003) (lf 1474723))) (node (node (node (lf 13624270987) (lf 10200907800) (lf 13624270987) (lf 13624270987)) (node (lf 6863008549520194945170) (lf 1004410480989077554) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1925349) (lf 13288128568) (lf 1925349) (lf 1925349)) (lf 3277077)) (node (node (lf 14161191059) (lf 102266661453868) (lf 14161191059) (lf 14161191059)) (node (lf 516151) (lf 81373255860236) (lf 516151) (lf 516151)) (node (lf 110016824881924623630630956) (lf 129749620686940) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3162443)) (node (node (lf 12550627475) (lf 963882482523619404) (lf 12550627475) (lf 12550627475)) (node (lf 8634058124478159274122) (lf 882786895388770324) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1675407239156768868) (lf 3424633)) (node (node (lf 1315075282931302404) (lf 8855446081551400173658) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 118211661586583) (lf 129749620686884) (lf 118211661586583) (lf 118211661586583)) (lf 114852675792889672121417788) (lf 13826023502))))) (node (node (node (node (node (lf 155653) (lf 15033720928) (lf 155653) (lf 155653)) (node (lf 56628540203047) (lf 9298240000213807661152) (lf 56628540203047) (lf 56628540203047)) (node (lf 1761433) (lf 108856349229094) (lf 1761433) (lf 1761433)) (lf 141304224719037)) (node (node (lf 1155085) (lf 1116976278525018136) (lf 1155085) (lf 1155085)) (node (lf 103915996995733) (lf 1098983324385181746) (lf 103915996995733) (lf 103915996995733)) (node (lf 1990887) (lf 852024) (lf 1990887) (lf 1990887)) (lf 3522841)) (node (node (lf 14161436819) (lf 117659824472108) (lf 14161436819) (lf 14161436819)) (node (lf 565315) (lf 765688905285795852) (lf 565315) (lf 565315)) (lf 139104127639757) (lf 3408207)) (node (node (lf 1286173) (lf 113261912113206) (lf 1286173) (lf 1286173)) (node (lf 59929625469003) (lf 9932423188) (lf 59929625469003) (lf 59929625469003)) (lf 16443662517) (lf 3219847))) (node (node (node (lf 1335435) (lf 83572547584016) (lf 1335435) (lf 1335435)) (node (lf 1053937981793255562) (lf 105012756447244) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 138003407855819) (lf 852006) (lf 138003407855819) (lf 138003407855819)) (lf 2105591)) (node (node (lf 702640716170477700) (lf 8855337958876459368472) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135252682399922) (lf 1004411581708681284) (lf 135252682399922) (lf 135252682399922)) (node (lf 7315693605) (lf 1062952873401057340) (lf 7315693605) (lf 7315693605)) (lf 3326245)) (node (node (lf 10537345173) (lf 16912449580) (lf 10537345173) (lf 10537345173)) (node (lf 15369609413) (lf 765688906225369100) (lf 15369609413) (lf 15369609413)) (lf 7449731119) (lf 3391835)) (node (node (lf 846764701413228692) (lf 119860189937736) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 129756131000460) (lf 93461307244580) (lf 129756131000460) (lf 129756131000460)) (lf 16712130791) (lf 13087408144))) (node (node (node (lf 1105927) (lf 900818891184865296) (lf 1105927) (lf 1105927)) (node (lf 61026049810471) (lf 1098983322371915796) (lf 61026049810471) (lf 61026049810471)) (node (lf 12839492374438441861196) (lf 111062083518506) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 8658067569)) (node (node (lf 11745222795) (lf 119857237147676) (lf 11745222795) (lf 11745222795)) (node (lf 103916399583387) (lf 14094426194) (lf 103916399583387) (lf 103916399583387)) (node (lf 108807751488355205487820872) (lf 129755660517446) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3277107)) (node (node (lf 14429659287) (lf 1135043453861691436) (lf 14429659287) (lf 14429659287)) (node (lf 1646665) (lf 103363488743436) (lf 1646665) (lf 1646665)) (lf 1657395039200706664) (lf 3228003)) (node (node (lf 1269911) (lf 123159664394326) (lf 1269911) (lf 1269911)) (node (lf 12470512453668770955282) (lf 12616957988) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 16712130805) (lf 1597484))) (node (node (node (lf 900803498022584452) (lf 9150503874056812068880) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 11289668611578869858322) (lf 105014769418282) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1585337444088922144) (lf 134152364916786) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3318163)) (node (node (lf 10805715085) (lf 8855446047466539712540) (lf 10805715085) (lf 10805715085)) (node (lf 11658900734477227884572) (lf 1062972121699680338) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16846250187) (lf 14093615186) (lf 16846250187) (lf 16846250187)) (lf 3195205)) (node (node (lf 10805780629) (lf 14362771542) (lf 10805780629) (lf 10805780629)) (node (lf 99740291233317385788735498) (lf 134149814779916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16846315731) (lf 3457393)) (node (node (lf 10805813393) (lf 9298239987019668127816) (lf 10805813393) (lf 10805813393)) (node (lf 1761367) (lf 1098989367538040868) (lf 1761367) (lf 1761367)) (lf 16846250171) (lf 12215148598)))) (node (node (node (node (lf 155659) (lf 16107044931) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 105012755988492) (lf 1400875) (lf 1400875)) (node (lf 1843401) (lf 6174474278) (lf 1843401) (lf 1843401)) (lf 1153060609606975676)) (node (node (lf 42334217805837) (lf 918833290231250968) (lf 42334217805837) (lf 42334217805837)) (node (lf 103366241173652) (lf 1564728) (lf 103366241173652) (lf 103366241173652)) (node (lf 1925315) (lf 129749620686904) (lf 1925315) (lf 1925315)) (lf 3490077)) (node (node (lf 10182728842672787832836) (lf 12214255660) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1614019) (lf 909804095509135372) (lf 1614019) (lf 1614019)) (lf 139104127590605) (lf 3539279)) (node (node (lf 51131384569869) (lf 138550679928886) (lf 51131384569869) (lf 51131384569869)) (node (lf 51132458639373) (lf 9932570644) (lf 51132458639373) (lf 51132458639373)) (lf 136905641205941) (lf 3506557))) (node (node (node (lf 7158066364012550996100) (lf 7526974222785304559632) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 105013292859412) (lf 24741897609229) (lf 24741897609229)) (node (lf 1126021967331803290) (lf 846770192461004842) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 2056439)) (node (node (lf 918820095354028164) (lf 98966515843100) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 171527639580696) (lf 13154115652) (lf 171527639580696) (lf 171527639580696)) (node (lf 16443613413) (lf 115461874925636) (lf 16443613413) (lf 16443613413)) (lf 3326247)) (node (node (lf 99516339626117) (lf 1135017065582231596) (lf 99516339626117) (lf 99516339626117)) (node (lf 47834058006599) (lf 9002776796880513089548) (lf 47834058006599) (lf 47834058006599)) (lf 16175194287) (lf 3244381)) (node (node (lf 270359) (lf 138551887888456) (lf 270359) (lf 270359)) (node (lf 12322920488879339913230) (lf 93462246801444) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16577880247) (lf 10939990040))) (node (node (node (lf 1630343) (lf 112159850332176) (lf 1630343) (lf 1630343)) (node (lf 91277957943849737030778894) (lf 122608834625572) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 778331) (lf 129753781469226) (lf 778331) (lf 778331)) (lf 8657969249)) (node (node (lf 13892968591) (lf 138548935098396) (lf 13892968591) (lf 13892968591)) (node (lf 138001260044443) (lf 1826908) (lf 138001260044443) (lf 138001260044443)) (node (lf 13282196226605860044872) (lf 115462277578826) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3359035)) (node (node (lf 14429642887) (lf 100067235512366) (lf 14429642887) (lf 14429642887)) (node (lf 180326886875204) (lf 107761535320076) (lf 180326886875204) (lf 180326886875204)) (lf 1990771) (lf 3228009)) (node (node (lf 1237135) (lf 131956025983066) (lf 1237135) (lf 1237135)) (node (lf 14698569875) (lf 909834881834975268) (lf 14698569875) (lf 14698569875)) (lf 8389615707) (lf 123156241842220))) (node (node (node (lf 2885902347) (lf 8265123208911926280208) (lf 2885902347) (lf 2885902347)) (node (lf 100617462112403) (lf 12819185706) (lf 100617462112403) (lf 100617462112403)) (node (lf 876645) (lf 103360267518008) (lf 876645) (lf 876645)) (lf 3326221)) (node (node (lf 1812111379) (lf 9298275991627431346204) (lf 1812111379) (lf 1812111379)) (node (lf 139100905971869) (lf 129755190755432) (lf 139100905971869) (lf 139100905971869)) (node (lf 1941613) (lf 852060) (lf 1941613) (lf 1941613)) (lf 3342661)) (node (node (lf 3959660571) (lf 16644472952) (lf 3959660571) (lf 3959660571)) (node (lf 129207314784459) (lf 76972794019852) (lf 129207314784459) (lf 129207314784459)) (lf 2007157) (lf 3178869)) (node (node (lf 1008894837687255184) (lf 9298167931624653324364) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 12618104422856248573974) (lf 15838576676) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 68727732084845) (lf 918836589504331834)))) (node (node (node (node (lf 1204357) (lf 16912769148) (lf 1204357) (lf 1204357)) (node (lf 90068884532267570048622626) (lf 105012756152332) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1646745) (lf 909834881834975270) (lf 1646745) (lf 1646745)) (lf 1056891)) (node (node (lf 81000834017453136196747268) (lf 112160387203096) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 134153036538004) (lf 12818546744) (lf 134153036538004) (lf 134153036538004)) (node (lf 8929278100447367282850) (lf 8707746011679214305340) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473695)) (node (node (lf 1243008891927830532) (lf 12482723884) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1613893) (lf 76972793561100) (lf 1613893) (lf 1613893)) (lf 1135039063399416012) (lf 3293523)) (node (node (lf 103914386186389) (lf 123157785346106) (lf 103914386186389) (lf 103914386186389)) (node (lf 112713566560397) (lf 108861583835156) (lf 112713566560397) (lf 112713566560397)) (lf 16980549813) (lf 3408255))) (node (node (node (lf 2483200005) (lf 783705503087034384) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964941) (lf 909832138022010900) (lf 59926403964941) (lf 59926403964941)) (node (lf 53332555816989) (lf 103365502009386) (lf 53332555816989) (lf 53332555816989)) (lf 2023663)) (node (node (lf 1140973575) (lf 12080873500) (lf 1140973575) (lf 1140973575)) (node (lf 33539064487979) (lf 107764958068804) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892455) (lf 134153572876356) (lf 1892455) (lf 1892455)) (lf 3522861)) (node (node (lf 6641530511650192507012) (lf 1117004865827602476) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 113812943986823) (lf 882782497342423052) (lf 113812943986823) (lf 113812943986823)) (lf 16040911023) (lf 3375457)) (node (node (lf 221199) (lf 123158993305676) (lf 221199) (lf 221199)) (node (lf 999912930287337614) (lf 93465468026916) (lf 999912930287337614) (lf 999912930287337614)) (lf 9150697582724241866934) (lf 10940022812))) (node (node (node (lf 1253511) (lf 131951059927056) (lf 1253511) (lf 1253511)) (node (lf 131403384971407) (lf 122609640030244) (lf 131403384971407) (lf 131403384971407)) (node (lf 1827035) (lf 1062942977796309034) (lf 1827035) (lf 1827035)) (lf 17249018097)) (node (node (lf 149534722342924) (lf 8265060165114212745244) (lf 149534722342924) (lf 149534722342924)) (node (lf 9224227824150619963546) (lf 15839256684) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315742763) (lf 134153975529546) (lf 7315742763) (lf 7315742763)) (lf 3506491)) (node (node (lf 31337759301653) (lf 131953073193006) (lf 31337759301653) (lf 31337759301653)) (node (lf 1646789) (lf 111060070252556) (lf 1646789) (lf 1646789)) (lf 7852679219) (lf 3178861)) (node (node (lf 8191210140627507527822) (lf 138553498501216) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728661) (lf 1062957271447273508) (lf 1728661) (lf 1728661)) (lf 8255135803) (lf 11678277678))) (node (node (node (lf 11476770955) (lf 9150287705672744402968) (lf 11476770955) (lf 11476770955)) (node (lf 102816619585683) (lf 105015306289202) (lf 102816619585683) (lf 102816619585683)) (node (lf 942187) (lf 107758314094648) (lf 942187) (lf 942187)) (lf 3490065)) (node (node (lf 10134659219) (lf 1008901980485435436) (lf 10134659219) (lf 10134659219)) (node (lf 1135011022429913244) (lf 666609714423037964) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 62129722466349) (lf 16375513192) (lf 62129722466349) (lf 62129722466349)) (lf 3424585)) (node (node (lf 10537361547) (lf 1008916279774150728) (lf 10537361547) (lf 10537361547)) (node (lf 8043708269824413548682) (lf 1098955282677825548) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1675407239156768882) (lf 3342709)) (node (node (lf 417827) (lf 8855419053356566134862) (lf 417827) (lf 417827)) (node (lf 14430036119) (lf 6980075556) (lf 14430036119) (lf 14430036119)) (lf 68726792364093) (lf 13691543628)))) (node (node (node (node (lf 1204359) (lf 1008919577168183374) (lf 1204359) (lf 1204359)) (node (lf 129205167055019) (lf 9396019212) (lf 129205167055019) (lf 129205167055019)) (node (lf 1117015867253129368) (lf 1062958370958917670) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 974959)) (node (node (lf 86321394720901) (lf 123155503644696) (lf 86321394720901) (lf 86321394720901)) (node (lf 30239992635415) (lf 1004418178241675324) (lf 30239992635415) (lf 30239992635415)) (node (lf 7047258181) (lf 12617220156) (lf 7047258181) (lf 7047258181)) (lf 3195173)) (node (node (lf 10537312403) (lf 14362001452) (lf 10537312403) (lf 10537312403)) (node (lf 11953940561512599404548) (lf 846753699786440716) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 7584211051) (lf 3424599)) (node (node (lf 103914654638221) (lf 9150566947541339553850) (lf 103914654638221) (lf 103914654638221)) (node (lf 112713499443340) (lf 9932963860) (lf 112713499443340) (lf 112713499443340)) (lf 8121147479) (lf 3539327))) (node (node (node (lf 1220741) (lf 927820693310373904) (lf 1220741) (lf 1220741)) (node (lf 59927477723149) (lf 945860935041040404) (lf 59927477723149) (lf 59927477723149)) (node (lf 68725987057741) (lf 9002857878166480322602) (lf 68725987057741) (lf 68725987057741)) (lf 1958079)) (node (node (lf 9731956875) (lf 102265050841116) (lf 9731956875) (lf 9731956875)) (node (lf 94905178124558541550600218) (lf 1099000917779185732) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040911047) (lf 909835983359918150) (lf 16040911047) (lf 16040911047)) (lf 3506479)) (node (node (lf 5838921751) (lf 1117010363385823276) (lf 5838921751) (lf 5838921751)) (node (lf 7896134315035445444742) (lf 76971988418572) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13577380161132323242088) (lf 3490145)) (node (node (lf 1319067) (lf 119860592590926) (lf 1319067) (lf 1319067)) (node (lf 1728595) (lf 458788) (lf 1728595) (lf 1728595)) (lf 66528306077753) (lf 1080953531236483100))) (node (node (node (lf 1646725) (lf 8855337954478412857360) (lf 1646725) (lf 1646725)) (node (lf 16174669969) (lf 122608834625574) (lf 16174669969) (lf 16174669969)) (node (lf 1585337444088922204) (lf 846774592655032370) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3162371)) (node (node (lf 9731956877) (lf 8265123215508996046876) (lf 9731956877) (lf 9731956877)) (node (lf 68723570860077) (lf 16375513183) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906726091) (lf 1062960569982353482) (lf 15906726091) (lf 15906726091)) (lf 3277117)) (node (node (lf 10268893333) (lf 918836590645182522) (lf 10268893333) (lf 10268893333)) (node (lf 99740291233317385855918146) (lf 115458116829196) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 16443662547) (lf 3285391)) (node (node (lf 2214797329) (lf 8855401035659521736776) (lf 2214797329) (lf 2214797329)) (node (lf 1613973) (lf 13556596772) (lf 1613973) (lf 1613973)) (lf 16980598971) (lf 1597620))) (node (node (node (lf 11476885643) (lf 900803493190008856) (lf 11476885643) (lf 11476885643)) (node (lf 8929061901273753084066) (lf 945860937054306354) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1990885) (lf 13556596792) (lf 1990885) (lf 1990885)) (lf 3293461)) (node (node (lf 12013723795) (lf 1474604) (lf 12013723795) (lf 12013723795)) (node (lf 516143) (lf 7748299120674179547148) (lf 516143) (lf 516143)) (node (lf 110016382146554406048989228) (lf 134148204068956) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3244363)) (node (node (lf 14698111123) (lf 1080976072835465292) (lf 14698111123) (lf 14698111123)) (node (lf 1679437) (lf 9932406804) (lf 1679437) (lf 1679437)) (lf 139104933028083) (lf 3449251)) (node (node (lf 1315106069726666786) (lf 9150593986731289870426) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 9076798001593970114710) (lf 134148204068900) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139105067245805) (lf 14362632278))))) (node (node (node (node (node (lf 286725) (lf 15033983072) (lf 286725) (lf 286725)) (node (lf 10847144912193109418018) (lf 9298276029010826690656) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 16711950551) (lf 111055640920102) (lf 16711950551) (lf 16711950551)) (lf 141304224653501)) (node (node (lf 24740957921293) (lf 1134990677302935576) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702859460787) (lf 105015977410616) (lf 134702859460787) (lf 134702859460787)) (node (lf 1892547) (lf 15838576696) (lf 1892547) (lf 1892547)) (lf 3375389)) (node (node (lf 7748434236364146507923) (lf 123157382692908) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 581699) (lf 76969572335628) (lf 581699) (lf 581699)) (lf 139104396091621) (lf 3440975)) (node (node (lf 33537050976269) (lf 119858981978166) (lf 33537050976269) (lf 33537050976269)) (node (lf 51132458688525) (lf 93468420816916) (lf 51132458688525) (lf 51132458688525)) (lf 139104933028069) (lf 3375485))) (node (node (node (lf 1597579) (lf 810733704497561616) (lf 1597579) (lf 1597579)) (node (lf 1053944578863022218) (lf 105012756545548) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1126021967331868874) (lf 15838576678) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 2105583)) (node (node (lf 7526974222789667537028) (lf 9150566928849641881624) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1107989974220161174) (lf 909834889686761540) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7852564549) (lf 9003074060844199149628) (lf 7852564549) (lf 7852564549)) (lf 3162407)) (node (node (lf 99516071190661) (lf 918844280247222316) (lf 99516071190661) (lf 99516071190661)) (node (lf 13758931077) (lf 6936741460621285212172) (lf 13758931077) (lf 13758931077)) (lf 16175194347) (lf 3490139)) (node (node (lf 846764701413228684) (lf 123158724870216) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1695823) (lf 311332) (lf 1695823) (lf 1695823)) (lf 16712130775) (lf 927831143100301328))) (node (node (node (lf 4765048839) (lf 918833289694380048) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852390) (lf 12818251812) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12839366271999406604316) (lf 8707773023381373927466) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 8658067553)) (node (node (lf 13892706443) (lf 123155772080156) (lf 13892706443) (lf 13892706443)) (node (lf 138001394393259) (lf 14093639762) (lf 138001394393259) (lf 138001394393259)) (node (lf 13282196226605860044900) (lf 134153707094086) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3309875)) (node (node (lf 12282159251) (lf 12081020974) (lf 12282159251) (lf 12282159251)) (node (lf 57729259987013) (lf 846753702739410956) (lf 57729259987013) (lf 57729259987013)) (lf 16175194349) (lf 3260771)) (node (node (lf 1269903) (lf 131955757547606) (lf 1269903) (lf 1269903)) (node (lf 14698602707) (lf 103361072824356) (lf 14698602707) (lf 14698602707)) (lf 17249018101) (lf 112161125400620))) (node (node (node (lf 1138699) (lf 9298077826646756917264) (lf 1138699) (lf 1138699)) (node (lf 11289920813158002606098) (lf 860290894329774122) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 17248821409) (lf 945853785262669874) (lf 17248821409) (lf 17248821409)) (lf 3350935)) (node (node (lf 1319057) (lf 9150593952646429409308) (lf 1319057) (lf 1319057)) (node (lf 103916399665309) (lf 1098993770618060882) (lf 103916399665309) (lf 103916399665309)) (node (lf 16846250155) (lf 14093713490) (lf 16846250155) (lf 16846250155)) (lf 3227973)) (node (node (lf 1253525) (lf 14631207002) (lf 1253525) (lf 1253525)) (node (lf 120410416455883) (lf 945832893736435724) (lf 120410416455883) (lf 120410416455883)) (lf 16846315699) (lf 3482023)) (node (node (lf 15100813469) (lf 9298276015816687157320) (lf 15100813469) (lf 15100813469)) (node (lf 12618104422856248672326) (lf 14093533220) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16846119099) (lf 13087719478)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16107724912) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32438747504683) (lf 765688908842614796) (lf 32438747504683) (lf 32438747504683)) (node (lf 2040033) (lf 134148203675686) (lf 2040033) (lf 2040033)) (lf 1153060609606910140)) (node (node (lf 80999653353768227677749252) (lf 963869286505037848) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 134153036538034) (lf 778296) (lf 134153036538034) (lf 134153036538034)) (node (lf 1925283) (lf 7453367414664683094076) (lf 1925283) (lf 1925283)) (lf 3522845)) (node (node (lf 1243008891927830546) (lf 981884780365135916) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 1630403) (lf 9395535884) (lf 1630403) (lf 1630403)) (lf 9298240007368016167116) (lf 3162451)) (node (node (lf 85837127663781805736280084) (lf 9150503894947532996662) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 59928551661581) (lf 81370034929684) (lf 59928551661581) (lf 59928551661581)) (lf 16712114357) (lf 3539325))) (node (node (node (lf 1409392645) (lf 8264843985735028801552) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964965) (lf 860285395295158292) (lf 59926403964965) (lf 59926403964965)) (node (lf 9224371956382669815962) (lf 11408965674) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056431)) (node (node (lf 918820095555379332) (lf 10469343260) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 171531867463734) (lf 14966882372) (lf 171531867463734) (lf 171531867463734)) (node (lf 15906676933) (lf 13154091076) (lf 15906676933) (lf 15906676933)) (lf 3162411)) (node (node (lf 10537312389) (lf 927853678659469356) (lf 10537312389) (lf 10537312389)) (node (lf 98531217785703672605851654) (lf 6936777489418304241676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040943823) (lf 3277149)) (node (node (lf 270351) (lf 113263388508236) (lf 270351) (lf 270351)) (node (lf 131405532717255) (lf 846770192460890148) (lf 131405532717255) (lf 131405532717255)) (lf 16577781975) (lf 13087473688))) (node (node (node (lf 13355835527) (lf 113259361976336) (lf 13355835527) (lf 13355835527)) (node (lf 11745452175) (lf 1564708) (lf 11745452175) (lf 11745452175)) (node (lf 778327) (lf 134151828045866) (lf 778327) (lf 778327)) (lf 17249050873)) (node (node (lf 7600842263877932630150) (lf 7527172387765978988572) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7010609527555859234970) (lf 1564776) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 13282196226605860028488) (lf 13556744266) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3391803)) (node (node (lf 14429905047) (lf 109962840309806) (lf 14429905047) (lf 14429905047)) (node (lf 13490512069) (lf 8707745985290935238668) (lf 13490512069) (lf 13490512069)) (lf 7986913395) (lf 3260777)) (node (node (lf 1564823) (lf 138553095848026) (lf 1564823) (lf 1564823)) (node (lf 8929206034056095482002) (lf 13153894436) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8389615675) (lf 131952334995500))) (node (node (node (lf 5033517067) (lf 9298167898639304491024) (lf 5033517067) (lf 5033517067)) (node (lf 133602945179827) (lf 11409285162) (lf 133602945179827) (lf 133602945179827)) (node (lf 942181) (lf 1062952873400696888) (lf 942181) (lf 942181)) (lf 3375377)) (node (node (lf 3422724115) (lf 98967723819052) (lf 3422724115) (lf 3422724115)) (node (lf 103916332548252) (lf 134153237332072) (lf 103916332548252) (lf 103916332548252)) (node (lf 62129722712141) (lf 15838576732) (lf 62129722712141) (lf 62129722712141)) (lf 3162439)) (node (node (lf 6107144219) (lf 16912908412) (lf 6107144219) (lf 6107144219)) (node (lf 120410282221707) (lf 1062926485121892364) (lf 120410282221707) (lf 120410282221707)) (lf 68727597867123) (lf 3195253)) (node (node (lf 303139) (lf 9150666036628746534988) (lf 303139) (lf 303139)) (node (lf 14430134471) (lf 16375513124) (lf 14430134471) (lf 14430134471)) (lf 68727329366109) (lf 1080966176089964602)))) (node (node (node (node (lf 1335429) (lf 16913031292) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 860290892316508172) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 2039961) (lf 13153894438) (lf 2039961) (lf 2039961)) (lf 1056879)) (node (node (lf 86321394720907) (lf 113259898847256) (lf 86321394720907) (lf 86321394720907)) (node (lf 1499191) (lf 134155384815672) (lf 1499191) (lf 1499191)) (node (lf 1876069) (lf 108864268189756) (lf 1876069) (lf 1876069)) (lf 3490079)) (node (node (lf 86321931657363) (lf 13422362668) (lf 86321931657363) (lf 86321931657363)) (node (lf 11953940561512800755778) (lf 1098955282677268492) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 1135037413930598604) (lf 3342675)) (node (node (lf 103914386186381) (lf 131953878499386) (lf 103914386186381) (lf 103914386186381)) (node (lf 130305886871693) (lf 111060607123476) (lf 130305886871693) (lf 130305886871693)) (lf 16443547829) (lf 3441023))) (node (node (node (lf 4630683653) (lf 98965710536720) (lf 4630683653) (lf 4630683653)) (node (lf 33538124849165) (lf 12819005460) (lf 33538124849165) (lf 33538124849165)) (node (lf 68725718605901) (lf 846770194608521258) (lf 68725718605901) (lf 68725718605901)) (lf 2023647)) (node (node (lf 3154255887) (lf 900818891990171676) (lf 3154255887) (lf 3154255887)) (node (lf 67624059232299) (lf 107764958167108) (lf 67624059232299) (lf 67624059232299)) (node (lf 7047274567) (lf 1062957271447568452) (lf 7047274567) (lf 7047274567)) (lf 3359023)) (node (node (lf 1237015) (lf 1008919572671741996) (lf 1237015) (lf 1237015)) (node (lf 127008023109831) (lf 909804095509299212) (lf 127008023109831) (lf 127008023109831)) (lf 16040714415) (lf 3408225)) (node (node (lf 188431) (lf 131955086458956) (lf 188431) (lf 188431)) (node (lf 1071978770998050958) (lf 11945787428) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 2039929) (lf 13087506460))) (node (node (node (lf 1646727) (lf 136349106503696) (lf 1646727) (lf 1646727)) (node (lf 1071961176664260750) (lf 12818546724) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1827031) (lf 1062942977796407338) (lf 1827031) (lf 1827031)) (lf 17249018081)) (node (node (lf 1224996691971784716) (lf 9298077833243826683932) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9224227823600260169882) (lf 15838576735) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7181262891) (lf 945866978596896842) (lf 7181262891) (lf 7181262891)) (lf 3522875)) (node (node (lf 1261025489527685140) (lf 136351119769646) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1663051) (lf 7748542315054057996300) (lf 1663051) (lf 1663051)) (lf 7718199347) (lf 3195245)) (node (node (lf 2214830105) (lf 136355548954736) (lf 2214830105) (lf 2214830105)) (node (lf 14161584277) (lf 1098986069003108388) (lf 14161584277) (lf 14161584277)) (lf 16980599027) (lf 13087653934))) (node (node (node (lf 13624254603) (lf 783709901133545496) (lf 13624254603) (lf 13624254603)) (node (lf 133603213631667) (lf 860290894866645042) (lf 133603213631667) (lf 133603213631667)) (node (lf 106994141370981130044981282) (lf 107759119401016) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522833)) (node (node (lf 10403094675) (lf 1135002771930857516) (lf 10403094675) (lf 10403094675)) (node (lf 138551150149788) (lf 7231790286609372577804) (lf 138551150149788) (lf 138551150149788)) (node (lf 68726792233005) (lf 134156257230956) (lf 68726792233005) (lf 68726792233005)) (lf 3457353)) (node (node (lf 12550643867) (lf 1080973873812209736) (lf 12550643867) (lf 12550643867)) (node (lf 8634004080183119200394) (lf 9003074034455920082956) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1675405039932162148) (lf 3252619)) (node (node (lf 1400995) (lf 8855446074954330406990) (lf 1400995) (lf 1400995)) (node (lf 16577650839) (lf 129749620588580) (lf 16577650839) (lf 16577650839)) (lf 114852675792889672658419804) (lf 13691805772)))) (node (node (node (node (lf 1335431) (lf 1008926174237950042) (lf 1335431) (lf 1335431)) (node (lf 129204361715851) (lf 14966423564) (lf 129204361715851) (lf 129204361715851)) (node (lf 1794139) (lf 13556596774) (lf 1794139) (lf 1794139)) (lf 909407)) (node (node (lf 112709673787525) (lf 131951596797976) (lf 112709673787525) (lf 112709673787525)) (node (lf 65424633258023) (lf 105015977771068) (lf 65424633258023) (lf 65424633258023)) (node (lf 7047258149) (lf 12617318460) (lf 7047258149) (lf 7047258149)) (lf 3227941)) (node (node (lf 12147925139) (lf 15033172012) (lf 12147925139) (lf 12147925139)) (node (lf 13758963909) (lf 9395552268) (lf 13758963909) (lf 13758963909)) (lf 7584211047) (lf 3473751)) (node (node (lf 103914386137229) (lf 112163608428616) (lf 103914386137229) (lf 103914386137229)) (node (lf 1062962225558880396) (lf 129752305074196) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8121147447) (lf 734172510832263184))) (node (node (node (lf 1613957) (lf 1116971880478507024) (lf 1613957) (lf 1613957)) (node (lf 11068532865973856059404) (lf 105013293318164) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 53332555702301) (lf 107763548586026) (lf 53332555702301) (lf 53332555702301)) (lf 9445859000902036996286)) (node (node (lf 9731956871) (lf 109961632350236) (lf 9731956871) (lf 9731956871)) (node (lf 103916399648939) (lf 13556768842) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577781959) (lf 115462009143366) (lf 16577781959) (lf 16577781959)) (lf 3522863)) (node (node (lf 10268893331) (lf 1135026961187029036) (lf 10268893331) (lf 10268893331)) (node (lf 8486430125394151096454) (lf 76972793724940) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1657386792662171752) (lf 3514795)) (node (node (lf 1319063) (lf 123159127523406) (lf 1319063) (lf 1319063)) (node (lf 12470512453668972421186) (lf 6174474276) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 13872528070710259515496) (lf 100066497314860))) (node (node (node (lf 1253521) (lf 9150485859658302554128) (lf 1253521) (lf 1253521)) (node (lf 1974417) (lf 1564710) (lf 1974417) (lf 1974417)) (node (lf 1585320401457348640) (lf 107764085456946) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3187075)) (node (node (lf 1187983) (lf 8855419025868775440412) (lf 1187983) (lf 1187983)) (node (lf 68723570860061) (lf 16376389748) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906726059) (lf 1098989367538188362) (lf 15906726059) (lf 15906726059)) (lf 3350935)) (node (node (lf 10268893333) (lf 13423247432) (lf 10268893333) (lf 10268893333)) (node (lf 99739700883462732043010058) (lf 9395994636) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16443662515) (lf 3375473)) (node (node (lf 6509830169) (lf 8855446071655795523656) (lf 6509830169) (lf 6509830169)) (node (lf 2007189) (lf 111056849027108) (lf 2007189) (lf 2007189)) (lf 16846315739) (lf 119858848358490))) (node (node (node (lf 13624369291) (lf 918817891967926296) (lf 13624369291) (lf 13624369291)) (node (lf 8929043885775664726162) (lf 1004418177570586674) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1876163) (lf 111056849027128) (lf 1876163) (lf 1876163)) (lf 3326229)) (node (node (lf 14161207443) (lf 109963242962988) (lf 14161207443) (lf 14161207443)) (node (lf 1564859) (lf 666609716838957068) (lf 1564859) (lf 1564859)) (node (lf 110016824868412175078228012) (lf 1099008059235991656) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3260747)) (node (node (lf 12550627467) (lf 1135019268364009548) (lf 12550627467) (lf 12550627467)) (node (lf 51132458688581) (lf 81370840072212) (lf 51132458688581) (lf 51132458688581)) (lf 136905641320629) (lf 3506553)) (node (node (lf 10773348923200854310916) (lf 9298167939321234718810) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1843415) (lf 1099008059235991588) (lf 1843415) (lf 1843415)) (lf 139105067245757) (lf 14362894422))))))
set_option maxRecDepth 524288 in
private def p26437 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c963c587248d9f1e2c36746b38f161aca3a1c7930e8519763c9865c8e471e4c39147198f261c62381c7930e051b363c986cc8ebb1d743b8472f8eba1cba36ec75d0db91b2e3ae86ca8e5b1ddc39646fd8eee1bf236dc7770db519a63bb86688d2f1e0c34b400f8f06003a387c7830e1d18863cc86208f2b1e7431047918f2a18823a3c79b0c411d163cb86208e871e4431044778e8e11da34cc74508ed1a5e3a1847683771a5c0dd46958d2a06ea348c6990375197634881ba801f19740074dcb874a0de215cc2f905710af617c82bc87cf113c1f343eb889e0faa1f4c44f07d10fb622783ec875311441d443ad88a20eb21afc30906bd0d8e184836286bb0c241ae43c586160f12230c44b08c11176225845c88bf112c22f4dbb83ee36ea6dbc4551b6d36ce17f8db29a5311546944da983ee36a26d1c2ff1b45118e0f084629b2b135c6ca4d71862235c26b9c3111ae535de2b48d769ac70c446b14d37860a34da101c4a504050aee17c82ba9adb0c446b64d2b861a34aa12bc30304ad0eee22c83ba844307dc110422583ee0892111c1f704450ca61868328884f1154213437b86220dea1bac31106e90dce1888372876b11641da43b388b20eca1dcc45907710a9618082a485530c0415442d785fe0b5a168c2ff05a10b3e17f82ce844f07dc113427b83f209ea13fc1f904fd0f3e18983ce86830c3c1a043fd88ae0ff2151c30105450a9e18082a6850707e4141427d83f209f2140c1f9050108a60fb822886870c3c1a1433f861e0cfa19dc30f06750cf6187833c86ef0c441bb437986220de26e4c52b1a1d10be22a842e88571154215442988aa10a2216c455085934161888d0488d3114c2344d9d83ee36720d5c1f9035534ee1808d3a9b8f1ce4340c77d0d011a4e34981ba9b8b00dc18d4dc381e236aa6e0c4850b311b263be86c89b7f15dc18d8dbd8dd61dca6ddc24f00f208926dcc67d0ee536de0c08d289b6b07e42ee85d70505032606480c500590c6e182831a831f076c3a0818f0d1f1b843474db38bba0b42232c44b08c936c62948527092936be39c877b8efa1dea6d6c6250c5a182a6d5c305006e04446c6831a9b4b36944654da9862213a424a4da59b4a248a6d3c0411a4d0b4e17f82d284cf07d41334da585b626626d1c5dd05a535663288d5885ab0bfc16a4da185fe177416a4d9f82ee069a6cec4e90102089a6cdc49d0995084e0f980690425366629a85310929233e0f980690431216e42d88cf010e249a6cbc88b12b20aac4b646b18612135c3588d9583e601bc10c431d89460c72375c7330dd5364e33d81108cfb1ccc33e4d91895a18242cc4d8f860a0e340c48d371a3e3636376867f8dbe19fa6c5c483090a17a26c4c62f0c620cc41d94d878e7619ce3b3867301b1361629182fd016e09226c1c6450b9a13c421b85fb0a821e243c587609b03148c279854088c7112c32684629aff129426a81f300d2080c10b86af0d3535f6057864f0c7d35ee12b807b019a0dda6bcc06f042d1b063c186c09aef04141e742a185f60a826bac30f009e03341a14279805a344c13c82a69ae701dc1ba4d7182f205d41ba46b78f261ada6b7c7370d131e2c34446ef8dde1c0a057c5d90bae1252055c0ab002602ba6b6c07706ed35966b58cb31aca32aa6b5cd6b07060e045b14d6b99a60e3c5aa4d698bb6183a6b3c16f084535961c4838116990ede22c80cd076d358e03b83789ac33584659838d16c535861c583911699357e5af8cef071e32ba39ec73f0e79357602080f500590aee2ea81710575356e17f85e51ab3149c31f4d578b1218320d5c569020a09fa0d4c1a9037a06aa68fc0ef02251d2e24f82008cc31b94330874b1a3d35562ee863e9aa71d6434f4d518bde0e4427f4317860a0c5a6a7c5ef0af1080e0f780310476080a6a6c4d309f9352e01d80e3015135260f7822b0405351e182831c9a8b135411a84fc9a870c6427f8d418dce1d663bb875881ef067407b4d3f8be215e2332c6eb0cca34f63518d008cc7198c3b885789a7716cc0a782a69a73062404a46fb8df61e0c34d41ff806607cc11684ab03fd058e0b1815d03a934de2538037063934d607881129a6712a41014d3183b606ec23086910f261cd2697c30b0aa603c41e24d2d822619ee350875d0cf534ae02183288d07170c341873f0efd34a62ed842a9a4f01d40524d25862213a404083769a3f11cc26546a7826a008c07a80f781ca029207ac0f701ea0752000c4b90002132c68f86a6876f14dc1db4bb388b214dc1dd461384662eca308c6110c46184a691c051005934260fc82891a111ab622c83b68ccf199c35646f18d561ccc3784d218c42150c3c886ef8f261d7a32fc7830df5001e32f86ee8003001c00084b90411347e3c187488d5f1e0c3574d1d828a0752389c6630e251e1625b832e8e0319843a546c58cc61b12354c6a90f0a1b0a358c3610e021ac23aac4ff0df61e0c3aa4d1b8f0a1aa2380c6650e0134663c186a69a2f12e42654d1581b6146639d814d8ece19ca0a4c149029a00b228ac51908f61452689c14b028e00b20a0c141027e00b2688c5db02f210aa687c45506ce0eda686c05300b200b2685c08701a5342607c855f04fd341e0df81c5034d31c66388c75070631fa638c387071a31c2682c17502f20de2681c1c1038e069a680c1ef03fd) (q (ReplayFast.packedGroup 6 0x366277ec59d0b7d397e05d8e5e9df7167409d83ec8bef17dc3c6873d08b90eae0f080b90756119277cc0a103ca069a691c1d501fe348a77bc1830bce10aa05fc0bd017e00b277ac64708661182779c43106b2333a778c1e11cf93bbe18f83e29ddb078423242bd85c2083c15e4eeb88820642774c13b0b3a0faa773c2630ada0a4a772cd13005a09b41534d5d80ea07dc6ae4edf85563b7a771c14f07f93b862e68dce9dbf04e471940ff820603fc0ea4edd89ea13c44a248e3887a10fc21888e29db70fc41f14ed9834e367c0ba82269c67192c0ef8e329daf0bfc0bb81d49d0b032c2958e849dab05dc16a436d82f20db42164ed39c623ac40164e91844a14bc7484ed18a6e03341dc4ecf841e383a766c19b01e93b2e03a8e689d2f3a5c18c4e6989be0892702c2eb1cd137de0bb8da29bdf0c7c2ed83671bee37bc213839b038e0f2c2828e05076939ae3a18e6a9d9334fc763c51901ad39e632681e11cf104a608d8129005939be73780d69d8b078471280d89d8700ec0524ebb9d7605f413d4ec1895a166275dc1ab1d7609f275fc4e7044d3af62e685fa9d77159c2154eb9807a019275bc14705450eae1d58eb58e121cea759c2a30b5a0a02758c173023a068a757c0f904f53ab61e783e29b9f191c6e74eab86260c442144ea982ee0692753c36f1d4b06042164ea3803a04d274fc3671d3d3a8632281d909e638ee0438d668e0f38ec3834e9f8c46189c74ec42d1d37071c356499d8b9e17344ce478f8f1e064274cc041014919b633686ec9d2f132c74ac7010dc9397617f8e5c9d2700f46bd802c9d2313a43564df78bb637da747c22b161d3a361f086109d17194c2344e15844a08842748e149d13097c28a43e9827611941f48e878e3a1ce2742c33507713a0e5d8823918993a0628c8e4a9cff18441f083a49cfb02e406b4e7b9c520c6a73cc5210172359a73bc7190e6a119273ac73d08c139ce0b98175005939c609c815a9cdf053434a4e6d8e4a1c12735c75f0a8139a60bb8da09ccf05cc08e81a49caf19340f084650a4602dc39a873b0d6e05343b28d851cae035a732c6250c5a183a731c6530bba183a2d5c5ab0c7d39861ac8e5f8a4a0eaa72ec5e105a6396e2b1863e9cb314941244e57846a150272ac4cb1ca71c0434e4e519b960e8a727c0330129393634d8d009c9702dc06b4e498c6a095a15ec16d0b9e0af2723c65908d1391626f82229a3b115c68e4e438cb23772720c6f70e7504860908117005938fe10782bc9c7b37241b380cb018e10a41e6802c9c771c741f64e398ca6377271bc5db1c6b05e46fb4e3388ca371c0ad4e31814604bc0d14e2f8c6a152a716c7010ead38ae3298de09c531a943764e2781b6389628c84649c471adc33744238baa0d642114e219a260aa270fc0bb075938762798d669c3711046ef442f8bce10ba6efc1db010e118c6ef873b036a053406b4e19865a385e2d0813d07d937a62908de89bf313c4322844302de17341ac85fb1bf2108a70ac1830859384e34486928f1f1a3c3c74e1184762ca2707c1710baa0af2706c68b01ad382e2c0860a84eb09d41514e09863e0e7a703c1430551381619984949c0719646f04e0182f210b26ffc521075537f60bb82f09bf717342114df98df21e326fbc367085937d6252823b040637b66a984fe9bbf076c6f64dd983c604940d1479b9bbe1502366c5cf0f36148c107875f0d6e1b346ec82488e53060c2f3842c8a8b1a14394453f8a8a185c29f4df3841e09226f8c457078e34426f7c50d0b22182a6f6c4631ade06426f5c73d0d7937a605c83aa9bcf05b40c84de58bb610b26f1c521065a0eb26f0c1eb08d1377e6eb84649bbb079c2344ddb865a0d2a6ecc1b50579375e39e87689abf357c06c4dd58e0619ba6e9c3ff06813746292824a8d1705343454dcf88c217ec3b887369b9b361c2314dbf8ee217ea6c7c0a1034536063a187348cbb197439a4d7f80f202043564d1583c2022c68a84609af7012402581d49af334542314d6781ae15046afc6770ed5090635982409ab314ac1dc4d57894e36fa6a8c75d08ed353e295854a9a9317343b34d438172036269fc64708821182699c13b1a3d34c6082856905011a9e02086a684f30c0413c4d1f889634c2685c3051a851e761888d7a8f3719146c047998942353a3cbc4a91a7d1e4e2508d508f1735846af478983b2342a3c2c5d91ab11ac603786b0863b0c1418e4783847635fa3bec0371b1d1dde26b8d788ecf11346b3474b860e1e1239fc0351a651cce2548d488e4f07bc3a540f7807603da370c0371a3d09963278d5683eb07d413241fb83de07ea124c2fd049108560f98214843307cc10c421783e6085a1b2c30906c9082e0f8820a840f07c4103420983e20822125c2fd04950d861848360849b0bf4126424785fa091a100c1ef040107f60f781fc84d307d41344319860a0c621e1c30b07850cbe183832e877f0c2c1df43c186160f02211c44d08450eae22883aa8d231b8434846d78dc21b5a35fc6e10d7d1ad637086b48d0b1b8434246778dc219da0ddc73f03751a3639f868c8e171cfc38546f98e7e1c9a33ac73f0ce91b7e39f86f88d4b1b7c352466d8dbe19b2335c7330cd51c5639987148ecb1d9c3b247098ece1c2237bc7670ded1aee3b386ba8e3b1df438e46f58efa1bd23b8c78b0f11) (ReplayFast.packedGroup 6 0x36340864a139bae150a2b4c45708aa03a407880ef1446284c2b483ce9aef0c4c6bb4d5588aa116469ec4dd06e52bbe026833c95db179c0c182d49577134c55cc4a315d92ade1748da2956b19446aa4ab1862e2a9e74a84c89533011c1044a8984b60892542c4a91e752a0603583871f0129f611d873e94f31d543578e4c94ef11d41e24a738cd634f2521c4df148529c62458226948b0afc6ce4a43857e089a51fc5db084d28d626f85129467127c6804a2f89ba0dda50cc4e906f1024e03583890125284615f8280919f0bac140475589aa08d446746e18b663b8a36dc01b06ed1b1e03584d307121d541b042939a020b9436d869e83eb293c11486c703ea0a4c54d803909560804351867d0dc228dc077811303162b22370c4ab007228bc53b82010d4619f450c8a3285270a4c3708a77145e284450cc18b150128460e181c9034a22d2370c4ab00721b845228aa301de0804351867d0226062c57546e1946e1554255803914be03bc37082010d361b041338299150d1b860778555095600e4100869b0d461a84360867d0eba09a437082df0af107d63638a4f045207d4148890f0d421d74351867d095600e417f8301146e0bbc17881850bd6044c08a80ef02a62a1453a8d970b6e15ea0fac4ab007228442558039121e1a8c3758d4703ea28fc50c837f15de28d20fac039121e1a8c33e8f1d05fe07d4519818514e60bba519c11301e20f4c53e490f89561aa601c820083eb03bc255803914be1a6c35186c10cfa1bac0898d47151a0a64133855701de297c35481f50c66072418083d308562b845388439041e243a508ca5f1422282c50a80ef0532080434d86c104ce155c1e98a20943328fc1c58a428d8f293c1148a5f14f2286451986c705322a22363c03501de2adc55d83d315622ad42ab82670d8e1b1433e87150d42044c7a98201031610842528a99154e2bbc55c4ab78952155410082670d821a6a354cab70d360804237846b04ce1aa41034ab79a321b0455b4aef8c122bba7a9c0f31ea53e0e25580391a0119963328d469ea7155c1e24aef895a0e5c573c4dd0a2d2b8e21083c48ccf199c3764ab7840e11cc1334a738b2a0bca114c229149d29a60c280ac8ae7003c33c435b8eda15ca114c263045212ac25484a514323d4c55d8ab9050e0a247c18a99146629a401a8ab704563c0c351867d0226062c55a42299e5a0bfc180835b04522aac01c8ae715c6288450580f114e63e245154a73845229ca571cf2d146e2b8c57780f100720804351867d0dd604440898d370636054c0c2837d068a2bc2577cf2d15c603c401c82ff06022bbc7c4c55f0506005400e82010d4619f437581110636054c1a280649ee7005401180a89ecb135427e4f3f803602a2578c03b1e7d2bb66a38d4109f92b9e1ad80e3144d2ade0748f7294e715b4512cf2d07c51e5e1f6832b077108a61ad8ab7007208a4399cf3b0ee908a618082ff1d5e0a147b2854d1a1208a45158a170af217cc512422986020bfc75782851eca122c2a68d0904522bbc2bc873314ce17cc5394733953e15342bc85eb00721ccc3cb86a30dd6351c1be8aed08fa122c28b422985fe0c0c1144ac389e2359a1adc301155600e41ad8d091eca153439386a10eba2b6c54685458b7a15da1adca37155600e41828a5f09723cb40f887270d361a8c350867d0dd61d745618d37158a1c3c07885531a6a044434b83c3078a15dc2bc81d702760d6c2e684390ece16f42a2815a9587286c5618f1d14d92b0e01c87270d461bac33e8ac315ce03a40898d47030a0df45784ac38d461bac33e8a5f09720bfc18080f10226351c0c2837d15863d061418af1802a008c07180a6958715342af830514be07c434d86a30e1e1a5c37583c509aa135c6a3841f15e22b0c1be8f409f0f0e5c7a04f858606038c1304f8385fe0c0c26f82288f2713543c94f8188420d8a7bfc6a503f93df60fe8d539aa613f27a6c4fd1e9a1d6a7bdc30304c13de625b84c89eef080471483189eeb260415589aa9ee703c4573c2ff06023cb4141855f15cd3dc620e85530b6e15da7b7c2ab12193db624185168e131c2438f4f6b8a76144a7b4c34706353d9e23c84830a253d9617f83011ec703e41414f6189ba35b27abc0391eae08027afc5bd12d93d7624585989eb716f40fe8f599ca6131a7abc69d1e1b1c047864f55807239ec1004f5385fe0c0455d8f1914f108a603a82289ea301a40494f4f8e0213227a6c6a51a013d2e17f83031e9313a404082289e8f394c264498f931e0aac4dc4e55893e39543934f4588a202ec0dd467b81de19ea7a1c4a915dd3d0626e8d629e7f019479ec01b014d3cee35282009e7301ac79bc6a30cd6025279ac3ef1e6701341a04f3180de135c1b1491585be24524a6c6a10eba15ca444c94d05562222797c2ed115d3cb617f83011e5704142b482829e5313742874f27807e0ca2792c75909f53c8e0fd866901253c861cc83289e3f275c155898a9e3b0bfc1818f169e370bfc1818e449b7304446dc85769e33157c13e46698cd21a7a78bc075044119ee088867b0e4d3c5601a81111e2719ec1004f118c5618e4787c3db0b913c361a384b71b353c2e2bb8f098eba1a82783c5550aed0be617c85cf0e853c1601c8665062d396e2b38e5a8bf7173c2fd4f03806a07ea780c08903b2064277fc5810b22))) (q (q (ReplayFast.packedGroup 6 0x69402d805502e605d401681f905192ade135905d156d2f466b78de68eff165482a45d383ee07e44008be30fd117462858fda849b112c8108c98840b167c17e80bb1e8a1af43bf8747049a2f442e085d10ba6081424d8d509a3f10d40b78d1ea13f138c111509d86b2334a76fc04b02a125fe27984f512fd3ad676f898a9c3f0cb42328eb51c3d426e05b88f2a00f0b4480382d2a13305fc1125093a1260a9a84bc50b0c1542562468538a127071416b43cb87960d9c2135091808204d282fc4d90a211c2605d905f0e12378a847c17705ce09ac169508d8b2a3f6a845c1f90549422631786270c19421e26c85129fcb14cc7f24dc79b8e055a842c019004e02b27b7c6270c6a15fc2e447d39ede248a3e8c7d10fa61252841c0b9027942060bc81a2a0ff033c0ea507d83b620a2833d06708bd41ee03c82248847108c736ce6d1cc11c1e05d813d827a1c1a83cc35707351c1e19685a10e0d41c6838841ca0ef321483acc7b068e31ca839c0f11a5941c61e386e0a0df16447ed506d857e088a835c64b08c922c604488b09adf35bc22f506984d634ea1f5c13d07d5063e0c78460a0cf35bc7ea506596c216f45b2501d898640726edc04d07691c1e38383ac8dbf3fb45f5453d8c92130c29e86df1bb5418e6218347187d41867f58cb49fdb3fb45e7505f8276416a82ec1c5054d0a8609c82a09bcf076c16d8de6a0b70cb42ce83eca0b319342324d519aa215e280dc4c32035415e0db83aca0ab0bb43065053896e3952828c0391a8d413e148827105e5413607a8150a037193480d846486470c8c825c597096541263a48d1915312d3e01c8031169d411e0a782a8a08b007403246df8dbe1da2821c64b206d4106175860e9e4b3c9434f503783c23b1c2324a9989762a62670cce116e60e0c65b4f51820240da539c03114e63d423c7c16f0f1e3af237dc6fb06c53bae15f82908d1f112c3478eeaa07f0afc1794a11850e2842818c073206140f601f8064a077012c1fe4bdf8c962f7a738c4f313752f8e0c182d6979b2f345f18bd506fe2fda341c59f0d0639c281cc05107ea0d0281bc2c1050140d6325903383be11927c7c0111f1d199e3338fd0a063065c052501f8082407a80ac013202940be1968ddb07da1bce38c86f2a05b189c31a858d0b9140ae7208464a03b192480e5029858a089a485c90b09e22402813c3bd1ced409619683eca04703e413f50218baa360280fc19f026a008c0524cdd886e0d6466e4daf82560a525efcdaf08c9024e335809297a3167c2e14bcd97be2f441c28bcc97bf0e041c58bdea03b167c29e85c30ef61d8a80dc73b0eca14f280ccbcf071e2c3a80bc075015115ce2b98112a02b006c032501381fa09fa808c2d51daa05fc056500f807602a2806c04d067d09a62aa80ef04d1402e55383188adf131c2b78696a013044c0068094a00f01f41124f7d82e6041a713c4a51ef9372e0ee8e26892313846e54279892209e2685c4a31a15151624d854495770e0455d4ee188663b8233dc0350cf53d5e24e8f569dd7076c7754e7183ba39c2366c2dd0d991e76181879c9933076c64c446383c2118a7ebc4351fad40160718ec29f8312b47e04f9580663e527e8c49d1fa12ad617f8ab494fb07bc53e4f8180663e027a2c2fd1e89398605d8e60884705c42114e1b85c2386a801c4ab20053b8e0a582a89a7f16cc771477783b634fa0f9c1f30eed1cfe0f7873e9a231154688500380720c62800c4b70972306a7ffc2f105ee05dc16b4665895619927fec36b018e0ed2354c49d0d510a862cf82a09ff70f1c7fcc17908553fde028833c9feb07140df81a29fe713841bd4ff1897a0cfa7f7c04f03a93fb61a38bd89fd7331c1a38cf49fd303bc6964fe789720822771c3d31dc5326621a846099271cb43884c8f991e0e2c1c08c98991f324c1c28c8e9fcb14bc24a4fe386ce3a7c23481bd038210b431786ac88c702dc76384629fc313cc32285409fbf02e429083ac9fbb01d41134fdb8c4e18bc3054fd98862118a7ebc16f1fab076c0c84fd38aaa099a73bc64b03be39dc7744fd1868e3712571c0f115c529fe07880ef14fd157622b84550aba0f3a7e7c0f11e293f362af85989a5b00d469682009f97067c6d34fc9895a137c7e04d91895a3644304848b0a2129de2108a7715013f1e011801501493f16175860c9f873d1c1004fc18c1214427dfc19f1d313ef601a82009f77007413f4fb98b120bda088c03502211b9e3738fb78eb213e252ecf3b097212dc52e4fb580ea08927d9c3df14753c8625780431e41366e6cd83169af307846bc4a018532081a475ca0111d53ec609880aa9d2b097c288468f8d1e1e526cdce951b353ebe2a985449f5b154c2bb4a01940210d45024fab81f204d27d4ce9506353e9e26f82268cdb19b418c4f3b88ae116479d4fa581723b127d1c0f90501375e6eb845e9f43137c2884f9f8c9a1e6a6ebcdd70a813e760188d009ea710847a94f9b856a36527ccc55f01f20a24140432f808e12ec1974daf9b5e170a7cbc1df02b21a0439c846486bb134c1c2842106b9198e33186e89edb11e47b64f958706351a3c9c2350f253e4e04084e906f53e462af82809f1f006c0524f8d857e0bc2789cf1302153e2e22b84551aed3e2615f82ee8ccb00e43324f81871a351a72cc0bb1cb13cee1a98aee9c9b) (ReplayFast.packedGroup 6 0x12a42f98c3aa12f194484b512d894e3e02895c0c3077144a626e84949e6b151c31f44d78e2a1dca1b2c3531e6901be228844d00de135c1b251278caa152a262c4730989449603b8d4aa2470d4c890c03d02ce019288fc397223b01dc054435f88a211341af43bf8aa6113422783be992711342278553222e324c1df5117889a112c88b511b80ee00b2070c0731e8a058c07090b0a23301d401651178bde111288ac07100ee1ab21afc06b06bd0f06226844f01e20f02395c65f0e55444e1cc80aa81f703ec01651118cb2353a743c55704cd0d8e269836287db416474383ec9aff14ac6bf8e6889f717c425084fa849702ec125510f860216a431f4a1981022862886c2ed0c21442e2d385c8a2131964295846903820ee2883c017004a02a2458c08b11613afe1638ebe8acb396c13e45618aca158431f51058ab6156431f510383b20b840438190a203177416b4dd1817637422e1c61d0b8543fe2d285a3092943f61958ed0a1f7137c7ee50f98a42150287bc261019a14dc3b183b682b707740ad50f58c9a3bb2879c64f0c1516fe3248eed0e721cec3bd87650b7e18742a150f183ca068a877c02506f143b60d1808503e90fee1fd8051068143ae1738ed4825b04b405181a89f9f13741bd4f13897e18fa3b1cd9d04ad013e027833c890f1924243413d925624f409e89108497149472f8fcf04951c2e29086490986150c3b187690e3a1c2a5cacb95173935be01a8f128e171c2c6b750e986220c34246847f0a220e6a873c47909061442841c5212105439619d90e38682013c35650e189ca0dca86fc4db0a2143762c485c8a1b718bc311854a8a7b192429e50d98b2a1842868ce591cbe3f3e38586bc822b12ac7e7410f822a00140874b9597260d1c5ca4a05861e4342472c9fb140a10ec4724d0d895634324eac64b13a942d60ee90b4a147192485150478b52411a150c2ab0541435e2ed8e00a1ab16cc823436d8bc60db26fbc2eb1bed348e1878d229c7b3aac71e503b809a40ea869c28d0c120a42868c4bd0929433e6438b39071e31ca5d6c23b1759407627c8ff19a820c5a6e3c1df1b8d2d260188b4897a32ce4617822d17792ebe1c68b3890432c144104b099c2240745b1822d17d92c165828b08964f2fec5e88b72960b08f4119823916092c265d78b09045e2c9a5d7c23b175d30e60268ff0978f2f1c5a3822d187143366ce839ca197100c79950b3897a0ebc8064b5586fe2d52850c22d18693dde25580391eed42365818231174902460c48113001a024282ac03700722df280ece111899375e3268dd6a03709ac6d94f2387a215aa708cf23045e3842791cb0f046a2ec2619cbc3168208b46194baf846a08f45d74f05a042421a75ac23704562c626dbcdb7145d39ee7c184ab007239ea70fc4a717f93436251849d17f5323624f84a5095632da62bc5531aad30ee2a9857897a308b462b4b4980d208b479149d7917e245c16d8990938f1f4c43d49c183b634324c2c2ab1309262e646823b17811b5e32686d692ab428482a4953968e08ec5e34821969230ec1168bc88f7b2d8c650823118991c6e16d89928daf13d43cd463b841e396229ed0590986284a243c4c30a85027e04f908c87971b5c390424d8f7a10d4410420589563c1204fc05f0c5e189c3bf871b1c56096412f848709b213b428d8635040a2adc82382a92116088c0df81cd013e0164030863b219a432c1b5824d07964284325879b12aa26a44e38e1f13810f2e4e889a7138a14f44df420580c2432c715825f09da146c12690cb0e361434715825904be121c276851b07964284325901b0f363c7c2ca820521111c6e02f84d904be144c2c9871b101b0bb4404c13105291c6e26c825f0a2640b412c84ed0a3618d44048ab704464314030871b1246228446589b913a63694859471b901a4284325879b136e2484464871b132e02345e8480d923e27444a989a7132a130c1078c4a9013136412f8513205a13b428d8061218a09341e590a12036192c3cd8eb4879722744c482ab2039093645089d713a6077c7cf42058c96077c22582e90bd618bc28d89551316202c4068809124223244cb82fd0b3e04e40b6820f049a08144e683cb138140764e88989203a269a38dc9b7087e2322359c71b0d6608fa859c99903ae0234859501b913e406c44950cd855242540e28082a197189c31a90c98b161722863c4b91ca90f2e1e58fe4813f026404f8d1294e708b453950999b6642646d143e78b3a0f9a862c6271bc118ee02c863aa18712b47e650c182f2376285fc44310c542f61ac8b54a177011c10550b9826206a2817c4c30b3a04ec81750b78076029a837d06f1c1636c285ac1d7105142ce21f8d0c9d8f3b1c23050b180760192424c857104a0aac42450af837a11a279ec0111e79382e31786271c15419e1a38f789a1b05b483349d58c86275231dcd130c7a18ec31a82a71a1a0752815d02b069534360fc81011a1942b6244848f0a71121e1878486a15710d44d950a9897a0d0a853c55f04fd121e1888487214b030c1da50a38c962742850c1db03be21ca84acee31dc9415e25e833aa04311e481042799dc609e282ac89d03ae231a810c47b0a7127a6221843b13d1121e24390949e8b01cc03881d49bcf010c0524d6f8b3a0cb482b83ec9aa3138c112417380fa0752091c1e30246)) (q (ReplayFast.packedGroup 6 0x1edc2f590e9035a1edc8bf88030fee10dc2f58e43101e143c2788cee835b17ec05687d705fa101c23f8813231a190c2468461100e06b40d887910d9e0af43e241b1889a11444018fe30ff506b623088070362075c3d781ad08121ffa0d6c1b1035a188423f88130c86123405687d705fa17ec8c6831306221fac2178803089a1d1438e8461100e416c20687f2836317ec18983110fd610bc401816f08fe204c321918d015a1f5c17e848d089a1e54230880703621a4434387ff02764612343c30f06261b8420487e702721eba310c31306221fac2178803087605bc2fd847f1026190c8c680ad0fae0bf4203848d089a1d1c37c8dfb0c421aec3a1868706fa0c3c3fd825d101e42943d291030d6236122fdc3110626173c8c14461891a11fc4098643231a02b43eb82fd06220c4c22581db0882118439a873d0e8e0be48c1448d815a1f5c18783110a3614941d987fa88ff06c420788070c8e11fc40184030ffe02b43eb82fd1a3e04ec20b87ae836302b43eb830f062202dc05d81b10f4911fe20187ff081e201c2208647015a1f5c17e830f06220c4c21787eb084e3aac0b6862f038e0eec3fd80bb082e34cc3d744078bd6101c287848d08fe380c3d2447f86260c442f584070a1e09743fd847f085e1fac05687d701761fdc22181d901123832246c5eb080e143c18783112302201c0ed86470fee110c05687d706220c4c3fd84610e6a1cdc38186890ee2398472f8803085e1fac8af83890bf511fe40187f7088602b43eb83591cda3522203c7f7030a0c3418890851ac909761878311230106c685287fa815b02b466e88170362101c12e880f08fe12343e282f30a2213cc65041b1880e02b466e881704ba203c3228c550ff6148422887b70056008423f8027091a0c3400c8311062610bc401816f0b9a10ec6fc8e870f8a14442798ebd0f1a1e1c346839f010a3f543c788070362075c3a187af231a106c409440799ba02b440b87b705c21f1212ec25d080d02b60568f6b947e200a056c0ad19ba1edc84e8807086a076c62a87fb080e46547b5825d101d3dae056847f091a3daa8cac4ed0a16203c2908dd6a13b38ac20340ad99ba009c18680190622360c3fb80ad1ac9360e186831107353376203825d080e1f1484e8817101e13cc62a87fb08fe123428883110626360c2178cdd1005360e3e28817101e14843f582dd232a1fdc6c19188a32b123423f851123294276203831121ae200c3e28c550ff609744079197232a1fdc27a909ca32f11fc246830d0622144c050839ca32b0c3418880a1074533761889193014233743fb5193861a0c441d18d650fed3f5e3458fd6a3230e046674a3f86220c4c51f518f8a423e7a706ce0d0112457a8c6c30f0626167c2ce87e70dc21ffa32ec65d08bd101e12d8406a3171cec0a68ef0a31345fc40150bd84d60a3a053c7f70f4a009c00c83111c7237943db80a71006022485e4dff81720e0c1c78dff0dde43e2203c7a5101e31543fd80b9080e201c8c3c1e101b2378e0a6873b21e9101e62a87fb0a4202e48c380d9081a19bc33a87f30e061da46f184870ffe101c409518783ba461620887ae8bf70b7c2fd4c558a6e31528c1c7eb0b9a10bc4014c55861e0c4406683ba97ef07140df81a48c2731543098bf698ab08ac11c8c54a30314ac1d9517f82f23aaa8becef11c463962874ce4321d12ece0668bb2a2f73e4469881011a5145e67758294a2ef078c76b508183c642028bac4ad0a2545ce25f85b31e6540ae32684c32055063e0ed8435031d373e22081db1b9d437632790dca2e312fc2d38f32884b10941f1516f8a5630e28b6c4d909b618fa83fcf4520fd45ae64e8c91071a2d127aec47b1eb932366468d0d17aa12645e945878afa161c24a4f4f8d3a11c47a74aa7862e12e45534343897e169c1a1511983ee0134187803b223145a60cf9090a2cf455c5b0516589060dea7b0c3971ec102f606180bd06ed458e24e84b920153d562558f54a15314ac854506b89ea10fc6eb48b183c241aa133c55504cd20ee458883aa2c302042748224a2bf05b416f8190a2bb10ec3c7409580d606341c3809491f70ad447d45ab88ae16aa6dcc43d1b9d2b0e72d82828583191456142b982da0ae20d7c55301e236e20bec17d079a10a207dc2c10505036e01e80fa81ab03540d780daa2b707141694173844201e40b94a138a46193450990f49d0f1fdc3fa802c991f323c65040f381e63a1a8acc49f03f9455e658838f19e5455626e8378a09b41340ea5153891e120428b4edd873a3f3c1d24e1f847a2c1a504c49d1c3d19a61c78bec811f00c46808669011d250676e894109ee2822287c48d08fe143a8a8c1f704ad453e13682a2a29b39cc0d0514b805e061c04a4d53894a354c101409381261a8a8a4c2df1325451e25c84c8a28b038c85847078a4a1c1a8a1c4d509fd36f618b8dbd0a89099e25c829909961d2468c86c10416002c133514189521ccc61d513f8aa60f1289ec1e7034944ee05b8e6ea2730c0c29a863ea26f142c2a550ef830243ba88dc03b22353c0e3048516930f177c894842c9137226c15589869b273c0c01a80ef1b2544d60c185e705a544ce2998337077144a618884ad225143be0be802c8d070aac34150afa1de1252217c183085d379632990af1bc9177e2ef85e3092944c629586aca25f) (ReplayFast.packedGroup 6 0x64094482380323b4a410c0191ab9207e00c8d98903700646f7481780323a4a409c0191b61201e00c8d7c815f006405747f58032344a0a0c0190281052600c8148805b00640164495803212523f7c4c31df91fb61c4838f18291f861b3865c8fbf08bc11d8b188faf2c0c11a8ba48fa3300c1168b208f9f10ac76e47c98fc210cc3ef47bf8b1e0a423d5c5470a92072e0e481ca8927176c3054279892609e207dc10101f51be62558a088d1f127c7de45d5828e453a2cdc2e92035123603a8ebe8193006412182a101910246017809084f316b413c42458f8609140fb82a10d1e1f5a122c48d0df209143d580a10352166c2768e7e8b371be424682450f563be405081f903ee36cc3f687c10f9e05e43e585d51c561f34326844b1a0e0a8429182fd0926120424784891cd6166c15387bf0b42167c3e484030fa11eae3f687c7091e12043e7853b0a261be424681e5048a1eac0128d4a8fdb1f3c29d82a10902123c0fb87ed041e1fbc2898e828fdf12343f786f88fdb123437c87ed0fdf028440347ed8f9e14ec0fc81f7048a36cc240848f0a261fb427a81f717da08ac62647cf891a1be40fc81f7048a36cc3fa80a10f9e204c1508481091e07dc3f78513041e3a0a409c25f09191f3e246825f0f9d1fd624681f903ee09146d9825f0fe9201e0fb88071d1e2ca23fac2a103ee1f3c3f7820f100e2ca23d5c37d0352069c6828e8d1ac9197606186ac891b1e8c12287b30ca20a8440988050f861f6c3d58811091a11fc40087f50a1635a2246c7b30fb60914246850b21b1123600c87d702e2107c15087a30f661f0c1078813100a078422580b705fa124c0fc8481091e12240fb87f5215e10c401087f90cba34ec3f2910701161234737829d16451976295817110261be432e81e3024a3a6c0d2465d8ffa201422582a105fa1eb409d865c9027091471c86f88f5709140fc858b051d056681a82ab02b21ce209cc1f902721efc69d8812827304e43d548138f9204ec3d5c4110f551fce3298d688f731fa40b687b48df31be43e14767886a1d9a37cc7b90df11f5e0fc81f7048a36cc3f447b983f207dc1228db3061e0a8237cc6f90f851ece150824304c11be60fc81f7048a36cc3f486f903ee0b6c61a46f983f209143d98595051d0c3e10787e8848b0a840fb87c3061e1a3c12287e88d1f083c61a45fb84be206a14fc5fb08820a7a2fdc7b908661eea14fc43b103d09160fc81f7059e05ac0bb87d70e0a0c3c40a87c305420bf4012801710021f943da844d087609143d180a50df2021c2fd8b1d053a2cba122c7f303f207dc1678177010a1ed440a8705100210ec3eb87e5037a05ac16886230b960c3c15082fd08d2317461b8c11100a0a7c12286470d1d1fce18787c30902123c0fb8e9510410c3e40a87c303f207dc17087f3061e1ed22e7c5cb0b9a173c2e9480f83f20e02405c80503be1eb23ebc1f903ee0b44167862d20b91f562ca910c85431f5415082590f450a8615087d50fae096c40587f901721f0c0f081f70f3638440428de301ad1e6e290864d03c21e6a403c1f7046208dc5d842a185422012401ccef17d208bc62447ffa2020bba3fdc651226d1fde09881a2849b093441142a18faa0a8406090c522a11fce3e1881505ba1fa2150c411081a0a823f5c1c108d11f9e0e682568fbb2c243e347d7819a14dc8a84407889a05bc0ec84068f8b390c13047b7a1422d122fcc64509e617e23bdc12b05211c160c187048d9307e40fb82e91b651a061b38e9c8b83079c0d143ad865a1c0c38c83ad0c3a4092150c017003e01920acc59f02721a04364877b02b20a842e081091dcd1ebe16982cf09ce3ed23d2c5c50b8e18fa373c4710dcd1e3e17581a48f1b12e424f84ca8e8b00dc3a247878b4a13023a2ce4d06351d0e5a28c9d03122e42392c1db03b2214a382c1f903ee179c16b46f983b21e8a36bc4a706351ad635a87408d6319542e44691873a144a346c64f21911a1e32a826084cb177417482648c4316a415445fb816e384c88145f798e22cf2287c62d0c19108e3248422891b3ad4846447f83c222c40458e8088c3017c130442f85ce3aa2211c4c30d05101e0448e6e8397072c31f43818b520a92189cd1900550c4632f86e31f290c3e0bb82ce861b462c87a42fb85f60ab212ecf7f0ee906b62528f4c815b134c1c084fc814f09ac15282a30c5a456a015c4bb2175009e29186d6804310c4211401984ba201c05381ad102e00ac0108027061a0064188830f0ff602b47438407085e1edc0ed8312885f28fc013830d01423b72203c1ad102e008400c802b004e029c18780ad1d0e28fc401825d100e0c3421a8edd01421eda189d19507350c3e1878311214902b60d688171ed609743fd8807035a205c05687d708620d6473084230e0a1c0c3f587250e6a0c4c3db8e05041a4342189c7670c2a326212ec1ad102e38ac053c0ad04c206b440b8021003200ac01380a71d0e142c6c140a786fa06b440b8a3f1006097421787fb014e201a0d8c1e101ad06b618981b1100e06b43db843323110c4e18984ed0362201c32380ad0fae464c0428461080e1e92230c313035a1edc05087f709ee1f12189c1b1100e191c0d687b70bf645fc40184330bee06b43db830d062615b41f181310fb910be188825d1de61fea203c0b7057b078476341b1835a)))) (q (q (ReplayFast.packedGroup 6 0x3a8a088cacd03a20f7c0e887c10222054c56983eb06fa114c22b85a107ba0f5420e834508b211545258a5514b6154c6de445588b204440a9845303a21f0422b841d068a0f541ee8ad30b4229741f5837d0f3e2af455985bd0aa6115222cc1d107ba1e8a22ac4cb15a616841f5837d0ea21d3c375875d062e151455e41d18222054c0e887bb1f1618dc31485c915222b4c1f5837d052216844b685bd14b60f443d041d1822228ec54883db03a20aac79d8aaf15a60fac1be849d0efe1e7c3728f0d14990c4e4b38969086625ba0e8c3db15a6298c51d81d11496127c7de8f3b0d360c4c55241d195a6298c51d83eb06fa12743bf879f0dc6346479d802b1499044622a8fb30c6e074422a82a915a6294c24f8fbd1e2a1a8c074867d0aba29fc22c855f022111565698a53093e0fac1be856908aa042433d83e30f3e161a22aca3b15a6294c3e285690c6e18a42e4849f07d60df422984550f3e2af42de896d025604c443a88a7086a22a23e2c5690f472b4c529849f07d60df45458a970072414454286ec826f0a1409b456995220f7451d83eb063e2b4c529849f0d1e19ec78a86a30d4203c433e875d021e062456f85690b7a3c842bd85ef0f451f06314863707be17223ddc3eb0c52114c22b86370b923bbc20e47b98cbe1c3c53b4111822203a453f828704fd1ed6117914288b3044408780f108b11ece14c80f28f630c4c34d47a9807a04d23d3c49d1b350d8e1b1800d227d1e8e22b8455150635dc57247a18f3e2af22b4c3eb063e00d42b482011e2a1a840a9875d07a2114c22b8f7114451e7e82886ed0d4a243a3bfc49d006e351a364c90f095638a482846318172148470e43eb8c62114c1f589b48c6318c43644705a1562302318c3eb08aa1c1431886b88e0b0fac4b046318c6218a43bf46c98d920fac22a90aa8dab04ec7cb46c987d6230235ec6b311ae10cc46946b9937610cc4d946b3886a11044f5468b85da2582331c48b08fa144a22cc18b15390fae1f58ac106fe2abc22c83eb15820e1c50f83551e410fae6aa83ea8b9f004479f45a18936127c52d45879f1629ea22cc3eb15b20e1456043eb88aa11646b98ad90722287a1f3c2ff08a6194c2ee8cdc864f16841f5431d82f238f41938586853f152479a429d8a06142424a41bb8a0a143460141718b1a15fc24a4129818e032c094413781f245a2014c4a7071617bc331831c803f0a0c13f828715d9005e3d187db048a009400b801f0d920bb40528171054202dc17e81f903ee1f0c3dc87b50fd2021c1078029141e2c8c58c81bb053a04dc15187e482e307643da401f803e2052014c2a1041e091416c86bd0daa092430d8e3e803f1e8c3cf85eb005209143d987a102e2007c1798705053d007e122801f0e0a0b9c3e4401f900a007c3f88433100214ac12282d905420d9c74f81791c6a10a41d98d890a960ef4195841309da0c7c1ce80850f861fa43fe8811041e1acc1f3401f8a560d1400f8489100a10cc400836702f210a41e38341076505c63d987a1054207dc34581710e0a1f0c3f4820f189105c6150824505b21f0c35c87db0b9e201440082e70c8e1fa40b88e3f1cea1b52345c2450bd61a2a3d0c029003e1224884840d1ba51e7e2f580290f421e7c3d9915322211e862f581f7220e454c3ee479f848a0b643e188050b9e13dc0f08db88f2b021c76446b983c2077440284110f59174e32b8ddc8a4b021c4e0440786f21ab2187c5231f3d00a63d18407061e00a440287b503c20a8429286b9010e392c0a6873b0eee20543f485dd0ba5149629287c28d7f1a2488146b98f821c143e5452583c2091416c82a1010e3f5c7254407880e0c3c014824505b20a843cf87a70f521e840ed816d041e396435e86b90e7a1b3c71f861508c9101e18780290542101c40e87cd0f76083c0ec80871cb2388c7254407861e1fe43e182a1041e45f404387b4861f00a43d1830f048a0b6415087f9102a0bac3f487c3041e434472c83570d72435c3678ecf10010c3e1508407100a112c32387f90b9e1f94292830e880f20140f0824505b20a843fc84070fd21c143e188011dea3b8439a873b0d6e053472c82351de1101e35f840710211afe15085250b9e191c22582fd0b3e1e5435f863b0f85101e15985eb048a07e417881310f7d0c3e15082fd03f234ec40787fd102216746c088b080531ecc3e28d85004a07dc00b80a5005204e658487c28053009400b80a50cb209140fc8029003e123c0fb86010a160ddc2348de5037a0b5c09c8e870f460a840fb808b061e2ca209cc2a105fa1e843d887c70f9602dc09c84069b0b1e8c3e282450d170bcc38287c3054202dc3da881510020764043816f0876035c34591028f8b0a8412187c49b0707240e190ec9abb05e46ae4d7d80a23fba6b4c8170345357e60881a28f1f05dc3c74d5d83ca363a6a4c0cb005934ce74f881a9a3f07846e6425d895209742a24d1383b641aa267c6350c4e1722266c1dd1abe121a235c4cf08d6133266ec4bd1e25161e0bc8e3d06ce028c1ce40198032161a06dc01901b5261e00c898698bb006488d4c55803242ba2efc0190bbd30de00c90ee982b00648a64c11803239ca601c01921fd2e9600c8e20965f00648374b1d80324252091c01902452c0e00c8fe4947f006477f40bf803202fa504c0191dc9048600c81208253) (q (ReplayFast.packedGroup 6 0x46401647ff8ffe0bda7e6c4a31fe213f279acc111e693eee0cb80e482231fa40884a9d953a0bc27dcc39315cd3ece61b842894cf3c6c5334f97804601fc59142db85b622d2167c26b059d3e565438a650456291a616cb33177208b46164f8b8a0e14042a48c031af617f414f42d185aa05ec3fb82d0854f0c043fa802d03aa04041534f7f86a61e1a533ca49142e08b45334f75986e283a7accf590e4d297607d8a5c9ee32d341168c3e9ed729b41168a4e964718dc5914f69989208b45f44ac9871a2b227aec03715e53d366f0841c8b5f16bc2604baf975e320a7a2c4af1e4d3cfe2c490f29d1f067c74782f6986b18ac31e854a846708cc117823918691f463e88baa9c5f18947174f3b85e60bdc13582d6965708bc11d8b2a9e6f0a1c7e64e8f850a3a3a5b1cb6317da08dc6504f3594220bca5a2cb0f04722d1278fccc519660d1c6794f1387420ca2786c3a11e4d3c2e626822b194108ce5d8823317893bfe25185ef2039266e61f8bcf045e32ca466c4e7044522f64cd88bd05ba233277ec55517dd3146273855c968308dc5a04c33847208ec5994bb5977a2ce411d8c86975b12c41944235962a08d45da4b6996d22fc41168c50903b0c040a7881d1a752c966198b25046a2eb2592cb07045e2c92766c223044211ec76642cd933622d20e5c2cd0395264e4c982dd1375266e17082db13353be64d682dd13213bd67ba88928acf159c1474ef38a02141c0578e749dd722544dc8efb136138a644a898f9c52263a773c4dd0d5917a626d85e89dcb01f48144ee18b5a0a9a76bc4050b6a39363d18e4c9da7008c11045e580fa089a2f0c2d70bc21792767c21d05e53b36009832891d709ac17948df91d6110421988de9cc3161c7304ec9823e00b2275c62d09d537366e681729d7b31cc2de8cb49d6b2b0c80a4eab971a320459c8c7d06c6320a754c7cd0a2113ae27585ac9d473cac1f14be38bce2f8a74fd077151a388274ec4ad1eba144274dc50d0a0a16b274ac7a31d813a4e24784810a213a46693807505ce088252dc01b14b53a3e16b82f29d1b0dac3564e8785da142c055411182220d02741cfbb067d3a064008d649cff127c6b74e758b5a15720b8c1710b9139ce32787a09cdf2c3c7aa8b4c9cdb136c730c5e1092916ae2d585af092926364c689da9b7326246dc89d29cbb077c4124e5b843600b2726c56107c538fe00c84ce8bcb179424a4e298556260a711ced11f2538863f4833e8b5b16c42d684949c3b177c709cc37085938461138e0d89160a0a272c4e50ab9371e6e390329c0713a46ce81711dd537ee5a88b4d068e2d826fcc4df0929296e011815081b7036c52d4def83aa1f240a880ff07c537962ae82d70f0a16d235ec6bd033606545914ddb858a01f47d34dcd858a07526e2c6010c0e157252eca5d03a936e6155889c9b670b844514db1813e417a6cdc079019d366686a841c9b1f078c0d04d8980662b3264bcc91193e0d1c64b4d85a0c6312a6c0c5170bae12526bec3ef067935ee60185c890570234045882a9ae7021c45f4d69a0ca2ce2133c5bd0936099a6adc60d0c5a13040574d559a4a35923d7c0750f5e08825a3c073014926364c682ab11452b065608b469a4716842884d17838e34160e081a499bb18b431185c895a72b4c45f4b7980ea13a46ce8ef706f52c8e0a881d4963312dc56645a198061682572c03b21623b0c3e5c1410f952b7e30187a295b3010c1cc80a895a70b844d64acd893a402a561c16102d20752560c5bd16952af63dd80a8956b2c542de8b16956730440ea4aaf81f200b2072c0e501ba0752552c0491bb52a760f2817703452a5e0e381cd020d2a46057860a9517163c7dc4a8385ee40fc1484a7794ee1a8a408c14907f91f9661b842a8f5b20443d682ab0fc929fe2ef842694f70074083813f216129de017867d0cd64022531c04500c9297607e815094b73cac1484a559e6e07ea529cf1f113d293632c841c949712a47de4a3b8aa63c2a049c0310476024c10146fb89a61bea3fbc78504fd1ee617887f705e51bf6272837a8d330b34113436381e2062401787b90cf2044a05fcd310e5235da04cc4a109a60c2421085530d3211dc37e871306c5020e05f802d079e026461b836f0105288e5838bbf03122de250fc36f085128460bf817b0059283e03f837893d70c0c0f18d1d00b630424e0c3c71ded26ce255905091c7207c46bc0c904ad234e0e38d711a0a14bc1dc48a989363da2453c02f031234d243ac49b1a2d208607381d4903b0b240ea4817894e371240ac19303a9201e0978ff4900b01f40ea480186ee0dd4272842a8ffb1a947de47f9894a07f2088c1111af91fa60888cdc8fbb04446b4429f82220a7a3d2c1110f49159608885648fb7044483f47cd822245b23e5c11122ed1f26088904c82e704440b947c582222b0a3e0c1112271038608880e08f7704447a24561822215823d1c11122091e86088910e82c704440b1479f82222ad23c2c1111cb51d3e0888d228d7b044476646a782223b5a33dc111104103fe08880fe8ccf044440b463f8222397231bc1111af518a608887848b43044440345878222356a07ac11101e915a608886a68abb044431f41d58222075225dc3b71d21116647186bc88af157c508445589761a5a0c7c16f031d114e333802a87d7008c11341d18022) (ReplayFast.packedGroup 6 0x259262bc1a9024a315a681d1a91369315e13081a90cc614546818d072112143c15490231b2e37dc4b082571ce2367425785f6965308dc1158b2884632c3c5d88231178921d65878be70066315a3d8c5bd10e9132e8e490010f6216f426587490ea6346435281fd174e00ac5ec47b197de30a466387b103f947266588e7b17d5468e31291a2a38f0784421507d83c241f28e2ce6d05a9411675e8cb093d318d446b443993d210e20e9c1d30c7a1ab2088c1c102213416199853307650f360118107079a0de265ccf5103452f5e24f8bd3831241ca52bca57005e00d45874a5796fa00c457d47439a0a1d0a094c1290771236e0cd81950c6d23661be8664917734dc5ca48b3802a411237cccb90df22f5c24d8bd28e0f22cc45d88db0e0e2362516ca57031228b23d3c4b90f4d470e1e6901aa38335241dc51bf96be2fa45a48c48a37b0bfc13d51bb992219945e24e8d805a352474649ff929a07f24f6c7e91e6510e64f6843913fd34160c5818d15f5234e1dc88d31a0927f64fe8a0682b3077c0ac45418c921502010c02112c11b5644586d512c946e60e381c1034146de03d8a2ea36b2e4c73d8b7c8e8f148c3a34d49818e35228d9c3b9018e4552287c6250a1d36de6db8d3ca3630cdc2d751af830e28da182c305061632b2057c0af0c1932e637c84a9093e32e28d6cbc51cf632428d5c0d1011d46a64db918f135d469e0bc842891c709c4471513b85fa44ea160c52105811bc6378802aa34b00cc58751a38c5a18d431c85aa941f137450751a1945e333a55ec19915791a6603e869887d7139c16583eb0f8904460e381d30221467e69e8cce8e371c6c460519da2c210b2414c82922b9218e431808711a91e560f08794a33713dc2bc519985e60a145f1480580f220128cbc78b120146561178b86a3272c2448c4fb79f6e1a7a8c6cb91178a324408a8c9a8f7741ec6e641418146026c0a0415f82be1eec74c485b9056216a6d9cdb310e5462e3f38620a3133be448b483b95a6245a415c82b10753e2e7c585890b910b3616688fc9ae735cc4255185a2c20e7284dcd43213603622b3c5671ec506b626a81ac9d5b100c7268eaca307191c4c64c519e3a31447ee48cb810e22e645c88730556232a55cc4d5157145fe03d8378a2fb1b245de517785c226328b6c07b03a945a656f85fd0fd2402a414c08b011a20a28afc5dd05dd37ae72c8deb2069457645780891071438676a8aed21c10dd66d08aed06e9264e4c98918959b0f541e9829503551b9e18c86e7159927f621d89fca2b731cc451cf771779224645182dd11213f567ea8294a2a716042c884949ec70a3c7b18294a2a30e4459c514f98fa321c1c28c829e4b3c946804b3f871231f24c5c98b167d453607e827ea28713546a9421f843e095a3b1c537176603343b15139833e02aa7fbc5ad05513b2686a833b1fee12fc1544e71946a421c12b4e1f8a6e033412b4c6f8aba1fa42da4b418b5a0a922bac57518de2d045e14c339ce226da2bdc0fd050515d66378c331c3d11be2bd846f0ae91bbe87c86ef1fbd15a60998ec881bb03742b4513780ea35461288d50a23730bc643822f1779040608082d4a21f03f41404c6f96662ee411d8c6e975f2ebc639510d96060eca883cb61068e2d42882c38f15a9440e00090c6994b08dc5b94c6198c2317c1a38c6292a7254c652505b8916416a6c5cd8b068144064d689a708662692855c6471f493f0e24f84b91f85333e667838d871a42aa87fc4b9040d43be657820517d12d8e5f58b61047633ca5a2cb63168a08ec11e8bc49dfb2f741c48bec960b3bf45db47bd960a1ef2854d0a90a95362e6c587e8a1db180c2fe8e7496ab28641db4abb95762f721c6c38d16a943a6321915c982b071460a419d83f230420cbc19d032e0752864c30101fa3ada275c63509d5370623c8dc09fdf00b407ec0fd1fdd43168128514a10b0a74638c5290981172631c862b0b912cde0bc90f08bef31c42fb908506fe2cda85dc4ad0f9a17f428844e189c20dca857c64f0b91139631a86271e1d138627084e4a1572d341c38caaa14332d41028beea13b2bbc79985330cb94256170896ea11b0c042d487cca0c7418c8b0508598e22cd257bc03915ed35ee3278d7aa0ff193c3064e75860239d2837cc9d16be061c5cd506b9da23552832cf8315ee07ea831ced11a4923ae14a88eb05213d760198f5c95ef00c401a8af6a0bb45841cf505b88fa1442828c585209b44a41ce503f96060ee2814c62d0c5e1302812c4ad0c061f342894e3d813e371260ac1bf0341237e22d88de81c301c4070497f848a3052485c97f121536c680e8e3c943f097c6d848a9806e22a23dac4a50f691ace21f86b2803f157c00f47ef8c921fba0c0c181143d09d60a38274853b0a7480ec25f002d406e02e805700c2005c016500b8a0e140412f8017092936f62538dbc81c3006c0704d538476354a504d08b1411402640984c0980b12e46024d5586fa35527f8c29101f60a524eac9d50c8e276a6c7c2450242363a667cccf16be0e0c6574ba5a1162e92010c94712b6259c4b4802112c53fbe08081d49fcb333c5f48caf16be0e0c3644fd7930625444d8899f0e0e26ba2d5c5ab0ab93f5614882e905050dd603f8374812f025c04e802c8dc310741ea86e090ff18bc3074127910e10f443f4119824e))) (q (q (ReplayFast.packedGroup 6 0x409443f4f3980623ce47ce494d8952253410047338e6611ba8bac96d10f2242447f88ef1eba20da4aec20f12b943e63b182609d7706ac77b8eba8a5b14b482f435986b237a2339c73b036e19ca7aec0b70a4613326a1c64509e243e21d6c0b91a860eb43374d87816e07846c388b09e5b13748ba4a7184f609f40118a70826b03d409a87c89c9f08ec5de466d806619b47274c7595ee3d724ffcf2d07aa0a42408c4a913fd169e2d38810977f2efc3328c74a39b435471451cb8b2a124a8e4ccb319560e146575191871646428e3c1ed0f9121fe313887ea38b02c41dc45198a3203528dec38b0d91283e1d983b9039a283a728d07b0d5915862b085ab079d10de728843680a30fd402851bb837a3a2a8d8c049019d30ce0de842c9227071c08340af8ca6143405744238846244a4eccc3309ee27628d6cd9d074546a61c18c18a2cb0fd420e40dd80be037208ec245023945362618922a1df139c1124bdf8c3a2f7a870d161074142ee1cc860aa147439c7d08ac08127024c5b0501d8c0e180428285aa957b2af41d0409397d6024c6794cfba03a33ea0a8cbef19ee08ec5b2405180a2054284accef16be08ec5f44b7386fe1b224ecc4f513b127c601182711f4d056602f825f121a21ec49190a302b2247a4f7c94113e213cc4f7491d92361c2c48e4915922a2492590cb2109722dca04cc1f10131424625c820aa0df08ec61350578fd20d02049c09319a1322e6188bbf045e322a80ecbf5045e314a7b8cc4f045e2fba616cf6f205a2c0a560c2452389239e4b68c2d11ce2b025e3c07f06ed178614385e091cf30b45e385bd11cd384603e80fd05923842456c2310e8622b26a0c4a109fe350469b4c41845608e46204eff8b12184219dd16506753bce1cf8d65120127ce4f988fc9cbb23ac17b4e0d84ae387c82b4da584b24582689c62d0c4642ea67fc40515dd316615f8e0d20d92ff65958bfb09422ff2595c49f093612645ff45e39dee367411385e3084d2c9e11e8b14846b2c9c11a8b2b164d2b262918d1292672fac679822f189524c667f822f18b124be17b82ef0bba43ca493c931126a249c499870b125d23168a6907b02011c1622d8705087e231242cc85903ba214a083c1cd020e352255ed161161121664e7889c90a3191c232443390a2214c219885893e7425445a493f9592286a35cc431127d116635c843d08b1273e0f08e5c91d3005c0168da501491fde8de87f691bb02ac0208abc826b065409a48679ee22f3a419c5b10f81113e225844f08a227ca417c441087e219a416c82f105a10f441948d581720af222cc6b90862273a21cd1c712d110de21c845911aa23a421b88dc8bbf157426085de9daf300c3584a9784ae2a5c46b48c5918e10c44624da59822041a4c2c3011b4905c6407817081330e1404c46b3930a270a318c6450c6110e635984389dab349487043759a4a0dd275ec5350f0d0c7680e831c9d3f14cc8d8421f818a087a12ac4e304a92abe0fc8aae9bf307dc6fc47e3802e097c3f145fb8bf6005a40cc01704be2062743c6251dad379617f8de49c0707dc7014e81868a3a7a72dc37d1d012b9600b8ae49b4b194477941718b5205c24c3c4ad130d30f61c58efe95eb097c74349fd882a04ca28fc51d0a3e1a5a476cd511cb5239e61e822d179523864fe88e711da10cc4704a039cda3b52099c40d0265132e65a8f7717dd0cd66578f7717d104ce1a98a0302660f5414a413388021b541be8a03066a0e648378eef0266047c74c8071168e369c7c7808503da0d1414782290f920a5c13591cb21121be48ad84cb117a31b2471cb33031a062c57a487584e6238a19ac6d5063e280c1ce8295023e04cc1ea906f06fa0d1400b8335051e456c11889c710ea46b48e4826b040a3af46d24875979e2fac5f785bd10e929560188a54a0df20245014c6d99223ddc5e24a03881a1b5418f8a02825f1f9c154411d825e04740164a0398da280c8378fc7212141be6368a030daa0e741be83451cde456c83782311b3a365c13a87a8a0df22b4877818d2375280e63686d51406026c08e901a940731b436a839d002e0f54097811d0f6e0cd66ce808122c23bdc7e7802d066a3b424fec9fd088210d45014c6d8daa0c7c8d4410184fe040413e47438e8641ba5c5c4df1b752cce5c58c6d03122cca681cbbd040a31ca36ac4150da91c6e38d89188dab103436a479d876e098236ac3530f3a00f436a8515211247344aa83d501560f7428a84ed002e047c8e08db7199e340a8e8c4df213239128e6c79d02621b528b6cf73015638141414e5b87d615725aacb551c3d2ca6329860c8f3b0a5436ac415081a25b48518b2902121e746cb84010daa25a23cec8fd0f3a2ca418081ed0156198c28a834507ba45b428784df1cb60a92594c415239a12bc51a879d01561ede47e823184622ca43db42db92b60b6c47e51cf810e24028e6c40d2351209e04588269cb7005c02b805d04c236ec07e8e5b221d45b61188f551ee1095612a907a98af094c1304a0f941e45b48aa479d98ae1e7402090170a2a01048448f732397235c130479d84c2315c8e585151bee43ec7b9879d095e010c84388d68f3b315c8e582610a2a37dc87d8f730cc60f8c8448401079e435c26e879ca397315c7b986630a2a0a04702805d202d46a64b683e3077a10044b4888b1cee) (ReplayFast.packedGroup 6 0x11e424184890a660edc1d981d31a0a197419c83370d5a0704063877b0df602c4094850b0a9222dc04290b11d86048418e8d8b085e323c4b648b788f2120c29983b71a0a1ab406386fb073a04a2456cd8f1d720682094cf271a9622b428981290a2d22b66b291928f57211404388b68f3f22b45de479d852a046608c8eb88ef714cc35681c11c8e14cc32e879c8e37104485846fb8a66120c8b08e508c7b3c84244803f182237641a84567895a14422b0c03b0a03038c88f44cb8a2a198c7b988cf0155101e04689c6879b0e2403582030df6134c1c4823b1e7210ec6fa4377807644720d2c50b0996141c793812989961404283863d080e151c12d81a50ac20ddc6bf81290f3e0f343008566879b142c2a3879f053e1eac555893f1c52059c6ec871b153618241778a250ef504a626586510a02141c31e854704be005c3168639234604a41d98aa520ad04a612f80170a02141c8d186390c5a132c32889ed04be005c2808507234618e4316850b0a8e132c0949109077210740e381c1039a01ec065805b141e00b43f2810507990dde26585010a16141c203825b034a097c00b88c50c72468c7eb8ccf06ee46dc79248c58a16151c3cf8e45118a0a7c6e285678bfa159c3db48c5955624fc50d8f6b1231101e283825f002e14042d683010a16151c14f89850bb613047fb8e071d9240540e684068c7b097c00b8c030b121ac22b0cbaf0ac2096c5de863d115b1994639463d967241dc0268651046e08b46358c2f0c0235fc7404561975e142c4cf44cb834a141c280865104be005c29d834506aa104c12d85470c7a018c26586010c1239d437c8d97175e0d4c4568b3518f22eec63b80310ac22a143a948ad862e1b9438088ad0ac22a9c60748ad9eee2f02265c25f081a140400b85070ca2104c28584cb115a17f46e08d9718d62ebc242835307be13040d48639229207b446290988c7b151c2ca863d115b141c328825f002e0d4c6ad463d8a0e1404328825f002e151c3008e7505d2165420a840d06aa104c0d284010c7a3a141a9805d2382008c08f80db07c518f612f82ed03da141c2808651002e151c3008e75068a142c02b805d0c7a333c1bb8f75236e36dc01189ff164518f6714915a8ac3126c23584c91ef216f46024229835222b20d2c50b04be02ac2b086390c7a08a46c18f21034a0d3c26041a58ac208a412f850b015607240e181a505da360c31e865106023dcc3fb86090c6618e4791900a8ac3151c2b083550ac2100412f81370a1602ac71c85cf1ee6141c2808651002e39344ad83cf07c643b48b486090b2a345c13f8d591bee096c010495b84be005c62e90d68ac3097c09b850b0156173c7b985070a02194400b8f2112b6180430483e30ac23174700495b92b6097c28580ab026e173c00b81a500763042532c5891d59256e12f850b0b9e02ac0f190b091cb3e4c03a839c8c27071c0e081a28997097c00b91530a1647720afcb3903122e32027ce1f009e383209bc61301560f7474c8077073604dc285827b02be0f540c0837d07be29d480a83450826132a09bc6131d3209ec0af8a7514ca184c05583dd1d3201dc1cd895b0a1a14144728071008209ec0af8f8f168e0f7c00b841d026604dc5a091c692b7184c74c827b02be256c53ac40d2029256e3098e9904f6057c4ad8a65880240524adc8e50c2602ac1ee8e9904f6057c1ea818107be1074055834506fa132e8ad8335099623842de90450d922faa472c6131d3209ec0af84132029237628490090539184e13d81990326005c309809b033e399c3334613808202a40929015008202a403b90170262067c1ee861304f6049446e81cd0826103402090170262067c1ef81330a8e095c4b688fd108625844b4847f128d237e46f88e48c2723f430989608297052c1514891912221ea47dc43d0cc909ee7c2822984be0bfc1808085186a23ec07c82291f6209ea47dcc3504be0f7c8f1895b02ce23ea4adcf1d07be18cc0e48af5051d23ee78e82ff0602256c6cb8a75150e29947ca88fa92b73c740e4819f0ffd23e661a8f7a822700dc0898d8d1a8d0ed647f8903106e23e4484908312090b764b788fd05ba256a12ac3b304aa0ed28f1c6390d623dea8f0cc6b167208dc5de489b9b7222e421a889aa3af31ac64f85bd194518fe1228a110c7d3fbe26e91d69e9707e47a580811fdd3706241847921da370259fcc87167e2ce2849d1db043609ac31a862f2125477e24a881f043d3dfe3178f7ea367296c4025149a29226ec2ca8960a29345244604d81895a36043d250e9935a269487488be9a7b46cc69e51dd9b02183428b4d8189b6360257acaf51d1d476e01180130436235a2f9c5f308dd2536018894d08ea37d28ecc18520090d46026835100c9475e25783930a2545ce8b982a48253005c01e812923ab22cc8e0415f82ca057a820c5a9215d03760cf80dd203d057e02f815e9f630e647d8482181be20827bec03f009a100c20b909d00c938b624c84c91c5a3512792c07f1d6935b6328854a991f25a4821884281af035c0d88858822f045c7be48d391a635b2309c613191d32e62528f24988f17748204c41997206a25e6c84d12a226e44db8f5d1129069e7ee81a68c272f346208613045608e41bf8c46834f3b940d14175903e098208ec1a702ea04728e9ccdd0c15409631a863d2112)) (q (ReplayFast.packedGroup 6 0x29045d08a3d0c7308042de8a3a8b93291c50a8a31152a2a4c2148bd289ff3c4408a4429893e3d0a181c6b3112d07fe07188f883eb06940e941cf86aa04520acc159216a21ca0d0c05500b600b208acacf151a297c25c8aab093a06840e781c3060607d40a9805f114a13fc2148f7b0a76293c53681ff0d3a1c0426385bd02ce2b6c51b811507a62b1227fc1f500be23e20fac1a11556073c0e1830303ea229427f8429149e00cc52f84b9093a0bfc18086390e4e1a743808a6d00d208b44e385b70d1a131c179853b030a46ac7bd44ff949e2aac45291050d9109ee24e8e9683eb0c046cb85c903420bfc2c482f083432a340fa84ed09fe229413d8167034113fe0fa84ed0eb6229413d88ad0343070c0e48085034213fa456c3df0b911d6e0fa84ed0602229413d89c689ff2a6c8d788ae84f702144568a4e83eb13fc0fa808504f622b452c427b847a08ec52441f5949e07d413d8a17047228a227fc8a515362b5417f830309fe134426a822314d913fe5558033159e13fc3ad86a51466293a27fcaab159e12741c782ff09fe13f42f5853b13263dec068808505fe0c0c527839f14e63d2453648a5914a286a077c0ef021522b611b8a671541229613d81f490eb12b440987a490bb095c70f8c388ae70c2c0788572830f2d340c38c9090b3062c0c38b70904736748b091351c4511561838454903b3c2c5f64717973e46545be44f7894a1c5c38786a50eda13dc6804819850e3e4227bc4f718752056668838519d9203e25085531a5e1c5c38786a50eda466c39f47e180be3d32255c80f09550d76304835c894700948ef43cd894a0f32056c4a301591eee24e9066878f188c1e347ab80c24272070c27b01c119ee13d867a86a343bc70a413f807e0d4208bc13f022d1dee18a8c748e9f273c42c421f8a62087a028c25f00a11bee02080a50de3066413d88148dcf116c4aa805f20f91a9e20b8e868d230f6c828463d862a22ea29cc4990dcd0fae0fc887487d3466417b42d185fe0b421e3c62f07d50eee6d9887a865f12b4876431d8de20cba0bcc179103238dc71a83671fc60c744f2862f0c66469c0be89df0c8e1f841de83c70a7221744ee83bb03c20cac31e81e307d2229231ec8191c621d3c04d83d5034514e60e08e311a91136600c90f2895716a458e44338ce638ca216c7ab11fd0fc6324864513cd0f2e7e38edc82b3075c0ec882480a30964028409da1f64332028c42d1d96027402f84df1e3608947229161004601f403084331c561074028906d05d234ec3d48d9710420fc4755405180be018421981591c56107426f82250796391403e802322c23c6c765809d03ee474402887a921aa365c0d58eaa80a3422402f80611c56107486a8273092a017c030841d0b5e014441041598a1a12bc23e843300be018426f822522c20f2c72285dd004641ec765809d095647443068653083a13641358ccf1c5247840ac44d984fe039c40e44ab895e137c112807d1c8a008c78d805f05d21ea4030805f104238ac76d841c8867017c26f822500fa0f2c0118f1b0c9e41048858edf104105264718b33167a061c5c740c1a346300c20e409d83ca10cc04e8ecb1c8a0bac6cf409d8292030402f84331e3638e40f284df013a180477281d5029e018420e82511ce5052621980c100be3c6c0f284df013a3b9417581d51f4e46cc1fb82511b890276060805f086638e40f283cb09be07dc76c90fb00ea02742ee86a7029241fc21bc061083910ce12c842d9d9614547d09161095e0e72214c4df1e361eea1e5cfc9095a137c0fb8a351b763c6c7d085fd0c060d746fc87e9207e09641128ea707b623921aecf1b15be157c12891d08673136429c4337807e0d54032427183c6357a0e9c4af1f7104a67b48b5e82373dc467b411186fe1dfa083c9ab0c96269a06bc1e11c4a035a04cc5330766341404c8f7d020e044429986ad018e1974241847902363b0c348411b822214cc35680c70cba046c761839c8237074c083853301320ecc24484790906152476b91690a2d044629983b30672341432e81070132044408d412182422fac24e8bce8243127c2558cb0823714cc1d983391a0a197435680c70382071c25f81d30912120c23c88ad1b8a208c28b4107813214cc1d983390cba34140838111882e42c2083c099082e3414299865d07660ce435680c70236026419b84bf03a63ae4459840f21ba11e47938483091207040e384850fba041c66e83d3085210dc7f24107838e044421683cf0b8e0f8a04cc3b70df61dec29986ad018e07340e380b107660cdc19c832b0cba341425a8489090611e41d38ff70252041c08d808521623b0c01d8153005a04841cd8d1707b60f4416c8a7b04c6098485490db1ada190404c90eb108640dc4b4409982fa03a40c28085013209c481b89cb132a27144c482bb0796385a138c8390866322a04cc0850132215c81b89d28133021404c88392086247a04cc09916562ff42548930813309c42de8cfb01323c545d1822f171102665d48bfb17e202645f04271974234b40878bff17f22f945f986790cbe0d7208dc4791e1a0e7a083c533076e197413084790906122429983b70766074c682865d067212fc19b86ad018e1bec0e381290a920a7c28588b7007e3c8431e8db1005a01946c5811b07b60f440838271058627cc47388fc916f) (ReplayFast.packedGroup 6 0x45414e839711ba3dfc04c8aef009a102c858444583ea17141e0c55b053d0e1e0cb82f283eb337412f829f0b46169414e8d4b082601ca037cad100de29440fa8a390d1e1a6c38783c1070d02a6054807380e201cc4ff43d7895a180c28287e909290efe0268eb8870f0f4c5634383811622ba0fac3df00dd06e602580490de101be56e806f15ae2b2c0dc8aad0716445c39786e90bc106e6565806f15ae2b740fa8a39089a29441c1880f03710e0e64981b883eb07d450e8043159601bc56b8add0bde113422583d7158e324c1df837d070a1c4455f872d00ee29a422441f595ba01bc56b8acb03ea29421afc18914ee29f20fac1f50e621a9410143118b7a25320fac391222d06e61e88ac680df0c440fa806f15ba287455f8aad094e06e2188c1f500de2b7450e8abf15961134225838706220d7a0fac06f15ba28741c18aad03ea3fba1c1cad1159600cc89686ed0d4a1c9c52843118dfe1c4c39783bf088e2b1c0c483d7147106e61c1831106bd06ce25386d70cc2355a037c0e3089e114404284ed089a112c2b081b90c3217ac0d980ab06fa29bc5658abf00de1cac22246198a2a0df45378abf00de197c37185e1936629420dcc08509da06e40d9851507322ab20dcd113155906ce30f844d036606e430c844b1c72435c4fd8d6710d9113e12f85470bc23c8456c840d222a100422745e194a22ab429d8a8f00722b74568849b119612e453044519d96096c276808500a21784228807509be36ec2b084ba88a3187c22881b303721864225886b1ace27da2f0cecb00a20214276861f08a211340d981b90c3228b42f08397076e28ac4348d6713e928b612d8eca8bc3178471c851494571ca487d49e580f6279243ac875182d289e28a8915215d0b367b182cc944b2d147d3823094433b4413048cb8b7a3d623fdc05f002e016c38ac05508d91aae04380d48b4338fc2d0468d89e6375a33cc4a51bda34020bac3db02e9174651386108af339d43fb4175882205d219bc9c70413232c424417582ea082419b8dad0d190cde10481751c56005c192c1bb0d1908263298469038217443fd8175064a38ac00b8e390bd628ac28283930732098451082e9145a289424a854d04c2090c19b813f07a20f740228a31041219e434d876d0af22e8451b8fe70d561c5451e8b6b16b62b8c5b84a3d805e1c9c5f74a3799c62dd467e836319f115e62bc849b09522fd458a8b7f114e2fc2104cd190cbe3f9c1048a9908e2332c65e8b5315023322518ca31138e212445c8087163d28c66058b1b1706301c1b18c0c945b1414715822706aa4052515c65308d207042e88175064a38ac00b86110c162a4417485d91452089c246808107411fae3f5903e9453289413047fb8ca611a40df8a288ba317443fd4a29945236b41544a299d1638ac0df8325002e14147fb4a27a2be182a0baca271452194c23481bf1c56005c2858505064a38e4515860d1cea0bbc770827702e928ae3008a209453194c30585dd0c2238e41774a279c72194c51082ef0bba182c85d839307a2103c1ee8d971d55289629a825694430c9471580170ca6422409f8d5a943704bc1304a17915e076441c4a159c0e0192507c0991e664602506c3551e8921d658f838f184d045608a88748af704542bd4a0b822a29924ffc1151d6927b608a8f9691b7045446d40dd822a03724f2c1151e49201608a8804826b045409a4821822a20824efc1151b01277608a901c930b045482b4983822a38422efc1150bbd23b608a88ec878f04541e3495b822a31ba4aac115221d03f608a80fc927f04547544931822a344a0cbc115032d138608a84e0922b04548624909822a371247cc1151c7916ae08a85aa91cf04546e648e5822a2972471c1151645233e08a8fba918b045472648bd822a37ba353c1150d4d22ee08a8e948d7b045435e48b7822a2b0a456c1151c41168608a85a0914b045469140e5822a03923f4c1150fd11f7608a87dc853f045414f47a5822a1e922b2c1150ac91f6e08a87da8f9b04543e647c9822a1f220b9c11502e51f1608a87c48f4704543d14873822a34720b1c11502c51e1608a878481ff045407f4667822a199a31bc1150c6d18a608a862881eb045407a455d822a15720eac11503a9202605c80d68f7325b447f890912061c2c48247479fba46b236cc1dd01b11ace45e8915115d1a0e3168e608c7314f42618bde8c6704546c086b08c5726e442686831305164e0ec889500be21322c1c5830b261252236c11503c62aca0fec1850e8907ee36c86dd0d5e1a840fe81fb08da000c10c4293806a0a4a2f0c051015517262f082f28acf47248c88cd306fe33ba12aced122c2095227fc395223910a61178f64865f41243dd4301834a145a17fc32f0acd08f62c7880883ff07fc11e8bcb0476329a11ec237047a2ffa0ffcb1716ee08e45a541cf85fa1d1a0e4c68f0d421d742de85ef08dd070e2de8ba0822b073c08a82ff038607240ff805f07b60f74214829506021ee479088f8885304541ed84ff05fe0c0417882dd15462a1c7af8a9e860307fc02f8f7b022a0f6c319862b034a182a0ffc301039e045479081fe860304541e883dd07b613fc0e181c90602068c2e488b910e628b4359842900622ba4575863915c121ce5068a2714162884515868f0eb7154c78485448d6728b40c484290062))))) (q (q (q (ReplayFast.packedGroup 6 0x8673280210a1d025e7718096818706943088e6506660a9204bc2a9025e06fc0e68d070cf62fda013c0c30faa0164061880112c204740a38801029609644a388fd1c7225a40f282a505463adc6d681c5004e0f7c0d140279c72025c40580270fc5047608e8e651dc5051e0fc80e51b5a3b8c0ce881f119e051c04b481f83ca068c1ee878a8187200412f8f670cc6030c2d9880f9c7210da061c2590af6203c17680511c0a079412f89090672030c4aa82a4901f143c771811d83ca399c1228097023a06a2400cd970b2a20323edc2ed034a43623c8c88912ad0eb609d81dd07591e3e0d2874b965e1d160d28d6c8e6312e446540dd807a03740718fbf206201c40b145a18a1a14142d0452d8a6214d412182a1099e38fc256852c8a33146445844eb9e7a012c275472f9ae22002396c13707c51cae17390b88df740541c78eb900921bea389c4a5149617bc7db471187162fa237fcc9d1946326c3028bc48de32c245418b448d4f097c00b82f10d063ffa302c0350c09197626b8ae28c0b292c351867d0d361c3c8a08d2f087634d22d8c82d105e42fc4374529a02a00ec858903101ee18da275c049032d128e60887da815300ec054444da39a1072138c837120e361c477422180ea3b0a072c55f050e3d4430286090bfe07e4138822100be3784251859109d616cc0a7844d01ca0f6c1d28d3f0f162814271919289d73cfc20e44a380c20882248c26100b6235a110c60902260a1c11082ee86f3057c45742218c120f6c1108287074a1e2c15f8b09120109c6304849104e20de2248c491050e3c6415f860909462c941ed83a5232d128e143805f0c1217fc79f8d968923157c14390131ea21824072822086f30de42af82871ea2088413f802303560f6c72d8f19057e464a1bcc55f050e09fc0118f19057e3aec68483db1ea218142ff81f90b221624581844d06f644341bc84831bca1a9c20088b286f70fcc4ad427187b608841d2415f82be320a129c833094508862af828702263f1c13f86050bfe088413088331d8616442514221844218140fc8e2f089a161c29491528443157c14381131f8e0a02089c55f030a38e42c4833305da0bac8bd8f99050209f40748023003a051c1108d9d04a63dcc0cb839506fa033c22685b30b6238bc13090f71aea0dec2688113083a054c64683d909221d144cd88fe822706142f5834504e2044c01b84918e2e46d2089cc8d0632044c3768bed0ffa2e7a089cd0b02261c5a138c99b11f9094e19982eb044236742af82ed0502008c7cc917b1882070412982571ada0982129c55f03f212447f984b11605033e12980cf18ad08862af833305da0bac13e8281028e0aa419982eb0abe0bb4140802304fa051c1388197044207e42c884ea8443093c11042718666157c17682eb0502005400e8f9903f209c432e8e091165197619982ed07b635944b043338b220cca067c52b019d0cce1998651188e197486c8f188cbb0ccc3288c471f322fdc73282a887b31b7c6b78b9486670f641ed865d07360984051809b10fe162471c855f03f21bfc702824f1b521f2c3788ed122660ccc20e46ff9f32367468b82568de30f4c5bc465d9cca157c32e8e05202e00540208bf721b20aa413f465d9cca157c7cc8bf70cba405c00a82a90505197643f8e650cb9035e05b80d68cbb157c50d916c8af718241ec85fd0c0600842ae829f095a421c0508609048a28fc1304021804218241ecc3df035100861ef86f107b218d425681a50af628d47028e3904b23e1c32e859500411bc60d2857b095a182468b8e7104c11a568ba894912ea211472b89768af7182468b83d9034a156431a8245095a141474d80a10146468c24a86950de21e3c2bd8fdd152e0982378c609048a156474d85fd07ae0e641be81e30b1216546cb86d7a0ee456a34acd771bee3f7451443d98ab218d4304824521ae344489484dd097e0f640d4839711a51a4e12f8017102519868958a208c3f090c150881e8c33094484f41cf97ee345c3fd406f80de073a2f3c06f227517860378e6a8afb01bc69042f980de0be222ac06f0d2511460378694889f01bc3c8444d8c0a17fc2ae444b85da048a224c1e303463fd40e387fa888f17747e244458c9e474a1c7c04b1d710cbe66e907e803f413c17b400789ba0d4c0e9801f04be0ddc0038d6916a22d845878f571699007e2568f02800f001c5f5853b02422f6436f8bcf0f7600cc7d44007a0c6097c1bb838f0a760d5c018801f10ce08b46218c4b1b0a11146008749065e011c00390d10e95007e12f837720c6048401881ef071e005c7ce869b0d461a7468c86eb0e0211146258cc3196215242a38069060e309464280470056003c14b829901d2318c3c2827f050639ec1a289e5145e45548e0801f0bce00f47f590eb107218f404488ae888b048426e853b2002132483b88cb20c212b4180438f8a762c241c78cf317da2d3c6628cb31466394c3dd438f961204841c78beb20321b7c5e790011b110e3e7ce869d0e020e3c6008c4b1b0a451a1c7cf9d0d3a1c0434f87590d363464357803103de01a426a87551eca0acc8679167071e21d480084c91952011c0158455060e003c14b82990a9a03a41418c6083eb269c45f84411359045612f801703ea11142be85fd022911160fa84ad0caa17143e68517088a097c00b81f50b8a) (q (ReplayFast.packedGroup 6 0x9ac1524119802e0462416c07b13d91cde28689dc815f091405746f5848a280a378c1bd13051afe13582a28d1b0bdc17982c305211566416885e878315641e045fb9e8e1a3a293c7a3225113668e7884688b3116440744ab870620fc046883088b30e0c0468836884f252c4ae8900865b27bc49a41b58f2a1ddc0da86bf0e6d0ca60438de905c3375477841db85c2076c22084f30d1a186c6e740a1865202840ef861704b6057c50689191612083412a89b5137222544d78deb12a10ca630b8a0d07ba0f6c224891903721bc2050c6170822283412d853b0bf624641948b090cb2152c7218527165e0bdc83680a107ba0a42194c65903be28342ba87bd12c238a419486190a950ca685e826b07c20a320efc41311fe0f741ed81df082e283479384790902337401f84d9133e100c1e8847d099e057c30b84ab22560ca421389b1135e11641968cc089570a4480a88b309560a0c8bc919283bf23fc20b84031e4e120401f83db099e057c5068315224e25ec446897112fa077c82c87390dea0d2419689792256475247fc40f13691d0e3a181a9046222ba436c1a910d920760308f44846708cc40e478f8952129467b41b984be005c3c74193807608847e581b9032523be26f9007044523ae87386b3201a325a472cc1711bb00ac65448d3995a08145f348d183ce367a443c78b1e52333a420c47909062d02211c841110e24b44a1842312890dce1b9803900622d322d2c5a518e10dce8d28bce86530ca423d8373178e10aa1c7c64f037615720aec15d071d233e06583b101320d02139c8cf11d60a4414a88e504e60bca467c9f305ee1bfa444caf7161600bc5bd487f896e09ea1afc4dd06be145a437c5c50b8e24fa436c743118121ae2d48ba481ef006c00880f701c640c431b48698c92248237fc3dd17220f441ed86fe8f5f24f4442883f12560eb449c419999fe04fa0c9c2451b4e01d40c98199155e00b43d7824f01e920ce51d8a4a80171b0468c82991fa6002c848482f92a620bc6528bfa905f08e4593427184e225b2416c9e713c2234470d89e2904f4544643481f8b7a414a3e6c5bd0365092622886bb0491123e24784810a25053e2fe814e83971f346dd88051f4e09440e581d490272d345b0834722e22d421c1c0890705203e4608827115d1c963738725118d202e1a2900d20ed136623d84d8900f14542d48915208120067f088fc8fcf43f41f647e3852225b23efc195033607523eac84312d6251c50989688927193c2494747953a06a235ccbcd133d1ad66198e468cf72cf459d8b430c0a2c1a30bc35503f117de1aa807289ef038c05543e599ca2e6c8398be8878710845cb435f834a144a0afca0d02bd0d3e1e88be682bf057c5f685f702bf0f741a786b5007e0134793848107b619ec1ff840301c607941af840507ca0f0c460844d02bd0f0e52b86b917d233c42a984f707850d7e1e883dd07b6185c5ae874706be33923a5c0810bc628621afcb9917ce0d7c675474799ca0e445ae46b987222bec5b28605161d0f0e1e180f117351ad61a7813f080a19ea0f2c1e51abd19ee793866f88f23cca331c22f0359185e1a78d2b08f23ccc20280e3027d0d7e11d835e8bef0f6c67b8cef07a20f746748605173d16ce49886030f460f5a2bbc791138e22e45298ac91b7104b62fb812c89ff1454873905b209911fe21e86b88087010c27f4437894211bc2bb85ef0aa63392199c0b701b2375472f432f8fbe1f4211fc4a504763ce20fcc0e30151069e4988511029f180c2ae4147846201445a24135853a402c003412d82922302050c25f002e16142cb8812804300842c480a104be005c08ecf8b088902860508097823a025c01085890c9e41048858cdd099e3cfc17681e50c9e037c02c805301c6283409a8eb1166e282a08ec0c30041028601080a10187162419740a18042162405084ed0889028617682eb1c721d3c4b4896b231e43dc4b14097812e143428280210b1235ec04b850b09da38e4150824510160bb44b4830f12d5025e01080278b121112010c801004e0084051809b0142005c3fa8097018639946d680e50545030e051809b1749025e00b8e9b1749008640080271c72025c2d980211d3610dc00b4021804e200401082eb012e18d46d680e501860a8c0e68ff507c246b412b40c39002009c04b8e390b66030c21b82608187142c71740979002009c84580970a161d2a04bc801004e025c08e8e390e9e030c010802300260bac4b48261043e0a940728281025a13b4484851b1f3e25aa096c47d1fb604bc6ce87471c123c4a08ec8010552053c40740c390020aa44038ba48043008468382a8812f0bb409680211dc6282404d90b8804f38e4013809705d60bb44b48961108623f4061825b128e022c3a78e4b0cde1adc05b80d708fe185c6f989988187025c176802705d6200413080c31a22435c6988d9d054a0a8c31a87e68187025c16c8e39004e0bb44b4880112c223f4421808b0186435408e866305da0bac71c8147203e3dcc1e783e306aa10720a3ce39083a0d5487b919e823b025c16c8e39004e0bb44b4880105d6258447e88430116030c1308dad05520a940df81cd12aa122c705812f1b3a069c7ee83dd1ac9030e1308e390e9e15ec08982a5054618d40e68257041a25ac27a90590d6a08fa04bc0271002030c1309025012e) (ReplayFast.packedGroup 6 0xd416986570dbe16dc12180931b0a048406b82010d361abc68c8a9919862d44800822d0f06084c1038f1f05660a6429687c518c10b4e36f809300321d3c6c2812101ae080434d869d0d5e34643808a9919862d44800822d0f0601a4263891f042e14747cf426f8a4219341d540d7984a305c7ab8c1a812700641a2830f172a0d1400c80730076029405480d70ba609bc187837d030a021483b80930dbe048443588b30a52008401a8fbd192e1a8c33e86eb067205dc1b89061052a337431e8d3505a606ac656437184c221ac2e285c706e225ac42190a712d235e489a831286e321ac146858d11da0faa19cc2dd052a0a342bf828281af035c049c153068a00641878073007602940c2801700aa024a06bd07704de0d1400c830f00e600ec0528085116614a401086df192e0ce476880d702ee44f420e90d5138e21246dc8a53060608e473c40d785ba0a54146855f0506035c86a86251bba107219cc01904c209be1a28019061e09bc5ca4093805a03a4049430f82ce1bea137c345003202a41be826f02421b7c01a834504021a8c33e801900e600ec052853b030a32c46549077182e1364087426f8d921b7a0e8d12102ce0742049c12107b1020e45b88b28033038c13783a5003100965418294803309bc071878b0032038c06880251a4a0a9a012c0e3004a09bc36f8f1f061e16dc0688093123208ec0418b4c804b0064207802484df038c068805104de0df4153c6df024236145398dfa84df006401285b701c6096436f805104be03447b38f05091e277c15386f909ba333c13742a7803200942db86df01c6097c1538e890a2617ac24b84ad20c20dcc39942a7803200942db86df00a2038c12f80d106fa0a9c1228fc10df209ba153c37d01c6096412f8019067200942db86df00a20344452849704df36145398b4d16c2020e7ab8b508033038c12f912b0c6a189c299852f0032378418784cf095a24547e08511048a168200cc0e3074a097c0718255161224840298059225614bc2998635214a039c06f907700be020c267878b0f8e3c7c61680191215020e3e189c711fa0a9c152837104de412c62a402581c61b7c187907704be020c02887091c563a24749837d004a13fc4b686c920891c2636f805f0dcf271c0becd8510ce08b4883408381c60c3c71583a50106097c0be8f1e81070e941ff805f04be1e2c44a825912a226dc4d7870913610096187834521aa38ac0f580df2192014c02c825f00a2439c82d8e890fc21a440418625073a0f8c1528025026209ac475430f81ce017c12f90770fe21c1440784ed00b2014c12c8db90f5a294c3c8830f0dce04c46af480f8fe2017c83b834504b2271c58482551aaa45841cf844c8fe3017c1a28d988d33317c7aa8bb689cf139c34c46b391663ae446d87a884fb3d8c13e42cf8d660b3c4f9412d835204b23e7c2d520522b023e4c64f0c021fa4865472d8e5a0e72382c05f1b2d15de02f825f0aee38a226cc4b70d361a7468c870100560aac263445985ce029a1d9c59516510cb6407845909b10be65e88d0285770df428a878a84db0df40558cce82fb2504196412385f21d7a08ec5890239033e067841112d20ff40318055024a048c1438704819f10444b48063134e01541fe803b024a017c00b8291052a098c16c82e7132a1f2404d8141005a1fec13680cf13121b5c2028043138a05f44e582bb0da21c7470b8e1906560ecc4df47c980be0ff403180a88e0b00ec02f816100e60f4c47446d7850e3a8a251c41112d110ae00b84a287fb049422443f78972000413d43e9854a09bc842435f8356408c1f143359d66381a133cb1316e22bfc4198b66837303a445981531e29060615489c681af3b8c50440bd8f2236e4424918301ad00a661e8475005101ee5d38beb176e099c5f7402580f602f401e835f00a6039c06f80f5004a3ff4895802d0902287a012c35f01be039c029807b050a0a2c0dc807f030200920dcc35f01be039c07a805304b206e403d828b02ce1be4142803d07aa0fa2012c07b06be01440688259066a037c07380bd00fe07540988024866b097c8108a1e8303059c20783ff066a22f2012c16707aa06040dc807b050a46fc36b802507021b82012c02514b6211c201873711c10fa6028825f01a200b47e790ad1d2634a448481c505461b5c3d687f110261b7c5398d8486bf01ec05e84dd02ce3ae480a83d502ba012446d835f1dca095475f87ce86bf0d7c1308547034a0ee41f48fce86bf0a2c12b8ed10c6a18bc2678ff307fa10ac1f491bb083906e603d837d199e02f6831816703723a2405e809f0c0e180471587a10dc106e60b38eb9202a0f5446d9155145e3bdc1f481b921ed02f61af848109ba00f40b38053017a039c7448f750f9207541fb88f8866b059c15286e1054618946f0815c80f7059c142803d068a015c03080170262104c200856907aa103409b807b105239ba03dc06100ae0d1419a807b010220b4382835f08f211f47148135054a392413048898b7a2fba416c34522b51c1603f8081002e07b441682a51d3618b479d4335802e0e747d989b50e0a0cd211fc389047d10a625284288d07188c341477b8ef62222420c4891081124e2c4849289d7038c275485f81ca3cda089c57b0225164e0eb85928de3071c37848478b6e226a41fca8b125d127624e8ab09063))) (q (q (ReplayFast.packedGroup 6 0xf7c65a43618b7216ec2de857c84bb097465842d3979e00c411784a505a634021add0451f590b4e34f87590f2632ba14dc55500160d6a133c285172508b62fb8ec280df19342f685ef08ba1cd439e891b121a23c435b806f05363742048c28321a501ae7659184801f28341ee835507a2125c13382d300620d8c0078b8d173a12a410086a10eba15142a98b98801f0b4c1b184a9141a0f741aa84af07a2125c1c9826700d60c2401f839906fa292c34d86a30d421a7432f867d0cd61d74380800f19ca06240488f391fd2043c0688237045a054c80a86ff078a0d8475543c596d2290c6334361895213b42a285bd08ea11cc2a78551098e11bc1b0853b0c8a17ac2908fa114d61782007ca4b0d421d7434d84a9006207bc2a9860501e23c540078153008a01940688051169230c42a28c5286c728341ee835507a2125c1338ba119e20d8c67542d3892e28341ee835507a2099c1ee82d316f9099e1cc8267162a2c1c5798ab516262c5c588849b1f5a154c32e426787320df41338b7117422dac5ba842101e2127c3478d2d1e2a1a6c42c81530cbe1c3c37f8f311ea62cb4632805109be0afc80a822684cf0e64254826716022e3457f8afd0b7a154c2108fad0eda1dd438786a5078a0014393426789520e6433d84d916da16f413344d9873207ca24bc3d107ba28341c98399092e2d6c5ac8b0d16ae181457c449787a20f74506839317ba125c5cb84a914961a843ae84d919ae31fc7d78cda89b3181466644979742337c6718bd719b1124617d8b9c82671654099861087833b041e08e9c891f08cc7da8b4488bf176c7534455990e2ef488d823b00ea2ce2223c7610ee217e221fc9131ab10fae318898c87d32ee43648c6887b32e3451181890cca2cd21e3c88710d90eee1ef8b92876b10fc15e43ab83c240cc3398dc6871b191c21e8ec686e340b430f434f8c2a186c2a143478c5e0ebc36d88ac86730e5c05542fb97d633d4673860519d90b5628a857b01550b4e5f48363069d0b3e50882d4859b021c73e42a7897209ea109ce2b0a2907ce3028b5c823b01344c24027823a162466e907f04c2090c01382ed0f92193c22385b7099e39cc2b284170bd600846428c8918b631ec24d85550ae21db468c8a991811047600b811c8347068c6fe81a8836b05a440281a08323038c11041818b9e1c6a0bec0e91add04f622081b481db168c2b540eb8822225206bc47b0916137488640d3811e3b4409e910900320d140478ed1027a14ac1dc804922422e54069907701ae1b7c0be918101d603b426e917f01621d1428b8497095a3ef483084250d421d740c085b708de20e448f86471d8905f6047825502f906061a2841d20e236e47fd87d310921e4445c8d870f2a276a076c019002e035c1a2808f1da204f48c0836922121424060852b0772012489090850a922312069c0d700320d140478ed1027a14ac1dc8049224207048c0801701d6152426e80d308d2142406088c5210903ae83b808f1da204f429583b901ae073412a8093161238bc893818081a7035c00c808f1da204f4884874f112a14ac3a283450772012436f907722422e54058918115ce125c7de8f150d461a8407580ed0cfa1b2c08782fb030a114422a83bb029a1a240c8818901a616c20c8c1911e02023441c41ad95da0b3c16640d78dbe023c768813d0a56006400b805b23820d141dc804922422e5409081b8811f035c12d80d7012600641a29077011e45840b990151cd235446aa839f224e152c8e68a4c82e7005c0b0816900b601540b98a111b3622da047c08f003205c441481f301ae023c00c817d142e024c1b98d850dbe14ec48c82a7035a426c78f814d0a161cec48f8851124907ce06b808f003205f404983731b0a05c483b86df0a7607cc0d68f1f1232103c20885090a06005c47e83370b5a0fa20f9c01922ba05c2047c0d71c8606141a280190dbe024c0be81711b0a0484034808f14aa084c0f982d32242006c0e8878a85a746e460a87fb0e9e426c0a6873b08be247a109cd61071a27940e841f3830a247c47e891b1e5e42ac49240d781ae04f20e8c37d234104f600c826081af1b7c09e8243012600641a2824f04a241dc06b812106e605c4100869b0d46346437581f3198632a460d90011fce081c02282970532448463083c70de227fc45b81d120d63c7c31e823b20c21e944e341d1878e3e9c8bc82bf0f4a06a419b40d7a0ee04f412886df048604840b881d1042616dc1698b951f7a1a6c06b8d191532330c8008207052e0a6463083c703561e9465f883320c10b4e00c8017068a44840b3803d0d660f5400d886b192e169c11b83b484270d141098b9502ce1b846cb41d18126048436f8019068a103c1098b952242059c35981d1003623f40f38d9f1449084e7de869b12da34640f98cc3098625aa0f9ca99184a0d1c60b4171812637ea09ec17d02e2059c36f8093048600648328d850d361abc0f9841712420d141098839123637a4381873521ea247c20480b90a420d1448e813c8427381c86a86350f721754248417180320d1483b8171042643540be87af123a24820bec6df012605f2109c6df20ee024c3734171868a0064459809305a62e5410985a91d7a04bc86a86270a6214b40b88b0910f2240c41b83ad12090b4e01e88d707be133a109c6df0b6e0d1400c88b30486) (ReplayFast.packedGroup 6 0x2f3c0018c3f00a204840798fbd04022e4c7e5837281e7000c61f8091057e317c65881210d361a7438080f30a76062c25a84c681e731cc0018c3f19623f2465a800b182d02460008cb1179e000c61f8b8b09be014487d8e451b3a18647d385e506e6096c3568c170046006c4b690c7068a034c80a833f1d92058c242809121cd02560008003187e03cc822896d031a43ec0008cb1179e31cc0799045000630fc65a896d031a048407d847906e61c9c34e8701012a062c04e8514831b0b2c163828e8317137c29d8a8904b611ac00d8d7f068a0cfc0694095979e32c463980f3196a0dcc39386a30cd62d340018c3f024203ec317862d121214342ed8caf1922286411b8095195503ee07d8373031628d486f85dd0139062e0fb853b04b6232c72284b50d0503ee27384df00ea43ec2468a890bba428a079c62f0c4618b40008003187e01440a787a31d8203cc87d848d0596064c14640f3979e04845a683d307be32b45c98bd3195d00066588bcf000630fc09085b701e6000466e89310ab612b429d8df9096a131c3a986a51f7a0eea079c6351aa2151c89b84cf122a02041ce400199622f3c6398003187e2e2c26f805103ee00043438ecb1cd245842ae837300361ab46018343095a32a4069881f1969000600087a5196900060018c3f182e16dc5c584df00a232c45e7800121f63e9c2f28373218e0d144ff400198e62f3c6588c17097216dc09091db01e600041b98727218e232c35080d30a761d748738fad06ca32b2000cbcf000630fc60b85b719622e2c08a90e70a2a0e5c25d800101f6431a000cc1704860484658800101f70d1480680d281e731cc2b68c170b6e32c40018c3f024217ac327829b18be0afc306400d996a32cc64885f108dd000e0018cb3179e32c409080f30b6e003465a818b17261a3c419869b195a346407d8297208216a435890e706ca239207dc0fb19622f3c0c58b930d1e1a843ae80f30b6e04840068cb5106632b40d58f0718bd03ee6588bcf03162e4c347869d0e02003407d418b87aa32b4006818b18e62f3c6588cb50eb61c9a0c5c37302ab038c09b400d87be003464880031966055462f8287179e2e4c304812105ee0f4c1e2415598e632c45e78b930d1e1a8436580f30b6e0abc6398299182d03ce0018cb318e62f3c0068c9102aa12b442f8c5f196204840f78c1709720a641e98305195a155c07986c30d8a346c3508477040e08448ac415598e62f3c6588121001a324465a904512da305c07d87490ea6002c3528c5f1f7a099a07dccb5000632cc8228c1702aa32b465884b918e604840068c910f62131c1a280d30a76013407d86070c020ba4456898521ee0fe447c40fb9962305c65a8003196631cc3d880d3009a411409084b9098e14ec1a28155195a0034648820d20b6439c799833f07f6435470f80fb18be002c3b68f0681f703ec410826082ab32c46398bcf02420034648883317260a1462f800b0eda3eb2077c06113f900365e78cb104564564350875d001a411465a85f3195d003616c820d001a01b61ef874280cf2f3c65891590d421b742f582e5031a32ba006c00319662f3c658822b22b21a6c32f86af01c600ec2b08cab1f36365462f82b31f322e4c0068caf00ce0df47988421092d019e2bd84ad05b2091428a8f6d0b9e390c70e899308fe247a006c18b115d000e5e7822f09aa085c0068c9100da038c658915903f61a6c35782190006019c65785f50cf20b941be8185216d01b610b8bcf045e1294036400d842e2f3c11784a5001a01b65a6837314f100360068bcf045e037463982850516097462f400d979e2e4c01a821709aa08bc2528c731a021a6c35186af1a3219f43aa8219042a2d34006806700da038c13482ad192240140778185106e35bc0ee81550bcd0ab65c982ad0317062c65742ad979e2e4c01a8d010d421b7417140ef979e2e4c01a8287200a317c0c2845d01dd09a6071801700762f3c5c980351a021a6c3608d19196a0adc1348cad18be0414016804d11ca0a5c0d580f70529085e5e7822f094a0acc1698b4d056a0ab410b82b7195a34c47958297052a2f3c65a8b930e7e1a84365869b1a3231cc82282b102a6038c294835311c90ade5e78cb517261cfc350875d06b5085e1568cb5179e31cc15a82b309aa08bc25281ef155203e410b8eaf1e560a0c14283050a9a324415b85f10ff2204434d869f0eb20d8427d4217856a03e41698b4d00820ab45e782b309aa08bc27687f90d361abc16f8fa304f2019c10b824305ea3eac0a1833485eb01dc04d8567084d0b7e5e787f90d421d741428c91196a2f3c1ea8caf225e32b2156cc73179e0ad41598f99172632c42af82d3169a129434786a10d3e1b2c3ac82f509b2061416f87b506fa11cc15682971e8111ce5c98bcf0d1e1a74380869b1a32054c071847315e1136615a82b31f322e4c5e784a520e6125e1e98cac88e7305c1a283530f1a0aac47242f585663e645c98bcf1922206414380e5020a0bd41e2ccad030a41ca15ac2d3169a2f3c11784a518be0ad464883c5172600d4680869b1a32364c22ecc7302a6038c2948c1706a60a6446e43c585a62d3415a8c91179e08bc06e828b18e6097665a855504b90d8628f836086c703a469642d385a60d8c5c98069179e08bc27682030d4619ac5e78031010a32bc3c58d3886c7)) (q (ReplayFast.packedGroup 6 0x26e04d8bea817b2ce45a88b61161e207c5b2409b8f9a2fba03fc22b0242000c120808304be14ec03f8e43013604d404281151ec202a4031825b02f6008405e8297026e066482a812d06360dfc3768b9b0ffa2fa20ccccbb19a2307c2298b9682f72ef46428c7b190631f401c837f163104d603f825f0482026c1fe813504560dcc00180830a7604b45d78ccf0042001c0d4916b1daa04c416e4135845640540e8899e8137390c115808304be005c284850304ce15242a3825b01360ff480a80c10bbe3b7204dc2670a061424115808304be005c01d809b061e23148d890850182058438a407f84be01fc055803b014a099c039407f82f608ac1b980030482020c12f853b0a8e066423c847d0a0e12b409681d104da020403f8d3d13ca04d40d6916a833305ec115837300060904041853b0332333c096cf77025a2faa0bdc22b06e6000c120808304be005c1be85090a16140c133839d13ca15242a38a891dba177c2d68c0302f608440948bd103ea09a62088ef48483020c11580d283331374180417b86fa14ec3d1829d0d9212d424e8bea825b3ddc58c8bd881070d4c0d28083201a3db41be8aef0906013412f8ec9033210141ff8403202a42c412d8a89073a0d5c1498bd10f3d020e12f804d22460d4c29581a5002e13b42a4825b1afe047431684db045604b43378341141e233c28b848513ca15841be8dc90bd2020c1f18103034205ec45d88310e5609a442489c70f2222e419b80b722ee1e2400186710d9209020bdc40f0b1e05ec0c2812106260f920bdc58f15161eda081c8b302f622da041c3cf0206020a096c2b11d3e43542958549023a136c316825f009a448c0d28017056644c40638d49034200ec667839d0c26145c3198e29025a12b434642b38a923a7c1f7852b04be013489180170a4e0f8a158c25f06a61014459411d86a615741f9811c855f0d147aa8002855b4454807429f80061b245f4429b893e3d62134cbd1115e0f645df426786a609a4242806304ce0c7c12d83450a06142c284837d04be005c2d290850b5a0a6c1568e4302620a7c0d442ad8a160ab214dc50b05360ab618f825f002e14242818269090a42142d685a500c6096c20682ad066e02f2156c37d10590a6e284850304be005c1348485063e42142d685a500ba018c133825b068a142c1be8e4305ce391409886d705220f4c21f829b053f021405e915a85370df41ce835705f20a4e3a7829284d3018c133831f04b615242a385030a16142412f8017092a1e143d18291051e015c02e8f35026209a2149c79106060ccc424426985e639b403582d684cf140c284825f002e15242a382670f0a09a42d68353210909a6284850b0a060c7c2a3854904be005c20988bb04ce09a402e80570aca1fdc508802315120d4c3e742698f0a097c00b82f1058639d41af4267863e017402b85030a12097c00b84130a92151c285825b06fa2d046cb8269092a099c03586a684cf18fc133426986a6140c284825f002e104c5a08d970a92151c285831f04b60df4260862d04d223bc168826684d3151c1a984c10c5a0c7c12d850b00d63ffa133c2f105ba0fa212ec1751419025604a8449004109165cd8cf117d2339411fc4a9106508de89584e501a508ae1ed800e843345846254217862a002210acdab2369084618a80d3214208145f58bbd17b216f443f420d9aca080c4cf42078d92000a101cd6501a61eac06f80e707ea096448c919311ce2d120fdc83f1dfd06ae86a9041083901be12f806f1241064e7d684d7227d063614891791da631620c5c91709e626b20c3c407117103ee434892281e7205467040ed8fa20cbc3eb409d819230440ea4095824a0082048c0e30325019e0768da8801b12645f6400987ba000e0008cb3179e02445a680f30012000c61f8d9d057e317c04e8c72801300046598bcf01222d3410186a30cd61a6c68c8067047624840908cb1000630fc648800d1726061c11f8cab22c236741218c1705663f9c149800909e2452a006c00119662f3c0488b4d18e6003404a8c5f013a03ce65583cd195d02760008cb3179e02445a682030d3634646588003187e45841218c170972280204ac00119662f3c0488b4d04061a6c68c823b000630fc7cc82c91a120a2407c82971de64584040824f04b223940b1901b077d00360008cb3179e02445a682030d421d74822800c8123000c61f80750002038c110900f032606145c9809119220e6c5e78001196608e40908003187e367465782b30bea0a4a048c003187e038c0c98b930442061403a803b024207dc5e780f706c600b2033c00104be14ec0018c3f04b6458403380750736403a033c001196632ac2698bcf169a35946a940019962000c61f81f7179e137c000809501f6024482284ad182e019c29d85470a920a7c73a87a306f6034c7e14067812241142568003187e01445e78fc9146a3e84648857b044202745a682b3046e019a048cbcf01e632440c58b4d046e31cc048800112da32c407d8003187e2e2c0288c17014e431c48883450532317c37889f1031a27fc734418d83ee09448ed81a1138d062e048818b0d3634646588bcf01f6000c61f8b8b00a207dc03a8ecb0486305c01d8221218e3f9c3e5834514c503ee0018c3f00a22f3c01a80fa83172f3c0018c3f00a204847de820101f72e4c0c9837281e7) (ReplayFast.packedGroup 6 0x2ae45d891611575050e33280ab800e0c543c54031800e14ec0838031028602ac18a8d0d0cd2455c7c1869d0e02451c43a40ab8062001c0558827190502ae00180071c5e0d541ed86b10155050e018825b000e041c5848b6322c235ac0a580090972058c77e4031800e38bc12d853b020e050c0188b63027a45840a581f10972362400180090142058c5f68bdd09320c2426991470e921a5c2a6816b224e0c7c055416b8c4e1a4c78783210155058e003853b093e08ec2fd8b9e829741bc5d34031800e14ec0188beb19e6354c269916119a100c60a5849f006228cc34f869d0eb21c048a384c908e213f4613414b97da12640a581518eae1c048a38ba682972fb46a6916117b9050e003853b020e2c240a5803117d6050c5d8414b82962ec46268c4b093e28cc7a78d528297050c5f5914319e5050e0a18bed1c5a12e45d34143893e3e7434f869d0eb21c046a29147184d05061ed8150827b393c643413787b62a0a09ac0070a76321c5de8663185d04b61a3811c8247004c4af41078246041c58783150d920df43c58ccf000e3cb2091cd6902462d8458f84b916c22c3c083831506e61b2414d837d0f16333c29d8f2c82472d8459c8b0f020e2d94253831500721c9c7ab869b0d461a8434e8b510dd61d74380835302460d941f78b1f08f212d425e8aef00160f5426388cf16622bec29d8d771a6e343c23785eb110d048e5b28fad16b9041e5a683db161e2d945a683dd15f62d341e881f316bd032e0038514818f0f547fc40bb811239f203fc01301561184009807f129e245c08a85231356041c4d68021018e032c14b8893117e075c4c8820f02da02ec13182b90da21b4c38e86bb048e396418e90d51df6268a05dc20f1a76052c4d1813b0176268409180b71096027c8958341097e0a92091c2fd049102ee17e80bb0c761aec22840c7820e26b4063801300fe09ac2cd82e9156e23bc7324107822a004c48b89ab0c92253c29182fd018e01fc2f586cd09e62644834826b211e268c45f883b0b3a041c4d285cd087636fc2274107830646745f140c7802601fc31680c71062041a08ac0ab1351041e4a782fd122e172c055807f019626ac4d485230c92264410786cd135a176c4d28e0f0d9e113c2ce90d51345032e4eb80211df1031e00980ab08c1004e03f81070246090c06580c7134e045405382270025031e12c82430542031c80a41238baa09640ae803d05521afc064863504ae089c2f281632029041e03f85d504b2090c1508531043e041c0d0815d007a1bec48b82a30d7e235c14282891f4e07fc41785bd1355041e12180cb134e045408385d90765004e03f82430542004c0918115020e165414a41238baa096475c803d13d23b8a083c07f022a090c08390d5015626a41f889ad00fe029c48b84f30246268429b8e1f0ec6089c6ce848321c5048e29089ab134626442a0859d0245045603f8243020e0a840098259022a40f401f85291dc6052c024863504d6095c7d38d9d044e11ec78941158486041c150807f00260964294811504d604b409b82a9038a06fc09a41378c6a095c0e381c1026b170474582f2825b3e9c6ce8d650746267a08ac2a505460a4431a81c5039a165c2ca85c104ae3b3c5a041078542257c03f8259202a004e2ea81431c0e07a431a81070026201446b41078baa0682065c2a1129e257c03f80ab04b2031c4e780cb0042116487b89a90316463c4d040cb84b2245c22d8107139e119445f873b1096053435540c780fe050c2ea8e070c6a016c0da88d6815702ac12d894e8157031c05580b70195035e09281ce8197041c76289a6818f097c42540ab882202ac20e80ab1346224c09d825f109607744af800700fe096c72190db129e22fc17e80b7122e031c228814d0f11031e72188bf02d605bc0b689a5132209ac16b91610d6902ae86a807f818e253c08a8ef500be212c06b89ad019601fc45f812d134e14ec4d58917107635cc279863121d226847f1899f0a2a02ac2218b6e825b076c48b40cb81ae031c4a789ab1302167c77a805f1096005c06780cb03c2015405881b7017227ac4d087e71345035e77a895f0896035a08ac25b1351035e77a805f109626ac06b84110a32269a06bcd73122d032e77a805f1096116c4d589ad0c86031c4a7895f0196267c06b81e3024a017c00b9081085e096c0e7808502820e1c4d4830d019a2682065c1e1026d031e77a805f1096090c05b80c7025a033c065811503c226b409a899f026f0e340458916826b3bd40f1812500aa017c00b9081014605040bc842a825b031c4d480071dea017c42580b712be22fc0968651122e35cc1348107134e0af421a91cb134904b677a812d0822269a096c8bf135a3bd402f884b027a245a08acef500be212c05b89ab019e104432580cb01af44041fe8ef500be212c0f080851d8d032e06389a90fb6257a063c2431dea14ec23040bd895a001c3048fc921ce1722041c023079501fe0ec88be800f01fc0418ed11afe020c03f91810a76001c1be8393072e034c00183730259001e0d2807f026a020c29583b90196031c12f801701ae460408a80bd0a2e12b401e8aaf2242001c118828f11f904d6295825f05590456041918103a6034a05eca5700fe020c8c0852b0772045425680bd0c26097c42d832d000e0a5208ac08300fe097c00b80d70a2d)))) (q (q (q (ReplayFast.packedGroup 6 0x2484071814700a6037c00d805f0122031c59b840300121af418a88070155031e12f89210122038c0a38259003635741b68abd1f82337406340918122097c49080e3028e0184029825900362a2c66e84cf157a100c340822b13520cf4069409184be2484071814700c2096400d8a8b135202b432785151612458404840ad84be248400d84cf19ba038c083806100a6096488589850f4244ac38380d3011a077a055c25f1242038c030825916124584106401b8156006c12f8921015a01840718259157a3c9a056c05f04be02b452980ab1242018408a825921aa038c00c8b0922c21eaa056c0ab04be24840718bb48157097c49080510156038c5e840ab8456097c030801b00be294c08a896b143e038c02880ab0032016402984891ece3b242ea8e8c803711e400d806100a212bc07180ab84be248402f8bd114a6045400c90d51e65006e23d825f1242096405682250036123c111847900be02ac4b58a5305ce0ba48348323022a0d0406983150962002472e40ad84be24840718b0881571154112911a815301fc4af409381c60372048c72906a223347524071802e00ec69382ce808705843fd404182620a5414882e70dad00c60c68294805300c4014800716c601040188029000e38bc679893317d6321489b8239224e327c03a825f00762e9412d8e911b2d01060188029000e01040188029000e2d8c0a980310052097c0038cf312662fac7e584a5173a01d400b803b01ee0884016818502f901066798beb0472327a018c25b006100e61ca80028063001c0148cf300720104018802917d6001c679853b1c4d0106003802919e62054003802919e6097c1c8838b16c2010c0014039805233b2018c4d309aa0864668402984b600c40388039000600a412f80930c4e010446c82ac8083024c32886590c8202140388039000614ec0148f830d3a1c04020869f0eb202b412f80a9012223d447b883511f62352048c0290082001c006825f0a760242054c8f3107a24dc49d80b711f60af2049c071000e353c48d80070a96146c01c80030a7601c40148f830d3a1c043dd80410d3e1d640568085001a097c1d4870d0cee035441a8091a1a2092c214914706fa0d140544071812200a4020822f189201040148039237a000a01cc3db012200a4020825f0a7600e40218071045e13540498e2680e30c5401480410a760024070403980e2024401480410a76000c01c810b045e02aa085c0030052001c12f820506fa0ddc2b340e1970e313c6248c4509a60e1438940ab989e31241c585ef0a71024e1be861680e3024403883150012097c02180290082001c006853b012602ac5d08b85171a12e47ad40ab80520104003800d0a7600d407080ab189e335467883850cc50386003914f026902ae01a81c9119612e461140938e2e046c88d81c9100501c604983450052000c01c804104be005c29d803b22de0134858890f02a61a8c33e80ab01ba061460880711a9600b41be80e90cc6042c5c3407183c601c488a887315dd03760398ec2815704940ae80e11d850246018800700ea44dc8938e2f1f6a18a4245847b09a24584014804104be14ec04885990076352c748837d0736389c11c86fe812300c478b8fb5000e38bc89b912704be01d404880ab068a161c32c91610052010400b9179007608846a5896d04e208e48eb80f7057e14a41cd802d07a2045a055c03100ea3c5c7da84d122c200a4020825f0a7608846a5837d0156389c11c86ff05ce0d544af40ab800e0e6a050cf77000500a60188041000e14ec0b1802916fa02445d884d5014208cc0a140a182c600a45be8bbd01ba0024145828501562fbc5828dbc806f370c1e98be6805314ec0b18029000600dc0208711014100a65f483db02c60104003800d04be14ec5f780290006010c0a88bdc80532fbc01b802882a317bc269838502a213e20b1c163068a097c01d804d04b60194039816902c2029421587fb080a233a0b1c0850082001c71790db04be05c402191810c2e0f6c1168bbd02c62fbc5f490971c8617bc2de89f910e2281c4ea8fa4828700247e680ab8e2201060038bed000e321c0208003093e14ec0048b9f006a0f6c67b8731184d0106020803104be005c003803b009a0d4c03990b1005a448c052815301d22e7c0c28e7e8083001c66284b7062a2fb4018808502e200e4006825f0a7617ec58c8f79173e0df43a98041202e44e435282331f0502868b18ba68063001c08380ab00060024018814b000e2d8c0068107027a050c050400d893e0032050c4b9000e14ec26387530d4a02840b5cbed1f7a2e7a050c25b000e2c248b0810704763bf455e80a08287001c5b185bd028100c601880ab0012295c00180070a76050c0b58c85177a321c63d900103de127c519830707b61a6c350869d19121d74380816d0ade32e20b6c3db191211d43cc8c8282d700c40558345000e38bc001825f007e05ac7718a1482d7001c71780310156000c0b1825b028605ac20889c682d7097c4918839123e0784458873b029a426c06c852b2389058e32a8f0e82870d1412f8007065645bc2a591270cb220e448f89230692390445840ab800e041c18a80ab027a433c3cf40ab84b600c418a80d3000e0d148b7854b0cb2449c12f80ab161245846b2839f089a05cc2028a0e815702ac00381070066096c29d814317da) (ReplayFast.packedGroup 6 0x70e0e18b8c832f22245de4173832e05ca02cc521090d006e2759144802f005c02c400b8016006a038c00b00e10a1e00583388107002c04141038016040a05ec0170179027600b809c850b002c4044133801604ca139c00b0ab106d600b81b484e3002c89141a1802e0682136c00b20790606005818084d7002c16a426980161a52013c00b004d099e00b84fe84cb002c35941b9801606e2131c0170a4d098600b82fe84bf002c2164259802e160a126c00b04d9092e005872c8493005c1c74247801612aa120c0171a6508ee00584228473002c392423780161f52118c00b0d7108be005832c845b005c2d9422580162882111c00b22250886005830e843f002c29441138016044a0aec00b02b908660058a168413002c104421380160cda107c0170af101ce0058072841b005c1eb4203802e0c920ffc0170fd507de0058a1a83eb002c31541f3802e11b20acc00b02b1030600b80c08233002c08c41ef801627fa0f6c00b224107ae00584ca83d3002c75c41e58016005c3ce41df8016379a0ebc00b13c904fe005813e83a7005c6bd41cf801643e20e6c00b0e9d07260058438838f005c70941bb802e2d020d6c0170fc9069e00586d4834b002c45941a3802e15a20cec00b10550666005885a831b002c7e3418b8016218a0c1c01722a505ee00585ce82f3002c41c417380163e3a0b8c0171ce905be00b869082db005c2d5416b802e3cd20b1c0171d35036e00b80da82bf005c53f415180162b920a5c00b202d052600b87dc828f002c3434143802e261a09cc017186d04de00b9128826b002c87b41298016212208dc00b2029045e00b881a822b005c333410b802e1fd207bc00b04c103d600581ec81cf002c42140e380162112032c00b00c900b600b802c81c3005c24a40df8016213a06ec00b109503460058854815b002c43240ab80162092052c00b10a5027e0058856812f002c42640918016218200bc00b002d02367ee84e318a101be0cb82ef0bba0bda030c8a113860eb44e4405f801601cc052405992620d741eb4053805226a2023c299008e4242028c433206900ce05881b70f2d00c60f081dd134e1044449401b9bee0bac089861080333d545d3400f872a185a005c06104be006c046800b0062003c00c9171215e439c8654031801608ac00584ad011a038c019801b00c2097c00c9171073a137485981a68017038c01983a504b200cc071800b0742458400d805f00a601641f0874303ca2a2a005c0e304b200cc87080610036038c22280e701be0234029805100163b2486a862101a607141ee80ac80170144019837d01c6041c0488b09003600c422282590016247c4928bed00de2fba028c01b19ba133c03080e300be039c06f808d0066014c02c82371d1a45c485780508017006c01880e3161200cc1be81070122247c267805f04b2039c06f805300b203443c78f9d14e61a6c6258c4d189e30040058311185601bc07e8e8c812303446438bbd190a30bc24c8a7280bf07dc09c405181ea03f41488fff0f7a23f2019c0e30066006c029805900c2017c04680df01ce006418a881d1e4e002424084b1080611140f282728067097c00d806122e2289c071803302be1e2a019c01b00c2077c1068da5232500c6207801b803600cc02880310119014612f82128063038c12c8031006601445849161040501463c5891880670234030801b006200640268dd3003600c471580e304be439c1d2401b80c2017c028841d21aa038c018801b00650146028805f012e00c403080e304b202444e387ad0e0a15dc0a3809f01561cdc82e8b088157017c20e409180c2017c6cc405180c2017c6cc806101c600c402f805900a6024400c801b0f5a271c0a38f3522ca2082018c0ab00c2017c6cc80e300a20c5402f8d97138e002412c803081570ffc06f83db00a638ac0f580e3007e017c1ee82730e8e43c40ce829080a3038c046801b803601448a68c84811b024418a803f00c2002407380e300a6023437f814712fe22bc41d89d712be0524132807e811b0184048825900a6038c07380df062a002404680ab01ba257c018c3db045600c458440dd8c4243541c085a9038a3c3c32780ad050e068c54540ad80be43c4139408d80c2038c054891700a301440834033815a0184071810700060964055803300a304f40288bd0806700cc02f895f1dea02342db8f77018f2e9c1538bea8157018448b4091812202ac056c06101c6051c48b40ab800601840718107006602ac1be8f77174e456c5f582a70b6e01fa055c06101c6041c12c899f011b006c48b808d129e22fc17382ed13221b344d6409180c2257a00dc25f1242017c00d80e3012201445e8802100a6051c02c8e931e6a2084873806101590246055825f1242038c12c8abc803702ac1be825f1242038c0a3810704b2006c2db809116122d8c0a5800d22c212e41cf84c7062a1d4c3a680090d4a1d640b5823b17ba134c27c85eb026d024612f892101c6051c030805300b2024474990e71e6a2084056c22b2072034c4d4409180a202ac048825f1242038c0a380e70036182474590af025209340dd40ab8036103c055809104be2484071814700c2006c54589a9015a193c28a88df212902ae12f892101c6017c05580510a2a025c5e840ab84be2484071814700c2096458480ab1d9a0b9c4b5409184be)) (q (ReplayFast.packedGroup 6 0x12bc23e8479008a0d140698ec91d05020e0388015008a11f47a880f91f460afc161800709da03dc17b8e8f07fa066c4b581150c6e00f403291db081a146c0e68f9f12d101c61158045002a01b40038fa10196144426e82f700e203dc82f839d01460f8c08288d680e30f740cf839c80db18240a7406b800e13b40714015802a02440658e3909ee047a00ac06b000e005400bc41301dd005600a8017095e000c003905b21ce0df4022806d04fe007419f80f080db005c2578162802f001c82d806b008a417c28890df1f420404036801707ba3c84114406d800e03bc84685a9025e051a00bc00720b6011486f8fa102c6040200ac06b008a143c00b85d70bba09f4140801500462e9200bc06b000e41fc306865301de005a035c045095a157c0a7806d07b60f7c041861f00d61d0c03880c08107053c282857b0c06001c49884ad04c2083c75d8082829f001c49884ad20be1e948614071800e24c420980571d3a15ec0c680711f210306003826b0732000c1be8045018203c606980bf081e02a445140c1800e24c42af84ad1d9208347d08100808b03042088044818f27cc17b91d6808b08ac07880c7008a000c0b58bbd029e3d54069804d03d905ae6cb816392be3b24069414f8006322462d8bbd19062e343be81071ec22dcc63e40f1881e0302063c0c1081e030402280071b223a742bd860308d210440de8da305b631ac0638d3b0812365a071c96d12d6038c261895e81c7039c29f87690cea22d44b188fd03b20b32063c96d015225ac07389630a4202e438584cd111d03060228000817f001c27689a901c625d43cd8972808b01141ed8121000601ec1be834507a60c5c371915b1eee1a643608ba70f662f9a03dc40d012101161a28355008a0df404880cb083238e44b684f7045e35a2022c00322b63ddc03d4039800e416a01ac2ef05ee09dc2ee850d0a0a058c30387c101c1006607a88e28003006400b822b000e439c07b8001008a0d940024001800207b200cc035002e001c256886e800300d42db822b01220df4026800101a63ddc00c87a717d500d601a811b034a08ac048841d21aa00e405f80c1052a079414783d50092013481d86250c6a1f141dc89c11f9e092a060c0bf006a00e420e90d5034a005c00384ad07be16147d0828d0506439c37a8017000e00d408d80bf21ce0244802816e817f005c0038e9d0456024405ec37d12da06240004039807208ac048837d053d00e601c8035083a435400b822b000e02f411d80bf07c607b402688db115e11040698928817f107400380be817b00e40038035083a08ac05e80bf87aa0fbc02280f6817b00e400b822b01220df400383e303da013446d800101a61b240cb82728073005c0038035043e08ac1334035882e001c00b8035095a3e8402d816102ce01541e9803903e6345c42f905f152e03da01cc03500b6015400b83c1007205ac05e40398456005c01a83d302ce054c048837d017e33fc00080390242034c56988d3236a03c410a40bf802e00d425680071f42387c07b403582d205840b380170456001c8738035008a3ccc80683f30816387c32d81ca808b02441be80450002415402fcf77032e031a01ac00701ed005e04885050a1a08ac0038017034a030401a81d30356107402f83d507de0f247ea80d301c216bc29a826880bf0f8c81d81ec806b02442868505002e030408d81a50af618242ca814f200a1ea46a88742802f0244115805502ce016c0b480350af6182402f839d0e8618240488505000e005c6dd8f4b104500d602d816701221414286822b03a6062c1cb805f08960f8c20280bf006a1f8a0c5c0910a0a14340e9816704560df41ce81d70342000400281050fc606263648196812302440fc8007020e032c036822b1ece06240cc80d31e660d94026840503d20f8a0c4c0071ece02440fc80cb0456009c07b83fd083a00846f88b55175e202c4cf406d800e12b40888a350c1201b2048c22b0196001c04881110c123cb466783df10d9047e11781068123001c02e805706a60d1411580cb082610040d38601023e071c000809107c635dc7aa81970fc5024616c810902aa333c083837304221a2c05688c10316021c325818f0121047e2098561068a08ac0658001020e3d540cb8bbd012a02b612388c1126a021c0564111800e09aa087c11f003d023e003851120be3b9a03ec07d03dd0116768808e80731bfc8c640358072042401a8004807308841454035832e00d467a83d1095200ec0018f550372034c0268073005900d601c8c290972322401a87270d461bac33e869b1a3201cc24f803b037200b4022804d0416331c1558fd1021e000c0c281de807300d439386a30dd6127c039803b0b7a06e4016804d18f622a41e88002800b001424881970512070a002c00502222fa45f78be717d6126c7d6830b0aa603c43b687730ede064c33e86eb0e02107c21088a717ba041c7c38bed174e07c425c84c70d2e13bc268877f0072358a088c00505f6127c0028245031200d439386a10eba1a8c375849f047e10dc6748111020e3e041158002822300ec790850100060444666400597422e6c5ce8b9916fa126c7d6876d0eea1c3c35287270d52001452b8003227e003c1e1428b83862e720cbc19717d50a26248849f031216f46408605190506266758cf120e606140c48093020d) (ReplayFast.packedGroup 6 0xbc45a80e712c2022400b802912d602e44b4864d076900be017840f12d202044b780e7012a222c0ee8017005225ac29080b320b100be04a888b002e00a44b5852101ce02e44b680b5081a00ba05ac02912d6005c290808112de02544458969206a02ce39d87651001020607380951116077400b83a7002a00a44b58e3912d20164326826f231e0a141ab8389010a38244b0402f899a257a00bc017005225ac052802f012a106c063402f881e039c445802912d602944b786450fb225a477683ab1b96461c39c8109017e021401780b501661c740c28573080625947fa83270c42256200bc963005225ac4b680170102257c26180c501a2222c6cb90d512ca43f4071cefb0de60d2a068c95f018a257c04a80291da2104406840c592da00a44b580e7128e148c7ae888b012a22d40ec853d0945020600b802912c603146cb80f70a6e033412b83b7026a020413a901a81c3038413b81ba818b025445a80db081a00a4062896a81b700a407b401792da039c06d888b03ba005c0288968802f103400b40db882a005a062c0e31da1005e4b6802912d6039c4af80c5002e222a062c4c30c9203143b587810b86121a062c6770d0a1b640db815a802f25b44af8411005225ac00b8968812b104404a409192c2039c4b5896712c60d64381875f0122350c4b7409181ce259c4b5896112c60d6438187351fb225a438686771c72024445a40c181720b0205ec0b1230d025601480e712d225ac8c380b1008501664af8969014a25b40e4896b098618e411b80590042030202cc0db017a259c4af896901ce02944b6896b098616fc458873b0eca14fc25081c90a7a146c30e863900b2258c1a787350e461ce438e85eb018a021404a88b5010e1b1c3b340c592d625a40738033003102f64af896901ce02944b6896b039214f428d861d11621cec3b2805912c61ce438e80c5017a372c00c888b080a00cc4b240ef81de02944b640ef92d638e405e80ef12c63f8c206895f098613dc5b040ef8822222c1ff8965205e10344af40bd81ce03bc71c80bd116903be042800112d2124c4b680ef116a43046f88d111116409c4b240ef8002124c4b681c912d202144b580e7011203bc4b080f112c609041b3895f1766130c11b40f181ce148429e895f1c120d5c13740ef92d60614068895f01c706144b480e711fa038c70d896e81c70cac45a81c912d2000407388fd010e038c4b1833112ca037c0fd896c81c70b847ef40df8b3a0fb40db801881a30cac4b4896b03920344052902b12d9036e202896481a3034445a40c7916a25a407380c712dd03464b7896b12d2039c063ce1b11f90316325864712da02944b740c184b602fe45a888b12d602fc22d80010c9a40d43bb8c9912da25bc2498966817f1cec0a680e701aa02f604388fc817713dc08340af89ee0e0c08340a5881e028e2c480010889026e0a590108123076405d408f8a7603ea038c161036901ae057800080c70974000400b8082002a02ec04d04e1001e003911080af001c7b34045800e439a020ce390001005e0e48638800300042008016804700540038224802f005c02280708033378c0d84017800e03dc0008413008a001c32d8001002e416c87384ad126224fc2da85d504a6406a00bc007008a439c82d865b0032005c80d85d50b6a24fc2578f6300820bca00bc019000e011482d80170122008c1e780ef05e604c4777401980ae008c0bf91db018a086c849862f21d6018c00c4057800e0114077901b05ce043a022c04500d60002022c0150b2a011402b8daf0029015e04885050a1a00540228057000e04cc20e40578b16074a022c015002e001c16c82e905da08e40228921139a03444e88997119210d4292404581220b6400a82ed0406011400b805700ba037c46189bd086a377a02ec4ed231d015e27689d3118e26fc05286490a4202e471d4045843213b448f918f1235005e0008057008a001c00b40458002015c0488045000e439c82d84ad026e0f4c0af404580ba0054022811680bb16542ed800720fe03ba02bc00106a6023c000809100ba015c04d8ea7238606b204dc00721ce416c000805d00ae04e40a18225002a024418f809b073a0dbc0d184248137000400390e720b6017402b81390286024418f834506fa026a047c00101221824303808f05d2117c2ed901b00ba015c2ea80db0359023e0488117002901c602f801500d7001c1a9822480bf001c02f806b081e0002035c06b00e202f4065407181960054257839907ba184c047406d86fa081a035c0c712d9017e256886f0781011600386030c0e193c07740358abe17f41064015806a0d14038801500be1804303804500da028c060825d1bba01ac26780be818300d41a28000817f14143c2816d049205c44ad80d2806b01c400a805f0c02181c02280a30a0a00d415f8a710c3205c201ac045002a017c051837d006a38e405f80c122b623f41cc8bd081831054010403580be011400a80a306fa01b401a82230137055400190551eee026c8ad4035808a005402f80a306fa041c12f803505f22f441ee8378806b104c0038107008a005402f80a3082a03dc01a82128147001c04881eb1c72047a041c165033603d2038c01500be0114003850d014602440f58e39020e10340cc405f808a00540368071095e000c04190550146032c1be805e8147))) (q (q (ReplayFast.packedGroup 6 0xe601b80330ca638e404b403780f600cc329801501b62d5470f83b71da2176c274812c8067008c1ff80391c7213dc3298411006e103c020840d0b2a3f6c6d680db017e013c06084e100662cfc0c38106808310343298469038206f42ca90d90c1607bc75f403982ea0e6c1d286531c7205540c680410b2a00e2020c6531b3a0ba404640399fb636b43058291017e36d201bc6530046472a015c0850c61003e015800f06fa0d541a280a08057003c1be835306aa0d145f58003006e2f645de8373024212dc13d819700562e9a007c03906a60d5401180db1da2010400780068083000c0838413019e246404781791bfe246a01cc355010e0d14892856700063ddc01b400f86fa003c58491250acd003e1be90631aca01d46a5400b80720114023800b00ee0f4c397400b808a003c1a2837d0016000c102803680170104005823305da005a022c00b068a0124022800b00820f840d48b0905da23f2022c041030a1e2c6468003020e2c2410280450cd90126406804100162c2447e400b80163672023c039022637dc0594039901a005a011c001081a08ac0008047004600e402480cb01a60df48ad8c6d00fe174c41d40498072011c06d8ed10046034c061804100fe31ac8ad89d706fa0dd412640238072008a022c069176100e6000804701b600e40208653008a0edc1d78287020e015c024826300d608ba024c001008e00e4022805701b60edc26e82590091015e1f380b2808b00548068c3900ba015c06282948073011402f900d008a00e402380db076e04dc024c05d0529011e000840d008e012403180410002181c20884690382036c049811b10ba387c12b80d3002a0744296801305f1012602380db019601141be822b1c3e000c80680d31eee245c0168088808f00042078b8b0456376c45b821f0006011c5d7917c808f376c00081ef116e3e9c054821f057e034c083805d22e617041094037805a0d4c5ec809900b20484001834501d62ef45d3802b06fa0444077402b97d612dc13d83190dc63464023802b176e0a5c1558d09006e2df2016c09907be2fac5be802d0092039a016c04d228a054c040905516fa0c54090803b00e600b407480f11a8e1bb433f80e281e30df46a5404996fa01cc5d38081062a04845f5803b17b2034c0788065009601240b98bbd08a60a5c14c82ab176e370c5668be681e32df404083150242054c0d080e903fa4012075c09907be4152073c09900b2000c084905501a62f6425b80e717da1c4413d40e784f60df408840e3a3b2043204cc0e317de05545f5849b01ce2df401d831520aa03ac1a28fed098601cc026802d228a054c0b481af17ce0d946be80ff07620262075c15517de2fac0cb80ea81df1c445f640eba0aa06ca073c0e701c7038c00140e797de2fac24d8b7d062a03ac40b86e90dca1d7438080e7177903ae01d834501a601340399145005a105c2028169032e1f8c57788cf01f9039e2a285bd0989038e1ee83d106aa0012046ce651cc6023206cc9ad09e6014a043c0cb008213da014c029010d00ce014803280a300a402840d580520f1a068c0290575033e0148920818f00a44b540c5805208b2060c0290cc102fe01481f6816f00a40e740b58052294a059c029026902c6014865a814b00a444f409f82160a8a04bc3db0ba102563f691a918410186030809e81230b140ea40898002103c02f807f17a1021e0ac82090252294c1f583028103000c02cc3d107ba0d541ed800480672c24493400780b226c40198097011226e404085eb1c7223042c980a50276001c4db80950e3e1c8438c814d0dee1d9434287790122267c26184870fde03541a681570a7e14740438d40812b00cc206808100b226c4052808913723ba41de80951a52054c775832b000e025c4cf8231075a26bc06685371766286412b4095806646ec0404007814a01644d88033012e001c04a89ae814b03ac01940818066020400389af00b226c404b80eb012b0eb4206899e810302244dc89bb0c8601644d8803308b626dc04088c1019e03ac048899f04621c2c26189af03ea038c4b0832b08b21d8a048c40d0065020604b818501022462044c40f006501661ff8033805200cc028c051012a26e2028c051012e26d444a8091136239dc1de89b70c9a078423287390e3a3bec195805912a2463c4d78bb30e96387a028c919112a025c4da81e1011227640108050812b104c0174091880200ba044c919012e2304040c4f7010e041a019c415005f00a44db89b5012e020405289bb0c8e07844288fa50e8226bc01780328103025c4da89b911621cec0a681e101b202dc4a8825b012e26d44cf88b10e7605340f080d9016e25443258fa5135e26dc87e902a8067100c4d88097136a07844db90590e761d9439c871d0cee225402c8951010214dc36c80a5006626ec48c861d1fc1020604b89b5136e19347d289ae80b3090c07b402f812e461c05880b7116e2544768804d00b604e45aa4017810200bc45a808912d200a400b83a7002a016418f80e712d623f483c832880b325a4073802f116a00a44b58017017201644b784411a3d022600b802912d6148407380b9011225bc208840d1116257c05284cd12d9022601788b501ce00a44b580170172148475088fc8103039c01788b503b2005c1d3802912d625840488089010203bc060896e8103) (ReplayFast.packedGroup 6 0x12008cf6f06e1003606d800b8022002c019800b043e005c173800b00420032005c00b00690046005801e801b0044029800d01b213d44cf801500a6008c06e89a1134e09bc05c835700720062008c00b1c3d003600685b70246008c643400b80160044009822102ce0072009c24f0022040c005804505960b2445b801d00764464009809a803b00342db80230aea20bc05484c3016a029c06340138016006c01480131da23e4c1e985e280270f6c011839a8023002c014824f001a16dc0118d9d044e11ec2458013008a006c00883db116e06941408283006e165400e913d03220e8a00ecd4b01a9004e0118221168900460e281bd0016093c00685b7008a1bc407e82a90c4a01c42348036801700a412780110016004c6ce82270916010c00685b7043e069401b8283003a010446d81e8803b008c1ed8d6507460142009c02b0021002e00880290822079c10f81a5001605dc0a4400b802210440d2821f03ce00a46ce82270916002c08a85c0801700541788411043e079c00685b7004607140ca84690c4a0aa41d08ff107b6002c08380d1131e04f2008c0170052093c00685b7002218940098ee5044e22dc17482bf020602c4152846707fe238a009c191004611ec274821d05e6005400983a31aca00ba009c0231e1900460c880291d7e094400685b7004604745b18107027a004c2de814101a50036006840f0021003600684170021003600e8011001a087c0d2811b006a011c01382bf044e120c245828321aa16a47718f3304da034a023c0db049e0044051801d02ba1f7c041809105e5009e00887bf01b600740088047043e046c01a82511d7e009c3d28040804f00740088f8d004e3e22023c265003900f687280d28063163c00b402980f201f200fc02304650046014803d003a00c410f801101b6008c00f81071da20afc09e9173041100a601e801d0062087c0088029003e0ba400b402981b600f400e8031043e046c008802305ee0bcc15f821d0052027c42080e1007e412a014c02300522ed201ec01d0062087c01ac023161100c600880330022007406d80231612093c00f82c5116d007e08380ad004636741d04011801a004400f83fd0043078c02d8055024a054c0c280db004600b40598059191a034c8068aef090605147ee809d02fa1c5a00fc02b0039004600e800d003e004401f802100570b9c00b4021843e046c01180d300422c94113848301660cfa010c02101660cac76480b5131a04a401a8302803f007410f811b05b200340118065009a236c00f8041013e15b45848ebf002e0bb417380b71b3a380401580b5131a0c0c29080468057008c040898b062a41d200fc065003a087c011801f00560b9c15f8d97164900ae02681a5001a0a0c05b8f2b0ac640ec030401f80ca012c00e80db034a032446d811b21aa0aa413c862d0c6a095c22b8a451c020f3c002401d803a007c06b8032803f00748a2804d001a0164069401d80462d12006c01d002a036406d8243001a00ac066803106fa0edc768801f01660dac026883b02a22342018c023030215d420780a88057003400e8023005606045a2402b801a036c121801d002a26b406c805306fa007c41d918901ba268446880310055007e0118bc9193e304c37f849f07ee3252006c01d1356106c10f80db0486007400a80d900462fb45b1800d2206309a00ec01d002e04c44d5801d002e08f44d58417003e00744d58027002e0b9c06c8023043e295c01e8e5520a61c9c86384b516421a8c0768c1d1c061bac09f80952006306201ec11b004608d46ce822708f63c3465b80f31eed007e00e89ab004e005c06c802317f62e0420b802317862eac06d8243003e163c67b401f8f621d243a88d190dd62a6440b8bdb027e2f5200ec9ab003a16244d6804900a5007602b89ab099e00cc00e8a570146036c019802301b2005c14a801f150608d407688d7054e431c01f8bd4803b036c01984cf19ba015c011805d03da00f40b3815d07aa1e1c00e80f50c42235c31b83dd133e1bc425980670745015e1be819d0175012645f81db134d011e4ce84471fc10116146801680830a4400b400b8016225201ac64509e61bba019c00f0125006e14a80168017029405580410016006c44e81e7002e04c4217401b8016006c00a889c8037002c44e887b06fa032c44884f50156022c206810700363282005c0ab0016022c43d400b81b600d400584f5015639e444b400b86fa002c2008046801722641be8047015600d40228033087a0edc00590fd0156078406f8413115500d6055837d006a049c6bc4047820e05ec8a24035808a02ac0f08021006a009c43e8639110900d6022864d015600d400588830862118c15e887701720edc4404045815601061be80ae807302141d04037801e366201ac00b21ad00ce3268d14802b194c019803702ea3a2c0df81c1006a00541d28039006e0ffc2068175002a0e941cd8077006a3a2c0de865307a617fc69480410fd20cec1b481828083194c01a803702ea00541cd8e8b037a0f4c69485810b22039471c803303fe3e4c3ff403980de182a00ac0350066194c300801501b63b4429b811c806b00dc74581bd0066194c01c8015008217746d08da30c1a00d412a40418166005201cc03702ea194c1cd83a50fe6183c731807701661bf201bc0371c72001c01c84f70f15)) (q (ReplayFast.packedGroup 3 0xa0c0bc891f091619347d28227002a246a00bc01110d6411c00b803f044e3674241803c8027033c010801302f202f448f4017a316036a008c0db0022005a001c003005900860128016803f046400b401d809e036a00ace1f01b5004e12b80da8017093c06d400980062faa003c0db001e002a001c017000604ac00183dd055e000c0f4804d01a63d540044003801e01640018411000601b42078015019632340c0877b04021a6c68c800d000e004c4e390ce8027036c121800703020054065829710ea43fc8b340038026000c01f8bad0009006600689188007004c0fc800300021e2c364401380da0f6c036800587a2) (ReplayFast.packedGroup 2 0x9082a0024208800902ce00041ed80048003001c0008003001a1e2c0054007800e245a005c0090002002c03881031b3a0e8c00c400d8012101400e80d28013003c00689170012003406784c31246004408d801f009a085c0694011881e00c4051800d0022033c08d81a500360104009802b002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26437 : (runProg 6 (evenMask 217) (s26437,get4 s26437 0) p26437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6321 := (m.poolC false [20, 39] [30] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h40 h68 h82 h84 h86 h88 h96 h104 h106 h108 h110
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26437 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4534 u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z5867,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R (R Z7300 u40 40) u83 83) u104 104),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3212⟩,⟨⟨(R u65 Z239 65),(R Z4944 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1286,(R Z6434 u110 110),Z1286,Z1286⟩,⟨(R u113 Z2529 113),(R (R (R Z7667 u40 40) u92 92) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3434⟩,⟨⟨(R u65 Z449 65),(R (R Z5331 u26 26) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6898 u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2781,Z3668⟩,⟨⟨(R u79 Z659 79),(R (R Z5598 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1930,(R Z7051 u82 82),Z1930,Z1930⟩,(R u106 Z2997 106),Z3864⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4698,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1070 u86 86),Z6078,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2300,(R Z7375 u83 83),Z2300,Z2300⟩,(R u63 Z3247 63)⟩,⟨⟨Z288,(R (R Z5010 u32 32) u96 96),Z288,Z288⟩,⟨Z1364,Z6526,Z1364,Z1364⟩,⟨(R u49 Z2546 49),(R (R Z7716 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3493⟩,⟨⟨Z496,(R (R (R Z5370 u32 32) u86 86) u96 96),Z496,Z496⟩,⟨Z1750,(R Z6930 u83 83),Z1750,Z1750⟩,(R u63 Z2814 63),Z3724⟩,⟨⟨Z718,(R (R Z5709 u32 32) u96 96),Z718,Z718⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z7157 u40 40) u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u63 Z3037 63),(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4798 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1102 u24 24),(R Z6158 u116 116),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2364,Z7451,Z2364,Z2364⟩,Z3264⟩,⟨⟨(R u79 Z334 79),(R (R Z5139 u32 32) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1479,(R (R Z6604 u40 40) u104 104),Z1479,Z1479⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R (R Z7778 u40 40) u104 104) u110 110),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3553⟩,⟨⟨(R u79 Z543 79),(R Z5415 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1815,(R Z6980 u92 92),Z1815,Z1815⟩,(R (R Z2883 u24 24) u40 40),Z3764⟩,⟨⟨(R u79 Z744 79),(R (R Z5729 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2105 u42 42),(R (R (R Z7235 u82 82) u92 92) u116 116),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R Z3094 u44 44),(R Z4266 u86 86)⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z4871,(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R (R Z6267 u40 40) u83 83) u104 104),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2477 u44 44),(R (R Z7598 u40 40) u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3320⟩,⟨⟨(R u68 Z390 68),Z5185,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1520,(R Z6658 u110 110),Z1520,Z1520⟩,⟨(R u113 Z2738 113),(R Z7815 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3620⟩,⟨⟨(R u108 (R u68 Z600 68) 108),(R (R (R Z5533 u26 26) u32 32) u96 96),(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1894,(R (R (R Z7019 u40 40) u104 104) u116 116),Z1894,Z1894⟩,(R u113 Z2952 113),Z3827⟩,⟨⟨(R u15 Z767 15),Z5784,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u106 Z2182 106),(R (R Z7269 u82 82) u116 116),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u127 Z3163 127),(R Z4406 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4541 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z940 u20 20),Z5872,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 Z2275 108),(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3221⟩,⟨⟨Z262,(R (R Z4955 u32 32) u96 96),Z262,Z262⟩,⟨Z1324,(R Z6454 u92 92),Z1324,Z1324⟩,⟨(R u113 Z2533 113),(R (R (R Z7672 u40 40) u92 92) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3452⟩,⟨⟨Z459,(R (R Z5337 u26 26) u86 86),Z459,Z459⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6906 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2791,Z3684⟩,⟨⟨Z689,(R (R Z5604 u32 32) u96 96),Z689,Z689⟩,⟨Z1934,(R Z7079 u116 116),Z1934,Z1934⟩,(R u106 Z3003 106),Z3874⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4757 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1075,Z6094,Z1075,Z1075⟩,⟨(R Z2343 u110 110),(R (R (R Z7382 u40 40) u83 83) u104 104),(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z296 u86 86),Z5052,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z6541 u40 40) u104 104),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u49 Z2550 49),(R (R Z7734 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3500⟩,⟨⟨(R u106 Z500 106),(R Z5378 u86 86),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1761,(R (R Z6939 u40 40) u104 104),Z1761,Z1761⟩,(R u127 Z2837 127),Z3741⟩,⟨⟨(R Z722 u110 110),(R (R Z5714 u32 32) u96 96),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1998 u40 40),(R (R (R Z7185 u82 82) u83 83) u116 116),(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u127 Z3051 127),Z4034⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4827 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1153 u24 24),(R Z6190 u82 82),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2371 u42 42),(R (R (R Z7470 u40 40) u104 104) u110 110),(R Z2371 u42 42),(R Z2371 u42 42)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z343 79),(R (R Z5145 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1490,(R (R (R Z6638 u40 40) u104 104) u110 110),Z1490,Z1490⟩,⟨(R Z2670 u20 20),(R Z7784 u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3575⟩,⟨⟨(R u79 Z551 79),(R Z5421 u26 26),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1840 u4 4) u40 40) u44 44),Z6990,(R (R (R Z1840 u4 4) u40 40) u44 44),(R (R (R Z1840 u4 4) u40 40) u44 44)⟩,(R u88 Z2900 88),Z3793⟩,⟨⟨(R u79 Z749 79),(R (R Z5741 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 Z2112 106),(R Z7246 u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R (R Z3119 u92 92) u116 116),(R Z4290 u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4878,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1260 u26 26),Z6310,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z7633 u92 92),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3375⟩,⟨⟨Z406,Z5189,Z406,Z406⟩,⟨Z1533,(R (R Z6690 u110 110) u116 116),Z1533,Z1533⟩,⟨(R u113 Z2745 113),(R (R Z7821 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3637⟩,⟨⟨(R u108 (R u68 Z609 68) 108),(R (R (R Z5538 u26 26) u32 32) u96 96),(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨Z1900,(R Z7024 u116 116),Z1900,Z1900⟩,(R u113 Z2958 113),Z3831⟩,⟨⟨(R u79 Z791 79),Z5807,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2211 u44 44),(R (R (R (R Z7274 u40 40) u82 82) u104 104) u110 110),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3175,(R (R Z4470 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4546 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1027,Z6050,Z1027,Z1027⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z7349 u83 83) u110 110),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,(R Z3228 u110 110)⟩,⟨⟨Z269,(R (R Z4991 u32 32) u96 96),Z269,Z269⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R (R Z6468 u40 40) u92 92) u104 104),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u113 Z2537 113),(R (R Z7690 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3460⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z5350 u86 86),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6911 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2801 u86 86),Z3701⟩,⟨⟨Z695,(R (R Z5653 u32 32) u96 96),Z695,Z695⟩,⟨Z1944,(R (R Z7121 u40 40) u104 104),Z1944,Z1944⟩,(R u106 Z3008 106),Z3880⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4766,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1084,(R Z6122 u92 92),Z1084,Z1084⟩,⟨Z2350,(R (R Z7430 u92 92) u110 110),Z2350,Z2350⟩,(R u127 Z3255 127)⟩,⟨⟨Z300,(R Z5078 u86 86),Z300,Z300⟩,⟨(R (R Z1418 u20 20) u26 26),Z6546,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2575 113),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3524⟩,⟨⟨(R u106 Z504 106),(R Z5384 u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1796,(R (R Z6964 u40 40) u104 104),Z1796,Z1796⟩,(R u127 Z2847 127),Z3749⟩,⟨⟨(R u15 Z729 15),(R (R Z5719 u32 32) u96 96),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z2016,(R (R (R Z7195 u40 40) u82 82) u104 104),Z2016,Z2016⟩,(R u127 Z3062 127),(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4854 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1159 88),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7476 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3292 127)⟩,⟨⟨Z353,Z5155,Z353,Z353⟩,⟨Z1495,(R (R (R Z6643 u40 40) u104 104) u116 116),Z1495,Z1495⟩,⟨Z2700,(R (R (R Z7800 u40 40) u104 104) u116 116),Z2700,Z2700⟩,Z3593⟩,⟨⟨Z562,(R (R Z5455 u32 32) u96 96),Z562,Z562⟩,⟨(R u68 Z1848 68),(R (R Z7002 u40 40) u104 104),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u49 Z2917 49),Z3799⟩,⟨⟨(R u79 Z753 79),(R (R Z5747 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z7253 u82 82) u110 110),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,(R u63 Z3137 63),(R Z4306 u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4903,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1267,Z6326,Z1267,Z1267⟩,⟨(R u49 Z2514 49),(R Z7644 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3393⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5316 u32 32) u86 86) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1548 u86 86) u96 96),Z6710,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2767,(R (R (R Z7829 u40 40) u104 104) u110 110),Z2767,Z2767⟩,Z3649⟩,⟨⟨(R u15 Z634 15),(R Z5542 u26 26),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1912,(R Z7033 u110 110),Z1912,Z1912⟩,(R Z2986 u42 42),Z3847⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5816,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z2219 108),(R (R Z7280 u82 82) u116 116),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3195,(R (R Z4514 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4578,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1048,Z6062,Z1048,Z1048⟩,⟨(R u108 Z2285 108),(R Z7360 u83 83),(R u108 Z2285 108),(R u108 Z2285 108)⟩,(R u63 Z3235 63)⟩,⟨⟨Z277,(R (R Z5006 u32 32) u96 96),Z277,Z277⟩,⟨Z1343,Z6494,Z1343,Z1343⟩,⟨(R u49 Z2542 49),(R Z7708 u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3467⟩,⟨⟨Z488,(R (R (R Z5364 u32 32) u86 86) u96 96),Z488,Z488⟩,⟨Z1735,(R Z6917 u83 83),Z1735,Z1735⟩,(R Z2805 u86 86),Z3716⟩,⟨⟨Z708,(R (R Z5661 u32 32) u96 96),Z708,Z708⟩,⟨Z1969,(R (R Z7152 u40 40) u104 104),Z1969,Z1969⟩,Z3013,Z3884⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4788 u32 32) u86 86) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1094,(R (R Z6143 u40 40) u104 104),Z1094,Z1094⟩,⟨Z2357,(R Z7441 u116 116),Z2357,Z2357⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z5116 u32 32) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1468,Z6562,Z1468,Z1468⟩,⟨(R u49 Z2598 49),(R Z7767 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3538⟩,⟨⟨(R u15 Z518 15),(R Z5395 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1810,(R (R (R Z6975 u40 40) u92 92) u104 104),Z1810,Z1810⟩,Z2855,Z3760⟩,⟨⟨(R u15 Z739 15),(R (R Z5723 u32 32) u96 96),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z2028 u104 104),(R (R Z7227 u82 82) u92 92),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3075,Z4170⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),(R (R Z4858 u32 32) u96 96),(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z6226 u82 82),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7487 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3298 127)⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z5169,(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1500,(R (R Z6648 u40 40) u104 104),Z1500,Z1500⟩,⟨(R u113 Z2727 113),Z7807,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3598⟩,⟨⟨(R Z588 u44 44),(R (R (R Z5510 u26 26) u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1873,(R Z7012 u110 110),Z1873,Z1873⟩,(R u113 Z2940 113),Z3813⟩,⟨⟨(R u15 Z760 15),(R (R Z5751 u32 32) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u106 Z2172 106),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u127 Z3152 127),(R (R (R Z4377 u26 26) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4938 u26 26) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1277,Z6410,Z1277,Z1277⟩,⟨(R u113 Z2525 113),(R Z7651 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3412⟩,⟨⟨(R u65 Z440 65),(R (R Z5327 u26 26) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6893,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2774,(R Z7841 u116 116),Z2774,Z2774⟩,Z3658⟩,⟨⟨(R u79 Z648 79),(R Z5551 u26 26),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1922,(R (R Z7041 u82 82) u92 92),Z1922,Z1922⟩,(R (R Z2990 u26 26) u42 42),Z3858⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5837,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2229,(R (R Z7289 u82 82) u110 110),Z2229,Z2229⟩,Z3199,(R (R Z4522 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4536 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z889 u26 26),Z5868,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z7305 u83 83),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3214⟩,⟨⟨Z244,(R Z4947 u86 86),Z244,Z244⟩,⟨Z1287,Z6444,Z1287,Z1287⟩,⟨(R u113 Z2530 113),(R (R (R (R Z7669 u40 40) u92 92) u104 104) u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3437⟩,⟨⟨(R u65 Z450 65),(R (R Z5332 u26 26) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6901 u82 82) u83 83),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2782,Z3680⟩,⟨⟨(R u79 Z660 79),(R (R Z5599 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1931,(R (R Z7056 u83 83) u92 92),Z1931,Z1931⟩,Z2998,Z3866⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4710,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1071 u86 86),Z6080,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2319,(R (R (R (R Z7379 u40 40) u83 83) u104 104) u110 110),Z2319,Z2319⟩,(R u127 Z3248 127)⟩,⟨⟨Z291,(R (R Z5011 u32 32) u96 96),Z291,Z291⟩,⟨(R (R Z1388 u83 83) u92 92),Z6530,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u49 Z2547 49),(R (R Z7717 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3495⟩,⟨⟨Z497,(R (R (R Z5371 u32 32) u86 86) u96 96),Z497,Z497⟩,⟨(R u106 Z1752 106),Z6933,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u63 Z2815 63),Z3733⟩,⟨⟨(R Z719 u110 110),(R (R Z5711 u32 32) u96 96),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1975 u110 110),(R Z7170 u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u127 Z3045 127),(R (R Z4006 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4815 u26 26) u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,Z6162,Z1129,Z1129⟩,⟨Z2368,(R (R Z7454 u40 40) u104 104),Z2368,Z2368⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z335 79),(R (R Z5140 u32 32) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1480,Z6626,Z1480,Z1480⟩,⟨Z2664,(R (R (R Z7779 u40 40) u104 104) u116 116),Z2664,Z2664⟩,Z3555⟩,⟨⟨(R u79 Z544 79),(R Z5416 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1817,(R Z6981 u92 92),Z1817,Z1817⟩,(R (R Z2884 u24 24) u40 40),Z3765⟩,⟨⟨(R u79 Z745 79),(R (R Z5730 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2107 u42 42),(R (R Z7236 u82 82) u92 92),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R Z3096 u44 44),(R (R (R Z4270 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z4872,(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1235,(R (R (R Z6268 u40 40) u83 83) u104 104),Z1235,Z1235⟩,⟨(R Z2478 u40 40),(R (R (R Z7615 u40 40) u104 104) u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3324⟩,⟨⟨(R u88 (R u68 Z391 68) 88),Z5186,(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨(R (R Z1521 u26 26) u32 32),(R Z6662 u116 116),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R u113 Z2739 113),(R Z7816 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3632⟩,⟨⟨(R u68 Z602 68),(R (R (R Z5534 u26 26) u32 32) u96 96),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1896,(R (R Z7020 u40 40) u104 104),Z1896,Z1896⟩,(R u113 Z2953 113),Z3828⟩,⟨⟨(R u79 Z785 79),Z5786,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z7270 u82 82),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R u127 Z3164 127),(R Z4410 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4542 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z941 u20 20),Z6030,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 Z2278 108),(R (R Z7337 u83 83) u92 92),(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R Z3224 u110 110)⟩,⟨⟨Z263,(R (R (R Z4968 u26 26) u32 32) u96 96),Z263,Z263⟩,⟨Z1333,(R Z6456 u92 92),Z1333,Z1333⟩,⟨(R u113 Z2534 113),(R (R Z7683 u92 92) u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3455⟩,⟨⟨(R Z480 u26 26),(R (R Z5339 u26 26) u86 86),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6907 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2793,Z3686⟩,⟨⟨Z690,(R (R Z5605 u32 32) u96 96),Z690,Z690⟩,⟨Z1941,(R Z7107 u92 92),Z1941,Z1941⟩,Z3004,Z3875⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1081,Z6098,Z1081,Z1081⟩,⟨(R Z2344 u110 110),(R (R Z7416 u40 40) u104 104),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z297 u86 86),Z5056,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1404,(R (R Z6542 u40 40) u104 104),Z1404,Z1404⟩,⟨(R u49 Z2551 49),(R (R Z7741 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3505⟩,⟨⟨(R u106 Z501 106),(R Z5380 u86 86),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1765,(R Z6943 u116 116),Z1765,Z1765⟩,(R u127 Z2840 127),Z3742⟩,⟨⟨(R Z723 u110 110),(R (R Z5715 u32 32) u96 96),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z2001 u40 40),(R (R Z7186 u82 82) u83 83),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 Z3056 127),(R Z4058 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4849 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1154 u24 24),(R Z6196 u82 82),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z7471 u40 40) u104 104) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z344 79),(R (R Z5146 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1491,(R (R (R Z6639 u40 40) u104 104) u110 110),Z1491,Z1491⟩,⟨(R Z2671 u20 20),(R (R Z7791 u110 110) u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3585⟩,⟨⟨(R u79 Z555 79),(R Z5422 u26 26),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1843 u4 4) u40 40) u44 44),Z6991,(R (R (R Z1843 u4 4) u40 40) u44 44),(R (R (R Z1843 u4 4) u40 40) u44 44)⟩,(R (R Z2906 u104 104) u116 116),Z3794⟩,⟨⟨(R u79 Z750 79),(R (R Z5743 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z2115 106),(R Z7247 u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3124,(R Z4294 u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4879,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1262,(R (R Z6321 u40 40) u104 104),Z1262,Z1262⟩,⟨(R u49 Z2509 49),(R (R (R Z7636 u40 40) u92 92) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3378⟩,⟨⟨(R u1 Z408 1),Z5191,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1536,(R Z6698 u110 110),Z1536,Z1536⟩,⟨Z2750,(R (R Z7822 u40 40) u104 104),Z2750,Z2750⟩,Z3639⟩,⟨⟨Z618,(R (R (R Z5539 u26 26) u32 32) u96 96),Z618,Z618⟩,⟨Z1901,Z7026,Z1901,Z1901⟩,Z2961,Z3832⟩,⟨⟨(R u79 Z793 79),Z5810,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2212 u44 44),(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3177,(R (R Z4472 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4548 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1044,Z6052,Z1044,Z1044⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z7351 u83 83),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,(R Z3229 u110 110)⟩,⟨⟨Z270,(R (R Z5002 u32 32) u96 96),Z270,Z270⟩,⟨(R Z1339 u82 82),(R Z6470 u92 92),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u113 Z2538 113),(R Z7693 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3462⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z5351 u86 86),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6913 u82 82) u110 110),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2802 u86 86),Z3703⟩,⟨⟨Z702,(R (R Z5654 u32 32) u96 96),Z702,Z702⟩,⟨Z1956,(R (R Z7130 u40 40) u104 104),Z1956,Z1956⟩,Z3009,Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4767,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1085,Z6130,Z1085,Z1085⟩,⟨Z2351,(R Z7432 u92 92),Z2351,Z2351⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z302 15),Z5099,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1447,Z6548,Z1447,Z1447⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z7752 u40 40) u104 104),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3528⟩,⟨⟨(R u106 Z505 106),(R Z5387 u86 86),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1797,(R Z6971 u92 92),Z1797,Z1797⟩,(R u127 Z2849 127),Z3756⟩,⟨⟨(R u15 Z730 15),(R (R Z5720 u32 32) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2024 u104 104),(R (R Z7198 u82 82) u110 110),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3063 127),(R Z4134 u26 26)⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),(R (R Z4855 u32 32) u96 96),(R u84 (R u68 Z173 68) 84),(R u84 (R u68 Z173 68) 84)⟩,⟨(R u88 Z1165 88),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7483 u110 110) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3293 127)⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z5160,(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1496,(R (R (R Z6644 u40 40) u104 104) u116 116),Z1496,Z1496⟩,⟨(R u49 Z2706 49),(R (R Z7801 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3594⟩,⟨⟨Z565,(R (R Z5460 u32 32) u96 96),Z565,Z565⟩,⟨(R u108 (R u68 Z1853 68) 108),(R Z7006 u116 116),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,(R u49 Z2920 49),Z3800⟩,⟨⟨(R u79 Z754 79),(R (R Z5748 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z7254 u82 82) u116 116),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,(R u63 Z3139 63),(R Z4308 u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4910 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1268,(R Z6334 u110 110),Z1268,Z1268⟩,⟨(R u49 Z2515 49),(R (R (R Z7645 u40 40) u92 92) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3395⟩,⟨⟨(R u1 Z426 1),(R Z5319 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z6884 u82 82),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2768,(R (R (R Z7830 u40 40) u104 104) u116 116),Z2768,Z2768⟩,Z3652⟩,⟨⟨(R u79 Z645 79),(R Z5543 u26 26),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1918,(R Z7034 u116 116),Z1918,Z1918⟩,(R Z2987 u26 26),Z3848⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5824,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 Z2223 108),(R Z7282 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3196,(R (R Z4516 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4610,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1063,(R (R Z6074 u40 40) u104 104),Z1063,Z1063⟩,⟨(R u108 Z2287 108),(R (R (R Z7363 u40 40) u83 83) u104 104),(R u108 Z2287 108),(R u108 Z2287 108)⟩,(R u63 Z3238 63)⟩,⟨⟨Z282,(R (R Z5007 u32 32) u96 96),Z282,Z282⟩,⟨Z1350,(R (R Z6506 u40 40) u104 104),Z1350,Z1350⟩,⟨(R u49 Z2543 49),(R (R Z7712 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3488⟩,⟨⟨(R u106 Z489 106),(R (R (R Z5365 u32 32) u86 86) u96 96),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1736 u42 42),(R (R Z6920 u83 83) u92 92),(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2806,Z3718⟩,⟨⟨Z709,(R (R Z5662 u32 32) u96 96),Z709,Z709⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R (R Z7154 u40 40) u104 104) u110 110),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,Z3018,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4789 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1095,(R (R Z6144 u40 40) u104 104),Z1095,Z1095⟩,⟨Z2358,Z7442,Z2358,Z2358⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z320 15),Z5124,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1470,Z6566,Z1470,Z1470⟩,⟨(R u49 Z2610 49),(R (R Z7769 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3540⟩,⟨⟨(R u15 Z519 15),(R Z5396 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1812,(R Z6976 u92 92),Z1812,Z1812⟩,Z2859,Z3761⟩,⟨⟨(R u15 Z741 15),(R (R Z5724 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2029,(R (R Z7228 u82 82) u92 92),Z2029,Z2029⟩,Z3084,Z4174⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z4859,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z6232 u82 82),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2454,(R (R (R Z7571 u40 40) u92 92) u104 104),Z2454,Z2454⟩,(R Z3316 u96 96)⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),Z5180,(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1508,(R (R Z6650 u40 40) u104 104),Z1508,Z1508⟩,⟨(R u113 Z2731 113),(R (R Z7812 u110 110) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3601⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R (R Z5521 u26 26) u32 32) u96 96),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1879,Z7015,Z1879,Z1879⟩,(R u113 Z2943 113),Z3817⟩,⟨⟨(R u15 Z762 15),(R (R Z5752 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z7263 u82 82),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,(R u127 Z3153 127),(R (R (R Z4378 u26 26) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z4941 u32 32) u86 86) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1282,Z6412,Z1282,Z1282⟩,⟨(R u113 Z2526 113),(R (R (R Z7653 u40 40) u92 92) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3417⟩,⟨⟨(R u65 Z441 65),(R (R Z5328 u26 26) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6894 u40 40) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2775,(R (R Z7849 u110 110) u116 116),Z2775,Z2775⟩,Z3661⟩,⟨⟨(R u79 Z656 79),(R Z5553 u26 26),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1923,(R Z7043 u82 82),Z1923,Z1923⟩,(R (R Z2991 u26 26) u42 42),Z3860⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z5863,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2230,(R (R Z7290 u82 82) u116 116),Z2230,Z2230⟩,Z3201,(R (R Z4524 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4538 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,Z5870,Z935,Z935⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z7334 u83 83) u92 92),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3216⟩,⟨⟨Z247,(R Z4950 u86 86),Z247,Z247⟩,⟨Z1320,Z6446,Z1320,Z1320⟩,⟨(R u113 Z2531 113),(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3439⟩,⟨⟨(R u65 Z452 65),(R (R Z5334 u26 26) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6902 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2787,Z3682⟩,⟨⟨Z671,(R (R Z5600 u32 32) u96 96),Z671,Z671⟩,⟨Z1932,(R (R (R Z7061 u40 40) u83 83) u104 104),Z1932,Z1932⟩,(R u106 Z3001 106),Z3868⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4740 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1072 u86 86),(R Z6086 u110 110),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2338,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),Z2338,Z2338⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z294 u86 86),Z5018,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1389 u83 83) u92 92),Z6536,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u49 Z2548 49),(R Z7730 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3496⟩,⟨⟨(R u106 Z498 106),(R (R (R Z5372 u32 32) u86 86) u96 96),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u106 Z1755 106),(R Z6934 u92 92),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u63 Z2826 63),Z3735⟩,⟨⟨(R Z720 u110 110),(R (R Z5712 u32 32) u96 96),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z7173 u82 82) u83 83),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u127 Z3049 127),(R (R Z4008 u32 32) u96 96)⟩⟩,⟨⟨⟨Z88,(R Z4816 u26 26),Z88,Z88⟩,⟨Z1142,Z6166,Z1142,Z1142⟩,⟨(R Z2369 u42 42),(R (R Z7461 u40 40) u104 104),(R Z2369 u42 42),(R Z2369 u42 42)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z340 79),(R (R Z5143 u32 32) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1481,(R (R Z6630 u40 40) u104 104),Z1481,Z1481⟩,⟨Z2668,(R (R Z7780 u40 40) u104 104),Z2668,Z2668⟩,Z3559⟩,⟨⟨(R u79 Z545 79),(R Z5417 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1818,(R (R Z6985 u40 40) u104 104),Z1818,Z1818⟩,(R (R Z2885 u24 24) u40 40),Z3769⟩,⟨⟨(R u79 Z747 79),(R (R Z5739 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2108 u42 42),(R (R (R Z7241 u40 40) u82 82) u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u108 Z3100 108),(R (R (R Z4272 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u68 Z189 68),Z4874,(R u68 Z189 68),(R u68 Z189 68)⟩,⟨(R Z1256 u26 26),(R Z6302 u92 92),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z7617 u40 40) u104 104),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3326⟩,⟨⟨(R u88 Z393 88),Z5187,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1525 u26 26),Z6668,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2743 113),(R (R (R Z7819 u40 40) u104 104) u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3633⟩,⟨⟨(R u108 Z604 108),(R (R (R Z5536 u26 26) u32 32) u96 96),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1897,(R (R Z7021 u40 40) u104 104),Z1897,Z1897⟩,(R u113 Z2955 113),Z3829⟩,⟨⟨(R u79 Z786 79),Z5787,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2189,(R Z7271 u82 82),Z2189,Z2189⟩,(R u127 Z3165 127),(R (R Z4426 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4543 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R Z6034 u82 82),Z1023,Z1023⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R (R Z7339 u83 83) u92 92) u110 110),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,(R Z3226 u110 110)⟩,⟨⟨Z267,(R Z4970 u26 26),Z267,Z267⟩,⟨(R (R Z1335 u82 82) u92 92),(R (R (R Z6466 u40 40) u92 92) u104 104),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u113 Z2535 113),(R (R Z7685 u92 92) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3456⟩,⟨⟨(R Z481 u42 42),(R (R (R Z5341 u32 32) u86 86) u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6909 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2796,Z3688⟩,⟨⟨Z691,(R (R Z5607 u32 32) u96 96),Z691,Z691⟩,⟨Z1942,(R (R (R Z7111 u40 40) u92 92) u104 104),Z1942,Z1942⟩,Z3006,Z3878⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,(R Z6102 u82 82),Z1082,Z1082⟩,⟨(R Z2345 u110 110),(R Z7423 u92 92),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z298 u86 86),(R (R Z5074 u26 26) u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R (R Z1415 u20 20) u26 26) u32 32),(R (R Z6543 u40 40) u104 104),(R (R (R Z1415 u20 20) u26 26) u32 32),(R (R (R Z1415 u20 20) u26 26) u32 32)⟩,⟨(R u113 Z2572 113),(R (R Z7748 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3506⟩,⟨⟨Z502,(R Z5381 u86 86),Z502,Z502⟩,⟨Z1770,Z6945,Z1770,Z1770⟩,(R u127 Z2841 127),Z3745⟩,⟨⟨(R u15 Z727 15),(R (R Z5716 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2002 u40 40),(R (R Z7190 u82 82) u92 92),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u127 Z3057 127),(R (R Z4078 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4850 u32 32) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1155,(R Z6200 u82 82),Z1155,Z1155⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7472 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z346 79),(R (R Z5147 u32 32) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1493,(R (R (R Z6640 u40 40) u104 104) u110 110),Z1493,Z1493⟩,⟨(R Z2672 u20 20),(R (R Z7797 u40 40) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3589⟩,⟨⟨(R u79 Z556 79),(R (R Z5432 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1844 u4 4) u40 40) u44 44),(R (R Z6994 u40 40) u104 104),(R (R (R Z1844 u4 4) u40 40) u44 44),(R (R (R Z1844 u4 4) u40 40) u44 44)⟩,Z2912,Z3795⟩,⟨⟨(R u79 Z751 79),(R (R Z5744 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z2116 106),(R Z7249 u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u63 Z3127 63),(R Z4298 u86 86)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4894,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1264,(R (R Z6322 u40 40) u104 104),Z1264,Z1264⟩,⟨(R u49 Z2510 49),(R (R Z7639 u92 92) u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3380⟩,⟨⟨(R u1 Z411 1),Z5192,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1545,(R Z6702 u116 116),Z1545,Z1545⟩,⟨Z2753,(R (R (R (R Z7827 u40 40) u104 104) u110 110) u116 116),Z2753,Z2753⟩,Z3641⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5540 u26 26) u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1905,(R (R Z7031 u110 110) u116 116),Z1905,Z1905⟩,Z2965,Z3842⟩,⟨⟨(R Z810 u96 96),Z5813,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z2214 u44 44),(R (R (R Z7276 u40 40) u82 82) u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3182,Z4478⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4550 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1045,(R Z6054 u92 92),Z1045,Z1045⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z7354 u83 83),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,(R u63 Z3232 63)⟩,⟨⟨Z272,(R (R Z5003 u32 32) u96 96),Z272,Z272⟩,⟨(R (R Z1340 u82 82) u92 92),(R (R Z6478 u92 92) u110 110),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R u113 Z2540 113),Z7695,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3464⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R (R Z5352 u32 32) u86 86) u96 96),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1712,(R (R Z6914 u82 82) u116 116),Z1712,Z1712⟩,(R Z2803 u86 86),Z3704⟩,⟨⟨Z703,(R (R Z5659 u32 32) u96 96),Z703,Z703⟩,⟨Z1957,(R (R Z7138 u40 40) u104 104),Z1957,Z1957⟩,(R u106 Z3010 106),Z3882⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4784 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1086,Z6138,Z1086,Z1086⟩,⟨Z2352,(R (R Z7437 u40 40) u104 104),Z2352,Z2352⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z305 15),(R (R (R Z5104 u26 26) u32 32) u96 96),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1452,(R Z6554 u110 110),Z1452,Z1452⟩,⟨Z2594,(R (R Z7753 u40 40) u104 104),Z2594,Z2594⟩,Z3534⟩,⟨⟨Z506,(R Z5388 u86 86),Z506,Z506⟩,⟨Z1798,(R Z6972 u92 92),Z1798,Z1798⟩,(R u127 Z2850 127),Z3758⟩,⟨⟨(R u15 Z732 15),(R (R Z5721 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2025 u104 104),(R (R Z7199 u82 82) u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3068,(R (R Z4146 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),(R (R Z4856 u32 32) u96 96),(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1171,(R Z6212 u82 82),Z1171,Z1171⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7484 u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3295 127)⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),Z5161,(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1497,(R (R Z6646 u40 40) u104 104),Z1497,Z1497⟩,⟨(R u49 Z2707 49),(R (R Z7802 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3595⟩,⟨⟨Z568,(R (R Z5461 u32 32) u96 96),Z568,Z568⟩,⟨(R u108 (R u68 Z1859 68) 108),(R (R Z7009 u40 40) u104 104),(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,(R u49 Z2921 49),Z3810⟩,⟨⟨(R u79 Z757 79),(R (R Z5749 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z7255 u82 82),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R u63 Z3140 63),(R (R Z4326 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4919,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1273,(R Z6402 u92 92),Z1273,Z1273⟩,⟨(R u49 Z2518 49),(R (R Z7648 u92 92) u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3397⟩,⟨⟨(R u65 Z434 65),(R Z5323 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1551 u86 86),(R Z6889 u92 92),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2769,(R (R (R Z7831 u40 40) u104 104) u116 116),Z2769,Z2769⟩,Z3654⟩,⟨⟨(R u79 Z646 79),(R Z5547 u26 26),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1919,(R Z7035 u116 116),Z1919,Z1919⟩,(R (R Z2988 u26 26) u42 42),Z3849⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5829,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 Z2224 108),(R (R (R Z7287 u82 82) u110 110) u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3197,(R (R Z4518 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4634,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1064,(R (R Z6075 u40 40) u104 104),Z1064,Z1064⟩,⟨(R u108 Z2293 108),(R Z7368 u83 83),(R u108 Z2293 108),(R u108 Z2293 108)⟩,(R u63 Z3241 63)⟩,⟨⟨Z284,(R (R Z5008 u32 32) u96 96),Z284,Z284⟩,⟨Z1355,Z6512,Z1355,Z1355⟩,⟨(R u49 Z2544 49),(R (R (R Z7714 u40 40) u104 104) u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3489⟩,⟨⟨(R u106 Z492 106),(R (R (R Z5367 u32 32) u86 86) u96 96),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1737 u42 42),(R Z6921 u83 83),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u63 Z2808 63),Z3719⟩,⟨⟨Z711,Z5700,Z711,Z711⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R (R Z7155 u40 40) u104 104) u116 116),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u63 Z3024 63),Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4791 u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1096,Z6146,Z1096,Z1096⟩,⟨Z2362,Z7443,Z2362,Z2362⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z328 79),(R (R Z5127 u32 32) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1471,Z6568,Z1471,Z1471⟩,⟨(R u113 Z2632 113),(R Z7773 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3542⟩,⟨⟨(R u15 Z531 15),(R Z5406 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1813,(R (R Z6978 u92 92) u110 110),Z1813,Z1813⟩,(R Z2880 u40 40),Z3762⟩,⟨⟨(R u79 Z742 79),(R (R Z5727 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2083,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),Z2083,Z2083⟩,Z3086,Z4178⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4865,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨(R u88 Z1218 88),(R Z6260 u83 83),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7584 u110 110),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3317⟩,⟨⟨(R u88 Z382 88),Z5183,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1509,(R (R Z6651 u40 40) u104 104),Z1509,Z1509⟩,⟨(R u113 Z2732 113),(R Z7813 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3602⟩,⟨⟨(R u68 Z593 68),(R Z5523 u26 26),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1892,(R (R Z7016 u40 40) u104 104),Z1892,Z1892⟩,(R u113 Z2946 113),Z3823⟩,⟨⟨(R u15 Z763 15),Z5776,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R u127 Z3154 127),(R (R (R Z4380 u26 26) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4942 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1283,Z6426,Z1283,Z1283⟩,⟨(R u113 Z2527 113),(R (R (R Z7660 u40 40) u92 92) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3418⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5329 u26 26) u32 32) u86 86) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6895,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2776,(R (R Z7850 u110 110) u116 116),Z2776,Z2776⟩,Z3665⟩,⟨⟨(R u79 Z657 79),(R Z5556 u26 26),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1924,(R (R (R Z7046 u40 40) u82 82) u104 104),Z1924,Z1924⟩,Z2992,Z3861⟩,⟨⟨(R (R Z886 u20 20) u26 26),Z5864,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2241,(R (R Z7291 u82 82) u116 116),Z2241,Z2241⟩,Z3208,(R (R Z4530 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4540 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z939 u20 20),Z5871,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u108 Z2274 108),(R (R Z7335 u83 83) u92 92),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3218⟩,⟨⟨Z261,(R Z4951 u86 86),Z261,Z261⟩,⟨Z1321,(R Z6450 u92 92),Z1321,Z1321⟩,⟨(R u113 Z2532 113),(R (R (R Z7671 u40 40) u92 92) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3451⟩,⟨⟨Z455,(R (R Z5336 u26 26) u86 86),Z455,Z455⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6905 u82 82) u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2790,Z3683⟩,⟨⟨Z688,(R (R Z5603 u32 32) u96 96),Z688,Z688⟩,⟨Z1933,(R (R Z7075 u40 40) u104 104),Z1933,Z1933⟩,Z3002,Z3873⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4754 u26 26),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1074 u86 86),(R Z6090 u116 116),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2342 u110 110),(R (R (R Z7381 u40 40) u83 83) u104 104),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u127 Z3250 127)⟩,⟨⟨Z295,Z5049,Z295,Z295⟩,⟨(R Z1390 u92 92),Z6538,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2549 49),Z7732,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3498⟩,⟨⟨Z499,(R Z5373 u86 86),Z499,Z499⟩,⟨(R u106 Z1756 106),Z6935,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u127 Z2834 127),Z3739⟩,⟨⟨(R Z721 u110 110),(R (R Z5713 u32 32) u96 96),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1977,(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),Z1977,Z1977⟩,(R u127 Z3050 127),Z4018⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4817 u26 26),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1151 u24 24),(R (R Z6186 u82 82) u92 92),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2370 u42 42),Z7466,(R Z2370 u42 42),(R Z2370 u42 42)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z341 79),(R (R Z5144 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1482,(R (R Z6631 u40 40) u104 104),Z1482,Z1482⟩,⟨(R Z2669 u20 20),(R (R Z7781 u40 40) u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3560⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5420 u26 26) u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1821,(R Z6989 u116 116),Z1821,Z1821⟩,(R u88 Z2889 88),Z3771⟩,⟨⟨(R u79 Z748 79),(R (R Z5740 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z2110 106),(R (R Z7245 u82 82) u116 116),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u108 Z3109 108),(R Z4278 u86 86)⟩⟩,⟨⟨⟨Z194,Z4875,Z194,Z194⟩,⟨(R Z1259 u26 26),Z6306,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2499 108),(R Z7620 u116 116),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3328⟩,⟨⟨(R u88 (R u68 Z396 68) 88),Z5188,(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1532,Z6670,Z1532,Z1532⟩,⟨(R u113 Z2744 113),(R (R (R Z7820 u40 40) u104 104) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3635⟩,⟨⟨(R u108 (R u68 Z606 68) 108),(R (R (R Z5537 u26 26) u32 32) u96 96),(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1899,(R Z7023 u110 110),Z1899,Z1899⟩,(R u113 Z2956 113),Z3830⟩,⟨⟨(R u79 Z788 79),Z5788,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2210 u44 44),(R (R (R Z7272 u40 40) u82 82) u104 104),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u127 Z3166 127),(R (R Z4428 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4544 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,Z6043,Z1025,Z1025⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z7342 u83 83) u92 92),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,(R Z3227 u110 110)⟩,⟨⟨Z268,(R Z4973 u26 26),Z268,Z268⟩,⟨(R (R Z1336 u82 82) u92 92),(R (R (R Z6467 u40 40) u92 92) u104 104),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R u113 Z2536 113),Z7689,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3458⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z5347 u86 86),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2800,Z3697⟩,⟨⟨Z694,Z5623,Z694,Z694⟩,⟨Z1943,(R (R Z7114 u92 92) u110 110),Z1943,Z1943⟩,(R u106 Z3007 106),Z3879⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4764,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1083,Z6118,Z1083,Z1083⟩,⟨Z2347,(R (R (R Z7427 u40 40) u92 92) u104 104),Z2347,Z2347⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z299 u86 86),(R (R (R Z5077 u32 32) u86 86) u96 96),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R (R (R Z1416 u20 20) u26 26) u32 32),(R (R Z6544 u40 40) u104 104),(R (R (R Z1416 u20 20) u26 26) u32 32),(R (R (R Z1416 u20 20) u26 26) u32 32)⟩,⟨(R u113 Z2573 113),(R (R (R Z7750 u40 40) u104 104) u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3517⟩,⟨⟨(R u106 Z503 106),(R Z5382 u86 86),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1788,Z6960,Z1788,Z1788⟩,(R u127 Z2846 127),Z3746⟩,⟨⟨(R u15 Z728 15),(R (R Z5717 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2015,(R Z7191 u82 82),Z2015,Z2015⟩,(R u127 Z3061 127),(R (R Z4080 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4851 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1158 88),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7473 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3291 127)⟩,⟨⟨Z349,Z5148,Z349,Z349⟩,⟨Z1494,(R (R (R Z6642 u40 40) u104 104) u116 116),Z1494,Z1494⟩,⟨(R Z2673 u20 20),(R (R (R Z7799 u40 40) u104 104) u110 110),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3591⟩,⟨⟨(R u79 Z557 79),(R (R Z5454 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u108 Z1846 108),Z6999,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u49 Z2914 49),Z3797⟩,⟨⟨(R u79 Z752 79),(R (R Z5746 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2135,(R (R (R Z7250 u40 40) u82 82) u104 104),Z2135,Z2135⟩,(R u63 Z3128 63),(R Z4302 u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4900,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1265,(R (R Z6323 u40 40) u104 104),Z1265,Z1265⟩,⟨(R u49 Z2511 49),(R Z7641 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3392⟩,⟨⟨(R u1 Z414 1),(R (R Z5313 u26 26) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z6706 u116 116),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z2756,(R (R (R Z7828 u40 40) u104 104) u110 110),Z2756,Z2756⟩,Z3642⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5541 u26 26) u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1906,(R Z7032 u110 110),Z1906,Z1906⟩,Z2966,Z3843⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5814,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 Z2217 108),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3194,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4552 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,Z6058,Z1046,Z1046⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R (R Z7355 u40 40) u83 83) u104 104),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,(R u63 Z3234 63)⟩,⟨⟨Z275,(R (R Z5004 u32 32) u96 96),Z275,Z275⟩,⟨Z1341,(R Z6492 u92 92),Z1341,Z1341⟩,⟨Z2541,(R (R Z7698 u40 40) u104 104),Z2541,Z2541⟩,Z3465⟩,⟨⟨Z486,(R (R (R Z5363 u32 32) u86 86) u96 96),Z486,Z486⟩,⟨(R Z1733 u42 42),(R Z6916 u82 82),(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R Z2804 u86 86),Z3706⟩,⟨⟨Z705,(R (R Z5660 u32 32) u96 96),Z705,Z705⟩,⟨Z1960,(R (R Z7145 u40 40) u104 104),Z1960,Z1960⟩,(R u106 Z3011 106),Z3883⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4785 u26 26) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1093,(R (R Z6142 u40 40) u104 104),Z1093,Z1093⟩,⟨Z2356,(R Z7440 u110 110),Z2356,Z2356⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z308 15),(R Z5105 u26 26),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1456,(R Z6558 u116 116),Z1456,Z1456⟩,⟨(R u49 Z2597 49),(R Z7766 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3536⟩,⟨⟨Z512,(R Z5393 u86 86),Z512,Z512⟩,⟨Z1808,(R Z6974 u92 92),Z1808,Z1808⟩,(R u127 Z2852 127),Z3759⟩,⟨⟨(R u15 Z735 15),(R (R Z5722 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2027 u104 104),(R (R (R Z7220 u40 40) u82 82) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3071,(R (R Z4148 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),(R (R Z4857 u32 32) u96 96),(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨(R Z1181 u83 83),(R (R Z6218 u82 82) u110 110),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7486 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3296 127)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5164,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1499,(R (R Z6647 u40 40) u104 104),Z1499,Z1499⟩,⟨(R u49 Z2719 49),(R Z7804 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3596⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R Z5462 u32 32) u96 96),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1871,Z7010,Z1871,Z1871⟩,(R u49 Z2932 49),Z3811⟩,⟨⟨(R u15 Z759 15),(R (R Z5750 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u106 Z2171 106),(R Z7256 u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u127 Z3151 127),(R (R Z4328 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4937 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1274,Z6406,Z1274,Z1274⟩,⟨(R u49 Z2524 49),(R (R Z7649 u92 92) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3399⟩,⟨⟨(R u65 Z437 65),(R Z5326 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1552 u86 86) u96 96),Z6891,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2773,(R (R Z7832 u40 40) u104 104),Z2773,Z2773⟩,Z3656⟩,⟨⟨(R u79 Z647 79),(R Z5548 u26 26),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1920,Z7036,Z1920,Z1920⟩,(R (R Z2989 u26 26) u42 42),Z3854⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5832,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 Z2225 108),(R (R Z7288 u82 82) u110 110),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3198,(R (R Z4520 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4694,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1065,(R (R Z6076 u40 40) u104 104),Z1065,Z1065⟩,⟨Z2295,(R (R (R Z7370 u40 40) u83 83) u104 104),Z2295,Z2295⟩,(R u63 Z3244 63)⟩,⟨⟨Z286,(R (R Z5009 u32 32) u96 96),Z286,Z286⟩,⟨Z1356,(R Z6522 u116 116),Z1356,Z1356⟩,⟨(R u49 Z2545 49),(R (R (R Z7715 u40 40) u104 104) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3491⟩,⟨⟨(R u106 Z495 106),(R (R (R Z5369 u32 32) u86 86) u96 96),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u106 Z1749 106),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u63 Z2811 63),Z3721⟩,⟨⟨Z714,(R (R Z5708 u32 32) u96 96),Z714,Z714⟩,⟨(R Z1973 u104 104),(R (R Z7156 u40 40) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u63 Z3025 63),Z3978⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4797 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1100 u24 24),(R Z6154 u110 110),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2363,(R (R Z7446 u40 40) u104 104),Z2363,Z2363⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z331 79),(R (R Z5138 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1478,(R (R Z6603 u40 40) u104 104),Z1478,Z1478⟩,⟨(R u113 Z2634 113),(R (R Z7776 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3543⟩,⟨⟨(R u79 Z539 79),(R Z5411 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1814,(R (R Z6979 u92 92) u116 116),Z1814,Z1814⟩,(R (R Z2882 u24 24) u40 40),Z3763⟩,⟨⟨(R u79 Z743 79),(R (R Z5728 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2104 u42 42),(R (R (R Z7234 u82 82) u92 92) u110 110),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R Z3092 u44 44),(R Z4262 u86 86)⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z4866,(R u84 (R u68 Z184 68) 84),(R u84 (R u68 Z184 68) 84)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R (R Z6266 u40 40) u83 83) u104 104),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z7590 u40 40) u104 104),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3318⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z5184,(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1510,(R (R Z6652 u40 40) u104 104),Z1510,Z1510⟩,⟨(R u113 Z2733 113),(R Z7814 u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3613⟩,⟨⟨(R u108 Z595 108),(R (R (R Z5532 u26 26) u32 32) u96 96),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1893,(R (R (R Z7018 u40 40) u104 104) u110 110),Z1893,Z1893⟩,(R u113 Z2947 113),Z3826⟩,⟨⟨(R u15 Z765 15),Z5783,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z7268 u82 82) u110 110),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,(R u127 Z3162 127),(R Z4402 u26 26)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4943 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1285,Z6428,Z1285,Z1285⟩,⟨(R u113 Z2528 113),(R (R Z7663 u92 92) u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3420⟩,⟨⟨(R u65 Z447 65),(R (R Z5330 u26 26) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6897 u110 110),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2778,(R Z7852 u116 116),Z2778,Z2778⟩,Z3666⟩,⟨⟨(R u79 Z658 79),(R Z5558 u26 26),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1929,(R (R Z7050 u82 82) u116 116),Z1929,Z1929⟩,Z2995,Z3863⟩,⟨⟨(R Z887 u20 20),Z5865,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z7292 u82 82),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3210,(R (R Z4532 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26437 ok26437)
