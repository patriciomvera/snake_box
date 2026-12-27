import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s28826 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819750800632234030) (lf 972886384317087812) (lf 57349)) (node (lf 32439284441139) (lf 1135012667535654952) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357895706) (lf 122607492284452) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105567) (lf 1098959680723648524) (lf 2105567) (lf 2105567))) (node (node (lf 1171471) (lf 963875884313002048) (lf 118761349546066) (lf 1171471)) (node (lf 16980074677) (lf 1008918478797406260) (lf 16980074677) (lf 16980074677)) (node (lf 1153045214564909216) (lf 127556168122472) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3457321) (lf 1098959680723828756) (lf 3457321) (lf 3457321))) (node (node (lf 14429642887) (lf 112159850037264) (lf 14429642887) (lf 14429642887)) (node (lf 7896134315035445444742) (lf 981896882375311432) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 127557845188703) (lf 1925227) (lf 1925227)) (node (lf 3490135) (lf 108863999754276) (lf 3490135) (lf 3490135))) (node (node (lf 6509830173) (lf 7896017197248293535772) (lf 6509830173) (lf 6509830173)) (node (lf 999912930287337614) (lf 105014501638182) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1135041812513980596) (lf 127552476479530) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 878297594512916496) (lf 12348915754) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 1335435) (lf 819754099167117364) (lf 972892981386952772) (lf 1335435)) (node (lf 64324987412517) (lf 113257751363624) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510321755) (lf 122610311200804) (lf 6510321755) (lf 6510321755)) (node (lf 8658034785) (lf 14497021964) (lf 8658034785) (lf 8658034785))) (node (node (lf 44531361898509) (lf 113263389204558) (lf 44531361898509) (lf 44531361898509)) (node (lf 516143) (lf 9298167918430513791028) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 107764958199876) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 7453367392674450538516) (lf 3424567) (lf 3424567))) (node (node (lf 12550627475) (lf 810727105817378832) (lf 12550627475) (lf 12550627475)) (node (lf 128107668906181) (lf 981897982155374670) (lf 128107668906181) (lf 128107668906181)) (node (lf 909359) (lf 81372987424780) (lf 909359) (lf 909359)) (node (lf 3514795) (lf 111056043720740) (lf 3514795) (lf 3514795))) (node (node (lf 417827) (lf 8043681221830785957916) (lf 417827) (lf 417827)) (node (lf 133605361377491) (lf 127556167729256) (lf 133605361377491) (lf 133605361377491)) (node (lf 1693423836756623476) (lf 12349145196) (lf 1693423836756623476) (lf 1693423836756623476)) (node (lf 89619862323216) (lf 118759605289010) (lf 89619862323216) (lf 89619862323216)))) (node (node (node (lf 4765048839) (lf 112163273752630) (lf 118760544010310) (lf 4765048839)) (node (lf 1499191) (lf 7600959373956556062766) (lf 1499191) (lf 1499191)) (node (lf 139103053766813) (lf 91266713640998) (lf 139103053766813) (lf 139103053766813)) (node (lf 3318163) (lf 14496169996) (lf 3318163) (lf 3318163))) (node (node (lf 12013723795) (lf 1008919579315667022) (lf 12013723795) (lf 12013723795)) (node (lf 581699) (lf 1008918479200059450) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 111057050402890) (lf 15638241477) (lf 15638241477)) (node (lf 3293509) (lf 1098959680724140052) (lf 3293509) (lf 3293509))) (node (node (lf 121506840682645) (lf 963882480107700240) (lf 121506840682645) (lf 121506840682645)) (node (lf 99740291233317385788735498) (lf 963883578008715342) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657385143260479568) (lf 882786899952435220) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 3539313) (lf 1098999263142838308) (lf 3539313) (lf 3539313))) (node (node (lf 88859811120685952352403462) (lf 963856090218020892) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7852498965) (lf 14967046156) (lf 7852498965) (lf 7852498965)) (node (lf 16846250203) (lf 111059801866314) (lf 16846250203) (lf 16846250203)) (node (lf 112163273539612) (lf 1044942878038360132) (lf 112163273539612) (lf 112163273539612)))) (node (node (node (lf 109960827576454) (lf 963872585778118714) (lf 1098997069891141706) (lf 109960827576454)) (node (lf 105565532897460) (lf 918839889179967540) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827031) (lf 118759201955890) (lf 1827031) (lf 1827031)) (node (lf 3391773) (lf 81369229459476) (lf 3391773) (lf 3391773))) (node (node (lf 810733704834072708) (lf 123158389522528) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1026932878448541828) (lf 8043708263219759530048) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266164902) (lf 7248535632) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539279) (lf 118758396182564) (lf 3539279) (lf 3539279))) (node (node (lf 1319055) (lf 112160655343644) (lf 1319055) (lf 1319055)) (node (lf 13758972100) (lf 1135026961187274842) (lf 13758972100) (lf 13758972100)) (node (lf 16846315699) (lf 14496628772) (lf 16846315699) (lf 16846315699)) (node (lf 3539325) (lf 945847186716491814) (lf 3539325) (lf 3539325))) (node (node (lf 25841409253391) (lf 98964099989544) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798002144061571222) (lf 1004413777510744084) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249050845) (lf 120960775684188) (lf 17249050845) (lf 17249050845)) (node (lf 105564055535656) (lf 134152767570000) (lf 105564055535656) (lf 105564055535656))))) (node (node (node (node (lf 155655) (lf 112163273687086) (lf 9002902928456405270596) (lf 155655)) (node (lf 92487031319405306755432466) (lf 1008916274136809512) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003542139083) (lf 107758515421220) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056415) (lf 5369004044) (lf 2056415) (lf 2056415))) (node (node (lf 5301739535) (lf 105561169854499) (lf 9003056058540317540434) (lf 5301739535)) (node (lf 1581237) (lf 8043708256622689763380) (lf 1581237) (lf 1581237)) (node (lf 106994141370981130044981282) (lf 891820484734795844) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260715) (lf 8560090972305744085012) (lf 3260715) (lf 3260715))) (node (node (lf 153933775552532) (lf 79172890591248) (lf 153933775552532) (lf 153933775552532)) (node (lf 1646665) (lf 7896134315027861192776) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 14967046252) (lf 7315742763) (lf 7315742763)) (node (lf 3440987) (lf 14497021988) (lf 3440987) (lf 3440987))) (node (node (lf 4362346513) (lf 9297969746852769595420) (lf 4362346513) (lf 4362346513)) (node (lf 5436465225) (lf 108860778733638) (lf 5436465225) (lf 5436465225)) (node (lf 8121147495) (lf 882803392626851890) (lf 8121147495) (lf 8121147495)) (node (lf 837759150552727568) (lf 107759387836458) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 7158066364012550996100) (lf 112163273736244) (lf 990910678431400004) (lf 7158066364012550996100)) (node (lf 1387172460461703188) (lf 1008926169741606952) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241869853) (lf 134155384815652) (lf 6241869853) (lf 6241869853)) (node (lf 8657838145) (lf 107757508788236) (lf 8657838145) (lf 8657838145))) (node (node (lf 1225023081257508878) (lf 119860458971226) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 1564847) (lf 7600959378354602573878) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 1098986074036666436) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 8117450179329202356244) (lf 3522875) (lf 3522875))) (node (node (lf 14698373275) (lf 8264979093723850162192) (lf 14698373275) (lf 14698373275)) (node (lf 1044953874296258756) (lf 981902380201885782) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040943791) (lf 12349145100) (lf 16040943791) (lf 16040943791)) (node (lf 3260771) (lf 14496170020) (lf 3260771) (lf 3260771))) (node (node (lf 55528894308389) (lf 927853683893977116) (lf 55528894308389) (lf 55528894308389)) (node (lf 981902380672499858) (lf 134153237495924) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056315) (lf 107761266982980) (lf 2056315) (lf 2056315)) (node (lf 85766403588124) (lf 972885283597484082) (lf 85766403588124) (lf 85766403588124)))) (node (node (node (lf 13355786375) (lf 981884785264377910) (lf 118760544239686) (lf 13355786375)) (node (lf 101717107957927) (lf 8265123225404600696878) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053652125) (lf 12819300394) (lf 139103053652125) (lf 139103053652125)) (node (lf 3293453) (lf 134148203872268) (lf 3293453) (lf 3293453))) (node (node (lf 14161436819) (lf 981902379597906006) (lf 14161436819) (lf 14161436819)) (node (lf 1630403) (lf 7600959383852160712768) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 1004423676739420234) (lf 7047274567) (lf 7047274567)) (node (lf 3293511) (lf 9002956945263654748180) (lf 3293511) (lf 3293511))) (node (node (lf 270359) (lf 1135019265948090384) (lf 270359) (lf 270359)) (node (lf 129207314784459) (lf 9298140911126400680014) (lf 129207314784459) (lf 129207314784459)) (node (lf 1990771) (lf 945837294735736852) (lf 1990771) (lf 1990771)) (node (lf 3424633) (lf 101166210170918) (lf 3424633) (lf 3424633))) (node (node (lf 1035923583015338118) (lf 9298167905236374257692) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1761367) (lf 134155384815628) (lf 1761367) (lf 1761367)) (node (lf 70926889558125) (lf 1098989368880562250) (lf 70926889558125) (lf 70926889558125)) (node (lf 981891931620196380) (lf 118760544862278) (lf 981891931620196380) (lf 981891931620196380)))) (node (node (node (lf 5033271307) (lf 1008913531397734458) (lf 115455969345616) (lf 5033271307)) (node (lf 1531963) (lf 8265006135112823734324) (lf 1531963) (lf 1531963)) (node (lf 12986944728738600452128) (lf 122607492759602) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3359007) (lf 81371108507668) (lf 3359007) (lf 3359007))) (node (node (lf 810733704834072708) (lf 138551552344184) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 98530627489893313900199942) (lf 8043744292016778559552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121032805) (lf 134155384815696) (lf 8121032805) (lf 8121032805)) (node (lf 3293521) (lf 12348375076) (lf 3293521) (lf 3293521))) (node (node (lf 1269903) (lf 85769960357916) (lf 1269903) (lf 1269903)) (node (lf 1695823) (lf 12819300447) (lf 1695823) (lf 1695823)) (node (lf 68727597867123) (lf 91268592255014) (lf 68727597867123) (lf 68727597867123)) (node (lf 3441023) (lf 118758396756006) (lf 3441023) (lf 3441023))) (node (node (lf 11142328850567594819598) (lf 112162400288808) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 123159866687688) (lf 1004418175557320724) (lf 123159866687688) (lf 123159866687688)) (node (lf 1056887) (lf 1044956068956667996) (lf 1056887) (lf 1056887)) (node (lf 109964249595944) (lf 1098993770148298834) (lf 109964249595944) (lf 109964249595944))))) (node (node (node (node (lf 1204357) (lf 963877534318641198) (lf 8117477227315245695044) (lf 1204357)) (node (lf 133603213615283) (lf 117661435084840) (lf 133603213615283) (lf 133603213615283)) (node (lf 120410684874907) (lf 122609103093796) (lf 120410684874907) (lf 120410684874907)) (node (lf 1958079) (lf 101166210138124) (lf 1958079) (lf 1958079))) (node (node (lf 11745239183) (lf 1135014321366990912) (lf 127557845221480) (lf 11745239183)) (node (lf 1482909) (lf 8043744285419708792884) (lf 1482909) (lf 1482909)) (node (lf 1876163) (lf 945863686705791044) (lf 1876163) (lf 1876163)) (node (lf 3506479) (lf 101165002522644) (lf 3506479) (lf 3506479))) (node (node (lf 18790744084) (lf 6862999522521609830416) (lf 18790744084) (lf 18790744084)) (node (lf 57729796874309) (lf 9298086864632337252424) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 120953527591004) (lf 16040943819) (lf 16040943819)) (node (lf 3293533) (lf 134152767569956) (lf 3293533) (lf 3293533))) (node (node (lf 15100813469) (lf 918839887569354780) (lf 15100813469) (lf 15100813469)) (node (lf 6510223433) (lf 14966390864) (lf 6510223433) (lf 6510223433)) (node (lf 16577880279) (lf 107764488667204) (lf 16577880279) (lf 16577880279)) (node (lf 900809545336029200) (lf 120952453726250) (lf 900809545336029200) (lf 900809545336029200)))) (node (node (node (lf 2483200005) (lf 98964100112436) (lf 8560280149878373056580) (lf 2483200005)) (node (lf 12148170901) (lf 138546787581992) (lf 12148170901) (lf 12148170901)) (node (lf 68725987057693) (lf 882810541465698342) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304157438144) (lf 107759387836428) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 87970662170760) (lf 13691543672) (lf 87970662170760) (lf 87970662170760)) (node (lf 1441222253865320480) (lf 8265123229802647207990) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7047258149) (lf 122608834707526) (lf 7047258149) (lf 7047258149)) (node (lf 3440961) (lf 7748524305053594992660) (lf 3440961) (lf 3440961))) (node (node (lf 51129237020685) (lf 7896071233846752313360) (lf 51129237020685) (lf 51129237020685)) (node (lf 1044953874296258696) (lf 1008926176989413466) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1076488969238724782) (lf 14496628748) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3178861) (lf 134148203872292) (lf 3178861) (lf 3178861))) (node (node (lf 88255274414891845003001860) (lf 112160655999004) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6241804357) (lf 105014500835340) (lf 6241804357) (lf 6241804357)) (node (lf 8255332411) (lf 1044942874817134660) (lf 8255332411) (lf 8255332411)) (node (lf 878300893853155356) (lf 118759202062386) (lf 878300893853155356) (lf 878300893853155356)))) (node (node (node (lf 13355901063) (lf 100066497855542) (lf 111057922818122) (lf 13355901063)) (node (lf 135801968418983) (lf 7896026217641687826484) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135030266232406172) (lf 14497079338) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3522833) (lf 14496399372) (lf 3522833) (lf 3522833))) (node (node (lf 172051) (lf 1135024764781297750) (lf 172051) (lf 172051)) (node (lf 11953940559313576148996) (lf 9298059838636526469184) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577798375) (lf 115454224498751) (lf 16577798375) (lf 16577798375)) (node (lf 3244363) (lf 1098997066267262996) (lf 3244363) (lf 3244363))) (node (node (lf 221199) (lf 981863891657768976) (lf 221199) (lf 221199)) (node (lf 8634058124478226456770) (lf 8265123247394833252438) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7718199347) (lf 81372988145684) (lf 7718199347) (lf 7718199347)) (node (lf 3539321) (lf 101166210482214) (lf 3539321) (lf 3539321))) (node (node (lf 162730472685604) (lf 95665565057064) (lf 162730472685604) (lf 162730472685604)) (node (lf 119311441748167) (lf 122605478952980) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020102025499227619420) (lf 127552476479568) (lf 14020102025499227619420) (lf 14020102025499227619420)) (node (lf 1134996726765027356) (lf 118760813297738) (lf 1134996726765027356) (lf 1134996726765027356)))) (node (node (node (lf 111061010333835) (lf 900827140743299136) (lf 134154915053648) (lf 111061010333835)) (node (lf 11585104751532957843482) (lf 7600959377255090946100) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 141302345474265) (lf 122609103994954) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522847) (lf 7748380189865518874644) (lf 3522847) (lf 3522847))) (node (node (lf 188423) (lf 918820095554453520) (lf 188423) (lf 188423)) (node (lf 118211393167559) (lf 8265123235300205346880) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500509225) (lf 1004423677276291154) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277139) (lf 7248101412) (lf 3277139) (lf 3277139))) (node (node (lf 1564823) (lf 7600842270470639566876) (lf 1564823) (lf 1564823)) (node (lf 100949364644900102929465358) (lf 120959097626716) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727597867061) (lf 91268592795686) (lf 68727597867061) (lf 68727597867061)) (node (lf 105564055560256) (lf 1044932977064558634) (lf 105564055560256) (lf 105564055560256))) (node (node (lf 131403384938639) (lf 102262634922024) (lf 131403384938639) (lf 131403384938639)) (node (lf 123159866687688) (lf 990873288258060308) (lf 123159866687688) (lf 123159866687688)) (node (lf 1007727) (lf 1099005861554978920) (lf 1007727) (lf 1007727)) (node (lf 117658683621416) (lf 134154915610740) (lf 117658683621416) (lf 117658683621416))))) (node (node (node (node (lf 1204359) (lf 1008913530592428078) (lf 118760409792580) (lf 1204359)) (node (lf 8929061900174174208146) (lf 138552156323880) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9224371956933029675162) (lf 122609640030244) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056893) (lf 882803388063301644) (lf 1056893) (lf 1056893))) (node (node (lf 11745222791) (lf 963880284506996808) (lf 9003056064037875679324) (lf 11745222791)) (node (lf 1135012671697354908) (lf 8265123228703135580212) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1892547) (lf 122610043617348) (lf 1892547) (lf 1892547)) (node (lf 3309875) (lf 1044936278552674324) (lf 3309875) (lf 3309875))) (node (node (lf 6107389979) (lf 7600869285471334072336) (lf 6107389979) (lf 6107389979)) (node (lf 110514274869385) (lf 9298140907827865796680) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389501029) (lf 127550597431391) (lf 8389501029) (lf 8389501029)) (node (lf 3408225) (lf 1044942872669356068) (lf 3408225) (lf 3408225))) (node (node (lf 1008911880453062800) (lf 864776898415689756) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1728595) (lf 14967046280) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 115461070061650) (lf 16577650871) (lf 16577650871)) (node (lf 927848735286345744) (lf 1044956066809085994) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 13221568645) (lf 878304194132918326) (lf 1098986069003436100) (lf 13221568645)) (node (lf 16443187381) (lf 918839888777314350) (lf 16443187381) (lf 16443187381)) (node (lf 139103322218715) (lf 122610043371558) (lf 139103322218715) (lf 139103322218715)) (node (lf 3227907) (lf 111056043720716) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 963883583041880142) (lf 10134659219) (lf 10134659219)) (node (lf 2105537) (lf 864793391090106426) (lf 2105537) (lf 2105537)) (node (lf 7852564549) (lf 990900776048754758) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 945837291111841812) (lf 3547567) (lf 3547567))) (node (node (lf 10537361557) (lf 9298023783451228373008) (lf 10537361557) (lf 10537361557)) (node (lf 12175328519692063694914) (lf 1135030265090900064) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8657936489) (lf 134149546344460) (lf 8657936489) (lf 8657936489)) (node (lf 3375473) (lf 127557845188644) (lf 3375473) (lf 3375473))) (node (node (lf 56628003282983) (lf 8265069172313467502620) (lf 56628003282983) (lf 56628003282983)) (node (lf 5570600981) (lf 108858027065356) (lf 5570600981) (lf 5570600981)) (node (lf 16980599019) (lf 118760544469062) (lf 16980599019) (lf 16980599019)) (node (lf 878304192388087836) (lf 107764488208452) (lf 878304192388087836) (lf 878304192388087836)))) (node (node (node (lf 79174032212100) (lf 900827140340645946) (lf 9002956974950468698186) (lf 79174032212100)) (node (lf 9076653869361651826838) (lf 7379535397975390371892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 882810542271004722) (lf 778327) (lf 778327)) (node (lf 3473689) (lf 747678904554389524) (lf 3473689) (lf 3473689))) (node (node (lf 172037) (lf 119854821228579) (lf 172037) (lf 172037)) (node (lf 1026932878649893058) (lf 1008918479602712640) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040911015) (lf 14967046224) (lf 16040911015) (lf 16040911015)) (node (lf 3359055) (lf 9003056024455457079316) (lf 3359055) (lf 3359055))) (node (node (lf 778263) (lf 810733698323644444) (lf 778263) (lf 778263)) (node (lf 8634058124478159274122) (lf 9298167937122211463254) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662515) (lf 12349145124) (lf 16443662515) (lf 16443662515)) (node (lf 3391869) (lf 1098979475289178150) (lf 3391869) (lf 3391869))) (node (node (lf 58827831894059) (lf 112162266054696) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311441649815) (lf 882786897200971796) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599029) (lf 990907375869984850) (lf 16980599029) (lf 16980599029)) (node (lf 100066497314856) (lf 14497022032) (lf 100066497314856) (lf 100066497314856)))) (node (node (node (lf 1206973497100812292) (lf 112163273834560) (lf 127550597431376) (lf 1206973497100812292)) (node (lf 12953542837) (lf 9298059832039456702516) (lf 12953542837) (lf 12953542837)) (node (lf 1153045214564942040) (lf 115461540216914) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309861) (lf 801722100888190996) (lf 3309861) (lf 3309861))) (node (node (lf 5838921751) (lf 702640714760290320) (lf 5838921751) (lf 5838921751)) (node (lf 118210990497927) (lf 9298167925027583557696) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108541542600) (lf 1098993765584617535) (lf 128108541542600) (lf 128108541542600)) (node (lf 3490133) (lf 97861903990820) (lf 3490133) (lf 3490133))) (node (node (lf 8191210140627507527822) (lf 7084360458003596869660) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 113813078204559) (lf 122605479723028) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554908754148) (lf 108860778528810) (lf 138554908754148) (lf 138554908754148)) (node (lf 734172510832263184) (lf 12348686378) (lf 734172510832263184) (lf 734172510832263184))) (node (node (lf 12953444497) (lf 963875879145439272) (lf 12953444497) (lf 12953444497)) (node (lf 67626072694859) (lf 122605479493652) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138689183988937637950) (lf 801722100888010764) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (node (lf 10939727912) (lf 127555697737832) (lf 10939727912) (lf 10939727912)))))) (node (node (node (node (node (lf 90117) (lf 878301994572759086) (lf 8117459212916736180292) (lf 90117)) (node (lf 32439150206995) (lf 112163608395816) (lf 32439150206995) (lf 32439150206995)) (node (lf 121510733439179) (lf 12819300388) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105535) (lf 91262015537164) (lf 2105535) (lf 2105535))) (node (node (lf 1140973579) (lf 981891934036115520) (lf 1098997070428012626) (lf 1140973579)) (node (lf 1532061) (lf 112162266611764) (lf 1532061) (lf 1532061)) (node (lf 876645) (lf 127555697705055) (lf 876645) (lf 876645)) (node (lf 3522857) (lf 828760197903564820) (lf 3522857) (lf 3522857))) (node (node (lf 14429905047) (lf 927820693310341136) (lf 14429905047) (lf 14429905047)) (node (lf 8486430125394151096454) (lf 1008918480139583560) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 127558315868264) (lf 7449976939) (lf 7449976939)) (node (lf 3539287) (lf 111063023042596) (lf 3539287) (lf 3539287))) (node (node (lf 270353) (lf 8043591149838238384156) (lf 270353) (lf 270353)) (node (lf 1071978770998050958) (lf 122606687682598) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 138554908639412) (lf 9127690282) (lf 138554908639412) (lf 138554908639412)) (node (lf 810727101253836816) (lf 134152767569962) (lf 810727101253836816) (lf 810727101253836816)))) (node (node (node (lf 1597579) (lf 878304193998700596) (lf 8117513256112264724548) (lf 1597579)) (node (lf 64324987412501) (lf 1135020364117164072) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725987057755) (lf 127550328922148) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034753) (lf 127555697704972) (lf 8658034753) (lf 8658034753))) (node (node (lf 44532435656717) (lf 113263389466702) (lf 44532435656717) (lf 44532435656717)) (node (lf 1581247) (lf 1135006070466347060) (lf 1581247) (lf 1581247)) (node (lf 1990819) (lf 107759388057668) (lf 1990819) (lf 1990819)) (node (lf 3359035) (lf 882786896194338836) (lf 3359035) (lf 3359035))) (node (node (lf 14698111123) (lf 9297969740255699828752) (lf 14698111123) (lf 14698111123)) (node (lf 119310502109321) (lf 1008919579919646798) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927759) (lf 9127100428) (lf 7449927759) (lf 7449927759)) (node (lf 3539297) (lf 118760812396580) (lf 3539297) (lf 3539297))) (node (node (lf 1368227) (lf 8265042150715703230492) (lf 1368227) (lf 1368227)) (node (lf 120410953375891) (lf 127552476479583) (lf 120410953375891) (lf 120410953375891)) (node (lf 1693419988264583272) (lf 134152767733876) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 1134996725959720976) (lf 1044936280565940274) (lf 1134996725959720976) (lf 1134996725959720976)))) (node (node (node (lf 9597689991) (lf 927841589735833654) (lf 1098987168514834502) (lf 9597689991)) (node (lf 65424633258023) (lf 8265042160611307880494) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103322218701) (lf 122606687453222) (lf 139103322218701) (lf 139103322218701)) (node (lf 3326211) (lf 120952453726220) (lf 3326211) (lf 3326211))) (node (node (lf 14161207443) (lf 113260637388878) (lf 14161207443) (lf 14161207443)) (node (lf 614467) (lf 112162669264954) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1004418179181199434) (lf 16443547845) (lf 16443547845)) (node (lf 3342661) (lf 972892978165727252) (lf 3342661) (lf 3342661))) (node (node (lf 14832378013) (lf 981896878617214992) (lf 14832378013) (lf 14832378013)) (node (lf 120410416455883) (lf 9298122896727891165262) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657395038999380048) (lf 891794099207192596) (lf 1657395038999380048) (lf 1657395038999380048)) (node (lf 3252619) (lf 127550597431332) (lf 3252619) (lf 3252619))) (node (node (lf 127005875364007) (lf 8265123215508996046876) (lf 127005875364007) (lf 127005875364007)) (node (lf 7852302357) (lf 122610311200780) (lf 7852302357) (lf 7852302357)) (node (lf 16846119099) (lf 118760812904522) (lf 16846119099) (lf 16846119099)) (node (lf 927831143905607708) (lf 107764488437828) (lf 927831143905607708) (lf 927831143905607708)))) (node (node (node (lf 109960827576452) (lf 963877535123947578) (lf 9003002010946742485066) (lf 109960827576452)) (node (lf 105565532897460) (lf 7600923348458071916596) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827023) (lf 122610043469874) (lf 1827023) (lf 1827023)) (node (lf 3473693) (lf 945837291111481364) (lf 3473693) (lf 3473693))) (node (node (lf 85771907383428) (lf 1135030262339436640) (lf 85771907383428) (lf 85771907383428)) (node (lf 1630279) (lf 8265069192104676802624) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 14966161488) (lf 1908841) (lf 1908841)) (node (lf 3178833) (lf 91266713174052) (lf 3178833) (lf 3178833))) (node (node (lf 1564833) (lf 927827290380107804) (lf 1564833) (lf 1564833)) (node (lf 14765629642) (lf 105013293342740) (lf 14765629642) (lf 14765629642)) (node (lf 16309182643) (lf 127552476479524) (lf 16309182643) (lf 16309182643)) (node (lf 3359103) (lf 118758396526630) (lf 3359103) (lf 3359103))) (node (node (lf 61026049810471) (lf 1135006070465789992) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798002144061472918) (lf 81370236452884) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549853) (lf 127557845450856) (lf 16980549853) (lf 16980549853)) (node (lf 105557613084712) (lf 118761350168658) (lf 105557613084712) (lf 105557613084712))))) (node (node (node (node (lf 77978150488493595035746308) (lf 927837191689322542) (lf 909834882237677636) (lf 77978150488493595035746308)) (node (lf 102816619602099) (lf 109959216431144) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510733373595) (lf 122608700391460) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023663) (lf 14495809548) (lf 2023663) (lf 2023663))) (node (node (lf 5301985295) (lf 105564055994432) (lf 1044956074325377116) (lf 5301985295)) (node (lf 16980123829) (lf 8265069185507607035956) (lf 16980123829) (lf 16980123829)) (node (lf 1892581) (lf 1004413780731969604) (lf 1892581) (lf 1892581)) (node (lf 3309867) (lf 801722104780570644) (lf 3309867) (lf 3309867))) (node (node (lf 153933775552532) (lf 1134986279256391696) (lf 153933775552532) (lf 153933775552532)) (node (lf 44535120453701) (lf 8043708267617806041160) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960523) (lf 134154915053663) (lf 7449960523) (lf 7449960523)) (node (lf 3490139) (lf 120958627840036) (lf 3490139) (lf 3490139))) (node (node (lf 6509830161) (lf 918834390011133980) (lf 6509830161) (lf 6509830161)) (node (lf 6510223439) (lf 122608835166278) (lf 6510223439) (lf 6510223439)) (node (lf 8121147479) (lf 97865662332978) (lf 8121147479) (lf 8121147479)) (node (lf 878304191582781456) (lf 118760812396586) (lf 878304191582781456) (lf 878304191582781456)))) (node (node (node (lf 1409392645) (lf 1008905283517022260) (lf 1044953873959944260) (lf 1409392645)) (node (lf 12416622771) (lf 119854821228584) (lf 12416622771) (lf 12416622771)) (node (lf 68725718605853) (lf 105014500868134) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050849) (lf 945863679390810124) (lf 17249050849) (lf 17249050849))) (node (node (lf 1225023081257508876) (lf 119860459233370) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 1581121) (lf 8265042165009354391606) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 1099000917779185732) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 8560172037099036901396) (lf 3350935) (lf 3350935))) (node (node (lf 8043618171440365453450) (lf 7379562399781945344016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 972888033719779464) (lf 1008923977966157910) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911055) (lf 107761266884620) (lf 16040911055) (lf 16040911055)) (node (lf 3309923) (lf 120952453726244) (lf 3309923) (lf 3309923))) (node (node (lf 10773132748219717271556) (lf 963882480913006620) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1089988771729391762) (lf 134149546344543) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389615731) (lf 945863683014803524) (lf 8389615731) (lf 8389615731)) (node (lf 107212853018652) (lf 9002893911361545863218) (lf 107212853018652) (lf 107212853018652)))) (node (node (node (lf 11208351879) (lf 981891933365026870) (lf 9003002008747719229510) (lf 11208351879)) (node (lf 101717107859607) (lf 981880384332185646) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135030266232520908) (lf 14966784042) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3326221) (lf 118761349333004) (lf 3326221) (lf 3326221))) (node (node (lf 7748434236364146507923) (lf 1008923975214694486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1663171) (lf 8043681241621995257920) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 1044946171204460618) (lf 7047274535) (lf 7047274535)) (node (lf 3424585) (lf 990910675210174484) (lf 3424585) (lf 3424585))) (node (node (lf 270351) (lf 927820696129224720) (lf 270351) (lf 270351)) (node (lf 120410282221707) (lf 1008919574282502222) (lf 120410282221707) (lf 120410282221707)) (node (lf 7852679251) (lf 118757189025812) (lf 7852679251) (lf 7852679251)) (node (lf 3449251) (lf 828760199111524390) (lf 3449251) (lf 3449251))) (node (node (lf 1035927981061849222) (lf 112161863352360) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12618104422856248672326) (lf 81370236092436) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727329366109) (lf 115457848393808) (lf 68727329366109) (lf 68727329366109)) (node (lf 1008895937198424092) (lf 1044943977549987910) (lf 1008895937198424092) (lf 1008895937198424092)))) (node (node (node (lf 5033517067) (lf 102265521111098) (lf 1098993765584617552) (lf 5033517067)) (node (lf 32439015923739) (lf 864790092555223092) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976450695200) (lf 1099000916571226162) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3408159) (lf 1098959680723779604) (lf 3408159) (lf 3408159))) (node (node (lf 98966516703364) (lf 702640709391581200) (lf 98966516703364) (lf 98966516703364)) (node (lf 98531217785703672605851654) (lf 8265105220901695832128) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032777) (lf 118761349439570) (lf 8121032777) (lf 8121032777)) (node (lf 3342673) (lf 5369053220) (lf 3342673) (lf 3342673))) (node (node (lf 1564827) (lf 1134992876326158364) (lf 1564827) (lf 1564827)) (node (lf 44535523139655) (lf 107764958093380) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121131123) (lf 101166210940966) (lf 8121131123) (lf 8121131123)) (node (lf 3506559) (lf 9003001991155533185062) (lf 3506559) (lf 3506559))) (node (node (lf 11745419407) (lf 1135007169977434152) (lf 11745419407) (lf 11745419407)) (node (lf 123159866687688) (lf 118760074805268) (lf 123159866687688) (lf 123159866687688)) (node (lf 1056879) (lf 120955406745692) (lf 1056879) (lf 1056879)) (node (lf 13691543592) (lf 120960776077404) (lf 13691543592) (lf 13691543592))))) (node (node (node (node (lf 1335429) (lf 981880387217866798) (lf 8560199085085080240196) (lf 1335429)) (node (lf 102816619585683) (lf 119860458373160) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407855771) (lf 6375997476) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445859000902036996286) (lf 91264834125836) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 13892722831) (lf 112163609141320) (lf 1099005866923688040) (lf 13892722831)) (node (lf 2072757) (lf 8265105214304626065460) (lf 2072757) (lf 2072757)) (node (lf 1876131) (lf 945863680263340100) (lf 1876131) (lf 1876131)) (node (lf 3522863) (lf 945857086750343188) (lf 3522863) (lf 3522863))) (node (node (lf 1269787) (lf 7084360451406527102992) (lf 1269787) (lf 1269787)) (node (lf 1477237857751474244) (lf 8265105225299742343240) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 16846250187) (lf 122610311331932) (lf 16846250187) (lf 16846250187)) (node (lf 3342685) (lf 107757508788260) (lf 3342685) (lf 3342685))) (node (node (lf 12953329809) (lf 7600923335263932383260) (lf 12953329809) (lf 12953329809)) (node (lf 5436416017) (lf 115457848500306) (lf 5436416017) (lf 5436416017)) (node (lf 16577880247) (lf 108864000294982) (lf 16577880247) (lf 16577880247)) (node (lf 112161125957648) (lf 118761349333034) (lf 112161125957648) (lf 112161125957648)))) (node (node (node (lf 4630683653) (lf 107214464286772) (lf 9003002007648207601732) (lf 4630683653)) (node (lf 16443154611) (lf 8264952088618760306734) (lf 16443154611) (lf 16443154611)) (node (lf 8389369885) (lf 1004410480183771174) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 1098986069003108364) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 13691805816) (lf 1204243) (lf 1204243)) (node (lf 1441222253865320480) (lf 981884782378696758) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7852630117) (lf 945864779774967878) (lf 7852630117) (lf 7852630117)) (node (lf 3473729) (lf 9002902902068126203924) (lf 3473729) (lf 3473729))) (node (node (lf 10477894764999764770828) (lf 8043645186436697161744) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1044953874296242312) (lf 119860458618970) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449976937) (lf 120955406614540) (lf 7449976937) (lf 7449976937)) (node (lf 3244397) (lf 118761349333028) (lf 3244397) (lf 3244397))) (node (node (lf 10773348927598900822020) (lf 1135019266753396764) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7852499027) (lf 12819300364) (lf 7852499027) (lf 7852499027)) (node (lf 8255266875) (lf 107761267212356) (lf 8255266875) (lf 8255266875)) (node (lf 819744752848519196) (lf 9003056040948131495986) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 13356032135) (lf 1135007172595253302) (lf 1098989367538090058) (lf 13356032135)) (node (lf 7010591510958326464662) (lf 8264961099116549947444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 14496292906) (lf 1826911) (lf 1826911)) (node (lf 3375385) (lf 134154915053580) (lf 3375385) (lf 3375385))) (node (node (lf 1946329093) (lf 1135024766928781398) (lf 1946329093) (lf 1946329093)) (node (lf 125907840344261) (lf 927853686309896256) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257863) (lf 115455096930384) (lf 15638257863) (lf 15638257863)) (node (lf 3260747) (lf 8560280123490093989908) (lf 3260747) (lf 3260747))) (node (node (lf 516123) (lf 9298140877041540218896) (lf 516123) (lf 516123)) (node (lf 8043708269824413548682) (lf 981902374564741206) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577896691) (lf 1098959682066612244) (lf 16577896691) (lf 16577896691)) (node (lf 3187075) (lf 118759605190694) (lf 3187075) (lf 3187075))) (node (node (lf 162734700568614) (lf 819754091852234792) (lf 162734700568614) (lf 162734700568614)) (node (lf 135804250415315) (lf 1004400583371014164) (lf 135804250415315) (lf 135804250415315)) (node (lf 14020102025499227553884) (lf 9127690320) (lf 14020102025499227553884) (lf 14020102025499227553884)) (node (lf 1135014318951071772) (lf 1044946176573243466) (lf 1135014318951071772) (lf 1135014318951071772)))) (node (node (node (lf 15944059559947) (lf 112163071459363) (lf 1044956066809086032) (lf 15944059559947)) (node (lf 12550824091) (lf 8043681235024925491252) (lf 12550824091) (lf 12550824091)) (node (lf 123709890961569) (lf 12819300432) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178789) (lf 972868788909555732) (lf 3178789) (lf 3178789))) (node (node (lf 450583) (lf 7600761199080276983824) (lf 450583) (lf 450583)) (node (lf 127007486189767) (lf 981890279936835648) (lf 127007486189767) (lf 127007486189767)) (node (lf 108807751456828358694338600) (lf 1044950569250971730) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375445) (lf 134148203560996) (lf 3375445) (lf 3375445))) (node (node (lf 1826967) (lf 7895990175650529263644) (lf 1826967) (lf 1826967)) (node (lf 100949364644900102929432590) (lf 127556167467103) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121131109) (lf 1098969577671262246) (lf 8121131109) (lf 8121131109)) (node (lf 117660831105059) (lf 1098976173398310954) (lf 117660831105059) (lf 117660831105059))) (node (node (lf 1071961176664227982) (lf 900825483422728232) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15034163400) (lf 1004423673115541524) (lf 15034163400) (lf 15034163400)) (node (lf 1007711) (lf 134149546344556) (lf 1007711) (lf 1007711)) (node (lf 117660831105064) (lf 1044956072177893468) (lf 117660831105064) (lf 117660831105064))))) (node (node (node (node (lf 1335431) (lf 95668451344430) (lf 1044942872669454404) (lf 1335431)) (node (lf 8929061901273685835922) (lf 963883575726948392) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029609626) (lf 14497079332) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067553) (lf 97861903990796) (lf 8658067553) (lf 8658067553))) (node (node (lf 13892706439) (lf 981894683016511560) (lf 1099005860212736104) (lf 13892706439)) (node (lf 532543) (lf 981883682867068980) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 990899676537126980) (lf 1892515) (lf 1892515)) (node (lf 3326259) (lf 101165002752020) (lf 3326259) (lf 3326259))) (node (node (lf 10537361555) (lf 7896017190651223769104) (lf 10537361555) (lf 10537361555)) (node (lf 128107668906183) (lf 1008916275747618888) (lf 128107668906183) (lf 128107668906183)) (node (lf 1639378441399517284) (lf 1099005860212703327) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3440993) (lf 107759387836452) (lf 3440993) (lf 3440993))) (node (node (lf 303139) (lf 9298023790048298139676) (lf 303139) (lf 303139)) (node (lf 6107619411) (lf 120959097962588) (lf 6107619411) (lf 6107619411)) (node (lf 66528440393833) (lf 14497022088) (lf 66528440393833) (lf 66528440393833)) (node (lf 963877532305375248) (lf 1099005860212703274) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 13221666949) (lf 864791194952532022) (lf 7748542346939895201862) (lf 13221666949)) (node (lf 134702591025301) (lf 8265006131814288850990) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709890977949) (lf 1044940128051331110) (lf 123709890977949) (lf 123709890977949)) (node (lf 3260675) (lf 945866977925742604) (lf 3260675) (lf 3260675))) (node (node (lf 10403094675) (lf 981897979403911246) (lf 10403094675) (lf 10403094675)) (node (lf 12953526433) (lf 918844287629197370) (lf 12953526433) (lf 12953526433)) (node (lf 7852564517) (lf 1044943972181205062) (lf 7852564517) (lf 7852564517)) (node (lf 3178821) (lf 990873288056635412) (lf 3178821) (lf 3178821))) (node (node (lf 121506572230805) (lf 918844284810625040) (lf 121506572230805) (lf 121506572230805)) (node (lf 12175256455500754599946) (lf 138552156323960) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315726417) (lf 81372987555860) (lf 7315726417) (lf 7315726417)) (node (lf 3457393) (lf 14496399396) (lf 3457393) (lf 3457393))) (node (node (lf 30239724199943) (lf 927827293198991388) (lf 30239724199943) (lf 30239724199943)) (node (lf 7852417045) (lf 6375997452) (lf 7852417045) (lf 7852417045)) (node (lf 16980599003) (lf 1044943974328762438) (lf 16980599003) (lf 16980599003)) (node (lf 864780749122306076) (lf 945863686236028996) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 900799099506311300) (lf 112162669617210) (lf 990910678834053194) (lf 900799099506311300)) (node (lf 9076653868811560468630) (lf 8264979113515059462196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 882803389875388466) (lf 778319) (lf 778319)) (node (lf 3490073) (lf 81366679322644) (lf 3490073) (lf 3490073))) (node (node (lf 434197) (lf 119854821228611) (lf 434197) (lf 434197)) (node (lf 918844288368394372) (lf 112163071918144) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577781959) (lf 120952655151184) (lf 16577781959) (lf 16577781959)) (node (lf 3408207) (lf 1098959680724369428) (lf 3408207) (lf 3408207))) (node (node (lf 86441664369572614215221262) (lf 819740897712603164) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 121509793849541) (lf 1135024762164019286) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577880275) (lf 107761266884644) (lf 16577880275) (lf 16577880275)) (node (lf 3416479) (lf 7748515307749944885286) (lf 3416479) (lf 3416479))) (node (node (lf 10994736874783047434250) (lf 927840484519739432) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 118211661586583) (lf 1004410478975811604) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599005) (lf 1044950571398529106) (lf 16980599005) (lf 16980599005)) (node (lf 107214597963816) (lf 120958627840080) (lf 107214597963816) (lf 107214597963816)))) (node (node (node (lf 1206980094371930122) (lf 927847087293972544) (lf 134148204101712) (lf 1206980094371930122)) (node (lf 1581243) (lf 927853685504589876) (lf 1581243) (lf 1581243)) (node (lf 1013431976714764448) (lf 122609640865874) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326245) (lf 101165002211348) (lf 3326245) (lf 3326245))) (node (node (lf 12282159251) (lf 810727101253877776) (lf 12282159251) (lf 12282159251)) (node (lf 127008023109831) (lf 1135012667536113728) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108541542600) (lf 1099000918718709842) (lf 128108541542600) (lf 128108541542600)) (node (lf 3359063) (lf 1044932977064558628) (lf 3359063) (lf 3359063))) (node (node (lf 270365) (lf 7379508363183486566428) (lf 270365) (lf 270365)) (node (lf 131405532717199) (lf 12818907172) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135041812513980596) (lf 111059801817130) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 878287698908119056) (lf 115461069619242) (lf 878287698908119056) (lf 878287698908119056))) (node (node (lf 1581201) (lf 981890277923356712) (lf 1581201) (lf 1581201)) (node (lf 104576584825608357357961290) (lf 1099000914557960212) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105595) (lf 882786895388639244) (lf 2105595) (lf 2105595)) (node (lf 138549404860456) (lf 1099005864776204392) (lf 138549404860456) (lf 138549404860456)))))) (node (node (node (node (node (lf 548869) (lf 837765199141748782) (lf 8560181070686570725444) (lf 548869)) (node (lf 63225878454323) (lf 927851479636181032) (lf 63225878454323) (lf 63225878454323)) (node (lf 138003542139091) (lf 14966784036) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056439) (lf 12348325900) (lf 2056439) (lf 2056439))) (node (node (lf 1140973575) (lf 1008911880586788928) (lf 9003002015344788996178) (lf 1140973575)) (node (lf 2072763) (lf 1135019268364009524) (lf 2072763) (lf 2072763)) (node (lf 876647) (lf 12348915807) (lf 876647) (lf 876647)) (node (lf 3162411) (lf 7231925398996240449556) (lf 3162411) (lf 3162411))) (node (node (lf 963870385950048390) (lf 963849490866176016) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8486466154191170060422) (lf 112163608789064) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255283307) (lf 14497079404) (lf 8255283307) (lf 8255283307)) (node (lf 3359067) (lf 12348686372) (lf 3359067) (lf 3359067))) (node (node (lf 532513) (lf 8264952078723155656732) (lf 532513) (lf 532513)) (node (lf 1071978770998018190) (lf 107761267105860) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2023543) (lf 134149546344490) (lf 2023543) (lf 2023543)) (node (lf 810727102260609040) (lf 118760409694250) (lf 810727102260609040) (lf 810727102260609040)))) (node (node (node (lf 1335443) (lf 864790095440904244) (lf 8560235113882099269700) (lf 1335443)) (node (lf 64324987297813) (lf 117655797940264) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332555816989) (lf 7248535588) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056865) (lf 12348915724) (lf 1056865) (lf 1056865))) (node (node (lf 1224996691971784716) (lf 117661435715670) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1564859) (lf 7600923349557583544374) (lf 1564859) (lf 1564859)) (node (lf 1597603) (lf 122608700719172) (lf 1597603) (lf 1597603)) (node (lf 3391803) (lf 7748515297854340235284) (lf 3391803) (lf 3391803))) (node (node (lf 12550627467) (lf 7084369458605781860368) (lf 12550627467) (lf 12550627467)) (node (lf 128106595131529) (lf 113263388852302) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449731119) (lf 91268592222220) (lf 7449731119) (lf 7449731119)) (node (lf 3162467) (lf 1044946171204288548) (lf 3162467) (lf 3162467))) (node (node (lf 1466531) (lf 900805695434719260) (lf 1466531) (lf 1466531)) (node (lf 133605092909203) (lf 9127690335) (lf 133605092909203) (lf 133605092909203)) (node (lf 1693423836756623464) (lf 891820487486259268) (lf 1693423836756623464) (lf 1693423836756623464)) (node (lf 1135014318145765392) (lf 101167016017970) (lf 1135014318145765392) (lf 1135014318145765392)))) (node (node (node (lf 10134560903) (lf 927848737836482614) (lf 9002956972751445442630) (lf 10134560903)) (node (lf 11437512784544503578646) (lf 900815591039369262) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709890863261) (lf 1098983323579875366) (lf 123709890863261) (lf 123709890863261)) (node (lf 3178765) (lf 127550328799244) (lf 3178765) (lf 3178765))) (node (node (lf 12013756563) (lf 1135020366734786638) (lf 12013756563) (lf 12013756563)) (node (lf 680003) (lf 981886981401952314) (lf 680003) (lf 680003)) (node (lf 134155989721284) (lf 118760812568650) (lf 134155989721284) (lf 134155989721284)) (node (lf 3162439) (lf 8117513229723985657876) (lf 3162439) (lf 3162439))) (node (node (lf 14832345237) (lf 1008918476381487120) (lf 14832345237) (lf 14832345237)) (node (lf 129206509478091) (lf 8265123242996786741326) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657395038999347280) (lf 909808497716707348) (lf 1657395038999347280) (lf 1657395038999347280)) (node (lf 3375481) (lf 1099005860212703268) (lf 3375481) (lf 3375481))) (node (node (lf 819750800901554310) (lf 981870488727535644) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1531287651155066948) (lf 127550328922124) (lf 1531287651155066948) (lf 1531287651155066948)) (node (lf 9298289549712696230074) (lf 1044946173352017994) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 927848736091652124) (lf 1098986073566904388) (lf 927848736091652124) (lf 927848736091652124)))) (node (node (node (lf 1138699) (lf 981886984287633466) (lf 990907372917112912) (lf 1138699)) (node (lf 12886417590) (lf 7896071253637961613364) (lf 12886417590) (lf 12886417590)) (node (lf 1843297) (lf 1044932977064927282) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 118757188206612) (lf 3490077) (lf 3490077))) (node (node (lf 98966516703378) (lf 1135030264486920288) (lf 98966516703378) (lf 98966516703378)) (node (lf 56630687948871) (lf 927847084408291392) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121032807) (lf 134148203872319) (lf 8121032807) (lf 8121032807)) (node (lf 3211601) (lf 1098969576328445988) (lf 3211601) (lf 3211601))) (node (node (lf 1826977) (lf 963856087935942684) (lf 1826977) (lf 1826977)) (node (lf 120960038027460) (lf 12818571306) (lf 120960038027460) (lf 120960038027460)) (node (lf 9224480056519836713138) (lf 9127690276) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3383707) (lf 990883183661285414) (lf 3383707) (lf 3383707))) (node (node (lf 11142328850567594852390) (lf 864791188308672552) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798001593970114710) (lf 122605479264276) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606975708) (lf 14496628844) (lf 1153060609606975708) (lf 1153060609606975708)) (node (lf 107215269134376) (lf 990907379091210322) (lf 107215269134376) (lf 107215269134376))))) (node (node (node (node (lf 1106053) (lf 927848737299611694) (lf 7748542345840383574084) (lf 1106053)) (node (lf 100617462112403) (lf 1135017065582231592) (lf 100617462112403) (lf 100617462112403)) (node (lf 138003542139035) (lf 108858027065380) (lf 138003542139035) (lf 138003542139035)) (node (lf 2023615) (lf 127550328438796) (lf 2023615) (lf 2023615))) (node (node (lf 9731956875) (lf 105561169879104) (lf 120960775454812) (lf 9731956875)) (node (lf 1581213) (lf 927840487338524724) (lf 1581213) (lf 1581213)) (node (lf 1925349) (lf 107758515519556) (lf 1925349) (lf 1925349)) (node (lf 3326251) (lf 882806691967041556) (lf 3326251) (lf 3326251))) (node (node (lf 18790662164) (lf 6641611572038928285712) (lf 18790662164) (lf 18790662164)) (node (lf 57729259987013) (lf 8265069196502723313736) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255266859) (lf 134155385634932) (lf 8255266859) (lf 8255266859)) (node (lf 3539291) (lf 127555697704996) (lf 3539291) (lf 3539291))) (node (node (lf 6510092321) (lf 7084387479601361141788) (lf 6510092321) (lf 6510092321)) (node (lf 53331750412305) (lf 111059801989194) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147447) (lf 118759202291762) (lf 8121147447) (lf 8121147447)) (node (lf 864780748316999696) (lf 115454224498730) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 2483134469) (lf 98964099989539) (lf 118760410021956) (lf 2483134469)) (node (lf 101716973740181) (lf 123153356161064) (lf 101716973740181) (lf 101716973740181)) (node (lf 8389402717) (lf 860285396503117862) (lf 8389402717) (lf 8389402717)) (node (lf 17249050817) (lf 118760409694220) (lf 17249050817) (lf 17249050817))) (node (node (lf 9731956873) (lf 123158993854560) (lf 9731956873) (lf 9731956873)) (node (lf 175926223028256) (lf 1008918478931623990) (lf 175926223028256) (lf 175926223028256)) (node (lf 7852597349) (lf 909835982755938374) (lf 7852597349) (lf 7852597349)) (node (lf 3375425) (lf 882786898073387028) (lf 3375425) (lf 3375425))) (node (node (lf 1286173) (lf 918839886764048400) (lf 1286173) (lf 1286173)) (node (lf 1044945627757707400) (lf 117661435363414) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911023) (lf 108860778528780) (lf 16040911023) (lf 16040911023)) (node (lf 3342691) (lf 127550328799268) (lf 3342691) (lf 3342691))) (node (node (lf 10773348927599102173218) (lf 981896879422521372) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1089990970752647314) (lf 134155384979572) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389615707) (lf 118760410251332) (lf 8389615707) (lf 8389615707)) (node (lf 783715955829489692) (lf 945853783786258482) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 13355835527) (lf 1008906383028650038) (lf 945866977925791818) (lf 13355835527)) (node (lf 135802102669479) (lf 9298167915131978907694) (lf 135802102669479) (lf 135802102669479)) (node (lf 1135030266232520860) (lf 107764957872170) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3457297) (lf 120960775323660) (lf 3457297) (lf 3457297))) (node (node (lf 1220629) (lf 1008923977362178134) (lf 1220629) (lf 1220629)) (node (lf 1728707) (lf 8265042170506912530496) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 111057922941002) (lf 6912794663) (lf 6912794663)) (node (lf 3162443) (lf 1044953870738718740) (lf 3162443) (lf 3162443))) (node (node (lf 778273) (lf 8265105194513416765456) (lf 778273) (lf 778273)) (node (lf 129207314800843) (lf 9298167932724164952142) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679219) (lf 990873291009523732) (lf 7852679219) (lf 7852679219)) (node (lf 3473785) (lf 801732000385220646) (lf 3473785) (lf 3473785))) (node (node (lf 8486322024707295297670) (lf 927837185984806952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12618104422856248672278) (lf 122605478903828) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852675792889672658419804) (lf 14496628816) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (node (lf 1008913529384468508) (lf 1098987173078532166) (lf 1008913529384468508) (lf 1008913529384468508)))) (node (node (node (lf 13624270987) (lf 1135014320964337722) (lf 127557845188688) (lf 13624270987)) (node (lf 11584834533905444192282) (lf 9298023803242437673012) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 106390194929471084095471648) (lf 107764958822468) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3440927) (lf 828753600833699860) (lf 3440927) (lf 3440927))) (node (node (lf 1237015) (lf 6641530507245635469328) (lf 1237015) (lf 1237015)) (node (lf 98531217821732469624815622) (lf 963875881427320896) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121032745) (lf 122610043732050) (lf 8121032745) (lf 8121032745)) (node (lf 3162451) (lf 14495858724) (lf 3162451) (lf 3162451))) (node (node (lf 1826971) (lf 6641611578635998052380) (lf 1826971) (lf 1826971)) (node (lf 61028331806795) (lf 115461539487826) (lf 61028331806795) (lf 61028331806795)) (node (lf 8389566579) (lf 91268592566310) (lf 8389566579) (lf 8389566579)) (node (lf 3539327) (lf 1098969576329019430) (lf 3539327) (lf 3539327))) (node (node (lf 16040452263) (lf 864793387331960872) (lf 16040452263) (lf 16040452263)) (node (lf 15034163414) (lf 118757188689940) (lf 15034163414) (lf 15034163414)) (node (lf 1056863) (lf 1098999264485212252) (lf 1056863) (lf 1056863)) (node (lf 13691805736) (lf 127557845844072) (lf 13691805736) (lf 13691805736))))) (node (node (node (node (lf 1597573) (lf 981891932828155950) (lf 9002920942854914785348) (lf 1597573)) (node (lf 6863008549520194945170) (lf 123158993305640) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9224371956933029675210) (lf 14965932068) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105473) (lf 1098969576328445964) (lf 2105473) (lf 2105473))) (node (node (lf 11745222795) (lf 112163609403464) (lf 134154915053676) (lf 11745222795)) (node (lf 16980025501) (lf 963869284357554228) (lf 16980025501) (lf 16980025501)) (node (lf 1925351) (lf 1004418178778546244) (lf 1925351) (lf 1925351)) (node (lf 3162419) (lf 118759605043220) (lf 3162419) (lf 3162419))) (node (node (lf 3959660571) (lf 7379508356586416799760) (lf 3959660571) (lf 3959660571)) (node (lf 119310502125765) (lf 8265123239698251857992) (lf 119310502125765) (lf 119310502125765)) (node (lf 137454927306954) (lf 1098999263142838335) (lf 137454927306954) (lf 137454927306954)) (node (lf 3318163) (lf 945863679390810148) (lf 3318163) (lf 3318163))) (node (node (lf 15100813457) (lf 7896071240443822080028) (lf 15100813457) (lf 15100813457)) (node (lf 6510223377) (lf 122609640472658) (lf 6510223377) (lf 6510223377)) (node (lf 16577781975) (lf 111063023550538) (lf 16577781975) (lf 16577781975)) (node (lf 112163273441296) (lf 120960775323690) (lf 112163273441296) (lf 112163273441296)))) (node (node (node (lf 4630814725) (lf 1135014320561684532) (lf 1044942872938086468) (lf 4630814725)) (node (lf 134702322573461) (lf 810743598491795502) (lf 134702322573461) (lf 134702322573461)) (node (lf 12839492374438441861148) (lf 105014501179430) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3187075) (lf 108857020432396) (lf 3187075) (lf 3187075))) (node (node (lf 3422724115) (lf 138552156643452) (lf 3422724115) (lf 3422724115)) (node (lf 1581241) (lf 918839889582620730) (lf 1581241) (lf 1581241)) (node (lf 7315693637) (lf 118760544133190) (lf 7315693637) (lf 7315693637)) (node (lf 3506497) (lf 7748542319452104507412) (lf 3506497) (lf 3506497))) (node (node (lf 10478164982626875818004) (lf 8265006115321614434320) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1663051) (lf 1135026966556016730) (lf 1663051) (lf 1663051)) (node (lf 7449976913) (lf 127552476479500) (lf 7449976913) (lf 7449976913)) (node (lf 3309933) (lf 1098993765584617508) (lf 3309933) (lf 3309933))) (node (node (lf 1368103) (lf 7896134290838605381660) (lf 1368103) (lf 1368103)) (node (lf 6241804309) (lf 107764957872140) (lf 6241804309) (lf 6241804309)) (node (lf 8255135803) (lf 1098986070345678916) (lf 8255135803) (lf 8255135803)) (node (lf 878301993364799516) (lf 1098976173398786098) (lf 878301993364799516) (lf 878301993364799516)))) (node (node (node (lf 110510650499207) (lf 1135014320695902262) (lf 972892981789605962) (lf 110510650499207)) (node (lf 9076653869361651925158) (lf 819754096281436212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 122610311200810) (lf 794719) (lf 794719)) (node (lf 3408153) (lf 127550597431308) (lf 3408153) (lf 3408153))) (node (node (lf 3557007381) (lf 1008926174237950042) (lf 3557007381) (lf 3557007381)) (node (lf 112713432342661) (lf 963882483328925760) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257831) (lf 122609640030288) (lf 15638257831) (lf 15638257831)) (node (lf 3293515) (lf 9003001981259928535060) (lf 3293515) (lf 3293515))) (node (node (lf 778267) (lf 9298167898639304491024) (lf 778267) (lf 778267)) (node (lf 8634004080183119200394) (lf 9298140915524447191126) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846332147) (lf 9127149604) (lf 16846332147) (lf 16846332147)) (node (lf 3219847) (lf 1044936279760633894) (lf 3219847) (lf 3219847))) (node (node (lf 162734700568612) (lf 864790088797028392) (lf 162734700568612) (lf 162734700568612)) (node (lf 119311441748119) (lf 122607895740436) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020088513050675347548) (lf 134149546344528) (lf 14020088513050675347548) (lf 14020088513050675347548)) (node (lf 95668450738216) (lf 111063023321162) (lf 95668450738216) (lf 95668450738216)))) (node (node (node (lf 15944059559941) (lf 112163072270400) (lf 120953527566416) (lf 15944059559941)) (node (lf 16845856947) (lf 8265042163909842763828) (lf 16845856947) (lf 16845856947)) (node (lf 141302345474209) (lf 12348809296) (lf 141302345474209) (lf 141302345474209)) (node (lf 3195173) (lf 747678909252026388) (lf 3195173) (lf 3195173))) (node (node (lf 712727) (lf 7895909104260166680592) (lf 712727) (lf 712727)) (node (lf 113812943986823) (lf 9298140903429819285568) (lf 113812943986823) (lf 113812943986823)) (node (lf 128108541542600) (lf 115455969452114) (lf 128108541542600) (lf 128108541542600)) (node (lf 3391829) (lf 101167015542820) (lf 3391829) (lf 3391829))) (node (node (lf 1564815) (lf 8264925057125391384604) (lf 1564815) (lf 1564815)) (node (lf 100949364644899552838074382) (lf 105013293678612) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121131061) (lf 12349145130) (lf 8121131061) (lf 8121131061)) (node (lf 119859854393379) (lf 107764488110122) (lf 119859854393379) (lf 119859854393379))) (node (node (lf 1581231) (lf 112163071459368) (lf 1581231) (lf 1581231)) (node (lf 1794139) (lf 1044916484390510612) (lf 1794139) (lf 1794139)) (node (lf 974959) (lf 81366276538380) (lf 974959) (lf 974959)) (node (lf 123156241842216) (lf 120958627971164) (lf 123156241842216) (lf 123156241842216))))) (node (node (node (node (lf 1597575) (lf 1135002774548742190) (lf 107759387934788) (lf 1597575)) (node (lf 1482805) (lf 981897974504865832) (lf 1482805) (lf 1482805)) (node (lf 9224371956382669815962) (lf 14496292900) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067521) (lf 1044932977064558604) (lf 8658067521) (lf 8658067521))) (node (node (lf 13892968591) (lf 1008916278633300040) (lf 13892968591) (lf 13892968591)) (node (lf 516155) (lf 9298140896832749518900) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 1004423676336767044) (lf 1990891) (lf 1990891)) (node (lf 3424565) (lf 1098979474081218580) (lf 3424565) (lf 3424565))) (node (node (lf 10537361547) (lf 8043591143241168617488) (lf 10537361547) (lf 10537361547)) (node (lf 119310502125705) (lf 9298167929425630068808) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 134148204101727) (lf 1957999) (lf 1957999)) (node (lf 3473761) (lf 1098986069003108388) (lf 3473761) (lf 3473761))) (node (node (lf 319523) (lf 918844285615931420) (lf 319523) (lf 319523)) (node (lf 7718264915) (lf 120955406639196) (lf 7718264915) (lf 7718264915)) (node (lf 13872528070710259515496) (lf 120958628200540) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 981891930814890000) (lf 882806693980307506) (lf 981891930814890000) (lf 981891930814890000)))) (node (node (node (lf 107762072748165) (lf 900827140072210486) (lf 9002920943954426413126) (lf 107762072748165)) (node (lf 16443154581) (lf 864786794020339758) (lf 16443154581) (lf 16443154581)) (node (lf 139103053766861) (lf 1044926379995160614) (lf 139103053766861) (lf 139103053766861)) (node (lf 3285391) (lf 1044946171204288524) (lf 3285391) (lf 3285391))) (node (node (lf 12013707411) (lf 981897981551394894) (lf 12013707411) (lf 12013707411)) (node (lf 1597507) (lf 8265042167208377647162) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 108858899685446) (lf 6778560549) (lf 6778560549)) (node (lf 3195205) (lf 1044916484390387732) (lf 3195205) (lf 3195205))) (node (node (lf 14832345243) (lf 900799098364952592) (lf 14832345243) (lf 14832345243)) (node (lf 12175328513094792527882) (lf 8043744299713359953998) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8657936465) (lf 801722106659618836) (lf 8657936465) (lf 8657936465)) (node (lf 3482023) (lf 134154915053604) (lf 3482023) (lf 3482023))) (node (node (lf 88859811120685952419553314) (lf 8043744272225569259548) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7852499013) (lf 122609640030220) (lf 7852499013) (lf 7852499013)) (node (lf 16980598971) (lf 108860778840134) (lf 16980598971) (lf 16980598971)) (node (lf 900827138327379996) (lf 118760410644548) (lf 900827138327379996) (lf 900827138327379996)))) (node (node (node (lf 900799099506311300) (lf 112163273785402) (lf 1044953874362597450) (lf 900799099506311300)) (node (lf 106115288719541) (lf 837768494790950964) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843423) (lf 1004410480989077554) (lf 1843423) (lf 1843423)) (node (lf 3522841) (lf 101165002162196) (lf 3522841) (lf 3522841))) (node (node (lf 3557007381) (lf 1135026965952036954) (lf 3557007381) (lf 3557007381)) (node (lf 8412634141899923931268) (lf 1135019269169315904) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 122610311200848) (lf 16577781927) (lf 16577781927)) (node (lf 3457359) (lf 101166210138148) (lf 3457359) (lf 3457359))) (node (node (lf 1319067) (lf 864776894657396764) (lf 1319067) (lf 1319067)) (node (lf 120960038027460) (lf 1008926171352268890) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577880243) (lf 108860778528804) (lf 16577880243) (lf 16577880243)) (node (lf 3441021) (lf 972885282792177702) (lf 3441021) (lf 3441021))) (node (node (lf 10994736881380117200906) (lf 963869282075574312) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 9076798002144061571270) (lf 891794096455729172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224719069) (lf 115457848606802) (lf 141304224719069) (lf 141304224719069)) (node (lf 102265520603176) (lf 127555697705040) (lf 102265520603176) (lf 102265520603176)))) (node (node (node (lf 1206980094170578948) (lf 927848738507571264) (lf 990910679370924114) (lf 1206980094170578948)) (node (lf 16980123835) (lf 963882482523619380) (lf 16980123835) (lf 16980123835)) (node (lf 9445746397716005191840) (lf 14497079480) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3162407) (lf 81369229508628) (lf 3162407) (lf 3162407))) (node (node (lf 14429642899) (lf 864770297587630096) (lf 14429642899) (lf 14429642899)) (node (lf 118211393151111) (lf 927853686846767176) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638249672) (lf 120960775348316) (lf 15638249672) (lf 15638249672)) (node (lf 3408215) (lf 97863783039012) (lf 3408215) (lf 3408215))) (node (node (lf 2214830097) (lf 918833290499489820) (lf 2214830097) (lf 2214830097)) (node (lf 131405532684431) (lf 9127583780) (lf 131405532684431) (lf 131405532684431)) (node (lf 138554908754100) (lf 9127460906) (lf 138554908754100) (lf 138554908754100)) (node (lf 89619861667856) (lf 14497021994) (lf 89619861667856) (lf 89619861667856))) (node (node (lf 12886327440) (lf 1008911876090232872) (lf 12886327440) (lf 12886327440)) (node (lf 104575551798932480008470554) (lf 105014500835364) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105591) (lf 81369229328396) (lf 2105591) (lf 2105591)) (node (lf 138546787147816) (lf 891820483728162884) (lf 138546787147816) (lf 138546787147816)))))) (node (node (node (node (node (lf 90119) (lf 864786796906020910) (lf 891820485607211076) (lf 90119)) (node (lf 92487031301390908245950482) (lf 981894675969933352) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733439131) (lf 107764957872164) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056431) (lf 107756703219724) (lf 2056431) (lf 2056431))) (node (node (lf 3154255887) (lf 1008913531800387648) (lf 1044950569519480914) (lf 3154255887)) (node (lf 16980074653) (lf 7896134304032744914996) (lf 16980074653) (lf 16980074653)) (node (lf 942183) (lf 14966784108) (lf 942183) (lf 942183)) (node (lf 3244331) (lf 801722102901522452) (lf 3244331) (lf 3244331))) (node (node (lf 153933775552532) (lf 1008885487810969616) (lf 153933775552532) (lf 153933775552532)) (node (lf 8486466157489704943750) (lf 1135019269706186824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 14496399455) (lf 7315742795) (lf 7315742795)) (node (lf 3391835) (lf 115461069619236) (lf 3391835) (lf 3391835))) (node (node (lf 794657) (lf 810733702887145500) (lf 794657) (lf 794657)) (node (lf 8781650092016033906830) (lf 122608700948548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147507) (lf 101167016247346) (lf 8121147507) (lf 8121147507)) (node (lf 878301992559493136) (lf 1044942872669356074) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 1597587) (lf 900827139937992756) (lf 9002956971651933814852) (lf 1597587)) (node (lf 1387137825643986964) (lf 1135024762163740712) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8389369947) (lf 14966161444) (lf 8389369947) (lf 8389369947)) (node (lf 1056833) (lf 134152767569932) (lf 1056833) (lf 1056833))) (node (node (lf 1225023080250851340) (lf 117661435977814) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1564855) (lf 918844287360761910) (lf 1564855) (lf 1564855)) (node (lf 8929278100447367282850) (lf 1098986069003108415) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506491) (lf 972885281584218132) (lf 3506491) (lf 3506491))) (node (node (lf 14698111115) (lf 7084387473004291375120) (lf 14698111115) (lf 14698111115)) (node (lf 128107668906121) (lf 1135020369486250062) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943823) (lf 97865662087180) (lf 16040943823) (lf 16040943823)) (node (lf 3228003) (lf 115454224498724) (lf 3228003) (lf 3228003))) (node (node (lf 29139809902597) (lf 9298059818845317169180) (lf 29139809902597) (lf 29139809902597)) (node (lf 1089990970954113218) (lf 14966390892) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1693423836756607080) (lf 909834885995774020) (lf 1693423836756607080) (lf 1693423836756607080)) (node (lf 89620666974236) (lf 1098979476094484530) (lf 89620666974236) (lf 89620666974236)))) (node (node (node (lf 11208302727) (lf 963870386754863158) (lf 1044953874094161990) (lf 11208302727)) (node (lf 11437512784544503480342) (lf 8265069182209072152622) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 139103322218653) (lf 1099000915765919782) (lf 139103322218653) (lf 139103322218653)) (node (lf 3244301) (lf 7248412684) (lf 3244301) (lf 3244301))) (node (node (lf 14161240211) (lf 1135020368882270286) (lf 14161240211) (lf 14161240211)) (node (lf 1614019) (lf 918844288031850560) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 122610043666506) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 8560235087493820203028) (lf 3211591) (lf 3211591))) (node (node (lf 990879889489084564) (lf 112159850692624) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 113813212455051) (lf 981897976518230094) (lf 113813212455051) (lf 113813212455051)) (node (lf 1657395038865129552) (lf 81372987916308) (lf 1657395038865129552) (lf 1657395038865129552)) (node (lf 3408249) (lf 134148204101668) (lf 3408249) (lf 3408249))) (node (node (lf 1035927981531652258) (lf 9298140883638609985564) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1531287651155066900) (lf 7248535564) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 2072701) (lf 111059802095690) (lf 2072701) (lf 2072701)) (node (lf 963877533110681628) (lf 108863999836230) (lf 963877533110681628) (lf 963877533110681628)))) (node (node (node (lf 2885787659) (lf 981891933633462330) (lf 1044950569250865232) (lf 2885787659)) (node (lf 12886417588) (lf 8043645206227906461748) (lf 12886417588) (lf 12886417588)) (node (lf 12987084341976450695248) (lf 97863783407666) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3522845) (lf 1044916484390027284) (lf 3522845) (lf 3522845))) (node (node (lf 98966046916740) (lf 138549404860536) (lf 98966046916740) (lf 98966046916740)) (node (lf 98531217821735768226848834) (lf 9298086860234290741312) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274537) (lf 134148203995216) (lf 7047274537) (lf 7047274537)) (node (lf 3244369) (lf 97859890659364) (lf 3244369) (lf 3244369))) (node (node (lf 1269911) (lf 1008892084880736284) (lf 1269911) (lf 1269911)) (node (lf 14765629636) (lf 105015306608690) (lf 14765629636) (lf 14765629636)) (node (lf 2007157) (lf 134149546344484) (lf 2007157) (lf 2007157)) (node (lf 3408255) (lf 9002956955159259398182) (lf 3408255) (lf 3408255))) (node (node (lf 11142328850567594852366) (lf 900819985864507432) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 123709622509769) (lf 945837291984273428) (lf 123709622509769) (lf 123709622509769)) (node (lf 1056891) (lf 134154915217524) (lf 1056891) (lf 1056891)) (node (lf 109962102112296) (lf 1044950574619754578) (lf 109962102112296) (lf 109962102112296))))) (node (node (node (node (lf 1138821) (lf 963865988708352046) (lf 972888583340376132) (lf 1138821)) (node (lf 133602945179827) (lf 113263388508200) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003407855819) (lf 122608834625572) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958111) (lf 801731996492808204) (lf 1958111) (lf 1958111))) (node (node (lf 9731956871) (lf 1135012670153392192) (lf 1098999269853921372) (lf 9731956871)) (node (lf 2072769) (lf 9298086853637220974644) (lf 2072769) (lf 2072769)) (node (lf 1990885) (lf 122608700489796) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 909828289731313684) (lf 3359023) (lf 3359023))) (node (node (lf 18790744086) (lf 6715425569931664982032) (lf 18790744086) (lf 18790744086)) (node (lf 57729796874311) (lf 927851482454802504) (lf 57729796874311) (lf 57729796874311)) (node (lf 7181262891) (lf 1044956066809110620) (lf 7181262891) (lf 7181262891)) (node (lf 3178845) (lf 12348915748) (lf 3178845) (lf 3178845))) (node (node (lf 10805813393) (lf 7379562406379015110684) (lf 10805813393) (lf 10805813393)) (node (lf 5436465169) (lf 9127583824) (lf 5436465169) (lf 5436465169)) (node (lf 7986667575) (lf 1098976174741028914) (lf 7986667575) (lf 7986667575)) (node (lf 878307490117713936) (lf 14496170026) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 4630618117) (lf 98966986227764) (lf 1098997069488488516) (lf 4630618117)) (node (lf 134702591025331) (lf 1135030259721961512) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510321693) (lf 105015709843494) (lf 6510321693) (lf 6510321693)) (node (lf 17248821441) (lf 1044942872669356044) (lf 17248821441) (lf 17248821441))) (node (node (lf 10805715081) (lf 123158994116704) (lf 10805715081) (lf 10805715081)) (node (lf 175930450911294) (lf 8265069186607118663734) (lf 175930450911294) (lf 175930450911294)) (node (lf 7047258181) (lf 108858027147334) (lf 7047258181) (lf 7047258181)) (node (lf 3408193) (lf 9002893894868871446548) (lf 3408193) (lf 3408193))) (node (node (lf 18143888187405) (lf 7600923328666862616592) (lf 18143888187405) (lf 18143888187405)) (node (lf 8560262138234951729288) (lf 1135024767532761174) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040714415) (lf 9127460876) (lf 16040714415) (lf 16040714415)) (node (lf 3211625) (lf 7248412708) (lf 3211625) (lf 3211625))) (node (node (lf 10773348921001831055364) (lf 1008918477186793500) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8929206034056095482002) (lf 6375637004) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615675) (lf 990899679288590404) (lf 8389615675) (lf 8389615675)) (node (lf 878297595318222876) (lf 1098976173398556722) (lf 878297595318222876) (lf 878297595318222876)))) (node (node (node (lf 11208417415) (lf 1008913531129298998) (lf 1044946171204337738) (lf 11208417415)) (node (lf 100617327796375) (lf 7600878312461798129716) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135028616763637916) (lf 107758515421226) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3490065) (lf 127557845188620) (lf 3490065) (lf 3490065))) (node (node (lf 1946329107) (lf 117658683899990) (lf 1946329107) (lf 1946329107)) (node (lf 1613893) (lf 900825486644019264) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 122609103372362) (lf 16040927463) (lf 16040927463)) (node (lf 3195211) (lf 118757188796436) (lf 3195211) (lf 3195211))) (node (node (lf 221207) (lf 9298122862643030704144) (lf 221207) (lf 221207)) (node (lf 120410416439435) (lf 1135020364117508174) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986896947) (lf 1044916486538067988) (lf 7986896947) (lf 7986896947)) (node (lf 3506553) (lf 882806693175001126) (lf 3506553) (lf 3506553))) (node (node (lf 57727112241189) (lf 963865983540641832) (lf 57727112241189) (lf 57727112241189)) (node (lf 12618104422856248573974) (lf 860278798225293332) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 14020102025499227619436) (lf 120955406614608) (lf 14020102025499227619436) (lf 14020102025499227619436)) (node (lf 89620667629596) (lf 111063023091786) (lf 89620667629596) (lf 89620667629596)))) (node (node (node (lf 13624369291) (lf 900825483422752832) (lf 14496399440) (lf 13624369291)) (node (lf 11585104751532957909018) (lf 918844287226544180) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12987084341976450596896) (lf 107764488331332) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3490079) (lf 7231871355800711905300) (lf 3490079) (lf 3490079))) (node (node (lf 188435) (lf 7084252365015470014480) (lf 188435) (lf 188435)) (node (lf 98531217821735768159698950) (lf 9298122889031309770816) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047028777) (lf 990907373118521426) (lf 7047028777) (lf 7047028777)) (node (lf 3227987) (lf 127550328487972) (lf 3227987) (lf 3227987))) (node (node (lf 1237135) (lf 918829991964557340) (lf 1237135) (lf 1237135)) (node (lf 61028197556295) (lf 14497079391) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389599349) (lf 118758396985382) (lf 8389599349) (lf 8389599349)) (node (lf 100066497421366) (lf 97861903990826) (lf 100066497421366) (lf 100066497421366))) (node (node (lf 16040452239) (lf 900822184887795752) (lf 16040452239) (lf 16040452239)) (node (lf 14564376776) (lf 122610043224084) (lf 14564376776) (lf 14564376776)) (node (lf 1007735) (lf 127552476512360) (lf 1007735) (lf 1007735)) (node (lf 113260637044776) (lf 14497022060) (lf 113260637044776) (lf 113260637044776))))) (node (node (node (node (lf 1138823) (lf 1008901984982138926) (lf 945863679390908484) (lf 1138823)) (node (lf 8929043885775664726162) (lf 13691191336) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8191345281055680184474) (lf 115455096930340) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067577) (lf 127550328487948) (lf 8658067577) (lf 8658067577))) (node (node (lf 13892706443) (lf 927851485340483656) (lf 1044956067077619804) (lf 13892706443)) (node (lf 2072733) (lf 9298122882434240004148) (lf 2072733) (lf 2072733)) (node (lf 1990887) (lf 118760409915460) (lf 1990887) (lf 1990887)) (node (lf 3277107) (lf 990893083024130068) (lf 3277107) (lf 3277107))) (node (node (lf 6107144219) (lf 918833289694183440) (lf 6107144219) (lf 6107144219)) (node (lf 128106595147973) (lf 981894677983346760) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389501035) (lf 1099000919389798492) (lf 8389501035) (lf 8389501035)) (node (lf 3375457) (lf 118760409694244) (lf 3375457) (lf 3375457))) (node (node (lf 15101075617) (lf 8265006121918684200988) (lf 15101075617) (lf 15101075617)) (node (lf 12396644407632502259728) (lf 14496628831) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577781943) (lf 12349145168) (lf 16577781943) (lf 16577781943)) (node (lf 927831143100301328) (lf 14496399402) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 10000343173) (lf 837769597188259894) (lf 9003056050843736145988) (lf 10000343173)) (node (lf 12416622741) (lf 7379562416274619760686) (lf 12416622741) (lf 12416622741)) (node (lf 123709890977997) (lf 118760074952742) (lf 123709890977997) (lf 123709890977997)) (node (lf 3219847) (lf 1044943972181000204) (lf 3219847) (lf 3219847))) (node (node (lf 5570453523) (lf 138552156905596) (lf 5570453523) (lf 5570453523)) (node (lf 17248559289) (lf 8265006138411358617658) (lf 17248559289) (lf 17248559289)) (node (lf 7315693605) (lf 122610043633734) (lf 7315693605) (lf 7315693605)) (node (lf 3522881) (lf 9002920916466635718676) (lf 3522881) (lf 3522881))) (node (node (lf 10478164982626875817996) (lf 864770301345923088) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 58829979639883) (lf 123158993502304) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449944145) (lf 9127690252) (lf 7449944145) (lf 7449944145)) (node (lf 3342701) (lf 120960775323684) (lf 3342701) (lf 3342701))) (node (node (lf 30239724216359) (lf 8043708243428550230044) (lf 30239724216359) (lf 30239724216359)) (node (lf 7852417093) (lf 107758515421196) (lf 7852417093) (lf 7852417093)) (node (lf 16980599027) (lf 108860778610758) (lf 16980599027) (lf 16980599027)) (node (lf 837759151358033948) (lf 891820490707484740) (lf 837759151358033948) (lf 837759151358033948)))) (node (node (node (lf 110510650499205) (lf 864793393975787578) (lf 8117513259410799607882) (lf 110510650499205)) (node (lf 9076653869361651925142) (lf 7084387492795500675124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 127550328922154) (lf 778331) (lf 778331)) (node (lf 3424537) (lf 1099005860212703244) (lf 3424537) (lf 3424537))) (node (node (lf 237589) (lf 1008926176385433690) (lf 237589) (lf 237589)) (node (lf 125907840311429) (lf 981896881838440512) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911047) (lf 14496292944) (lf 16040911047) (lf 16040911047)) (node (lf 3342667) (lf 1044916484659019796) (lf 3342667) (lf 3342667))) (node (node (lf 188431) (lf 1134986279257047056) (lf 188431) (lf 188431)) (node (lf 8634058123378647646346) (lf 1008923972329013334) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16443662547) (lf 97865662087204) (lf 16443662547) (lf 16443662547)) (node (lf 3375485) (lf 101166210711590) (lf 3375485) (lf 3375485))) (node (node (lf 32438747488267) (lf 900818886352863272) (lf 32438747488267) (lf 32438747488267)) (node (lf 135804250415303) (lf 882810540257738772) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020102025498824900700) (lf 118761349775442) (lf 14020102025498824900700) (lf 14020102025498824900700)) (node (lf 98966985670696) (lf 115461069619280) (lf 98966985670696) (lf 98966985670696)))) (node (node (node (lf 9887580933094851559428) (lf 112163071483968) (lf 1098999263142838352) (lf 9887580933094851559428)) (node (lf 1126004372998078618) (lf 900818889574252596) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345441441) (lf 14966784080) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227941) (lf 9002758786880050085908) (lf 3227941) (lf 3227941))) (node (node (lf 5838659603) (lf 8264843985735028801552) (lf 5838659603) (lf 5838659603)) (node (lf 127008023060679) (lf 1008911877701107776) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638249700) (lf 122609640243282) (lf 15638249700) (lf 15638249700)) (node (lf 3424597) (lf 882803388063301668) (lf 3424597) (lf 3424597))) (node (node (lf 1826959) (lf 783712105122873372) (lf 1826959) (lf 1826959)) (node (lf 131405532717255) (lf 81372988039188) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389566517) (lf 107761266884650) (lf 8389566517) (lf 8389566517)) (node (lf 138551552344099) (lf 111063023042602) (lf 138551552344099) (lf 138551552344099))) (node (node (lf 1433745) (lf 927847081589604392) (lf 1433745) (lf 1433745)) (node (lf 51133398278219) (lf 81371108990996) (lf 51133398278219) (lf 51133398278219)) (node (lf 974943) (lf 747678904554258444) (lf 974943) (lf 974943)) (node (lf 123158389325864) (lf 1098999267706437724) (lf 123158389325864) (lf 123158389325864))))) (node (node (node (node (lf 1204363) (lf 1135014320159031342) (lf 1098986069003206724) (lf 1204363)) (node (lf 29140480991253) (lf 1008919572671741992) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810525) (lf 14967046180) (lf 1810525) (lf 1810525)) (node (lf 1056889) (lf 12348686348) (lf 1056889) (lf 1056889))) (node (node (lf 1187857) (lf 109964249989192) (lf 1187857) (lf 1187857)) (node (lf 516151) (lf 1008905280631341108) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 1044942872669577284) (lf 1925283) (lf 1925283)) (node (lf 3359031) (lf 7305793440084505690132) (lf 3359031) (lf 3359031))) (node (node (lf 14698127515) (lf 8264952072126085890064) (lf 14698127515) (lf 14698127515)) (node (lf 128106595147913) (lf 1135017065582624840) (lf 128106595147913) (lf 128106595147913)) (node (lf 909391) (lf 134155384815724) (lf 909391) (lf 909391)) (node (lf 3490145) (lf 118760543928356) (lf 3490145) (lf 3490145))) (node (node (lf 352291) (lf 7600959364060951412764) (lf 352291) (lf 352291)) (node (lf 102158438020456222074355730) (lf 122610311561308) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710259515496) (lf 127555697967208) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 1008895936393117712) (lf 101167015788594) (lf 1008895936393117712) (lf 1008895936393117712)))) (node (node (node (lf 1105927) (lf 112162401181750) (lf 945864778902536262) (lf 1105927)) (node (lf 1098979476296319124) (lf 9298023799943902789678) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510733389981) (lf 105014501408806) (lf 121510733389981) (lf 121510733389981)) (node (lf 3293443) (lf 115454224498700) (lf 3293443) (lf 3293443))) (node (node (lf 14161191059) (lf 1008919577168183374) (lf 14161191059) (lf 14161191059)) (node (lf 565315) (lf 9298059835337991585850) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 122608834936902) (lf 16443580645) (lf 16443580645)) (node (lf 3227973) (lf 81371108868116) (lf 3227973) (lf 3227973))) (node (node (lf 10805813397) (lf 927853683088670736) (lf 10805813397) (lf 10805813397)) (node (lf 12175328519691862294538) (lf 8265105228598277226574) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1657395038999380072) (lf 101165002981396) (lf 1657395038999380072) (lf 1657395038999380072)) (node (lf 3506545) (lf 1044956066809085988) (lf 3506545) (lf 3506545))) (node (node (lf 88859811084653856798556166) (lf 8265105201110486532124) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241689621) (lf 14497079308) (lf 6241689621) (lf 6241689621)) (node (lf 16846315739) (lf 1098987169857306694) (lf 16846315739) (lf 16846315739)) (node (lf 112161126055964) (lf 990899682509815876) (lf 112161126055964) (lf 112161126055964)))) (node (node (node (lf 109960357789828) (lf 927848738104918074) (lf 118760812675146) (lf 109960357789828)) (node (lf 105565532897460) (lf 7379562419573154644020) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827035) (lf 97862910869554) (lf 1827035) (lf 1827035)) (node (lf 3375389) (lf 882786895388770324) (lf 3375389) (lf 3375389))) (node (node (lf 99516339626117) (lf 123156242038880) (lf 99516339626117) (lf 99516339626117)) (node (lf 1026930679425286276) (lf 7896134310629814681664) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 127550328922192) (lf 15503777959) (lf 15503777959)) (node (lf 3490127) (lf 91264834125860) (lf 3490127) (lf 3490127))) (node (node (lf 1319063) (lf 900805692213231644) (lf 1319063) (lf 1319063)) (node (lf 120960038027460) (lf 9298167939321234718810) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846315731) (lf 9127460900) (lf 16846315731) (lf 16846315731)) (node (lf 3506557) (lf 9002893904764476096550) (lf 3506557) (lf 3506557))) (node (node (lf 1433647) (lf 1008905279020367912) (lf 1433647) (lf 1433647)) (node (lf 8191327264458147414166) (lf 1004411578487455764) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249050869) (lf 1098993766927073362) (lf 17249050869) (lf 17249050869)) (node (lf 105557411561507) (lf 12348915792) (lf 105557411561507) (lf 105557411561507)))) (node (node (node (lf 1206980094371930116) (lf 963875879145439267) (lf 1044953874899468370) (lf 1206980094371930116)) (node (lf 1532085) (lf 981896881033134132) (lf 1532085) (lf 1532085)) (node (lf 1153045214564941984) (lf 14967046328) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424553) (lf 1044916484390076436) (lf 3424553) (lf 3424553))) (node (node (lf 12282159239) (lf 900799095143464976) (lf 12282159239) (lf 12282159239)) (node (lf 8486466157489772093634) (lf 963882483865796680) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638233288) (lf 122610312216668) (lf 15638233288) (lf 15638233288)) (node (lf 3424599) (lf 107764488110116) (lf 3424599) (lf 3424599))) (node (node (lf 4362346525) (lf 7600869292068403839004) (lf 4362346525) (lf 4362346525)) (node (lf 1071978770998051014) (lf 14966390820) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 134706416615604) (lf 14496628778) (lf 134706416615604) (lf 134706416615604)) (node (lf 783715955024183312) (lf 127555697705002) (lf 783715955024183312) (lf 783715955024183312))) (node (node (lf 1466419) (lf 105561169854504) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 14965620772) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105583) (lf 1044916484389896204) (lf 2105583) (lf 2105583)) (node (lf 810743601377476654) (lf 7748524331441874059332) (lf 810743601377476654) (lf 810743601377476654)))))))
set_option maxRecDepth 524288 in
private def p28826 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa9413b41cb8346072a0e3c1a3038d07360d181cc842b069410a4217834a085a1d7c2cd075d0ea616683a8838b068c0e2430585920c121f2c46107c90f8e23083e287c311841f04253854e094a12bc2a704ad086e0d2821a8433069410c430785920c1a181c2c906050bfe16482fe86030b24180435585960d521abc2cb06ad0eb616683ac87bb11841ee43df88c20f7a23ec45d08f9107622f841c8833117c20c441788be105a20dc45f083542a616590a888f7117423d447988ba11e223fc45d08fd459e164919aa2af0b348ab44a5894a459a878c46121e144260d29108a2030a9c88050df8346437a8d7c03b217546b64c38aa30afa018c06b856d1cd546ae01b915d01c146a60a28062a34f042c8d2c71b0caf1d2c32b51a39dfe0f0c78851a18a763c120e4c4df039119ae335815aa33f10b48b5519d897e13dc7afc4970af519fe3a5867e8e031c8438046a18e961a82738ce711ebd07c630981f102f1466e02984df060d025604c80950051466624c801d2231465e22a862908d54656314842f01ae45f488f91909eb73d6c1dd83b71d4d3d6e76183c320410eae16683aa9ce73d741e18e729ce3465473883c31eb546561dd83b71cdd464e217916aa32305fc8c7c115026946361dd9022a04b0f0c1dd9024a313188422c918107361c1438387650eb61c5c37e918908d5462e08a845923020e6c38287070eca1d6c32f86fd026a46260a483cca30f1884217917d230b06043919183826a199e35c8666a2d706348b55181823216d41cd83fe88df115423742df80720b7a8bfc71b0e931d2c3a4517d88aa0604217846aa2f71f948b587f6a2f3135427b5177808e45d601b8058a2e71a5435d51719daa40cc1dc9084a2df17f430285e48757158c1d54f6788c2165417b83e29ebf39dc7b383b91ebd45b65fd8cfb077232aa1d5c0c9075545ae22a862908d6443c1595169822e0e6c1fe5167893200740e5468d8d561a32170c35b05c1459605f83aca2c7005400e8058a2c345548ac515f806e038c8aec01900b1456e230845d07d9456602381caa2af117c23083a6a2ab137426c8612840f06841035153859a02fc1d55151859a0eaa8a7c03700bd4026804901506d6407a8a6c1a309aa071a8a5c08703d145168a29146a29314b429484a6a28f067c03381dca28b432c32251438c321742360c7150d8145062f1857ca27f44fc1e083b51bbd44fe6ec83bb1bd9171624a84970b89160e26f8582a27b037409a438388ba024c1c1513b8c5e11fa89cc5210542021c0f342b18c3a0ac289bc4550c4a0e542365135857e12d41685133896e14240cf80670366076c898d0cb0ce512063178480a25f01ac0ed46958ea61a52240c45d032e1202896c093016144ae89584bb096e40e2895cf1b09663c72894d129203a12e483d5129896612d480f512781920eba122c29f0489427614d909ca24b0b24026809d060d07260d1805303da0722891c395071624fa347c7650d1d44860b181750161447e38c911d8eb6198288dc58d22191ce62a285b98e721b622dbc5b90b6e129a88cc1a30391160e0d18582a22f12fc27b5115822e1002889c5210a89444629081b703d1431e231809d218d443e35a871f8e421c7a886c29f036e14840f48157048d442e2da811904dd44262b180c9042d441e2a9857e9d2b122474a851aa20b12c40d85103899a010417646358d9a3fb42608fbd097e3fbc31a8e20a1f31ccc33b50f58b7617927f5c5cb0a353f8e36286ba9d2b1cc43a98724835b066c0d641b3833600b40d947338e861cca366d0f51fdd1a1687c86848c6b3c240168ff1033612a4249848f059e1314366910321e606cc7d08e95043a02f410c82691efa019c28481dd0d0a18d439885770a351b3615f8491091e19cc31a86cd07860ef41db8e951fd63f8c05f83ad07ea100c7e880690a0e0cfa881c1a1095212fc7848ff1044206ca880c5990206095a87fc3111fd943f60cd81b2a1f71b3487cc7530d7543de7f690f58a763f62879c4bb044a06ca878c59902060f82877c6cd0ea61912876c13100fd43ae07a858b21d3043c873c5a521cb196c390874ea1c70c9c03040eb853e03cc2c682470b4a1a7c3b2874481cb16ec20c406381d60044072406180c6003403050e188ba120286fc4d50496013c0e550dda1ae038286dc5070a354366163832105bd435e05d80b902f1431e297838285b70b1c16d4005800a000c86350d588c60e0a364c7150d91434e2fc85450ec61ce63b28738a1a31d4c36650cf858e0b82362c6350d89433605e80e6a1770b1c85d50cb8ea61a12367c23721851b1e36386cea1870ad413346f18a12430a31ec63d0de1432600280010e5f132417546378c6e1cba34bc63d0d2d1b1e31b86c6a18f141c19e50c5858e0b7a861c7310a354306320868aa17f146c36687530e6142f630c8544a177130c17046d5817a03a2320c6410da942e630f85a08cfb1d4c33e46878e861a1a85bc0bf01d142d638e864d8e7a1932859c18f028d42c607e8101005142be07f80fb005142b62dd811f083142ae04380a88b07014c0e542b385360aca2bec583091e15f2854c11d023e0d5a853c3bd07623fa2131c24904c506be0cd81aea14b22ac851c39b114d428658183951275427e1c883891645348684f8d3b005a348284fc02b0062348a84ec18d0561) (q (ReplayFast.packedGroup 6 0x441454f913b14d6063452a842d23b929565358aa30c32063415986ad0d1e1ac432b86b705362784133839114ee0e54490838b151a063c89680570126115430c828303ee297451a85af0a4217e42c28a5503d2055c0874a55906620bc0da81b714aa09640b390af068e01c289dc28d0bd544160c8844508fd17ae4f081d5154618644c385eb220a2a7c2188181067a477438b871d14d61a3c39d81fb03ea248451a85212226073c39e51058bd6261c4f08a83154618648828a6b23c61ac435a86b30cae193c35586650e7644ec53b84ef2226151451a85f10a3e2a34863833506862a6c08b842b080144ee535817f23ca099c49091eb015602a40988157020d441655189e103f624840be913b220a29da2f5c987150617ac53b839107262a7c490819508fe107c0fd8a6b02fe478c35a866523d146061788380a2772a8c0cb848108fe44ec1f3817b086e47a454a8a9b0cbe1c148e345eb930e2a0c55185eb14d605fc8f186b50cca46044908395153e099c21991eba3d211e46ce832306cd47a621b8a9b022e479e06b8134a303478c35a86ab0e3e2a8c8f29181153d4796551819521c211fc89d83e7086e2a548e38a9a8bd709ec52e81fb124205f41ca8a9f032e120423f913b07ce10dc54a8a9b01ae03d43a585478212197438645418a8e17ac2a051e382fe0ab28f0c43b08fd3c2e32786b483ab075414b8f0aa397111c8e551df8d5e0aca8eec6290566443c19e51db81120dc28ecc64d0151475e25f84faa39f1cec2a24f0ba39e2a7c4c3842f23ae075414782671e15475e4c391cf153e0754541841f030210f454d811701ae04d488e87190c4a46c28eac6b70e81473e4c391cf083e4754416806108fe065c1338d58905b107c0bd913b032e29ac15686b10cae11e41f3882ca3ab107c8e9c19508fd474688e8654a39f07548e8819704ce473c78551d188fe473e2218a82a39b470c23751cb832211fa8e4c65b0d69471e08b85ad238b0e6c1ff51c38e3e1cfa882c1f5146a021c30c84ef0726444c88280a8a38307ec03051bf8a4a07a28dec0a9220a1512879c5ad07fd20b608780f5152907568798a6b105a07528ddc5d323731d0c38c51b7a26e46b685a80a883ab46b40ea90f314d620b64168a9f233e2a8a416c191105a11fa418c19121c120b62228a8283ab2a8c8798a6b0c3a430c4c3829904d205fc4f082b30d6219fc0e881d5099620c44168f0f1dd238142558509228e462e3468670a31318740bf82b30d6a1c7c8c0c431232d45a63948716a2c3190c38b50f3851a43ca8a5c043008a05e289dc41f08fd44be31f866ea22b056c39651058ca21d02879d0c3130e018c06b8e5ca1db0bc41f14feb811202a2354c6a90e451db6351826e8ed703242b182188ed3003400c80e883e30aa40f847678852462a3b2c58b23111d6e0d191608eb3115c8b4446b8c4211aa3aac02b21d91d4e2598fea8e97115c8c042e185960b8239ec2a122951cbe22e913a85630a6c15847218a1e44ba38ac45722291c2e160872e8d7300c4879446d833644120d5c19b0355079e15081e683bb067c0ee41db833e076a1a0c2c306810cf622a846c85cf0b0417342ed85820bb2123c29f048d06f60ce81bc837f06740df41c1833a07020f4c2a103d10b46161833c83cb0a840f241b1833606c2104c1a104110abe14d82ae855b0a6c15642bf857e0b42174c2c105d10bae16082ea85df0b04177439f858a0e7a1fec45707f9100622b840086e3116c1b843fb88ae0fea336c6b90cd91ade35c86b68d531ae435446938d721a4a341c6b90d05197635c865c8ca31ae4328415b8e42056a37cc7210df1199639086648dbf1c8436f46ab8e421c2a327c7210c9d196e390865a80171aac005467b8d5619ea325c6ab0c951a6e355869a8c7f1c5431f47118e2a1c42374c7150dd1192638a86488e771cf439d46dd8e7a1b72340c73d0d011bde3a586f68d3b1d2c34e46ff8e961bfa365c74b0d951d0e3ad87588e0f1d6c38346f58eb61bd2352c75b0d491ca63b287288c871d9432147058eca1c1237dc7650df51b663b286d88d471d94351469f8eca1a7a373c7430dcd1b463a186d08c8f1d0c32346e58eaa1b92392c7530e4918ce3a986328ddb1d4c37645f98eda17e23b1c7670bf11cb63b585f88e571da42fc47298ec617e2244c72909111c9e39384888e4b1c9424446718e5a1222337c72b0911056e337815a8cdb19c40ad46698cda056a321c66902b5002e321800a8c7f18fc005463b8c76002a31cc639001518ce319800a8cc3060422a846d0e321d6c3308115026a1d642d785d10e2e1d94351822304dd46d61b38356a36700ec867426d853a09b2137c29d04dd09c614e827087ff115c1ff43cb88b20f2a1e6c45907990f3e22c83ce86eb116c1ba437388b60dca19dc2c306750cfe161833e86730b0c19c51b188aa11aa233c45508cd11a622a8468a32f06348cb42df858e0b7a072c45f01c945660d19158a2cb0b348b25137831644da84ec6292139449e2b19126a33712dc0d9510b853a442a881c2c12205436626090d8a15b110485641f3855207ca1c3c463070d0b7616382dc882b117c20a42d9858e0b621acc2cb06b10d4e165835286a30b2c1a8438188c60e021bfc46306fd0e16231838484ab0a9c12a4259854e096212dc2a704b50e9e16683a684ef) (ReplayFast.packedGroup 6 0xa8c89081fca597155c8a852c98b96436a364c067189919be364866ea58f1a1415f52c5a1ca042a961c403074d4af601a92bca583003495fc01901cd4af60d892bb8cf24ae636082bea56f03a414b8580a56b019c03c5283a5060afa279c5090e4911b625884f308d94ace22d808b02b51c2e33986c50e15453615382a922994ac618c82dea51f19cc33c90d10c920b441c78078a517484409a51e5898246ca622c6790c9201f261fc4c905cd30ee1e88c3780920c1261ac06b0a1e0cfa618c06900f930be19084fc84d730fc1358c35187530b615382a304c930ae19082d89703155c2bc426b84d631149458239185d09ae13583c3186230dc190928f17012ff619084c105b12f3e15282a7176303242b1821a8e7b0c9401c82dc84d72ec45e7928b187e4ac45fe823d188a12ec1188c2d043a47942e58c2b233619e43248673219600b4899914700ce4a9c135852100f205f439e81350cca1a4286cc03b21b147969588bfd251608748f252b18a1230aa957c1ab255b19e43248078a557100c22752a98d2617e2953c06700f94a962849146a547191c33b4c358a7630d2950c4c305bd4a7e1e89152a53b0f4418d84d306094a6e01b9299817e039a94bc4c3252b0c8c16f5293864a4a3a948c09f03f94a3e26082dea51b0a9c151825ea5170a9c151825f185d4a2615382a9250f011c0e25285853a16bc3945283a16a06ba2b0c3a507c915762b0855ca50316bc2e9527f9d223f841128f04a4fb059c20e4637811618da929c18b0112494c237527b89c60cb293cc1290b86106293bc08d011e00a290bc62b242d3c2e78582b2a4eb04542d7826e8e5f065c39752738b2e096a938c19108f949be0ca90e0a4db03d42c583cca4d719ec3385269a15e00a41068256a4cf0e441c58b0e848f03cc2c68246a4cb040c1f25263830e043a930c58b0b41030e06380c302f1497e86b803701c54746310818723a1450e2d684272285252e0c282b0927b24f41c9838f161d24f64a5838912794976297809d0709496e09f90d68d4b00ec073427184e21a9435751ef887a47ba92cc947072a2cda27fc117085244f227ec4fd091613fa8ecc08723b2198a551c18b154602a28b0c45501ea458423752578aee08a292ac0d502f604d2353c6a7026946e621691b8a4a70dc436ec6dd0e39493e2168187249d494608183e2a373450c8dc9136a49f46c48dc85d0930f186c4c3524d859a0b2c20b524b8686490a924c57701ba3b52923c66d0dc149160918178a48717ec2ff9241883648fe0b490d48d4f199435346698cae19a291ec6670ba119862188660a477045c1ff523982d2106a320c37306e21324320833ea46f06d40e95235805e0afc03c92338c961b0a918c63f0d1548be2a48724a45b00dc073522b806e452c0145229a2960162913c03905b5489632b86b10565140e2dd8502a4470bd41c051a58302035c8d2917ca44300dc90fd0d701cd4876246849d0afd486e6e88d5f039e35b290cc4bf0afd485e221847ea42b1c1c38c5213830602a2908c6650d69472e31591ca823b0eec08540ef81e203bc10386970c75046e08d811d0051483e079810ea41b1c1c36d520b89de46f28d2d1a502214826261857ea40f146c902c64b0e6d19d62c886128c6f14941b8455d8aba184a0f3c52503cd13ce27986370ce9480e2a68724a4031ad438f846e8c83190433751ff8092016a09bc115026d47f630581f2a3f710c430d833ca1571c7432690aaa3f304542d78270a3ef130c86251f58566174c8f9c7430d5d47c63258670a3df16ec8eec11f0a05476e0c691dca39b47342a151d188de469408751bb866a0dc2535c62714d544ee315844323a542d633d86c2954742d42374a9fa3d60aca54ac5c308392a3606b810a81f3163c07c83ce95070e548ee4a778a3e476a535d1e323aa150a333c6670ec1297608c840094ab135451ac047223127861a18416930f46ec19e454189aa4462189c0f5021d0ae68e8810883ab0ae418981d50a820a5c3184921823e106a2a0c313153e2a0c0ea85ff0572261c53581810a8244ea417c51f06e115064c38395071624845468541012643541a18a5485730ae40ea46cb8776405a189ca8303aa18544f0862b0c5e2a8c5358a5d088a20bc54a8a7709de28d4490818905661ac4365831323db0b3c1b34a35952a29dc277882d146920ce26f8304905f2a0c52e8445032207543178a6b0c562a8c2ff8833105e2a5453b838907262a34490838301260e1489683470092453c0a3811b005200e41b34a95888a064423d83e7152a061407a82b123d71ac432b810e953705a40584a5d83aa18bc3158aa314ba2a0a51ad11303ee28d252ec98714d605fc8f186b50d561994357874314ba2a6a8f4c117085616b42004a9b930e099c03180d708663a5a52ec41f086e2a6c08b85ad07fe04d41dd9142905b1d0435b85eb830a0ab20eac5eb052e29740ea882d153d44ee21791dc905b261c2178541a2d629aa281c343083507564f085eb130e297453591e30d661cec35a864f0d62195c313817f0b8e2a0c0ea84432276474c490882d14ee13bc2a285410156140c25b91e5a33643e687c851a905b2a0c52e8a6b130e05fc8f186b50cca099c41691eaa27711fc23c819512420e4c0878a7701ea0f9c54a4a5d851e17aa52ac425153517ae5418aa30bd6))) (q (q (ReplayFast.packedGroup 6 0x2f7c1dd8ba697232e4494a8be599b214ec6844bdf99aa14ec67b4ba799d2347a5c8cb91174d2f461da8cec9717007c1ac46c18d822e2c6588b8b0a7632fa5c5d31f18712e0e184805e96ff1324265915b18711b0623084631716459c5c144f3839e06ba273c19f095613ca002c0050d822f32002cbd10d82001460f8d0309ce30845ef8b7f18152f7e98a83b11831139e5ff9327181600bc2558bdf0a12019c01784e697a3309c360c0051a062f445f28bf9181e1b0498a8cf6981f118423184cb0992330a360cba708be118c0cd84b118f6312c2808359003e003c3628c11005a117460781af0cf2192436092b5057e32949968ce3197e0e3c1ca82e707362d12607c02d039e310c8bb809f181e4ad263dc02d0962191433981af039e2e9c621917718d3027c95a4c4b858a432c39291470aa2152c1348c692676347a608c309264632fc1878ce297cb3044681853b17c930465e880051822312a63bc6c318e3192c95a4c4b88be118c1a8848d1a0600b42588c4b18e22f7a625c53b2366323a608cbd1005a340c608812d254e192433c853b233608748618c7698232f44284802d1a0612c460892a70c8a192c32490cb0e6e19e4952853b0a36466c13485c7043a31dc15a8298982300145e88d031822340c29d850900ce00b42588cdd18f61cc439a90cb0c92076c62592b498f71424219851a98e31424033802d0d761b0c865864b03b64ad429d8c4b83be027c63b8c15856a07f2608c50900ce00b4258841f06b630445ef86bb0d86432c32592a503b64ad429d811502fa476409a4c118a76323a5e8cbd10d9e312a607c6490cf24cfc10e80e696ff4cc45bf468d86d64cca273c45d08be333a002cc0f0d1a2de46438c710a0e01a416180051a0612ac98a8c11182a06bc2738ce9261e4afc63d4ce98a7633a2987c19b0a9612ac22e845f261e3a5260acb79190e340c29d8c14981f1a346078b789823117422f86790cee19246084c7198e24afe0a29247846e018a667c6c30d7e192c608c73300fa146c0969328972314ec5c84005805a3044016802f190e340c605800516fd321e643802d184d321e5d38c87199d33ee25881ae990f00dc64392bf1a0600dc034805900be027c03c864b0d8633ec65284af17bd33ee1918d08990f01a4161931519ee340c10e8c87045a309c634819b005a4cfc05b86730cf218cc324803f174e00dc02c809f00f1330e65f91671885303e0a2845d08be4caa5f0c58d0e5100169968c0f182a0c3c0024bdf857e0c341888cb117224c7c66c4bada4660afa5bccd0317ca14ec5fc468d8d1a2eb45f98be117f62de41de8bda96f3340c5f78cc317d20fdc5f28cfb248e2f7c9968b78a48f117c231830f06d62c2a67dc32316f1330e8ab848f252a2de25d6c68d198633ec98a9247267a0c8c5ca868d198633ec923933d07662eb299ec45d08c20faa5d6c3231759491e98a8d0d076633b267dccc30d1a4cf41d89315077a33ea1b8d24706e14c7e2308463263d4cf698a8cab0766325286dc507194930e623084631872459c65b4d57806e3326023805e935b02f410c468d9a061a346ab89ad1987340c689853b19b926b6661806926260d7c4d684af005e0ec466a8311057e1b0c325807d08ba117c214842f166126b6989845d08be32541fb8b31085a10bc59a82971359330e9898cc319920ec46454d5786c646ba346d31302ca05b45f98be1028e2fa45fc84ab0a0e355c36b90d10d1a19ec39890db0b8e2f445e692a5233609a410e933d05314cfe25881b2a67b0ad45ea533b8ab202f411a8218a673167499bc7490e554cd61c58b129a07117423083ed1a054aee95d90fca667010426682eaa6631174230832307d518ee31e863a8c7318e43688d84a65f061c31091b122fe1692996c46108c6012418c8300a64f0d6c993532b8bc61132994c5c708994c3e2e3930ea64f117c231835306a2003c24690cea64b47cc2e7532388c2117c23182ff0602125400b8358a64305940b6814683cf022c0f3531f863a4c2a98ed1cf05654c6e3128395226e470e8e185448c8f191c31c51cfa39e1aca98cc2b1262f47cc2e8531588c2117c98853138aae455a988c0bf07514c3e0a2844ca61b08940d8530b80920c02984c62b088e49c28fac61d0b5a47d2419c05310654c1e22a842d0ade11ac8bf85a0a60b0e441c5899ea607030c8a84a9b82ba2a6a864c041037d355e03490c89a7b34f411082231a7534f669e82251aad4a3e0348507251d4c062698302a5ff16ec20a52fd83361ae297cc0390076130c26092f9077637c46f9853b1ba94bee0348078a5f3353c6a8853b1a8d4bde08f841c9d0f08847434d8580d2141c1684d73843a087c6c792f9043235cc13481cf25ee361297cc21d042e09246d152f78a1206bc8989146a4cb166493252f585fe0c1c0248332a17f01a428390bf05a14bce0168d2aa5e3100c8b252ef897a00d487e52ed897615340d892eb840e4ba634a8672a5cf08e42be52e58562190c356514184724502971d2b30e591a6e284851a8ce31adc3a8420984121a6c33852e18c464b7e2d092dd8ea24b6e35b82b2a5b3188c15952d7891a12742bc52d58cfa06fa969c497091e13ea968c2a9054607f23a9c5090ea543261fb833e8d8f19b4381926c800b0dac00286c721914b3e36382d084d709ac94492cd8552) (ReplayFast.packedGroup 6 0x183e30886070c1e17fc9fb53fb8a220d529fcc04d06054fde8aa81cca7eb162c9e653f389460eb29f0c01f01c54f3e06b84330c364f3a108c6070c160e841084425a7c2194a03dc45500f610929f8c2cd24f223729f7c7010d694ee607a858b27714b1696285a4a7b3185c0bd80d70ade4f62546c17b15194fb61d0843d083108461088564a30f035c8c353eb885e4f3a9d9c60b02064ecc93282c92292068c0d2825aa76714a4296860b059a4ecc8a481a304b54bd697a8328a7d31b7c35a53e780360c0a9f2c17f05654f8e0bf82b10ce24efa9f0c1170c854f7e24b849d0a614f7606a935f82f64d7c15953db81ae061421982b126bf1ac435a86570cca4d7a9ecc0f30b1a4e5a928c11524a14f5e94286ac81ff095c12a80ff22314f5630d80d508624f3a971c0f30b1a4b8a9d0c433274117a607985e8a27b045489e52f3830e4bca9e9c0d7272d4f460d181a504a945fe8bf85a2a79f05ec8d8871b0e32195c88e935fa6be042a9e6d2850b5e4f2e3ab85d0a79311648e385ad0ec71c1c3b153c7899e13da9e2c433278749d408a86a6a783133c27a4c278a56309a9dfc6170ade16829dec42f01ae469c23453bb888a474a872d0e518854ee606d8575272d4ede1f083dd02020c0a9dac2cd05920f729d9c1a5059a158c25345e9830e035c8d3917c8b4f155c2bf45a38b4e17a42d153b18b5e4ebe2b785d0a75b10f420d538987c64e241ee53ab963e15d453c53a9967615d45425041a0da40641869040a74f10740b383e4a74b036c4ec526381e6498a9d1c0db01ae25b29d0c5d10ccf199c09a539f81ea4d5a9cec57703a94e6e7ee8fc7061a3ee29ccc17b21d5493e0c392f30ade17bc927444188822482323c64700f94e5e96285a0a72b1c6c37b83c6a69b040c12d5185832e485a77dca3525660cb2733d1850679321e6438e671df63d12645cc8b1e6239841118ef8829305249a6421b843608fa9c9c04907013bee11182251df54e4630d842d23614e3e1cd83cca71b063c623538b87ce3eba9c4c0fd07594e1e20d8415024645421e7c58b079d4e16312846ea70718942334e67990e399a9c0c43908354dfe1c48ae28cd319a4085537d8c3a4d5a9bdc18501aa489408653798b1a03cc8745377821e43942d05375820609629b9c7490b394b5696a8672a6e3006402d536f8ade169a941c0352505432626690c8a6db057c1f1536b82be43829a2c0c526894da638386aea6cf15b43925365805a34f495a5363805a000c69ed2a3035d052669e8d53043e363a088c5a70e9e196c086c111029204329b0c0dd230d4d7e0a78134a6bb0e641e346618c3619829adc62326ad240e48193598716241a9abc185153d4d561118e5aa6a701141f25351887a17929a7c12904ed4ace0299118a403013c90050e78b1a439c959534d9a7a359a9a5c18526930acc33885a4a68f01441ec8304a68b09cc10c53418c0e17fc9a053439d56329476c53418886179299dc6170ae2168299bc00f002e017a996c047008a096a995c621030e11ba900c24b039545a60c2807f8c52480484e407b8b6a45a2001c07f000601ea994c31f00924c02993d3370b494c8e0248302a63f02d45c8530f8e524c1e3a285a0a6074c4c9815161830e4582898c59122612fe62108bf8a5db088497652f38c2e4c1a95cc23d00c5494e1c69252a49f186c92752b38306483a924c43324911d6e944875a884b060421252a5805a06ba928c2a125652a0e0c58a82a38f10a48e3475988521d62235c45508d54446150911081d71884075516d897a45b2922c03525e515862c88560a3f708ec94651e1832247828eec17f056147660c091fa8a0710f42815197887e4772390c19f0e4142b622f90aca2db00d415f515780ce14240ed514788060d5a898c4a3094242c401482f907c5449e2109196a1b70d1c04b83809f67012418e914e9f5f16649284e89899e1344309473d89821cf2122c58d04893a1e08f841899d3064423d4ccf8b7e333a671c051060133566dc830b1b59333e08f83a1087e1062661c4d7060532fe026817899630e441c989449957063c0478178994b0ef41e18ed29933326463d8da9061e36c264ccc7b1b49323e6be8d2f1ba644cc6af41bf899606fa645cc8b043e08947d74c8b9d0e3b02643cc871f6608947444c878442087c76c4c7b98f637441868db698f70c441858dba98bb09ac0e78c809897157410c4c4788c6024c0bc4c43830a042a212c42523612d5e22a845916ad30e606b80db12f130ce04486b50c9e02a2613c527094d304621b8343249611fc0ae81610836181c86a437381120e3c28f8372981f065c317847c981717fc30385e49803117c9224bff831e44b25fcc74b242a11a25d3c62124c12e462a68206970f08941118c0096ff1bec3a246c18472430a35cc19b0d7244c4390448989124c4c36083b922b633b2360cb910d33456c64c4489974e12c40cd8b910d820b045bf846108be118c34c8c33195608941dd8c95059a449c1d4915718ba02cc00f84970a9212741ac8c8b170e456412082070d2e436c2444699974e00c42588b91019a1b04230845f07860c348b68c47059a449c1d4915718d602cc00c84970a92087c34c820717bf09040e54699a5721a625d3cb91174e302c1e18c28974f2e9c9898c18974f2e441dc8c0a97232e4424791570986)) (q (ReplayFast.packedGroup 6 0x4d149ff4cb987762f62656d2b5189d2f76247848b19592dbe18484930922123c24584530616346c5ee8b97196a2dbc9948049076e33aca4b83c3077a2fb48b28cfd006e02fc2038029012e05e40a0940897bb123c2458bdd17120edc5c98cad87a20c1400c915097bb34746068bb9076e32ca5dcc035091e2ee494d92ef251e0ef41e18cad19724bc45ee529b843a089494d8bdc9a3b122c61b83d1076e0f0c7d98be69a37122c65e8ba51a0e30dc1e883b719e90ce622d84570a0e0ce2685c31900bd30fe22d8459187d2eae68594bb1a3a346c1938baaa977347427e8d1aa97311c4a49433b80d20cea68ec53b1a393d9e16382d31ecd52de22d845522da1b9e3738396840f154410354b5872a0e3c545518b833e462aa59c6830ea13bde0c190ea80a7014ca594e859dee08941108e84a967137c18154b18b2a0f8a77bce5f04463bda9d5d39d27551a9e08a86a723f123a69ce88e90aea20d29cec56f273952be2af855b0c2552b626a81ca8dcf1b9c35f54ab8aaa154c30952618c46498415951bf8b5a109c2e64c7f811646fa63ecc7f18fa05e2a54c5f50b49529e88e86af0559529615981570d62195ca4d54a38b161692a50c2f121da527e0b78384a1df4bec8778d849e17062478580a8a93b03d42c5862305661ac432b86ff0e92310c93683bb0b410f3e07a83cea937060c087446f8c4a11baa4cc2f124b94d562fa854488df062c1ca846e9dcf4d547734fa19f423fc41108f08a92f0f6c0288304a76f122c24793b727120eb400c8302a92b136c30954939d1213d2a48c5752921290628f8521148152460ea85771461523e0d181f2a91b29c448a8389123129c61c9838f14e1522e0c4917aa3fb47f412d54178ff61f5c3be87f90fc2505c3f85489888a33a2026c04d060150960c482b2a553187ca12452588b60a8429292a903d1521e0c4941ea90b0624a0053e789364f9a02ec05d008601241c2548389d613bc51554818a6a173298bc03b05b51a4630e9317129518de289835083cf079c31b86df0d2151fe269831f09f151ee164947aa73728a4517842b12cd3ede9cd8fb71f820c2c7e5476588421d92a2cc4bd28b150560c19414a70316ec9c052a5896e4a92220c5bb08814dd62cc9374a567137c959456181fa15826b9c02d1ae50dc622d83708413068410452b7847a4ada905c393241503be07980eea6a701249a9547d9ed62b1aa3dc4d7094d51e67ee8f51039e3c1263bcc77057d51de01681cf255d51d67ac81cf1e2151ce008801900bd133e26784c109f151c60e9946f8cfe1ac2a36c0130036017a763c1cf1d8d3d8e7948f63039e41b2a35cf291ec639047c7906d096251a60e793648cb31a0432c546785e23ebaa32c10f239347241565435808e515a9ccd43513394af625e92bca11313b49cc4ec7a1120ee476c4e63876e0f0c73181cf1d8d409673781cf204a40da79ace631e6a39aa731c3b70786398a7b5c62726ad39be72f8e6f039e3aaa0e0c04103813d0684c8f41039e3daaa31c1952259518627689b089b313640e3518b8a1e462c390545fa4ca0fb2a2ec0d726bd35be6f18d6f039e35826bfd1331afd35c66c091331a6935966f78d65039e35c28eaca0507162822048c091016145ee8bd82ac9a5b34b41868d34a2f74754a14512f808244ba692cd25039e34d2749ce8d1d3a0edc74950b5a5de42d48b647f7a2f61fdc0c687e4a8b712c484d54539ab2514c6cf5459896a12bc7a15035896212dc25e9034a8af136488c545589b207b488c5453839e35aa236c1cf08d95146a04823ea89f0f6c20e4fe9a89e0f0c1dc8fe8a89f3f141dd8fba9bbf377c6a08d49076e354a6efd44f07860ee46ef544f9b6a0eec6d54f3587723cd26b4cd81039e35a2a26d0fb05a13c5678a8e5f07763c72a25c39b01ae3ae2a24c4ed283d511e1c48a1ea88b224ca21c391115951063fa87e123261e9aa1fc26504564d32a1ec389141d3bbe775853b1ddd50ee8169095076e4202064c56301914abe03392aea40f1424033920700f150e625a912aa7cb06149f2543795b20e4456351cf8c4e473c8f15435871226a27dbd39b06220c3c7db53e5830e4f92a19c4b726c9507e311941f056550c606183a8a85f06142c59400a84b13ac2a24ea99d8a0edc754537fa6fe5094566537f87224dfaa16c4b126c94a0e25e9282a8570e2c57e54298c4e150a554caab07162aa2a13c0bd01c550961c58ac8a39b18948e6453f8c4e14faa11c15f02de02c21e5c58b0795499e16482c70655174e2d781150ba5199e2d6811708560ffa2e9c6670ba51aa68ec86a923f12c6e9338b4b07122c6a122c245029e09baa10c44306cd507e33885a2a83b1dac93251f18b0e16248f851e78866479aa0dc58b222902ee01b80bb01c53d9e7b384a6924310ec4905419862212bc94154178ae2185c0c482b124c319c49305415830a05ec4775413831a11baa08c7430b99032606483aca81f10e42f2421b84fe086a9b6d36d21c150360ae847ea21344241f253a78c0e182c9d3540b9f923fb41868fbca81302fc07154078afe1792a02c4d7060d3bf673482231df9500e04983809d17088474554018c464d229ffccab01c14d2e311934a9b7337346f1830f1b71335666a8dcca7fb12fc9e053f789ae0bfa9f2c17b132d29462c58a50826705fc9f292110265) (ReplayFast.packedGroup 6 0x305c46a8b4517b20d1c1ec83e518ce42c260bc2cb07ce111461d8c4f06b22f641ec83e502de4f041c243d987b20de40bc4c098caa447409a4bc580122eac201840918122f141f38471197200045d5845329260edc5b64bdd97560f0c1db8be6978b2f141a78bab000200242888c0918ae100c1e183b717ce33cc1658455115a2f6462d8c1705e20c9c5ee4c1788aa22b460b8c67806e2e4a62dc45519622c0c1938b92978b2eac5e28c5788b6115462b4c099756116c22a8c0918af10dc21e8343181b2d342b78b4a98131024201800900022eac2298c0d193e2dac60483e72971313e009802501c530ee00793e098132eac00080090806303460483f2983b510c44e4c1785962f6485883e509a613d2606d1b3185633cc1dd8bf49813002464f8bf7864e2e125eed42307c92f662688591094d14465d5851106920d345e2c45b08aa2c8c21c8baf964e15bc592451197562f142888513092a000422b8455175e0b645e5c3e716612f1622d845708aa0d145a28443176f2d1c2b78b48975f00240008bab08a62e0c1f3847109ea2dcc64f861307a632e25c1c45708aa2cc25b7c34516611c3e0fb92b2801314ec5d584ad00121c3c65183111a0e0ef41e183b71a222fdc67a8b6f07a232f461f86c50d76316c15f4b6f817e0ea420183608e1f0004683929517490b9e01c90ce801300240008d0705ce0b62004c009175612b422b845919462f1c017833b076e0afc6838ccd19ea1aec1de86c51a2230fc2018cbd07a22ca219dc02f067643ec15f46d3863a30ea31ec45b08ae01ac2878340890b116c22b845908aa2d441788b4480fb18ac937400980020c2418882d9194500065d580010982002403e8d19061e32f45d2804900722e0a03ec4c10a76340429d84c100fa0c249138ba285df0f4465d407d898214ec611848f0952116c22c82d700fa0d6c5e28d0f005a0ecc2e58cf30c7a19cc33c86770d8a1924399851b078212141c98bf500f24a7c00382ef197518f697e919b17ea087494c407d99960ce436b86d321a219ec31e87310e1e33cc03e92c91a1d01f65e28bb700f91c3e22b84590a960ecc1cf8d0f077602cc05b8bf518ca051411880e88ddb0bfc9918b9707a22e4a0d9c3c117d900260008bab0366002236ac0491a1513ce00c80e285cf0c8c5d241b3891e12a4173853b184a1b5422b845503662ebc581843b160106ce5e38d11036619cc3628c3f197a0f041d98bf71a0e4a7c67a41b3805a06cc642821d044a08845fb8c67017a085c12484f318811b5629d8ba50646341a173c2e70a763092173c2e70a762f1a173c53b08b6115417386730cf21b143748c3f072e32f404f8ba500720c648ff42e78a7612a40d9821d044a08845fb82e718cd0ba61bc93f8801300042608bab178a1c3c26080091a1e0ba4243c03b07822fd2174c2db17460c8c680407da3364bf410e90b717e900262608c2300fa3464004919b25fa08741108bf518ca0b9e01d86d480131304611802d1a3219cc33b928f0d8a1bb43998ccb174600e416d84c11a3212a422d845708b20c6465d82e705d2121424380090a360e7c2e392ab19e501f60168d1908b611640968b6f1a1e2edc33986790d8a192403e800717460ba401c8cbb06320b6a5dbd2fd028a2fd25b7c12d005a115c22a85cb086a1c4c32592a718ad1c3e2608c23178a00b468c845b08ae116422a82d305ae2dbc0968baf1a1e172c21a870f0e261b14325807d0006001c5d1809f05d247fc65d4baf88ae115421f844516292dbe5e2802d1a322dbc1ad8ccb251e466c97e821d00c62fd25b7cbc508b6115c6878363076633cc5b7899f068626825b7c13128122fd2371c3e719d100060008ca30dc62eac5db8b6f08b611546048baf17b24bf411286790dd20e5c04f8c4f2266077c0fe82b518dd2ebe6048b6f175e027c5c2814522bd2ebe016845b08aa0e5c375864b19592e3600780588e2342fc2bb919a8dc700045d5845708aa326c5c68c9f194630242e58bb70dc61cd439b87110cf610d48cd92fd025a08740318bd88dc7328c5b785cb0766324c254845b08b2115428d848517720e5c37186c505ce32245d78c969773027c5c28061064e325a5d7c31b17b92e360008b7d8a76328a5bbc3e709010cee22d8457067500065d58b6f091e00045dc86bb0d862ebc868867b174a2df419c83b7171a2e4c201916525fa2dda5dccba516fa00d489a4baf877a2e72373c3391a3100065d58b6f098a0004024803f0dce116c22c83b7175e1aec36282e9181a2ee46594bafa2da44d40178bae800300048ba8c1707862f2a60bc00122da1b0c33d92fd21c62fb2373c001184a45b435d86c30cf61b14373917525fa2fda373c45b08b200fc02482e91979000604f848f08b6116422a83c3076e1b9ca5b83970dc61b9436286bd226a00041748c0d1796305c94f8c1c8dcf027c254845b08aa316c37382be98b700d46124b6f89160c245b78c5b06220c2c5d18d01197630dc1e88cb9876e33ca62dc309170a01841848b6f193e0c3c6448b85192e122c61b83d119264c8c02493470126316c0578b6b08a60eec92f8bd898b72dac249849108a6063c0bc811b006e32e25b7cb6f18120c2464b8b8518b619e43248bb7005a0e4c6564c5b994630245b5848f08a62edc97e919b17b208741108037229e316ca3990e3008a)))) (q (q (q (ReplayFast.packedGroup 6 0xb341d08c2711be15bc47140bb97ce0844036800108b211541f580bb059a14445608b5911c62f62560cbe700da08441f580bb0a220b3400084551582324c21e8b93183a2f62560c06d17ce08441f580bb0a2214ac000845908aa0f44182800d218a2cac21e835c8a23116422a90d506fe05a41e88b590a062caa05dc3eb17ce0844036800108aa2ee428882c9017643545ce816911c61db62dd841c81772f9c036821107d6303422a80bb163a10f458140bb80da181c20e92f717ce08441f58bb90a220f5c1648c0d152a00240008bab08aa0e4c3b6843d017625523b6c607083e084400085f302aa053422a8c1d08a226bc5608c270526159454081ff227a1db432f4bb9981a116422a8b59125310f459543eb84220fac0368cb3000208445f38c9b08aa14441648929173a22b4637843f0f9524a60368be7196614441eb82c9152a0844000814d08aa181c97b8929113a268c55e8c270aca07fc06b93c4925300041088be7175600240368c9b083e32cc54a851105920f5c30392f7083a0e4c49480bb82ba44b416f80bb28fe327a494c607029a11543cf88f71252309c2b280d7177132ce000806d04222f9c22a82cd07d60f441d0837f2806309c44e83930f3d2536a0183931299326e6068c9307a20faa649c37f0702181c91c4c0d882a105c303923e97cf08445d5845b08aa2f9c6064c6f88662fc606b8bf098574a3c8cd4a9582522a525f8c155029a056415cc2b902692f9e108806d0012115422d84411372115422d80d719ea2d2a5ecc3a1184d2b0e5a18c11165d0bbe88e91de842308440048bab08ae11641778b530ade2d548e58d1b13790bbe108806d175611641778ac318220b72561c45b08b22f9a177c62b15850846004800117560f9c10884fd18dd08465d58001001201b41f3821105de10dc2228d0b08ae05540a6815916c2271406b81090caa2ede88e91e68b6f116c22b8bb685df110c90b8c6f02c232cc17793c121a90bbe22d8457182e2d1a108c3e700da0004108862b05de4f042db8ac3887250349c045b788b6115c22988ab164222a41bf90d507ae0bec0ba85b70c250bbe1f3800105b208440048bab08ae31bc64f8439076e2c04679830b05dd084600083e700da00245d5845b042217fc2388c6f09ea134c1bf8bae842301b400480011756116c22b814d16e2478460b8b25116222cc4d88b3b01ae4e742198b9d0c16181c6138211074215945618bb983fe4f0a5cec37f21aa0f4417d8169090e10725b8cb330ade2cd22e0cb050ade2c1a2dfcb0f0ade2c42288d3a706fd121e2df85c1094d01b60368bd9090e0f9c27e8cba890f01b40048bab16e2343c24383bd193d121e036800916e2343c28880011756121c8674b718a220004615806d17562ee4649845b08aa1444591845716620d3c4568bd900da0b2c0008bab08a60f441d184110742309c65e83bd070a2fc45b8816124562e72649c3b7077a33ba5dccbab00da14445ec845b08aa2c8c64d8ca30b960ecc59c8c9318160f441c28093177225125ecc3ef00da14440048bab08b22cb467a83c1197a0c84687451188b6116468e8511068601b45a08455167e2eac6598bd89a3b42fc1f384fd1a3942fe68585110686116c22a8b4a9a3b342c288834300da00240008bab08b611545a583e718dd32f61e183c1193532ce31590f48a2301b42888cb307ce13f465e4d1b81ae33d2685c009182d33d62fb814d02b217b49624cbd80da144465983e7197700240008c6f175532e665d830b193d32ce22b845518ad32b62b7857516be2a6422a8457195a0a2c5784cad8bee05342f69348990b024c1c24c6f9a1e0ef41e08c67993e2fd45fbc03b2189144622c845708aa2d443978ae900122eac5a9845708aa11645a885f702b217b42b78b55239626f406b90e50b4901b65d5845708b21154036851117ee2d442218b5518b715bc5a94bf788b6116422a843706862cfa5f3cb4117b315bc5a14bcb862a0c6c65c8c9e978b115c22c8b288a2301b422b8459172614445944b9388b22e2622a8b2a8a2301b45d5843908b20b76597856f165901b6004800108ae114c22a8511178a2e245c98bd906a20d5c007806d17960b7464f8b6b17ce0e141ec847316612f9e22985ff0c0e524a5e5c45708aa2f2a5eccb8900120d6c64f8bf706b62e2400484fd193d2e4e5c48bc50a220024000816900de0d5c1ac835b193e2fdc9e084f509a60e125c4cbc50a2200240008bab08ae2f645c4816900de0d5c1ac8c5b07ce110c5ee830b17260e149e08cba97272eac5e28c5b0a222f645c4806f06ae11141e880bb87860edc5f380bb1725316e22b8455178a315e0048b5d182f17dc0a681590bda43a2604c60b06ee0f925eccbc51756115c22a847316ba15bc2ba8b5f05262a625c4cbc50a222eac22d845708a611545ec83d517120d645a28351001e01b422283c328122d8c0bc4b8997b20f445c481750c220e125c4cbc517b20f54288841f1756115c229814d02b211540bc8c4700da0dec04d914717120f0c5ae856f16be11244e1810b02aa05346044b8987a2115c22983e708e2110ca5783ad0022016c5ee830b17112f7658c856f162d2f665e2851117562f641a883b708ae114c22a8b6d07b232cc598830b07ce2c025eccbdd178a1444165800900022eac22d845708a611541db8cf316da) (ReplayFast.packedGroup 6 0x1bbc368863d18a5040630593b50a4e00049c482f105fa0ddc08084c3218a004ca3d4101800204040d98c2684230024000845708a6115486a838507420bc417d82fd00da040410884bf090a2c5423c926f1062250c2218552890b121464b45538902115c56589a127b62c62108c2cb08ae129c1a28b8324de250a080c45708aa004c46a8b9724de016a036c2cb0986431416c801304210026036810100110e86a5585570aa500261c282fb05e243541a683430596000422984550742002425388df0aa7154c0b883e08013115400443a18596155c20184a708f222b2080c0011a0e12fc29d8d0080db000422a810100da130c25f83a10686100c1bb8479129a0ca4581406d800204042ab860b276a149c295806d094d0e860008339898606ce25f81b3192e12141d083390a76332a242c3111a010e8686886bb0a7645b461141b3800212fc26184a9199a328c68c831106762f1a080c60b0c1e0f72036c60708aa01b40b3815f21c222b41a1944f070101b600986110c0e182c22a83e307c243b41bb90c50012304444e83930f3e01b4623840706bd01b622a8c110002159c2f9815d0326106c2818885083e1a444714009915a224c93783930f2500065d58001001201b408083a1090a16fc8708161119606cc86a83811a020bc49e048df890e184c86a8591069a129a465c3a100da16fc0808479087210dc418848108b62c9c56993db135116fe24283a1020201b40048bab0bfa17ec2df88df08f605740af841b07c62dbc46548df82020e8421b88df0c562eac22d8bae8b7f01b41d088df0c5600245d5845b173a16fc680894d26522e5a5cec06d02020e8424285fd11be002400082d9218a10dc006847b02be0f8c9808d00958717fc2fe94a092a7125c24d82fb12a5237e00081011756002403684850bfe06cc1bf82f1173912161d0810108b611642428b410a23304459644fb82aa053422c8ad51356477490891e6890b0e84080806d00022eac22d8459090a15bc27d847921c210e40b08b430366435227dcbab0ade0e84080845b08b218ac56141b38366232a242c3a1020201b45d584590bfe11e421b843905b90e8603683a1090a0024680831f172d121627d8bab00da040424288cb0742116422a837f0702182c0b790ed11be1442242c3a100da0024242806d172d06ce1a190cf007606cc67e840317da0eec6754b6f862e3402545c1230051232e64b83b7077a33ac2018cfc8ddb116c22a8361164516de21f8b2289f72eac22a845b169615bc2ba8b4d05262a2a242c3251a010e86036800108b611541d08b0d09f612144a644fb89f601b400484d31a0113ee1d0806d00022eac181800d09f6431467583b7192d13ee1cc86ec87430404036800108aa16dc16688cb074213ec44e8c2712a60bec24384a7069a14524a9cc2706fe0e141a6816f2962129a27dc5b70202232c1d082cd00da000427d894d05b243141a18013184e0dfa4a6cc97061632d227dc95309f6232e080806d08b211545898b930686232c4a984d3186e2e5a465c45908aa25322dbc10108b211542db88cb15830d0c59548cb820200240008bab119610740b490d527822b02465c10108b211542db88cb119a00240008bab0c0e121c1bf84d31581183e303837724fa0f822dbc95300da0f7427dc2fb000213ea1bcc16906f21072080c4550202115c62b43dd87be0f740b7860b0709040622b84590c1e04045f38b548203183c080806d001200045d58b6f0b6e0bc417d84f51581183e0368101001200045d591cb0c5611e4870844302be2f145b783e10b2a183c17884fb12a5183e22d845717b10406036845708b204043078c5b16aa18ac23c84431651316e22c84570c1e2f9e62d8baa8c1f01b4080860f00122eac5b782f10b6e115c22d860f17560024036810116de0bc4315847917bb110c5904b6f88b6115c5b7815f02c206441f1860b070a2f665a38d1b136d2dbe87085fd0bfe18ac1f1949f0b6d254e03680091a01183e22b860f175601b40808b6f12a6250a5dcc45b08ae2c824a1cb010726250a4a9c45324de06542ff86030c5611ec06185b7089e0ea41d68383070a12741ed90a902f1183e0808b6f00da0024000845312a649bc0ca860301860eb424b860e92a704040368bab08ae2ee423c862b12a52f2e01b9408977304042218bab08ae254e4a98bdc973b0bec3074b6f80da2eac22b816121c218ac5ee85b70126254e1c989510ade254a242d0c500722e5a080c45b08ae11545a2845916a2121417d810100da0024000860f89f23402242c45508ae040422d8b45059a01b40048001090a0e149e08d00890b115422b88d508b62d1422c8b5100da00040b794b107c6182c2c8837f16de129a080c45508ae01b40008bab1662115422b845b168a121492e8a4908b22d447d78ab111aa0b3486d8b9d02de42c4080838505aa183c1958037145206dc7394b9da96243b4305859106fe08461a284a680db00245d5845708aa08440368cad16b92b0667983b70776319a1f5c37f0702182c05dc16f07c901b6036800917562f9c05d83eb17960dfc1c0860702d210721f5cbe700da2b041bf806d17ce2b0464982cd0422000422a83eb087a237c1d088ad184d2b0605d800906360c745d148df88b211544948c9287d72f9c10880011756116422a83eb0a232d642b78b5687d7)) (q (ReplayFast.packedGroup 6 0x13d60ca847a890b002422b862b01be0004238857909860d9c59940df801217fc2fe80010ace115c24e848f0aae037c27d862b0c5e121423884f501760bc42a98b1716c22bcc1c98b3312a24f6c1c189c5068e2ffc94a91b489eb17dc22b814d0bda116457492df16a5121600484fb0c5e037c242845908ae2d4c57480010ace17dc0a685ed25bd121600484fb0c56037c0008557091e125c2ff85fd01760bc41f084f502be05bc23d90d5083e1a44242835b03651a4600085670bee17cc22b85ed162e2c642d08d010e8e14eca0844fb81be00042ab84a30942123c00486030bfe17f422b845908aa2d4405d84fb0d220f840b3815f02de03f486a834708a633ac5cb92b124562352348c45501be115c00485fd0bfe00042ab845916a21a4405d44fb88aa037c22b8b3081bf13ec00485fb0bfe00042ab83790686037c20c816702d20e142fe845908aa2cac34883e089f700242fd85ff0002155c1bc834301be3a1c20c8169070a17dc0a6862b0c5e13ec178889d133a26444d884eb28012276465889d27b62b6a465cb3b160e01b450c4527862a06ca06fc009000217ec2ff855706f20d0c06f852717250de61bf837921a9149e60880090002177431780df087613ee22c84fb165d037e00480010bba155c25184a1091e125c2ff85fb0bfa02ec178837921aa0d3c1a188cb21e20f8485880df087613d400081b3090a149a06fc0010366177422885570afa037c67588d5992e0ee45f648cb88e21a4205dc0bb07091a4617883f28a23000426184bf090901b62788c1680130024348806d23961b44288889d8002159c2fb814d02b217b49e948318ace4b7a036c6910012115c22c806d220a4784594406d8d220024368869100da30440048459165e1bbe00085670be605540a685ed05f501b600080090ace17cc22b8155029a17b422c806c8dcf2b549ed8b2e8da3115c22c89bd182226aa348c00900021a4436886e68aab15542ab8e868dcf116422a845716a22cac1a18c0d0aae15e4261835e8da30004348800908b211545ac845716a2159c2f98155029a17b4595843f05f626fa348c45708aa11640048b51000224a422b845508b22d442dd8ac1270e155c6064671a5b61d82288c00916ae002422b84590a222d4a31ec16308fd183e2698c368b3f115c22c8b5280db0bec5aa400988ae00240b0809300da154c17390e107ce2c5c1c9895085cf115c22a8b5c83af0ca41738330820318f45d1406d8012024c0b080010ace17dc2f98155029a05642f681d700da43848f083e708fe10e420f81010742183c1c988f08a4f2c1c553899d27b22c121bec2b306f719c42cf406d8012075c049806c867332c458141d783ae0d0c1bf82f1001205a42818c1102ea114c00094ab0af20fcc19c421186860d820ebc60b001205bc1be83e50002155c1bd816903ae140c2bc84c306c1075e305800902de0df41f280010aae0b341f1837b0a4e14ac04981690ace17cc0aa814d0bda01b48f083e727024ff4108839f074101b600085f7029a05642f692590ace4dda004c0010ace17dc0a681590bda115403681d700120bc41c0834326ee2cda004c00903ae0fca31ec311170918ee24984a30af1075e2a981d68c1f159c9e943a1960e267417dc433247a479a0ebc00100da304400483e7036647840eb82fb087211fc0ae80e507a20e8217dc00900da30441f382fb083e474c5828393128d0e861d0838485f7002403691e103ae000460883e70366183c1c283d707a200042be82fb0002114ca5585790c2612fc2048d0f0a763442307c00103660e861d08b0485f700045b68b6b077208f45b141d798220e041e88c0d083e04020d9c4c305b104065f889b080db0bec004800108ae040403690d50702149c16483d105e2075c10881b306c22cca108c4c3218a004c25341b380024ff40d984eb0002159c2fb814d02b217b464f859d19e61d3c1dc865b0211075e293800108ae115446a947b09860d84598406d801200042b385f708ae05340ac85ed08aa01b41f3937716b901b6165810105f60024000845708aa01b40eb83ad07a200941c28c27097e0e7c0d98b1483af000408082fb00da075c10881b28b7f12fc2bc41b388ae2c5c00085670bee05340ac85ed03650bee29582fb070908461d0838505f608421d0c00106ee4ff41cfccb906220c3c644421184220c445be4211800208448eb8c9e842300241c281d70002114c10891d719e62e8c1dc83b117ea343c01b847307b2435c09d80e28423475c5b941d787e60022080c0090002159c2fb84570bda11542ab8101074211542f68159029a115c2fb80010422155c2ac854908a611642a988d911b6183ca5582a9054e0a941358b6d16ce2d942df8a4b15662b140dd80b7073e03640eb863a8c1f115c22a8b5d0002155c1bb8c0927fa057c23f8b3306b6520c65c45bf96c647ec5b4455380020f762b385f7029a05642f6937687430f9c1788b5d24ba49945248ab10b421d14347869f221a28a2108c5670421040600080090ace17dc22b814d02b217b422a90d507020bc40808211962a2c5c0d9d39701ae26848828b008203123c9e080010aae15642a481010a760c4465192971749040622b84591996319467980b7073e1bbc36886e68013000422b84590012084408085490ab2155c1ee8377198a33ac63080b7073e) (ReplayFast.packedGroup 6 0x12741d6857905220f84878825f0375078e0c891cb07421204674844521c217f402b8039006e071c0ee92b309fa004404f93b72646125c1d6857907c243c413281bb83763c447fd8f831eb2389c81a946883bb0f8c7d782650601071e0c8805709fa00e4007800d21c217fc2fe8ce9088a12041d091cb03ba10940f183db038e3d4c7848fed2816073c50144258522099a1edc03900ae00340f1911904b20c0627e80ed281651f20f1c4fd0916125c2bc8ff1281617020eec301060a0e0c24a8356837713f42e08fb707b63d6a097c2a304d62dac0ce8c07084a08741488293189a2ed465086c9005a14248cd91330ce619e40f190cb0d2a07742298ca908ee31b411b8bd7016a2e4412181bb036e18fc3d487e30ffa04bc15685c927ad11de2298ca9084a0a941538c59176208c464883bb17ad114e212823918d910969468c6c86f30de461043dd833e019c31943d9833a44ba1bec01717190de65e18379193a0df45cf4379973e0f641bc873d06c62e7c1ec837909820c94231845f09f2125499b835887b32f0c6898c55096e1174231936519ba0e3c1e3c395143d0df622e837d1a2e4c4c67883b9000a33fc19383f286fb0f0c1db837d17e50e7ea26916c86fb4c5467843799a06073c244800517850d3696a81ae848b08042c685af048a1d1499d42458d3e1a8c122433988de443c15642e7884e1d2a0acc429247505561cd8577084e0f1c3a587050de5053630f8a16824f1c1c37e40df884a042a036c2a90a5a184a004cd271a720884691400188b60004004845705ce037c22c8b3d07ce2c2c5a3806d1439000617380df001200042b385f708b605342f68459067210dc397812707ce2b7c96f8b40824f037c19c84370e5e002400085670bee116c0a681590bda049c572815527a6264a0aac45b0012037c19c84370e5e049c56482e706f200048e591e1023e15542fd84190af20f4426184bf073d049e06f8339086e000409391cb0aaa15e42618366824f002400085670bee17cc22d8155029a05642f681270aa626ec17d834c824f037c17383790672002400085f708b605342f685bb242e05749f6812707a20a4c2bf921909860e7c4188b0e86f30fbc17343398672037c00083790322472c08f857d047a051a1bcc0090002159c2fb845b029a05642f689a927a62c9219cc00101be11642f6814d02aa116c2f9856700120b9c21d843906720de44cf89bb00da258a1bcc0df08720f721a6d3d3169d0ce61f38b4305f626d2173c0df00020ce41be82e7086e0de2173c34d098611ec0ae8b8105cd0de600080df06fa0e841a680090ace17cc22d8155029a17b41bc437d8002037c00485f308b6115c0aa814d0bda0df459085670886111423b8b488673037c00480010ace17cc22d845702aa05342f6833906fa0f645a48453088a11de17d89b688a700245dc43d981be002422d845717b90df622d800908ae037c2408ae10002159c2f9814d0bda11e43158b4706fa2d2219cc0df001200042b385f308b605540a685ed069a0f641ee836706710f7606f80090002159c2f9845b02aa05342f6843706710f6606f83a10012116c1ec843713510f66004845b01be0e841b389a8874310ec6744379867226a21a6c62b087211e219cc2fb164d0b9e20c85fb08f1049e21c80e48203049c54540df88aa002422d80df137200042b385f7029a05642f693d31695037e004845b08ae11545a285b70002002422d845708aa2d1406f85550af20a542bf40df88b6115400480010986037c1b38b2281bf0004004845b08ae11545a285670be605342f6841f164610fc21e80df169a4c6457140df8012116c22a8001097e130c06f810108ae2d14201848b03ea291c50f8efb05ce14ec6798c3d193e06dc1dc8aaf19062fd412e806285cf346461281cf1881040600084c300121bb206fc001097e130c245800908b61154586839f26460402004c37901be144400483d915860e84173845506720d0c581433986f2037c28883a100120f6456184550002130c1b08b0281bf0de400485fd07b24ed456183a105ce037c2ff845512a60f7460e84a7069a4354049833887bb0de400483d915860e8417385ff0bf6000422a924b0686465c2ee90d501260f7458e839312a90f7622a83a106f200241ec8ac30dde268c1c988f687b30e8417380090bf600042b385f302aa05342f6845908aa0f6492591970bba26fc17d8b5887b311641d08b8886f30e8417380090bfe17ec1ec834306fe0de41e883ec87b311541d0800107ba2cda05dc3f307da0bc405d43a185ce00242428471182218bc31580df0002159c2f98155029a17b42bc84c3097e13ec1f383d907420e7c1e8845316760bec4d8445389d6327c68783b119e50f6624280010012180c06f82e70c5618bc2388477248613ec1f38579097e130c60885670bee114c0a685ed023e0f641cf8b0525be2b1a27dc57d182213ec14886d089f71164373448585ce3044004862f0c56116424284fb15aa2cbc00085670be605342f6837d86fa4c9496c44fb890a0b9c60884591659121600080df001218ac17385790a22304456185670be605540a685ed090a33a41d044858a2200042b385f302aa05342f6843b07410b9e2a982e686fb00042b385f7029a17b429d837c85cf167c17380df0012000422b862b090a2b0c58b85110af1))) (q (q (ReplayFast.packedGroup 6 0x178c56247e981ce2b12241c3f706be22aa168c7e9043a42d41648f1f05963c8c794836b0fd2209c04f8e0b005e01a403c86450c964344361848305a1209e8b184a48fd30b1c78b821d0fd219cc41390fd005a38b2413c2c7104e3c5a3f4c2c71e2e1fa4413c4b720591fa616382cb201e1fa478b819b059a40841649001057a209c8cc8f5d099a3ef4392854b0aa240bc1178fa8904f432c0ef87211f091fa6283902c894b0b1c1648cd5104e129493387e9113235ba44fc02f258e455a44cd2670922126427c4827a4ce0b2416692651132209c6cd825d10f206ec44f4827a4ce209c250802709220b2c1668dd71b863584594883d042e363411082011bce21641fb8b211bc12ca66b09267104e12840138491002a2ca46c68221043e379c95b8d4a9653499c16482cd24ca22646eb84a1004e0864134839b10b12c862f18580962f148428f8b0f90120e1c4514b0b858e0b2c166900f076e4152562c2c7059a2b067ad902f1da20ee48414ab390aa49944694ab1887a21c2553c2c90596500a3b6c2cb059a1db243cc87915170b1c1658360804707dc0114a4b8f721f4c12287b4906b05ec41a88e905f5291e21c8870943f0b1c165844906c9287630f8089071e147c27691bc913709340e5485985960b3442c8a95113526fe42792651199238645385ed0f0f499442046a18f0e49943cd42478d42091a448d1c308cd221e30f862511c1008e0fa802291071ed493287c690fb187c2768ef690e30b2c16692fe8f7b26fc3de4715905e483438a47e5858e0b2c1ae478f81ba15dc9d0402380461f921f1c43b1379008e1c3887d0a3e1e3c1c78089058e0b248b18023112218640c180a92416193c438873f24f61512011d1630f1e0e1c43e838f0112220c4438027003a008c00a83e308860b1c1668da91b960ec46e74883943a220c0c580a90c9a1c742109136943b0b2c16685bb082a10f443c43878a5e0b24165809d070d26fe184801d058e005402d89bf138a36bc1dc8d4c938b0ed41d88d40937f0b1c1668d491bb20efc6d549bd823e49324dbc5ad238e185c2b787052795261e2af83a6929b253450a49558022003c09e812a92a7184c20786e692a33a647e083b91fcd25364b091891431250e26d8599186d04960928070925310c40c0898691c710b450c48df8aae160246dc23b04cd17262e48e6491b3100c22641c7a18e071a46ac43d01c9232e81a94591e3612ac78c4661872a198244ec02f057d20c6183849506b10e96049808d06a903f616482f701fa0f841d284a68907120c15f47fd85b64be416c47a988920d9a37ac59926991bce20180c88ddf0bc464241c7838e459a376c51308120d5a373d4af075918de20486368da3155c364c40307591a4610e94908ceb507488041638cea05c40ba816302d60a9c151826118f919d60b1816b02e205d433a823718f919d65df8c1b17d600c410e82a9054634148cd86790c923144033929100f118ce35a86df071e147c04491bb06c517de230867482970e3c8bd40ab83d64462053c0a7029602aa2f9c61f0d621acc3a4873b26aa16922f6c29f01e619b22e4cf3707823cf22e0c6f50e3116de2c9825904b6083c133433d867a48542004271a3c60454138459f85e2500a2aac48b1ebd154e290862508de0e548e1452d880a0e9a288cfe91d2513ee2b789e289534e749d4448981924992229c323244d0f8e43c887500510e862c592850e8a528a18cc4ed03a50b7688083ee840f04340c2922483bb16641f740b7816e081a0ddc185293901de1d0819121c217f40dd80770c06120422e81dd05ba040c14882611c410b769da83e107c6012416e80c727e6046a0eecce903ba33a48e5819108a608742be83a1088a43842fe81bb00ee0c64301845d0952122409e914b013e04b402f8309000648cc8b644a9815a4882244c21d091203241f090f101fa0a0c10a44899d0a3eac10f8eae88ef12f42588fc088a7114c01683a119d211140c890e10bfa06ec03b83192396027c096847721fa19e4324800288ef12a425e903508ee44aa242c4b5095e12e484d44778af2125c27b445399d20776222812d03b90e0e27784eb142d0c6691390cf0632123c9c441dd813e3ca479d80030c961b0c0ee853b1e721cf478b825f805e44d20eec309244e3c5c18884fd1e71075e5d6800280ef07741848ce9088a0e8404f812d08ca075c18f831904be41bc848902d095e394401782bf0d861af432586e500ee0e5c032806906d20d4c82f425f83ba075c18f90f7090210920ebc19121c233a422283a103ba472c24081bb08a6075c212863483af17fc642847706a20c2404f812d03ae433c27b8497074e15e41c18267043a097c7168e4b076e394a12fc0030c9219e48cd825e88ef12341cf81d688a710947f743db805a30aa12fcf3d04be3cca1cfc495091a13da1c1ce211e123fbc7ec8fbd1f923f44034850706d60e7a180c49b092613da16ec0ad02f1077667484450322438430183a12396117491380ad09fa078ca1881dc83c70a442be41dd83ba078ca1d82dd09d6170216ec53b20e1097e16e839b16e1078e849902b076e41fa0eec4fd160a2cb450b8b3309de0e6c83f41bb83ee06ea0e3d0f10b0506ee0c8805709fa00dc01c8011001e43842ff85fd19d2111424083a12396027c0e381dd2566078c1c18357091a) (ReplayFast.packedGroup 6 0x16bc14e82c9059a03a401183e300f622ac22b815524ca229c17386ab0a85055603d839d01d2008c45983e3115621042c684270c2e4efc3a38743276101ee07483ff004703a4459839d0c2e10543e08883004621e40c292dd277d008e013801501c6105415580230f5e1284248807b0af200741638499059a05543da81cd1ce206dc3d541558942124403d857902aa0b1c166825d0a2105561ce88b3082a01ec13482c9059a1ec4525926505321f1c06d81550e5e10dc3e440e9873a22cc16482cd151622bc074926516ca4bca274c2c9059a4994074c3ed01d10e7603d88b700f610543e9839d11ca0ffe22287e4873b01ec20a87d309d222cc401829d05920b2c22a86210eca237408c84210b621c5c382872914ba0ffc28e839d06fe231a1cec39d0a1610842d8871b0e921ddc15e82c70592148c1b78b290ae60edc74a90068ecb01ec20a87d3137a10fc45b46a186be22da2d8c18708d513a616582cd0b5216d497b88dc882b1a8403d88b3082a239408a9186882b22cc03d85b10d42105430f84e8882b0b2c16685a90b6a237421b841489d322cc14e807b0b621a843b2880305920b2c166876d118e0e1c608881f07d6232446e852109d2234a3b6c45b11660a7403d86a11006147c2fc865d15662a323b2c2cb059a107c214842f11ba1d9447246a188661a823b2d24d082a05743b0c5fb08fd1a8645986170b5e15bc2e887610d6e1a8414491dd10f11a86459856f00f6185c2d785d10ebe199408a9255106916ce1f588c68b6301ec2d885af116d16c603d85b1086622da2d8c07b11660b2416688b70c2e15bc2e887570ec21a3c35b91dd004621e440481fb0f2a1fb45628b1722221e1c03d88b3116e229c30b856f08b24fd203dc8b300f6291c438841f0b6216cc35081fb10f205fc8b589bf0ec713b4a0046a18b6201ec438841f148e07ec3fb45b380f60b348568ab10f8116c603d82cd215a2ac43e0807b15621db40b48113148e0a7445988af0f2a18840c0917d158a1c8c2d8845505920b348b088e08b630b24165838d0702228a2a9c58b09d31d8c3a544498c3e13ac873407b889201ec8e5833d09d21cbc2a988788b13188ca2e45539166188c3e0842928b913a603d833d23961f0403d8449116613a4011861f083e0cf408c85b508ae0a7416482cb059a2c5c40485430d561d2c453926507d62104451817b25c5150e30f82c9059a2c5c396858b0b1a1e1c45344e9883e478c35a866501ae4642224c07b11560cf616382cb08860d7219cca8b115d01ee5b088870b8e0a7445982bd00f61dd446b8b2108aa0ce445e8387154e20543ce852103160e5423785530e2e473427284e90e5216c42d98e9486731154590829d0a3e0ce439485b10b660e2c28f87750b8e0cf4a09871d0e76063415e91cd0a8a13943f9433d851e21e219cc71722fa287c3e4407b910e0a7445982c9059a115c2da807b137e206439686ab0672213c93288cd07360cf219cc457110e206445989bf0e52194c19c80f315190cf60ac833988921f9203dc88706720cf4553807b0a3e1484406842122d6008a03dc88706720cf403d838b0b6a115c14e88b30eca108423387170e52163444884ed0fb501ee553829d11661d94422858d00f6287c3e2433d8b6a115c14e88b305920b2c16687650f361a842c6833d0e521c5c995838b07d61e6219ec51f0a421e641c38780867304642da829d03160e545fc88b308de1c5c38283950316115c2e38421067a0ffc1ce83390ee6150c2c687290a3e148445c83871021150e237871d0e761c5c1ca82bd16c61ca42a1931b0b12141c3f9c4e91d290ce623787230e2e062c16482cd06722d8c394858507ca03b4336808701121fca5b1c51f0a421fce42283870fe50ce6237871703161634394851f0a422d8c19c802296c70b2416582cd07d620325b0c887053a22cc16482cd16c622bc58b88ab0f2a1d9422a84210b6a44dc5b088a696cb16344204b63954e2d8c4514b2185920b342c5858d16412d8e22d8887053a22cc16482cd115e2c5c455876508420e2c2da88a727062d86932871717c221025a9c36b16a52d7616382cd202e0f0c8354b579d820edc7514b55876e0c2c7604b53858e0b2475983b71d3d2d2e16482cb059a3ad475c836b1d6122ce54588b28ef705ec0c1877a90070b24166858b10052d1e72d8e7904423a025a2c0f518852d060c591ac937f0b24166858b0b1a26fa464c45908ae232259ec4ed2945211616482cd108a499445c46a185920b343504ab385920b3407a80f315652ca631082c9059a16845d388038b1a2aca3f9c2c9059a200c93288108fb70b2416687f324ca1f6a441c2c9059a162c2c6888296432324932884a8297147c0a54b0f8c3a3c2a40cc51f0a4223041c38818958b02240438b0e92974954908894a88931f3422488ae91334a2ca1243dfa6d60f7a09ac17f022e04d2414c5ad0c3a1742413c16d0c251fa6185836b113a43ec6c24341a0820c2c18890468017002c36b8340894b066c25b850724d643f2074c0e90612129400e801500bd0b4654a844e81d30b4441387e911321f0441484a1004e12441638015059a03a42c080dd0bc63b2c75383b11d85209e168882711330a5c25084910b021fa601380150fd1209e16884a1004e124400a80e9104e1604562482785a2005401380e90fca)) (q (ReplayFast.packedGroup 6 0xb3407b926500f60074221844707c621043ca877b0f82115c14f80f3158a016e06b80de803b007400a805b041201ec0118027058e1f9442e828701c6091c4e280d71a99082603d833d0411091e013801501c61ef2104c0f700f60b2416582cd23960fac12340f780f60cf48e580f70412091e45187c1004e005407180d71695082603d833d07c6472c3e0811701ee229c52388c911660b24165838728060e04404879501020a840be80f50d8d03de85183e280f7082407b87d305a201ec25084910af2009c163801501c6035c5ab8b4a81ef03dc10488e507fe22da104c2cb058e082420f842706ba0f8a104c8b30ade01ec25084910af2082412e85ad048e0af4172c3e720e10af61f1807b094212442bc802310b20af401382c7002a0b34172425d894212442bc807b116615bc1048ce504ba0b4415e836f0c2e116c01382c7002a0b2416685d10eae1ca42c2858d048e49949da884107ce20f4172d077203e41ac22283b901c62d5215ec2c920850826459856f0c2e03dc01182cb059a21a44df8a9511ae16b42e8875d0e924efa07bc0f708ca13a207bc8b300f60824216839d0e361d2401180f7057a20e207bc8b300f60824216839d0e361d2407b82bd8b1a4efa07bc2cd05962a54459807b041210b41ce87190e8603dc310884b0b5a1742104c0f7116601ec16682cb004621b454a88dd08420e7438d8749165103de459862108ca0b4422d807b00460b1c16482cb059a15bc2ba85730ad623a44368803152a2374210839d0e361c7c37f82e7066e03dc42a829f04120edc1fc8ffd06de1cb2104c2cd0596008c4368a95116e01ec25084910af222cc8328b5d08ce113207bc2cd059621b454a88dd057a0b24932820b11a60e6c81f83cd1f5a0b9407b820887c7008c16582cd10ba2a54455436d87360f340a790f285a30b4416382cb06c201ec25084910af2008c45982cb059a217445b88af152a15bc216844b20ed0b4645982c905960b3412383eb0a461262123c07b004622cc013801505960b34123856f10da22dc4698a9507fe2374071944b0fa5091e03d84a1092215e401382c7002a0b3480f906b07720ec45ab907701c6120c22290a480f7091c03d8a8b00460b2c16682d080f7091c1f184a1092215e401382c7002a0b341b683f7076201ea1fbc027002a0b3484283bf01c63b221b6c027002a0b341de83b70786038c762424787c6091c25084910af20b2416582cd06da0fdc285819108fe17fc1bf852306d641141d8904a8a47008c141885e8a170db416382cb0a160d74457450b86da142c1fb89bd048e12842488579004622cc16482cb059a10b4825908506d6148ca01839505061e2a291c5b3073622f2285c2c705961a821fbc3f706db120c545824700021284248857911660b2416582cd116e22ac30b856f0b5a142c1cd88a724ca0fac42088a3053e16341b6930e8a17000445982c905960b348228cf906d6228c1f588a70a861c04936448380460b2c166850a87c7008c16582cd07c6120c285848307c6091c45982c705920b34291856f116e111447285b11ffe0dac4638aa7072a1e922d8c56f083e0eec233452389060f8c25084910af20b1c16482cb059a40248138523073616c445183eb114d16c625084910af20b1c166902707c6120c16582c92012148c1cd8445116616c42d9c8c7108a105446045b185920b2c1668aa707d61e6c1ca88cc8a4722ac45e8445154e235c1ca879c89070f8c12384a1092215e416382cb059a26f41fb90330906409a1fbc8b3058e0b2c2b786a087c7091c25084910af222cc16382c905960b341f185230b620fdc2b787d327e210a4811900307360dac2d988d287ef0b1c1669033204e0fdc3e4843327e116c625084910af2008c45982c710da219c2b784272065148e25084910af2008c45982c705920b2c1668a95192621b442f856f20110f8e01182cb059a0f8c168c2d110b90f8e25084910af222cc01382c7002a0b341f190270ade1f4c07180d71d490f8e25084910af2008c16382c905960b341f190090a46113454a885f10d22a9c1ca878a8a470b1c25084910af20f8c16582c9201222cc0138015086e12642d8839b0a461f222d8c2c7004e00543e3852381c6035c757449985920b2c16683c907d6211446393d90f890f8e12384a1092215e401188b3004e005416482cb059a15bc1dd886d152a23741cd88d307d6231c0718b52848f128424885791166009c163801505960b34123900d202a15bc1d983bb116e0f8c75080e308cf111447285b1030e2acc8d34247894212442bc802305960b34233824720b20ec41f184990a1710fc54a885c893312842488579059a0b2c123905907620f8c164903d061641842338499088a22ac44a839b07ce229a24cc4a1092215e41658247059a41641d883e3058e0d8422544158b1a4bca123c467094212442bc88b305920b2c166856f0ae60ef458583b7116e0f8c81d8445082a0c2c472889d07da1aec1e492650b621b1442a871b2206091a233c027002a0b2c1668467076e0f0c0718eb488cf12842488579004e005416582cd20b20ee40718eb6882b0b2c16683b71c750f8e16382cb059a404482b83b720c50e76310846685cf0b1c16582cd20160edc826425d8596414a0aac58d0b4103a616482cd10c6499441c407b81c645c2011c8b3073a) (ReplayFast.packedGroup 6 0x20ac19e879e866f09b414882970046002408c843f066e221445f879f0c4e18cca1243378926128c2c083390f46223c19b88c4867310b4154878d104a0e542bb9076866f18cc84e42a99506476c1c5879684f310b48ed426d83ee00220f7cf571ff2076e0e78f0e820b20b429f40df8046002408c87c30f960e2c8ed4023801207dc01140a383120ab2050c6f507dd008e01181a3001217fc0f981050142111406f40a1834a008c2fd81a3001217fc0f9816904ee07bc317862b0c2a046431d80a101461f0c3e887bb0f4e1edc3e787b308b6147c1c7829b09da076a051c009023205f405188c5111e1fec473851f071e089e276807a8147126c2498009020a13dc08c80a310f61f84445883b10ae116c28f838f09da0a7c0edc58d0b5e434a051c43302fa478c35a86af0c9e1d0c05188c302670e3c7f540a383464ec42b787dd1e8220a421b886481431e343bc87a30f421e248f1843323e64ec2011c1050012128c24980230886485c0b0948f0526181ca0340238012041418081db220a313c0d281a30c76008c397847f02be05848fe826528a608fc3d387fb24921f5a011c00903ea008c0b78301001204140ed8119083e44140d281a30552486ca29813300020994133825b04fe161429a853d0a7602843c6838f10f502860c282b328021ab4473928510d5008e004810504da0c040ed833708e604641f38437083e18ec8828c4f08ba068c13c80ed03ea0aa490d822700461e343bc85890f41008e00080a3071e028443d87c3118a008c45d42a98fc21e9c2c487f884f3046415481a5004a00840d1817923fa04ac19c82b504f2514c3eb87ef0efa0cf61c78c8a8673068c132827f28a6505a19bc1190946009400d849b08f24384198843702be058418383ad291e182c1f0426d8926126c27c826c859b10dc1ac426d82324f9c24981a3002643140ed8c99112e1f9c3c8838f2435089e0d182019a4a348a0f7c1a5034617f42ff825b02de07ca0edc01b002601620a5c189029504ce24981a3093613dc6b24105801207dc004810502661e4c08c88a11126022428f91cb116a07d430c88750fd6062490541338f260464450889301121efc0be851f03ea21d43f58627241504163c98009020a1efc004811911420e3c0be81f510ea30cc8f141058f2604644508105088e22d41c786190232228404481f51e1621d208cc09d0a5e523a082c793034a008424f81a306aa228422d851f0112041437a88a50266523c8fe860701da059c49082771152216c0c188b1053a16d408c861f283504ce0d281a30dea22940b4816f04b61614302892104ee22c4454885b0c3e03d40c1829d0b6a046488a41059142147c22d81910f2606940d1883f020a07cc0b4813308fa4c2460786150bf622d4458887504ee16340c482b327ae216a099c79307ce22944588183293a07d443a4105907e2284044845b093e00841aa819108ba0aa4012801b0bfe181c0f7927112420f9c45488a5020a03d40c1858f073605e41e681130bda1c0a06fc16102d2009400981470522039a004c0090f5a0a5c06f400981be0a4c3ff80d50012201c3ff817f0c4e0acc359873b0d5a1a8c358869d01be0a1440281150b8e0804099826f044e08a413685a90be2143425d802d00ce0b340ed88170d16432c3248731256a1a6c1ca942884031ffc1008801034a068c37a880f0012201c0bf82e78c4e0b4615986b10cae2d12166c009100e05fc31382b30d6a19948c8841f01be0b3431585e481bf002440e82d10f5a0b9c3ff83371026037c14c43378012201c08b842b12950b9e40e82d10f5a09fc4028009100e0ac60bf82b10d6a199408a91e685a3207414887d50ffe0024403881b030a15c4a2442cd85a20b9c16682910f590b9e25184930b010b4614b87ad059b0024403817f0faa159c00488072892206a083c39522d10026166833704f6201408a817b176e1954004880101e607ec3bf810701aa0b42004c2b5034a068c37a880f04aa094c2c2860b02de0024166c28f1039002640d82cd04f6201425181a5004a006c24980130b8e16bc30b82e70b9e1464144828d03f61ffc2bd80e100b20c047888e9d001235cc6f842e788b209ec402829d0eba1d5c37f8729079e147c17182e6820f060c08342cd859a0cde14687ac85cf0e1440542cd859a2074173828b0ffd0b9e09680250026087406a80e1056a069474182211cb90b4614487fe859b15bc40d40df8252037a165c52903e50b263118f0a858f175c2f385d4857b084c13b42b98a5e4fea143c3d1106509760c6838b048f147c03d4209a9462dfc1e7410b82c205a4170814681ef10a4219842f16bd03a60c0817f02fa24d206fc1a50b8609da03dc6272639009e0c291c91885008e14d811725c9007630d91b0802b0b341658023152a082407b81871166188400e8027058e0054164807b01c6220c06f846b0e36195c3a485a11eb60fb493292630f6901ee011828700f5008e10480f7030e22cc03d802310ba1ee40748ab110ce1084235871b0cae042c06d8295104503a601180f301ea03a2104c8b301ee18848d240f7803a0ce202dc45700b5037e06f8421085e1f2206fc7cd0852235a00ec2c9059a03dc03d862b01be00741f383de81bf0b2416680f724ca01ec011913b10ba0f8c420828701e61f040bd80d70852045c15c401d8592))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c98a82d1084e175422e84610bae0fb467642d18baa107c22e816502da117c1468297028e2bc422f845d16be1874066845f08ba11845a8818505a1175622f842d0842175414b828d15e9175614b84210baa45a22ebc45d08c2117c5ac839b16bd175622f8463085a0e2c5a445cf8b9e2cc42138b388b9f10b42108b348b6716cc5fd8bcd04422f4a2d9cb8718d6087c61445b185b60b64006848b060510e621c91d28b533174601436d8ebe1aac3ae86ff06d9168677e82251d15163e0c2862326f10ac69598fae8013000400487d705220a4c144827f0f4e1fec3f082b10fb916261128e828927036c92b40258b764d42004c00900021fe2004c00903be30542ba84930012077c0d28fa71e22087c74e81fd043a0094009828d01c1124e10e84a3092615fa2c0c0870a5915ee61a90d10de115ce30c878e8ad700043f5455f8c5e44122a7c52100f501460288cbe8a870e840a3411b8236051a29ec09b005114b61ca818b236d135e1c7935885d719bc17542e781b60b9a243c03b25310f2e26b9494824f0f2c09383fa802b00542434101802a040208dc015023514a600a8c268a47005493b44a7802a49a224dc01522910e8600a922a84c3005485741e1802a42c2014c0150051037e00a84a68003000412080df02b70ad4132400181be0ad400081e102b6099c360821d046e0e820f0c00101be0ad413386c1043a08dc291415b81be078415a888b0bd61ab435186b50346069442886f5119e116400482a104c200b4133821d05260a4413f80f5030a466c47387cf10d619e408a91f90c92056c04392b484c3037c0f082b50002099c0d18291046e1f3c06b8e5883c3037c15a800103460784130821d052608dc11c88530a460e8424d856f1dc90e860d281a31c06383c6fb83a11c29148e0d281a31dc63d3473a8f6d074302d497e854d25d507860d181a50dea037c15a800104ce0a4c13f81e1040b188c15786b10cfe0c6206fc2050002027c0d18e111eae0e8406f449b805a20848cd829305220a2413f867910a61ecc41d88370c92477435686a323f231a400481df03f90e860d181a51e963b7425180250926004c32486792336087c1108e6d256e3d6206fc1a31dba00b495a8f4880370d0c136400180360a4c148828904fe00040d281a304ca1bd40f080df11a2239c12ec4ed285d037e18083a10346069437a81e10c3a0abc35886ad0e9209742c2825b01da037c2c5853c81bf1a8c00482a110d61f3c0c2811501be47e212ec61d04b90e861ff81cf08cd09760048521250a21ac59e886083c30024447885711162204290861f01ff13b422c83a08003124c24d84f700360a2413f82910526087412e8001001206dc15081a501fe1dbc41d88530f6620dc42891e30c4e05fc08a852109da3e8c7118f7f1e1a1ab403381e1005a4a14321854f01dd03fe00481df034a068c24d86f504a603fc07685850a5213b429145299ed6222a291d34b111e1eec30c817b269643ac44041d98d6a19941c341b981ea3daa00dd0c3037200240db81d90035082674c81cf1cb9006e41084a3034a009400d8493002601646c38d590442087c6d192b71a7d07660dc8009036e07ec41d8627055e1ad438f801b0346004c1809453015a017c057825d03b20824426852905e220fc1c08343224e2122104c0130036017c41084a3034a009424983e710a2438403b84ed0c5603842bd8c8683b34e7c42341b9801206e40d281a30dea094c29180ed040a07ec180852d1ed620943b8888b03b22202102c1a30036124c24d801300b213dca2941d989da187c7bf8fa31c463c3410481d900ce0812291c00903be06940d1849b0a4514fe6b48d548a7b23449be88808a5b218442b80f526b621aa294c84d0716210a291c25301fe059c302827685530aa41b0450d8dea0992285cf49039e3dfa27fce11039e388a0b5c16b104d13a61f68330857b12d43f4412182420af2250c23d2351127e2af852c893316ec9d6449180022f8a241c001191911f60008b8e88cf000466f444b8002336a223c00118e90ffe0008c1287f300045dd43f7800233821f5c00119810f8e0008cd287c3000467343df800232ba1ecc00119ad025600a81df001202521e6c1811ccd0e760bd93bc81df0684077438d805a4aba1c3c17b23cd0dbe30b936e867b155c981433982fe13fa154c367087e0d62102c1a9034e081410183d884db024c86a4119834a068c07980f50fb21bd43f840eb8002317a06fc1e10c8501fe0db84ed01d5008e276854480431bd41f6400980120084011807f02320e2c3f7407f8042002403f81f70ef901fe03f8021001207d43f0407f8046062c03f40238042008c3fa40218042037c0118009023222b41c588a081bf00240fb80de84bb068ca3c40e981123c2a06fc0090042006c0d1801300b2486c27181f50046002408c88ad1142097443a4021801207d4010826d0046002408c80df0f3e1e34154877881bf09b401080230012046406f887b0f7622141c680e9085e44dc38e864d1fd5037e01080090232189ca1283390f86037c20f8632867309b4011800902320ce445f82a9885e0aa219cc627066f509435a864f031204ca010c26d0012046425184930042127c14b8291066e0d641b1841f028a16040048119034a0ce4154878d104a0e5464543398046002408c81a5117e) (q (ReplayFast.packedGroup 6 0x21260be889880b705ec02d42fb82f60bea423c17b27a5211621489b690870b0c8c544a7a7a2129a420d0c7256511b6265846c907f2b6c2b78adc907b40a481783c11d4d20ee7b4905f209241bc2878f9690733e148078f5d2002143c80c42cd859a0d82346ceed0d1a3ca2416cfb91d220f0c7f047e78fce0d82402d32d10091b2e12b93d104c1094e36581a304a5208e416882522d6208a41bc0d5131d1ede1da87b7204d03160628178848b27fc4f289ed140209144ea482d905a2b6241aca2f13fa4f6c4b3482d96724f6c4d7482ba7b62ce22fbd1710bee46343b2482781861b9a412c42d085e26ca411cadd279e2642410c3f302c51386270837880df01bc1a9481f8ee2446240ec6210aea45fc8be481b81ea2a7a40cc30f1b7d205e0c780b0902b019c30441db83b63d5a31dc02d0c75204e93c83ab0f99118e13584629023338c40847c987961f22408d2b324e60bfa252c2c309490ac615886f485cf0614173480f80de00a2406ca0d141210c44af480b832a02c2404c101082d201e0b3807104c120161538261005205e4062825a8a4b185c2c5808b0a49200e0798f6a8f972a6c890912d0f95200622e80e2836f06dc63f46d5946228040dd8a26868341041a09001061e40aa019c0331be9165601c86d485ef165417b47ff9e9e3bfc0e78fc089ff13fc702414d81da05349ab89f48ff327dc0dc8a1a8fef28644fa8a171422185c9cf47f595fe2c140dd8ac68fe725344fa47f19cfe3e6c1e08f988fdf10844e347ed9b2e36441888d9e8fd7092c13247e984c209922bcc48b092e15e23f3c35908160d9a3f2c06f02020d623eec30f1ac51f6e6e98dbd061e37ba3ecd43f04cd1f5e13285150f851f568b980b68d1b3b8478f8f230a1f143c035836b259e1a323e9c54d1e611f4650a916913e91b2e2c982568ac3407c3658ea281fb44c407e85608f9f187c2d244b9897212f4a1c8f468a2b181428a85928f9b170c9a747cb800a0c1a1a3c34721a91f2600283048f8f1dc40e245e18b1a4f8a2edc5db0bc1088e7888ef5044639723e2cd2d1a551f0e12c825b0f8308ac13347bf93e645a450447ab9e1e1eac74d47bd88c6072a3ddc24d06f11ee60cc8265049605e23dbc3bf0ec917de3b283c322e113862fb859501bd0bde17b84e08f6b030c8a845e18bc20de23d9c45111b20d823d8c7b1077e0f047e247b19f7e0f0c7fb4597877a3a5a2c9c5970b26037a3d7c10108351eb64198db88f57087c7d247a59bde36cc1868dbc8f4735dc6bc830d1b011e8626e889a8f3f010c9c9479d8986237a3cdc0d701b623b23ccd14525691e5e7048eeb00564ad23cac06f02f11e4e0808418835731140d54791897600c4986478d826212dc9b14789a5461e223c5c02d1a7a1e2601692fa8abb0e3c56443dda56a0f7432242178aba085a3c3c3891371104e289835882d7104c0b54781a8e20aca3bfc01508351df603486088ef70dac877477982020d2c03847779d22087c7cf477581f6032a291c52301611dce0c191eb01450176642805c8c53036c31493ea850f0c54143433988660ce2163c56f08660b1a3b8c04f009605e23b7d37507551db6111931e8ecb1d943b68ec9077a3a923b6c3b107663aba3b2cea91da91d7627685a28eb70d541a9851308310146534827d14b5001600280508e7b001491443cb800a0f2a2a1c0050a851cb600289528dcf001437346f1800a487a036c00500d91b1e00294308d4300146254699800a52ba337c0052955195600290dc8c27001465545d5800a3a222aec0050ab916ce002925a8187001406143a1800a0e822adc005229507c600281f088c700148aa4461800a1d6a22ec00521ad0de6002861282f300140bc43398c2e4eba177c17f05de4642168c17f294e0ce20b2c4970ab628d412d4005800a456c60f400585a212f42d9802f02ca456c95d846308ba11842d9800526520de4168830b196d16ce8ad8bc088c30b441dc82d1006611842ea91350d8619ec2d981650caa2f248cd8c288cab0b4401984610baa44d4361867b02ca4c4c5de919b183117562d98d1f262633da2d9c3c305a11186168837908ba1184231830906160c449858cb70baa340a1bcd15b19b10b46337869905a20de432a835b0b66307a345c389167d19be34c933108b9195634c865508ba1cf45f28d028cab114c22e463ba55a4cfa304d19b005a4ab2300c4cd0e4916ce0b28d09198e2f041ed8cd888bb456c5cc4177891e13da0b9d17904b505b624b857e82cb456c5cc85b3043a0b441bc816518c62fbc05e814501c105960b28d0d044a307a0b2c2d106f24504230817702e611740b2816d07da31f22d9c6010b66087c60245b38c0203340ff82d10b660de2300c1ff05a20de43008bd50b6745042d9460185a20de410e91a88be31a5405b45ed89a60c1a070c03701c1179e13b82988baf135427c45d5864e4cf222fc5091d290fa627584ef12d10b4622f82d108ba11842ea83b50bae179c2f6832107d117b695c8bee8bcf117c2ea83b505a24ae45bc45d78baa0ec41da845f05a24ae45ed45d588be4c4c16885d5192a0efc2eb45d588be4c4c16885d50baf4ae45f445d588be4c4c5e892971729117e3008609083e1794168845d08be03dc2ea8421084e27222eac45f08ba03dc4e3842d138511b6018846c85a30b4420f932085a3) (ReplayFast.packedGroup 6 0x2bc056805700aa030c19383230fee15ac037817901da1f4c27688ab10bd02de1028327064613140928293046e08ac10e805b00ae015405780ad013e071c184856b016e32142b2886a816f232c13282410fee15ac037817901da09843e9806509da02dc42b8f18840b071c05680af00ae016c10e823704ca049410284f524de17fc1c2824b25260a4c02a809f055d0e3684a8ecf1e763ec443a92fc855f1fdc2b5806f02f203b413087d300ca13b479c8e4f0c124242125c329073e0d442018ac0840b050c092c27f03ee099412082370456087405780ad013e0c240928323064e232c1b3824b114e10dc363856110ae39c410282af0a7613b44418e31071a3e22102c2051e310abe29d888308da3ab2125c3ed0249081605b8f8700ce38ba092c23700b602bc056812509ea10dc1ad824a824b08dc10e805b00ae015405780ad013e0464102812501861b1c1a58028840b0d6c14882930e5a208c3404125824a172410283b3076a3b42102cf931c96205484041259c9a3cdc7ca8815211901be080806e80b7016c133411980021f8408c8f6a818b0494014405b8522099411b822b015a071c02b8055015e07dc13f8293040a016c191832706c20f2c262856b02f20abc0808a35018a125c31884710d19016e02d821d013e3e3c8378f29102a3902340c7e902f1016e13282370456087405681c700ae015405781f704fe0a4c102805b083e0d8c460880702f204043408323064e13141578a35092e1a361d385f6855f0abc1324681838e015404f830909ea18c4062868c840b01547d783e70b32040c45d86f50c6205e4a2a816a80b70a4c13f81f704ca08ac056805700aa02bc02d8323064e0d8426288c10fee0f2c0bc8101040a0314157c83d0fad016e0e381f704fe0a4c10e80ad0702015c02a80af013e0c2434681a3036a1fac52a81790226040402d86150189016e15787a100b6162c3408a0112ba21144fd4681863213b4340874d0f9d016e5728a3d15e6266404582a100b51e8657789f915da15bc2769092855f0abc0dc86ad0d1e1ad433286b10cfe230c18c87f918fe273a346c68d107642d441c92930f4218241ed80671f15081630a85fd04b606d410288c51322422456d48c5855e1ac433f831903a606145998b3b0a7647d2102cb2d040a2b52461c9c1070e2d6a460c0010fed22fe0008f6b0fc1208e149844d02020004a2047d39ed62b6a3d0ce510a76393a3bcc7d31df11cb61b3877908991c8695e8e631d8d137e290851f12e111d607a8772879715ac40341c99e42158c7778ef0838f0f2c18e81c709ea072421b926f0bfa07dc95980af015a165413386c1046e1f64125c6c7158102de44287b9216a19cc33c86950c9201e471580b71c3107261e5831d038e49bc31585fd03ee4acc27a8057015a099c13285950d8208dc3ec87c301f61fdc000880711562b020e3c3cb063e0c74184804900b245d442a81fd0b2a099c10e82650d820a44149827f10461e8412581c903d6071c1b08367086e25540bc84750e5a2b020e3c4c50012071c390440b9e8a172c79f41c789be113c00a837908ea05e4203840b038d1ae681b90131f0e1ae475547b9910a43f21e5c26705261ee40fb863104ce099418f831d0b2a0124148822b0562050c1b08367089a0d2c1a183ca8f730c7c3dc826704ca01240fe882384561bd441181f302de49cc89248238a5e50123dcc2670b2a01240d187a12566137c0e481f703d60df442a86c105220a4c13f84c50f7218c43b2812a81bf0bcc1a280de8287099c1488293104504f60a1813d02f11efe5048a0507161efa45ec1010839071e0e392b28a2b182c28a45c589120fb2062c7a1146a50d42e283788183030406248bba1e20c7493242f785ee1ede3738765802a0de22fbc5f70eca0f043db48b99dce3bca45bce991e1a087c7d1482793aa45a44ef46c9a28e1274364416b82d6209a433c1d509d613b44eb43838706219a44bce870531217e9a1889710bd22d643d916c91674f7c33748b191f60e544ef4881a2462202457ca0307222852456d435190922ae20183a8906314243cc43cb865220c497a8409079522a6a1e8a02914f110c42d8a3480b703d402d456190ae1582452ca0f071e240243cd09f10f1228e53d838b15012286a5a89190716247a44dc9df0716276a0f8d30b186e14ac136406d80da48040f84899922e0e545404885806a221244bd343194a0efc84c4895a2a22b02449c6ed06f122461f691010de64992447c1770b7d222e8158ecd0786424a443c42f085a269a019c02f0065221601680311bf5220e78d8f47078639a2440c945071e2c8a2b2c60b0ac921ee7f1933290f350ac5814875a5d21db2438c2cd06cd05de24b817690db12c49b14787a60a1e1c4d145658c0e159226bd019216a3ca21e3c90309ae0f1a435c529070921a648083951429219e50184ed160921960178c7690c726a41c589ae90c313bc27589fe90bf40dc1e090308ba705ec06b84330ba521760c2944890b710dc23888598b8a118a42bd0b51e692156008915c907b182c12d47218b9242d441e45638e42430461a436d884e0db20b2c56302c9214e25b869a82ab188c0aa4851811a02c221cc62b0871213e310917c909b0e3c53b460f863e183a1abc40306b612341ab801f1097123c1d64463836a118a005c2c30015))) (q (q (ReplayFast.packedGroup 6 0x1d6c20b48b38d96181445e452595ba2b545698ab515b628e42d78524884b0a3421248a788c607322e6c6170b99225e0739299112d17b62f6832a8e9b181c20d409b8136488a07ec48f01f90bae16082ea824b04943a647ef8fde123c8a947d39b460ecc6cc46b98d720e543e986b8835700b40d5489781720f9244ad0a71f89126e24d82568bef17dc7f044e18bfa1382449cda31b220edc6cc452b871e2c9a179c2f30a560dfa41dc39512591ede41d87b690b321641e083b31d710e0686392b30701220e29490d490d721ac43ac02b00623822435ce61005a37f242fc85920ca0eec75d48599d8241ac1da907690af10a459a48459d96423c1dd907c8fdf4c4408f87ee907b04fc09c855a8ee300449b844858ee2121478e84ad1e311f960b483850fc920ee1c98391123d085615282148d1b040434643478052025c1a3483982c2438215bc2b70c61208e2c68a5090231bd4408481f9baa36d41888df0901f0e3c5a747e98fd224d2403c985072a23b2402c99d08522c023fbc471112504ee09d82b88feb22cc2bf438187020dfc04d94568fdf454c98884970efd1fae17183728fd30e2c1ca892e8fcf2c741c58b108a7b0e3c57145318a620de204bc0970a791f5e65890a08fa70e2c47947bf83f6099a3dcc5210a3e27323dbc915072a29d20a0cf33076e3cf209dc141027605e2298c4630a61028605082648f67132c1a6426184c2096a3d8c3d107951e862dd89868ee3121425d84b1206d164e42c9118879f4fbc1e741738b2605ca3b7c4ed22251d9608f841680430084132474d9392109c4e1472d874e4f7c1e54721a382016a35cc8f7071e26e2270c6050c161834270416b820616640b592648d1b005420e44fb8d2213ec0ea468191c628522fbcfb9076e3f5a2f0d1dd13ed1726310859c81f303e44fc459793e6282c4f38a0d0bc2257a2b2c9f51406285c1f381bb142115861858d428a274544288450f827a1142279c30b1b7d136e6a583c31bcd135e47e9169120d13163d88e8d0b2e3a7224dc16f100d11b63a2859c881b3c047748f051dba143c781440987763662203cd591b46089469f43cb8d320e9a1d4c6f30a210e360068304829723fc4f9814b14090df6231881e8123065404842cd80a60b320e4c1c91f3d0d0611e857c864b178c22842ff9e1a42d47e0416b82d605e217bc4c122f10b369ba82ff19c6136c12c409d8a5e027215ecdcd1bc60c446d6409d813a07ca15cc00d09e50abe25784b51ff109de959833084971dbc5d8420f83062872102d1010b05077616a803c83933f841108f04838f1dc42a041c39b3a172c6d041bd818208620a6c52906fd050e51683951211049607b842d0fdd016e02d82a704c904865a388b9043e08947b940b7a4f2225a04ac10324ca05e41d6840708220d7a036c36706c21024209405d89da2b3a02dc6c104ce08dc3e082650482016c03084fd015e02b404f933728da01b42ca8039199220142c285fd0c160774937805d071a51ac9bf8b1b0a764d2a036c2670f820874132805b00c213f4a3980b70dea0fbc04a84f5158222ac1b0838300d90256030826704ca1bd41f782930522087427e81f702860d9c1b087b3089a0d0c04a8811068102de133829104ca09fc10e805b00c213f40fb80af015a51cc99b824d25661faca1a8a3502f2321424a812b0fce0d541c18121016e1034203837907ca11c41a087f482430fcc03640b789fa0e0c42f4095812a1efa02dc6c100b501b679c906d2122393c1ed905c80b7099c02d81c700da09947d790e30646131445d938b10aa00240fe80b7052618c205bc1030b3202dc12d81ed03861eda05bc5990492083c9d982f6812b025479a8f14812b39c4390824a80db087402d81c7061201b41928327073e05dc0fe925d06fa02541aa812109ad025642a837d0552457c44a406d80b607f4132885506fa0024036803900b2098404a804704ca07f411591fc80db08140e3805b03fa49740ef82650482087442a837d06120ca4465812500da05341aa849d22a20a4c14880b710aa0df41aa849d22a212540fe82b904ca1314004824d037a17da0a6c06d00b6131409288cb040a071c19481fd24ba077c1328241043a2154004830904ee02dc8a883a90b6e0fd4076814d0fa613b415790b503923dac08c42af8d723c6213bc265049a07b40e1829305221fdc0de885f09da518456d93db167506f62388765089d01b602d8125038e0ca410281fd24ba099410e806d06c2232c0e3805b03fa077c132824110aa0c241b388ab016f39c442b80b70f7219cc33e824b037a4324265900484974094738406d86fa011c126836706c2016413f8473059a11c421b851312aa01b2102c05b038e092c10280390646016402381fd24ba22047b187d0824b07f409282648497016c0fe826510aa0df4004820500720b4c02c8261012a011c2db849b03e508160e383ed0651049642a837d001200dc8bb822d04c202548fe4121824242d47918f3b1e3e0af470541219e2e403c71683db20590466496838f15a502de42b8f1480b7016c133406f8f9a01bc1a88607190901be13b8121101d016e02d805700aa02bc056826500de040c45d811902f2030c407406f84ca08dc115805b00ae015405780ad038e0a4c0928205016e030c0378c850c16515412d80ed117e00a41a786c680df) (ReplayFast.packedGroup 6 0x25602a887903721c8405780ad03ee51cc18f82a702064dd416689191992059401c8094863f01540fd937f030a0c7c1c888b901e6519218fc05503f64dfc0c285eb0d62195c46b810e86230e44a2341b980aa0c440fd81b926fd0c4646983910d150bfe1c4839116990abe6a783111a8100c60188d46847708ec79684af1e2508ee25884bd2035080e313861915b906f60de8edb1db214ec76041bd837a354a0f0c21d04cd06f673586d3063e06f41b492931d5e12f401a8ec11d6649741858a55057e21ec73b41bd9d824a4c75793291d660c2c25e8035057e1aec36186c50c963b6c0de8e7726663b047008e8100af0e3c02b41bda5263abc01a84bd057e1aec8658a5503be3a048ab8e0083533a640158e22833f05a40b0814681db08ec1f98063239615f2026c833013a013445e40c983c21382062c0c5112a3fda062c0c51fca0edc7df40c5a14e0ecc7dd40c1818229b414b897881830a4c1488289133501de1fa80c880df368c1108d8680ab239402a4057805a4ad202ac05706463fbc02b85950646015403786d3061201dc7cf853b1f4501de710809f00ee027c06280c101da14ec7aa40ed80ce0b04020853b1e1a00b430483dd040620c2062c53b1f95030629d8f7e80ef3d447ee8fc709560104782947901da00b49b287b3254a01a40f3870a80af1b4c02b80c480cb468478640578da60c2404f8057033e069a02bc0671ef206f47bf4055815e02b402a80570da6027c18481a500ee16540d48065005203045d98067189106a60d3819f018b388c0628e1e834f3ee47e1853b1f81067e157923481db3c14a3c802d255a4a9203bc06f0da6027c03b8f0528f2387c7ee942d1ef101de0d2806f015e02b402a80570da6027c03b821d01da16a427f80c1005201940ed8f7f1eaa3f2c7868ff9033e142416084cd0352069c3cc807904d21914917821883b714ec0ed40ed813e03b4062895309624d940dec53b1f0103b67bf8e231e1a50cc7fc4077813e1b4c02b81a500aa02b405781bd018200a4032807701d906f61358c0319022ecca3b8c4881db3fe4712863b1e1d01de29d8e230c123c32037c0af015a015402b86d3013e4a240fb9287146a1374037821d094e019403b8795118623dc4a9863b018b14ec712407780de0a4405780ad2512015c03b8801047d01de037829303ee15e451a406f815e07dc51a84dd092e1254959928700aa515494481a3015a015c062849b0fca01bc2aa85d90bbe0df2037c0af03ee4a1c51a848b092a015c02a80ad2512125c062825301f64acca2a81a309ba126c3f29101037a01bc03b83230de2144a03bc1fb015e02b493780770bf619542f3406f837a02bc0fb9287146a137402b8055015a4a2424b80c50d9601940d1849b28aa4acc1c281fb0da6027c184863108c601bc31b835b235203b42d181d505fe13b444d45a38f56149629d88b681db3c143bb85a280df06f405781f7250e28d426e805700aa02b49448497018a122c24a825301da068c24d910128aa4acc1c281fb036a2554191836700de3dac2924955815e07dc9438a3509ba015c02a80ad2512125c06286cb00ca3e8404f8e211fde182478441bd815e07dc9438a3509ba015c02a80ad2512125c06286cb00ca122c24a825301f6440404f82970caa144c1918e211fde3c247d08608818b068c0608795018a06f23cac1a30182093c3ca802892a714ec787494d81ae036c4ac45b582f649422a9c29d0b6a115c2a9494b830a189c27787808a8f03d40bd8429120e035c2a349439af623947bb42559286095218fc31f00c125160fa805a912f3e9c4748d8e89d3225c27449298b5e24a233ad375256619d21c6c2d905b6122c1c6493b8982175a1eac3d502f12466166926490734a9c902869a86bf0d7c41c46fd87261bf2483c117238915762ae892a9207055c551489d830a498241cc3e705e22b0c41c83848e0f37541e18d468dfb060c31194a51e15054e2c585ad073649b437e86ff0e0e1cac0a990f286bf0bc42ff860b07ce4db200ac34306be490417982d3002917b62f683328da7227418f8721113a51fc31a889d063e4a4ca3f84bf2652183c17e805f006e134c3698510913b23cc949809f11d23fbc7ec8e211f7a3f2425a802f06162274361864b256a3df247bcf791c3e019c2d148f3864e13f2474c2b500b5179e11f85e691cf12841b34033910a00ca472c1fb00b514a6294834691c7061c0c28ad891c32f3ca2847898f124a92368c0c30da1237e2b7917f2721237649d838f15f903e607c89e481172c340458a4291b30fcc6f14811a566204246bc0f31551234e99a8b0891a3449c4d048c787222a0242fc5ef277d206640c8df090b3216442f47b5a122231c72743d587aa1ed2467c177243105060a08f16919b12dc87c92a491933ce429d8f3a918f231c79c43078dea49cc18348c78efa41722d1cfdf1c3e182478243e987d2257c27689a48b4313ac2d144898912440225cc5a11f6a3d1c10f8eda824b12e489540f781ee0492462c4c317ed230e7868e231ff21df47e9416d891605b2460c42f07991eee0f687ba89c313841f248bf8eee3c1245ec83303e602749fb48bb895a3d0c2598f44895b12c425684ab1e8d22e61c48aae8be713ac2f9405d90c201723f4c185030624d229ec2f10299085e3f483950a79085610a82168eb7)) (q (ReplayFast.packedGroup 6 0x6bc07293670ce5011626681c08087010c022813a888f28248b589f280f3027c034807888270ad4115850c87ff0ad43ec43f99cca0f0c79e43f7872a188448191d0877f44741df42338ab208cc2bf43eb88c6446205fc0bf0c6d054e05f815287c702fc33443e1817e4ce21efc0bf27990f6605f872a877f02fc33543b1817e190a1a3c0bf0cd90cee05f85f8861f02fc394430d8bbe17641bc43039fb63fd429d8ff281d7221c58e84331345031e18a91f6817f03ac1fb844b0606031c24880bf07620f641f18557253e0f7c1868467047a4862063c303018e0efc22540c787b20fdc1f08467061a0f7c05f830f07c60fe418184b50aae0b3c22c84550e160f4406392c3093e0fac1b0833b16560c2423884730f790c361fc8303005e0c341a343e1817e0c3c1f184bf0bc62e02187c3b90605051e21d811f0322051a181c48307b202fc94b847c81d702fc8a08446817f0fe41f083f7017e112c1ff80eb07821242075c45707c6172c181847c817f0f841fb845707c60f641ff830f09060f0c24880bf08b60fac37988ab01d60f4411083df216a0c24209445b88b610d2187c45707c604bc1f5845b1b0a1b5c33d864b08ae0f8c01692fd233630c4187849088af0edc241852507d60ecc22583d906b6115a292c45b086a0ffa22bc45308f90c3e10e812d061d10d66c286d70cf612cc3884303817e115c22a8bcb245a04b410e84350606466a1a3c3472269104e1868467094611f21a3cfe3187d0c0e33d871280e32a6c03842d7851a07f2154c495055101a603380691285095e2c594848147028c9f4837283bb055c90941b980aa07720aec3e724dd032e31584430372032c16b862b23ae17642ea40cb8526032a072c4b721f206ba065c1b90196169c221862b08f211fc883815f0afe19bc07291f707de0d8c00683e51812330a072c443037218ac065847908fe057c0ae91cb0b4e039489d9185282a0a142e383e7220e099c2bf85590ace095c18181d510464b840608a5714ca30e43b38a66860715fc2ac80630f56149445f42df83aa275444e89dc83730a4c221862b05be11e41f381b90f4217920dcd1cb00c6110c065862b08f24a540dc42df8886472c03180cb218a004418f830305be06e2181c62b26821b9a16bc32108f1088e11182d7037a0bf610f889685af08842c4426f9aa218ec69b4219822a09ba0dcd13f037a06e46a640cb85261f4c221862b098617942de8c0b22de009416b82d3091e122c89d8009230a11e423f836302ba057c0b083ef01961dac10c877104ce1cf2065c303070a1ec417e80cb068d0c0e2098017003e0c0c37383e4876b0ed442281bd07663b0a3e9d1cb0526018a39ec7d31b39059e0b3873c8fcb23c41c789a882d705ac1f640ed81da4e323eec0ed10791b4607686d08f9303b43fa472d81da1cb23ddc0ed0f7504ee076813a8a6303b429847c781da1fda0b5c0ed02d51ec607687b08a1f03b428743cb81da0f2a09ec0ed02791ef607687c88bb703b42ed47b381da1ef23ccc0ed0f8d001607680048e7b03b439e454381da150a373c0ed0dcd1bc607686f08d8f03b436346a181da1a82337c0ed0cdd1e560768c008c2703b430945d581da17522d9c0ed0b65030e07680c2874303b41d0455b81da156a22ec0ed08b90de6076837882f303b40bc477783da50d2070c0e123560154a3946cb868610fc1b142a7854e365a1eac0ed07a91a66218818123b2447c09b4357877e0d5a31ec0ed27be1a6231cc185241d017602e886113e505ee0c3817b135d18461c98389127d1836096806301ae12a42be81bc8427004410986ca867b03b41e8833c81bf037c44146038786353a2d4c4b5113d134e2e5869a86af0ef40de42a58982134c18b84f8854700b425b8838841300ec1b34175929606d43e1417180aa508a0b1d209065903b6966820901da0b7c24581750c220d5c913835b21aa4c8c9508c2d0c1a00e43018171054a0a8c2d4816308860fbc1f288e10531180e1ab8c2d041203b42d4844508760b6c16c87fd0022123c1d68c788b530824410435784122084301863c84d70b0c034863884134b3402a92d0825f0d6c1ab40ed841203b45d082a300b63202076c2a30b52016c07685a9025e2dd41e183bf175245045cd40ed84d60a8c2d4805b16f6073c09792830612058c95f80ed17360ef45d445a9980608242d4812f283231ca23bc3090945082696686d325a1071e8a681c683b71b4ca3c81db0da613fc02a9473013e3c3423b94790ffe3dfc03392351f6e43fc7d98209078625447fd870b87a24b2a104c2091cd91b2695988ac8d17011c6ab805522e9195673788f31a8118ee0988dea8c6f0a7c2c693268ac307ec56343b5908a0f041da908280b3015402c42af855e351a1e4c5611a8d0bb617683c925851806160860085d70dac28382ea8c6321e48e593988bcf4acc2a0832c806300c46af40238c3e008a1abc357219e003c00886c88b7712dc87e40fd893a03f22d1c429120d07c602a81f0863f18ac18f401d885a0072055c04b015500ce16780328aab061c3f444ab80aa2142251c6d300c1126e9e8849a81fb128c07e44238886216a1eec5ad08460fea1becbff190a16541b3431f8b76503a00ec18700390c3e01d90b685ff20646ea42cd9abe1f746ae42a79b3e0c3c6c941b9876635220b2c2ff0fcd) (ReplayFast.packedGroup 6 0x14a213ac0570d8205c402a81fb0b6e0ccc0fb8a9b05aa0b4c19882750562096c18380190c26038c8a883b505c2145213ac1fb0f82015a134c70f0661098614c8da11aea09a44184173873e05ca10ac51504c106363f7876482cf06340c5893682bf057c0b342138c3e1dba0e0c19d0c0103f62c880fc806700cc23e41af803e084a0bfc4c30b4d054e2138152823706bc03b83c30ffd03b610a825104e9030e3ee82b881270d0c1c0406580ca3c3a002c1c102fe119443c8279023e024c642826d069e51140c78005083e03b406180110172046a049c465083e05fc0e08279023e181c0498e868187063c2a18bfe8127063c43c80930186107c5ff90b30ad60e8213cc42f00f9070623287d682ff0e442108b00828705fc2bf837d01b6070450b8143145a157c0bfc143145a285c2ac82790aea05fa13cc4fd141609e44ff8627028628b41be8a3102fe04b40c881850566155c35a89090dbe285c22291d319d217ec2ff83ef0af6109c515811f003624847438ccf14420cd41ea8081105d15ee721907310da3caa1beca17028615645164279828628b413c8a0b07260e244848a17144244ec0bf93bb088a17fc1be427984f215d61488143145a27fc0ea826701b60b9c03b8a2523521b8a13cc96902fe285c0a18a2d01ae27fc313913b12120e3c5108c111456045c21488488287050c13c8a3112d215d44f8857b0b1207ec48445898cc215fe14481d48af709e40a1817e8aeb050c13c827b02fd09e6142814312d210bc13c8909226e1c8c35b8575213a27fa2bac14312d210bc13c890903ea16044e8427993e2050c4b481fb232a27fa0a1c28d02860a5c518827913fd050e232814307220e2c5058a2100aa2ffa2b4c43701960d9a2acc0cb284105fe51889ff12d2477435a8665146227fc4b4817f01ae10cc0e0918f0ab207522adc11703b1156613f89f08aaf0e4c58781570ee5149e03e843310ad07660ec91dc8a4b156c02c43a1a66e0e82289c1b503e5143e03e806309e1143606d807689e701f4278c0d700ed136625d84b720f503a641f8ab515ba03a42d782fa893f0e4c496449b82fe062447644918bb2177c3d987bb07d5064e0c992451ab5120e642809488fb2214703802b1cbd118e0c48462875b18f41d644778c222372233c0fb0e49118e30e86711051116e95984d90709058e198832d02c642ec2be85570196517a22cc5150935115e023805888ab120402d444b81ae1ae20a6c3450299010e021805888930f4418d929d00324b4c8a8405980b2017a1ebc063027601da1c6c3f300ad0dde0318c3900ed0dbe031807682f315f49ce81bc80af015c3668fec80af366c02b92931f79015e7ec8d9b0c6a51fc7e4830b1e1245b435d86c30d8a192c0bc81f514aa3d4c9998e2100ae3df20bccd9b0c6a51fc36981fd03be3f647e4830b1fde38842d48f7c81f7161c2d585690c2e0c3c983404f809e52b407d8103049e05e486f82f702ee144a127c4bf22f105e626a911709aa013c2a081cb0206077c345817921be093c86c817722a635646d18d291b4244cc7ba83b71ef5093e0bb804f09aa437c0e5824f02060904345817905ee04941b7837722a60c121bbd0df061218d42eb436f8326491477f4305860a3bfc7838ef50faa0afa182d0fd216a19cc7ce85f11f7501be0378d5882f3135402781cb049e040c10e90df02de057c467822323521bc401d821d119e03140bb9152827304e409f817882f705ec6ea422d817a08b435242e989e2353a13ac37904ea1a82145c1bb14f907e66e4836b1b7d077618a81f903ba114c3fe8ddc83f30c541e8838c83bb0c540ee87fd05b2122c16d800d060a0f447938527062a07743fe85b106d20b6424582db001a0c141e8906b07ae4d1c00793171c7e10d482682e906ee21643e385db0a1d046e0c7811a83bb0c5416d800d05b2122c18283d108a62ff43fe853b1bb501de748807703ba3a6203bcd3f00ee4a4c74640779d3634fc03b853b08ee3a6203bce5d216a39ec72e916d0d7e1ccc10e853b1d320b3c03b88530b8e46720eec53b1d3501de72e81bd0976088c28884c500ee1bcc74740778aee144403b857a838308742be869100c606f20c9c02f006a348a0bdc4f31b6905d607a938e81d3045c08a8ad7156a082c3e6407d9362258403e89ab01d221f447840e9936201f44d5858b12c251843e787510d6e17ac0fd899080fb01f44ce817b132203a44c58599020605d44b0417b851601f44ce89b1072607043a7865b0c9e05760ee949a81d301f44d8858d133a13ac22487cf11e21d4435b85eb132207e44ce89b10b1a13ac3e787450d3e1a3c88d896080fb03a44d7807d11e20fdc4d840e996ee264403e835f01d101f61b7815d0bfe1bbc03e886282bb25841b7815d10c61bbc30389b1135e05ec30f8055032611ac20f81fb13221154a2485670bc9064e39186b7213a26440c9912c86df26c422b807d135e4cac38d874912c20dbc011407d87ce057403e862f1366112c4c8445793621cfc3a0871f0d6e4cac4d7815d0c5e17ac4c841f983f225ba074c8f10c4e26a43f280e888ab061415686b50e3e26bc41291b0889706144d882ad0d621d242b7875d12c10dbe2fa94610f9e26c2145c1fb11e1070627585a103820dbc4d941c18aea0a2c4be41afa8ea3fea09dc0d701b625ea072c5070586)))) (q (q (q (ReplayFast.packedGroup 6 0xab4556894b0c4e1ac40da937b0e92231c0d081bfa6ea08ac37a41b1813e098c69782cf005e00b46e98d5f1afa20c403392070b5e04542b98608835b07ec0d5909f0fa213bc27e8dd083570244a3181fb035622a44fa89cb030a02cc2a741ab89fa07eca3183831ba2367c1c08557084a032c17441a19656285459b86271679064e2b7914282c70f5402987ed03b622a209fc05b28c5039e41b8a5e81c7018c2a480768197035c03e40238bea008a063c21d1bde34d46e2877d1ac502f60c98d9103ae34a205cc0d500f902ce27584ef028500b6092824f1195001e2d48007005a02e40598fd881732fdc24580b3007602ac05e9427057202e205ec03b027e0a4437840b985ba072a059c23700c62fdc352848b015616ca016c6cf0b52001c131805705ee00b40598231043a0c8c01d8291051209fc1499409017202f47ed8dd5018e0ecc79340c789b206b433b873309b23de42698fde817b00ec61d82b9062a033420f835b05c21144376848d08e20d5492e88a700fa080c9af80e8817300ec07180b918760ae4a048315034602f406582d308b2039c22684730846031c22e40e7886e1a3424a80c907d9032e0d190cf08a2113c24584730f2a22cc063c1eb039902f61b18fdb1012149a059c2f7005a0c5424380630d4a4b0405c85b301660fb48e584fb1fc102ce93283e50bfa18140f588a6805b08f42619107235e0c54191803b0682032c27440078b52001c01680b3118a3f82059c0b3064600b46cb40b380ae00b601682b500b63732016c3a111d2375447482b5046e00ec4628265018e058a003c5a904c602f411b84870ace0e841168529257e001c3bc8f2d1dbe3c9c79788bb1e56132c16285cb08be3baa003c063090e001c83483b320e9001e25d803b01ce02cc096848703423d848338cd11f5a38fc8328221005a4a942e581ab25da19cc9b188cd107214e400382430cfa14cc282833b037e1a4c89c41a183420ecc7b241a18a960b141d990731c86132c952867309ce3e4205ec5a9034208c405e41a18b52098c22b8f9f0ace0e840e48487034215347a88f051c3e3f747eb84cb097600b416281b10ce61c947ef85091ef1115e2d482631e0a115c0168e1e88af3e7c22b854d043a12ec0d886770e660e8498b8f511fba3f7c26584a51f9e0d6c7ed87531ef1115e6cb832300ad0e8686c83a1046e015a1d0c6cf090e46a41278fd71fc20ecc7ed42638b52098c36784570742365a22bd2931b2d098e2d484910072115c2d4826309224a4c4a294788923357c13185a91a8e077c6be8dd3092237542618c8f043e08cc6c54491844a44cc69742638b52098c94985b111d251e2131c5a909a2351c6af8d9704c616f40188dd50922087c6c54491849e35f469792b30aa219e432485b7016a12422a8d19b267e41e2248c24f1ba2374c99f867300ce08e4127819b1ba236dc16084c909ce18fc2a8803f1b9612443ce45bd806216f46cb82b525fa19cc33c86950c9216dc3b6824104c916de7b78e1b0b6e4ad22decd9704c70ad411582628b6f027c60a44d18b52365c90d84c1056a305427b942304ca13443e145b18072115a2d5c03700b116a67dc82b500b636a22d3c0672462455a2d0c84d0dba44da2cfc84b218916462168577272a007219cc85f0671162601b82b900b115fe3db88a106364972247c063091d15ee00b800f00b1152606b80db130909861308d288a7b35846f28d7f1a610d1624e83450a7905a62ee857c82c305a40b0876108310c3628f830c897f022428f8739105d093e25f824e861b187c2a2424fa22e4f1c268830d111d070627e83091b42015c190831b1b22364c25a85750d761afc399824f1ad635d4284869b0382171c2a485be8aeb097c694456b8642015a2abc23704cd0f261e183c88413082494c454387ce13d2296c2f10686324a038c08d00e114a60cd81a11df114567308dfd1d7a50b473e44b786120fbc6dc448f89f625340de42bb8826099a0ccc2bb03310e464068391273505e62e3817888fb14d49e44005800a45aa23cc2830ce9116e502838f11fd114e0e2804b08b508be117857c888f23a4479805687c703cc1f1441d84ce01da1e7c185079e4b621ecc51f0c4a494a1eac309193201841dacc9911ca3eda1d0c68b28f10e061c48b2486fb10dc23c437b806e01643ee8768869f12dca2d421b9a760f0c6b341b3932626ec0dd89b4801b4c5c0d981dd03ee2ff416c82db08a6122c247800d00224464a29821b274a01da10dc23f043609fc125926507dd0bd64579463115103f616a80fd1ecd0a6609c8768817b02f435242799e5e42d480e422789da089c15985f506f508360dd895c83e347749b491e88127107c31283910716024c0fd93e523621c8c35b82930f7e0acc1bb40f993f608344fc409383f6107c2268093088e03e41a1859e81f3288c8cf89f6812718940fd93e523621c6c39186ff0d6e03e41a1809281f3288c2f08962812707ec049940300360b8c0f8860b0c0e2a6ca11841d0756096c15680f884eb0e541ce81570a5908362d185ef02e906963a483d882e3099402b40df80aa0cc40b881fb03ee0694158825b24e617f43e5926f031e35bca208055066207dc0d282b102e249cc3e5816103f616dc19982d301be09d20d2c17100aa07ec2db805704ce0ccc16a82d306620694106827505ea) (ReplayFast.packedGroup 6 0x17ac07c895c839f00c46d041a1a8a6093c449412b8062514c09584650026027c27e839f185e0c2418d8da11b22518c4058575011a1af443886e5074a073c1cb41638062508c12c412b8062366a057d453049e368a056d1af03c601f497384f080c300c4030409581ae081a02fc3430e9a006a02ccd591b4242d429d83db1b22367c6ca835b23c9015614f83e28093004c01882f48073145c23340318da6015405688e5006202541da80490e1e016401b805f007200c43698095076a01548e088e502c6050c05989e90b1e27d204ac055238202bc4f98627030a0acc3588657012a18e44f34095812a02bc02a8a02815f01548e080af025606d41c18b05158e188c0c287808257239401881da815f239401881f7012a4a1c0ed40958062015447280ad00be1a2c01cd37507de015a018c05511ca0e3410d809506b602bc01880550b2a00e402c857b09ea11fc0f385fd190a00e486283ef091a4d4c2088358812b086c057803102260154472803900b251cc2bd91c1015a004c3cf8363012a068422284370b1204ac139823f04460ddc03b813b07122a3c0ec897e8437015491341638e1e076a056c8e500aa4704116821b03ee1b4c0b186c904760d9c1f9844507de44ec9ba81db0b2e02cc05683b4847701548e0821b0ace1b4c1c180ad07aa08f450140ad91ca1b4c10d822d015e02b419e8fb312a1058e2bd80552382086c472856700261b4c04a823b1152058c11ecb0510ba2b1a11dc87122764b5a116c8e500ad086e02a92a083cf02bc01c805900aa51cc30585ff08fe438416d83ef086e167c9a941a180aa44ec913405f83ce0684030804700be003c056945503ee1c3c1c291190906125443841a189fa06841b083a906cd068611f81a10446219c7e041a1847e079c111886704360f5412a81a113a60e4c47d81fb1006275210dc223216a3c320fcc56f140107c68ab8eea83cf004c03040e581ca387a021c0370085039636086cf1c9203941e18dfc81cb390471480e5252e34ba072ce091c92079c0728e4483cf38a49498d2e81cb098c0038dfd0f2219cc71484bb077638fc0cd83c11c8604bc71c8e470586141c072828707a2384c1d584cb2406386a072c0071bfa38a41e08e431c8e098c43a84bb077638fc0978e39033638d426480e4839f073c6c941d787da015a0e7c36b1b290736420837e839725d452481f1149906b625d834e833b4974229417ba3aa004a020c8e909b636b201ac1ad006a075c02088e91b59046e19a8360808304940e7819d036a23a432a8ddf1b6236d46d98449078236946d785a9099a010427e81770612046c1e983fe82370eac9618d890396369a01ac1ad039e06d40e48035061605ec03b851100ae046c1e184491f9905ee184817b1116128c26d417b91d2377c0e68449079205ea0e6c81f07860aba01ac1c9035a073c0eb81cd006a0d5c0fc88e909fa377c0bb831b03cd07e622384da83cf079c1e18d511a9a350c89a84cd008222d435d836b0d8a0bb46a241e7806a36fc6f98ded099a010489a88b50d7607e436282ec83af06d40d041c9839220b20e6c8e90c0637c20e4c8e90e0d06b60e488e90359072e2a682ea8393468c03b41b187f23c5a0d6c21b1ab506860d88077035a01840d041b18362046c02b83271b2106c603b83c30236015c1938da2835b01dc0ed81a19b220f0c6d1403180721492009c03104c6027c0d08d2f0026357ca168d7c802700c413181a11a5e004c0038d4703ee07ec2d4809f1ba224ec12782a5098213e42678d6d1baa36dc2638c8500821ee46af802b09760d343c5936526c6079c8e789f68343068436980310b52098c003809f035a391c79790791d7e21b425881310f1641d41ad9050835b068436980310b52098c04f81ad06b606c47228f2d0f12413a0d8c0130396004c0d8803104c6001c2d4886b19f619e432481a1035a0d6c03c41ad8da600c41318007013e06b40e48e431e5650b47c841c9802607240e5c7211e090726018800704c61b4c04f85150062001c13186d3035a098c009800710d633ec33c8649013e1d540d8c7211c3d06b604f8e451e5a41cc3c68ebc834300c413181a0806300c436982cf002606b4390947904761c3c1ea809f1c3e21947bc41ad80621b4c16780130e4206b40d8804900be00dc41641b1859e0f549418f04835b00c416781a111ce1b4c05780ad059e027c1b383610a2a1b440d683b91c7e419ca168f8c835b0ee479341a1802607ec0fb89cb13ea06141c1854e806300c41278dd11a5e357c04f8d7d097a4d9427788648063357c25e8035013e37546978dd3006235f42bb92068063374c6978d5f013e18240338d7c802701540d68d4700aa004c0d083151b99004e0d881a1059e098c02a81ad0062508c04f8dd31a5e4a9433c864925f61d546e08dcf06b604bc6e583bb1baa093c26190bb0662003c00981cb07da0724270821d2439072e02a880b28c60e941a9843925ad07260d0835b059e098c0fd882705220c920d8c0551abd068602a81ad00620c2404f85a9005a0afc361864b03421e5c73041a18b520c2485a821d034106b60d0821d035a00b42d48309013e42d470488651dd506b6167800683570b3c89484b5095e093c83c41a180aa07ec1338d96800b06ac0fd8005115e1f42002c1ad17fe01f40d581fb11c606c4a1b80051006)) (q (ReplayFast.packedGroup 6 0x9744b9405f82861b542b781bd01ae08344b2404b8e6e19ec39a864900623484009809f0a7616ec3f892b51c1900f6018809128c6204401c84fd006234843ed82cd0b7619dc39984fd00620bfca318013007a050c1c4856f144500f601882ff0fb613bc3f887531bd10016045800500960034018822b04ca01fc238827f101602340478a9b28460244a318237032a10dc0dc805f0b261dd401e8301060e00c4196835b05a6085400087a70ff64f6c3f0408b80960034132827f083e01f4101945d01d101fe018880b011e508c048946324de0ac42fe85ed00fe096a002c0310072518c0488005001a00c427e826704ca08ac40882b1096d0016018880b011e2a6c0489463002600e41c48195001a11c495f9141000a10dc04581b50f3209242c9814904fe298c4a589da8117003415d83ee80ff0bdc13b405f88e20f9c396404b84ce003201cc1fb0096017c03f808b00722b444d391e30d6a1994058841f086e2c6406b8134816300340fd804b00fe022c8e985fd0072017c58f89a715a2478c358867f0062099c1328a0d0456508c276923704b502be923800c811700340fd8031088a205c2ab819e807300c4025807f28c607dc520880b001a07ec132826709fa0a44923827f0456022c0df82b10156108c01c80af020a395484b8ed70262263a057c03104de0fa201cc04b001a00c403f81fb04ce099413f822b03ee022c15881bf101602ac211823909fa004c29d840b0a3201fc006804b006207ec133826504fe08ac0fb808b056206fc40580ab08460d8c19a84c7036a0a449238d21043a0204a318a4108ca004c04f819b0b7619cc33c86e9072e02bc4378acf146e0a8401c40af8a320a6c2f586b50d5a1b7c347837503d20b0401c8a4481170034018807f03f6012c133821d09fa004c04f83ef09ea23246f290b50a7640ac1ad87b480ff1584057807f011502be02f8b0681174f6c03e407f801a0a443df405f80be012c00681fb027d017e0258439239644ec40281fb002618c45638b010c4e035c16882ef14de0a0455d404b83f6004c025937f030a189c15686b50e3e017c1c58013003a059414b917d133d017e00981fb00964dfc0c282ad0d5a1a8c34786b50d621a74586851f02f607dc0458a43036e07a455581b500be059403f8b130092004c0fd937f05ce29d203fc1bf0dea29d40ff849280bf00c4009887903ee290c54d8b0d052e0a143c38abd0b6a03d458981bf0dea07fc3b5910b11aa2c52025c04b00622ffc4d181fb27ca2b3415686b50cca189c54d805f1346035c0fd8acd04fe0a4c55e80eb2321017e0fd8acd14ea0b4458a93dd083e017c581404b80622ffc0fd8625009601fc4c780e727d501fe0188a9b17fe427435a871f00fe01f48cf89a70a06234203fc04b279e46543148a79050a2962025c03117fe09fc149804b233e2afc8ca89a6809700c41498bff03f6263c9e78ad08093003427e803108260fc46b7403d895606e40144011802600f48ea400d801a07ec0088309071900f618880128023038c018803d001a004c2878bff1146036c03b81450092038c0188a9b007a0034009850f17fe228c06d8077031e02c40468d9d0b9e1d6c2438010807b00c40718049013e00f40318d2104c100f601e80e30062012c16982d503ee2a6ca11812d031e184c40b8283015e1c3c88c85410f32125424b8253135a042c03f40af8062027c09580030c96192439b867902c235d4a298da1015e142418b84b30a3615dc0794161806205849528da082c300c46ac412b806234a207cd193105503ce018809f1aea34a40578da100ce172c3048d9d05c21032071c21d039e00c46948d750062027c03386091ab101fe009803100fe3684009809f0a76388c7e581a90ef501fe7e9853b1fa9012e0188011802234a2024c297007a01241498377001a075c14b803103ee018c03b93a3001a038ca11805722d6107c1b3836305a60c54142867500961bbc604817f1815012e009838b009601fc2ef87c880ff45bc8848222809707544ed807f149d012614b82930a1d00f6006838c802300c404f802d1aea21946c8400d807a07dc024819500622a6c0e3870f00220a9c006847b0f320fbc23c83d6807b00440fb8049032a00c454d81c7001a202c05584950916508c3cc8253052208cc1188077060634a409883e907823fea008c00d009200c440580ab092a122ca11819503ee2a6c3cc8253011a012ca31870f0bce4e2c1d5816106b20d8c8d990b309e500360248031101602ac24a848b284606540fb8a9b0f32094c0259457038e1c3c00685e7066211c401e91b3002202f614884f2807b13740d1819500620b5421181af0a45004686780110a1e0a0c350400d809200c440580ab091607dc0ca8a9b038e1c3c006816d054e00f4018809f05b20f5c242812d017900f622283d6801b0124018880b015612542459423032a07dc54d879904a61374046804b0416129c118803d00ae108c0064049825603e40fd8143009244ec0b180f313ca28049ec895c81e717ac35886570e920764079858d151a4efc4b541d993d64f6c4ad4163a27600c440581430c3e07ec2228283033e0a4412280cd040d012602483090aca015a07cc1fb26ea058c2fe926f07de0c242b28163028617f48e993750b0a07ec89d93bb086e1b542b790b90e9e1d4438086ab0d6e) (ReplayFast.packedGroup 6 0x1666948059015734a403b8da300ce36446d08d59080e0f6c6ca812f0811019e6d082cf00ce368c0e080ee80cf34a46ba80671b22159c4498d59015604dc0ef80ff04f6092c03790b50c120e4c6cb40ab9b2234a4077824f009e13546d180ab078601dc6ba813703be03fc2a08289053104de8ab913321961cc42bb885281df367c29d8d96803300ac09b91cb0032060c0778ad515b6162c18986530df605d456b831f05261b041bb413781de2b5407a801903062b7456d858b0c2e20fc9bb41198c2e162c0ba815306da46fc37d853308d903be015811913ea2b6c0158019041e03bc0ae41198232075c09b415d958e0d7c569413786be2b1a015cad90032066c0c5938503f61c6c38e8157010a020c32b864d0212029c0158ad9033621cc43b80d1073a191a074c0e9026e275410781d4826f03a45318137072a08545348a5f14c20d7c6088a6514ce075430f858b02ba472c53685ad084e054c9ce836d290105764bc8a63026e085452f80e9072a29a41af8a6514c2304453381d502fa162c06b80f502ea1c0c32e8108826f075409b8a6907ee03a209bca6303aa04dc074835f14ca21f44ea413783aa03a452f80ef89d6187c07787410ea252a495440ef8ca219740ae4073886244dc38c8743223a1c5c3518723072a186c14e928124ea045409b85af0d5201cc2e8854d01de079c1d880850b4d086e78581571ed50106407804081b7036c2c841c18d8207020a6c48d0299054e30b8152829b12740a6421787ce522210ac39301d108361c9812a818b13148a980c48417075407580df01d24e7444e420383762a1a0fec1ed01d907ee1ca8b4108dd06762c1819c83f30c7492e41f780c604ac0bc41e9849e23a4949882c83cf0a84043834683cb142c774406980d2206c00c4001800215720f1c0012919076e000844a83b300042bf4005800a0d120ebc001093d073e0008c148397000422d4199800206620b3c00102cd03f600280fc831b00140c641c78002126a0a6c005029906fe00082d682bf00040af41b9800211da064c005019100560028014836f00042aa41af8002085a0d4c0050f5d068e00287928337000441d41958002201a0c7c0010f6d0466000811882ff00143464097800a025a0bdc001113105ce00084d682db0004452414b8002052a0b2c0011101058e00088a082c300044584151800221520a2c00110d104fe002877e826b00041e3412b80021e6a080c0050201042e0009414820b000449e40ff800207f207cc0010f0903de000878281e7000448840eb8002248a074c0011225039e000891481c7000448740df8002246a060c001123d02c60008904815f0004480409f800223ea049c00111d5024600088fc811f0004493408d80022432045c001125d01fe000892a80f3000447f40718002251a034c0011281017e00089168097000447640498002242a020c00112ad00f60008924807300044774031800223e2016c001126100a600089348043000449b401b800223d200cc0011259004e000894e8023000449c400d80022522005c001123900260008932800b0024000c00d0f7e0a4400081fb0016012c00283010026130401e8366800b001400081fb00961fca000c001001a002c61784fd06121efc10e8031005a027c008801910ca42d46aa40198062027c6ad8db3102a35da008c0311a5642d46914001800207ec008800b0982004e00680312846099c132822b02e5004600686c1015e0102005c00b00964b9c006400b80620014008801b04d20014018800d00fe0044010801b056a099412681a300960adc11b8d210456004c18a945f07da07dc00c812f08a21134038940303720fd420283a3005214c401f8501007234dc29d8e0d1bfe38dc71e8e171c3a066c1b5806b016a002a01ec00500be004a01cc03100d201e432290d1067e371c10e8013013e182429d8f248033012c002800d056e004403f82b504ca0934010801b062a517c1f681f7003200f413f803901f201f201ec52d06c60d2420785308073001456c862501d201f200cc00d006201fc15a826500220084002801b061209fc0fb83ed062a517c1cc81b500960adc07b85930032023c37383ad230214741b48335007200f40a1883522d607e46f6403d801a00c411b8d21000a0ad49f28013013e34cc01e82ad22d61ab41cb868f0dd631c40f2403d800a003415a93e5009600f457b8ab715f2265c30f85af022a15bc17d403d8c4a46c438b868f0e0a07a40a883fd15ea2bcc27688de8073012c0028039147e28ec9278a3c807345ac0e5401b801a0ad413283f300350086387803c8037006c3878fae803700e401887ac80230034018807f056a0994115804b28460014009841304b6182c010803900920fc400888af057a09b400d80b306b60e4484540218062003403f82b50456001404580210661022e00682b504ca012c002808b062a037c3f980311add022e006803100fe0ad4115800500420cca03fd0c30019017e0498834800b0014025c00d05261efa01ec03107aa0cb401c400583f606540188091000a474c2fe9423001a056c3e1880b0f7e08ac10e86c10102518c0578615007a150c0188a9b038e00343df81b5043a1b0413f80130062017c03f80d7037a354429d804b0fe21d4c769407f89be01fc0608999132a03fc4c6407f8bd61ab434781e912ee))) (q (q (ReplayFast.packedGroup 6 0x4e74550862d052e09f40ca815d0852154c28e85210a6a14dc1e58a3321020764843405180fa0e545498a9900a20a5c08c8aa080a301f41ca8a930b162a6430f81950852027455080510e96154c384853726e501461ca807d00a10276214858b0c3e171c1b6857d089a46fc68a847c812f0db438491bf0e92027203ec0b90056025c54280b514fa03a439784a90c1a046403e843b14fd025e05e80970176304405c802b0376260454b855b152102f605d8c11017203a42af8063005602f454e898301ae05e205ec02b017a2a5c43e89e2817b05e49ce80d70232260205dc0b900560e3c5478a7b150e02ec20f8445086e25fc4db8a88817702e41c78a870e5e06ec07440b980560e3c05c8a71151e29ec5bb83e701d252249ed897e817300ac1c9835f14de028c6088a73017203a42af8063027605e205cc3930056028c04b897b08564eac23140b583aa025c313838f072600ac5428a6f14f601f41af91dd14fa1ac435787490e86162c163939d013b14ec2ce4097871e00ac0ea8097016a522404e83e70a7650bc0ea8a97273a521a05aca7b06be0a2a04ed48907ce075431385eb0d5e1d0c0dd802b152e2a1c608939d237e2a4204bc1d50c4e0a6c1c9802b14de078c05185eb18221ab43578a730e8616b404b85370a760c3c2cd91be812f075401593ab290d01d60ea802b01d64e74a0f406d9a9e36c41e18df080d7083409d403f813a073a015c559052600ac8e5806300fa035c0cb841c80570a4c8e5862b08fe070c20f850f056a472c03e80190c4e4d7a00ac021111a22241fa806515ee0e540b3862500d62bec00a899923b210c438b87190d4644743a1802b03be01b455c86610d5224a42d786990432463c284856322ae14642e88075016a168434486870ada169c57286970e4e00fc04e8b91098e2f7a036c06b15f600840328af7072a00544cc91d90e361a7413f87cd01d24e740ff80dd045100ae0358afb0042019457b8015133210c42c08a3c802b0194015811f00d62bec010806515ee10fc21680150b420cd420b839901b60a440ea401580ca2bdc010806b15f610b489b871b0dee10fc08f8ae50686465c4f0860707320d9400a83f3059e39348468f3720b610d41e2406b80ca2bdc010806b00da26648f7844115ca0cd41ec406d8526019457b862500420e54074806d02260374460406d80d6019457b80210932140c19a8ae5085e1682035c02b00cb2b6c023c047157210dc03680650226045420c8999028e0a4410440658042060c0238ab90ad23044572851f01120e3c14e806b109a0dc436d80f5223a2bb404b821700c9025e04b8afa80d701b4010856915f63044572804715720fd44468889066a24844cc8089071e147c0c185af0c3210cc06b85d327420e1c35385170a3215b432f866300d61b6439d86410a89025e1c3899880db17ec2b48afb18222b940238ab900da2bb403283e706f90196010818315f6186428f808900c901b62fd8021011203d40108183053a44144cc843301ae04541df918e80cb2b3c9058142808f2b6c09485c3086e106c19a802118222b944268283133205f437086510265010e21b8812806f455c14481c08067015c017c323005e0d9c02188e900ee00dc0238323005e0d9c0218033064e232c0a888e9061201942d482bf0d76432c04b80b901fe01b40e240b981ca077c054821d117e49fc0b481fc815316a413c90b503e101b6017857b064601b4023836706c223a418e81f507d618bc4484097864600dc3bb802f06ce0d840a888e9063a025a032c0370eee0c8c017836706c20544474831d00ca025e0a681f9068606741c280ff146a02a4244816f0916125c1d78253017611c414480ec80cb00dc3bb8323005e0d9c0218033064e232c1b081510af623a4184806d00ca0f9c238844310e222ac230837925ae09041288223060901960178323006e0d9c1b088e9063a15ec44881db0552456201bc309006e0c8c19388cb005e0d9c021803311d21ffc15f86c30c9601dc27f947903de079429d92a71e1a035485a4037864623a41938064805f23a40d3802f07ce00dc0d581d500be21f453e4037817a030c2d5402f91d200bc0b281f901fe0a240b2817b012e00dc05c409782a2057c04b80b90272038205cc077037e02e20d5c37b0a19069e01781450286187c1f380af02da28440c181f9277203fc14489d8805f23a40d380ff06460c242d480e5005e06ac15f86bb2196077c7ef91571ef1069e144828d0a1d019618481a7250601920fdd25d01fd079e20192c3115612745c541d7a18e03fa0e1c443019507060ef80fe814701bc15a8ad10c4e081c06b8425134d003659d8019001a06140e18b270a56028c12382e309c60cbc1f381c083870d7c0e0c1bb165d05d6a458a6b01250576079839514b504c61678066825f14ec6b140ef95ce2d0c12b8b4e815b0f446ef40ab806a074a054c4dd1469021604280a880df018402c4067834e016402b832300c101666cb803b9a5236846ac8d750076367402c807702620a8c0e1853b1b4607046cf405980ce364402c90d900ad01666d0853b1b3d00ee0338d910076178c02c8d9506b602b202cc0671b2200ec26182331b0e016403b8d291b42356410f83da80b3128401dc0ab00ce364401d806f1ab2368469483db00b23654184835b262d01be10e90cd00dd) (ReplayFast.packedGroup 6 0x26e04e8992812f0064a44804b012e264c04d809da7b22a9204dc09700960064a4489930856045c8788399013643ca04bc51f0096001c00c86190122025c04dc7050eae064a04bc019291200e402585ad000e13b430c8667073243c405f803c812313b41c78263097e0206167811a8097001c0158afb0056012c1af8080811b15bc08c40818022083c573404b802221f45774007809627f4003808113f627d4043c43b005644141b381470bf60a4424380b68103012c4fe8007005628040408143003252241f3856f023227e2003c95d13ea012c4fe8081013627e41f3800713f6023404b89f7010e00ac50085ad0122022438a80ff03be050c2b7906f20e214642bc911720da139404e858710863e3a04ec04b13fa050c0158a010ade001c4fd809713ee147c048817d0c3e045c2d6878f0006021c1ef827f13d9026e00389fb009627f404b89f70a3e00ac50081530285025e040804b13fa03fc0158a010b5a021c0a181fb06be431c17189f9066a0e6c093408d8286012c4fe802b140215bc00389fb0102187c048838f13ee0d7c4fc858b012e471a003c04b13fa10dc8f6804b13fa10dc0488c1113ee0e3c043800701ae3aea043c04b13fa00ac500808708662572043c091009627f404080190306050c30f948907ce27e49dc82910005012e025828304fe0a144ae800327aa2802025c0910fbe1f8c4f6808705260a44500804b12b9021e4f680910286000c0438297140216bc2b891b8810f000c4f6814312ba04549b04081812227cc03dc39300ba13f40308dd08097045430c839508621984025402785e207ea009c0d727b6009c07a801280e74b9c01583f280bf49740824055806e3dc2012c43d24960092002c14708760632001c003000a015414680e8800b017c13182cf000a00ac2be80630391017e002802b0afa123a02ac005005615f402a81d500be01ec3588657000601cc0dd8a8d131215bc172898080ab0754001805502ae0b2203dc627284a0152039c00500be01cc03d862703aa0d7c02a818905560acc3588749273a1d7416f407b800a017c03981d506be00ac0dd8a9680e7001402a802b00e62a3c3139425150a1114319407380e629ec039800503aa017ca4483e7040501ce30e833700a9017e03782ab04cd015600280550c5e00ac075805f220a07da02ac0e903aa001401580eb00aa071c9ce80e9000a00ac07586190006089c04f4055800a03a40ea8003005617ac2f980e704160f9ca44805e8097012c06783cc809744dc38c911d031601cc069918e800b0014074804b0006476c02a400580f6001414681f512d901f606886468097001402a842d00960a3c03e404b80aa10b400280e90102041c025408180aa03a414b810701d501ee0e0828f0382015403d842d000a01f6146898880f7077c07f800500f60a34025407b80aa000c0c590ab226d001603d8055085e160403e8055085e060400184690e324474096800501e501f602a842f04f6015400191db01d101ee03e807b03ea03a402a8181000610bc23487230d6e2a0c07491dd01d501ee147807a80fb01542178275011901ee074919300a901d62c684ed0f9d01ae0178060804b0d0c2818025087a4bfc091852d2595015603580031ba6000c4ef807501fe077c13182cf00aa0c24072825f0d0a02a203ac0c1000607d403a406b800603044ef806b00eb28cc04392130c9e1cfc10981d480d707d402d800a80ab29d44ef84ef0182000c02880e901fe189c0c48f0b00f61e04040851d0a25014615a800a803b00cc02c400b80b200cc030400380060752002c12b231d000e00e8051000a037c001802b01d64e7408c800b086e1cbc105401d80a2017a002c05100be0144001802b01d600141f380e709d600742af80e9030a01d200ec06b00c605e2002c051000600ac07594890902012c9ed80e880070144060818f02f60154005842100060b3c16a82d300fa03ac2d6939d000a037c2c5839b06da0f142e686f90a761d3c2e4400582c6063c0bd82f1000a436c0648399078a170400e407d81820a5c0ca8117230d000e0bd805100fa000c3d480ea8007000c02880c100aa002c2108163031e4e7408c801d082a037c38d80e305e21bdc9ae92648007026c19a807d025a014402a800b018205ec07c80f70c3e1ea42be80eb0b5a4e7404e853b0a6a146428b80b5194e38cc1f091f1000502d61dc83dd0e0a1c5c00e409d8b5a108481c85cd07721d7c35583dc81370d840bd407d80a2030402a800b02f6187c0ca884f0e2e1c1408d8117018210840b1818f0eb20ff406f839905e249942f480e280ab01440b1817b06860d840c7816302f60d0c04d82f301820b3c16a82d302021b2c09f817f0932065420f839901d6213c9ce871b0dee0f12028c39500fa05ec0c7816300a20d0c179809b013a0b5416981010d9605fc24c848700aa2a8204ec17b0422058a02ac54902f1014603e839502c6063c0289499146614841508a990c3e015414b8aa10b5a0274529858d034a4efa04ec07d072a063c02a829715424e74028816305e2519c2cc81030b8a096c0b081b50eba52cc18c405580fa0e540288163031e5264519808705e22a640ca817d022e152402a94670b32040c2e2825b02c206d408686590631015602a8a5280a30e5403e8a93037603a41ca807d15262a6430f839b00a2)) (q (ReplayFast.packedGroup 6 0x64011802502662812012ca0d028630440c98a068047000437e8a028043050c00085eb0d6a1b7c35887490dfa006c00c802112d6257c2b781bb02aa25944ad835f27161fac4b1402180024f6c00fc143000217ac35a86df0dfa006c00c80a30daa0f9c1af817114461fac9c5401b8002006400f801b072a467c024401b803e04d400c8a2f0002061415686af0e861ad435586b10cae006c0eb8335068628a42d69143084e10041fd814f0239007e0008627043605ca00dc0010032051450a868123b50066149828f04ce000c0158297003600644b3401b80060a3c000829700360354083809280370a5c1b7401981aa015c0068076802f014407f4015851203fa009c4fd0ad60ad400980ff098245e49e381f28027099c07f81eb02de130411584f724e6056a008c00900f10036031800d037e07d4133400d801a00bc02c400d8d9e01ba004c009043a0c2403084fd016637bc6b1800d01fe077c6b8400d8612018415a805880130c2403090c300b1001e002800703ea002401583e7005e003419682e30216000431382b30d621abc3a4874300221b541e7833912c90046a2484ed040e0f0c6d8400d865a0b8c000862700260044000802b0c4e062415986b10e9200341e7856f0eba2842008c001030a01a2004c007005607d400083e70012004400980708013001c0fa80010c4e0f9c00480130312206c5964013888a0d9a004c1f507ce000400486270129002623a89c0800f07d400083e7005e00ac0ef82cf062a4974003800925ce1b3c1338d21043a0054007804100220e3c9ed89ba801f004c08580010ec6005c2c5800e802f004c00084ed071e06cc9ed80ee802700040a187f9071e004a00ac10b00020ab4359873b0d6a1b7c14d826302861b543fc830d0a3e12b4272817501f6004c4268843094a3baa009c1bb016100460098030801f004c00d4009800a04c2003c005059e1094033400583ea0c6c92e839f02ee0c8412783e7005e00240078007000a0e9c008801503d6013c09e4015a4ba10942fb81a102d9004621280c4801f0d441aa800f002e007c8a880110346001c2fd91e0802310ec003400987ce00bc1b0836710e211140f38c3b1bbd001e00086270196081a000c00100122bdc0148007003221f40138010801300240038625030e4e1438d871d0e921cec00a84ed0046169200ac009030e4e1438e864d0e36195c00a8889111a00840428af3242610840538157010609d402d8108802300a41078ae28013001c01d8395004213b4004881d00720a5c008818711bd0026003803b072a0084276819b000206bc00c8003036e237c008802500121084997846b0bde162c2c68717052a00b401e870500720bc4932839902b100ee000802915ee001c0d7801910fa009e0138aea80330004030805d09fa2362000c04300022b3c03d80208003010c030861f0086017400080cd003200ac051856f0221006602380010076010c27e805d0056001c1f78019009611146f483bd068237c2025c0630096376c1e88c7a80970edc6f888db046a31ec1029452808f010c02340018086017427e8de3008601740038001059e016427e8d4f005601b41e1822f0eba02843a881b50d060c6201dc04309fa00ec02e80011bc500ee02180608003010c0308043000e006401d800100fe00ac051842715963044564820f00c90006021805d008600ec00c80070096098c00084fd1b620d6c0eb403b800e00ec131404b9b5e30bc6f4403b8032012c00384ef00860e4c27e803b1b6237a4133835b018d012e00c804b00fa0e241c9808b1822109c004407d84c6001a02dc0d900f9012e003802b00220e4c131404789fa01746f1404380b6001c025804306d20d7c00c8c11008e2bcc003804b00860da41af80191822011c2d684270736151c4cc8191088a52240178dd92622067c363405b800e012c021836906be00646088aed008f1864276856f008e21f443f8ae903061d742d6842702221d3c3a380d901a2196c32786ab0e86043c8df8157029e03c4052826b0801011e016808d0011010e021802f07ce012c00c8007008e016c56f820f15d9016e43e8ae500ca2bcc1c785ad084e373c2a384451331011e02183e70096186400c808b005a008428f858b0ade03d40a988470012021c01c40438102001c0218adf011621f4572404380b6020400c94890096001c28f838f007200b42198043008e00242d681170b46042c38680d72305010e219802d0c3213b42c5856f0b3a0f7c3a7808f0d56471c021800880b7020400c94890096001c13182cf011200e4045802d0a3e0244199832922ce016ca3c409189c642f41b3873f086e1aac8e38008811300640038263059e0204a44804b0c320c24044899302fa0244195832903d2093c1b3843715c24c442d6811702821e3c85a40918032001c13182cf01fe459c04885ed002e026416588708123459c003860f1ec5022600c800704c60b3c040804b01120b8c8b3809709c60ccc22a94788113186419484e3023612fa040c0192912012c0038091008e2bcc0108ae5133216b41c780890856098c0408714812f147c1b985b92179024600c80070096186404b8091086e026c7d7810305f202741a5834901fa0d9a048c00901222b8204ec43706fa0d742fd82d50351026e00c948900961864003809b012200f401c93d90095) (ReplayFast.packedGroup 5 0xb000613f400e82b5084a491c212800100121b0400984e3000e00149f282ad0d6219fc0558010800f00243608013000d00160028016800f001c0d840098012000c019400980b2000e15a81e1001201ac15a8011000e00040018237047217ac358867f001a06d46b28035059e04bc131400d800e0742004c8e9000600540ef853c800f002c0078011001a0ad407f8007003e13f418d8005061249740b290b504c5001e0078007000608dc11c80191a4206b487e867321960ad407f81df0011001e15a80ff0022077c0078003046e00646908239035a43f433990cb00360a44149800d003e077416782b501fe07b40f5815b000e098c92e81b8803f0ad407f81df001e006429e400f8d9e1b0415a80ff03be003a006c00d0015006e00c801a801b003418490c3043a42d400c82370472073c69081df003e049487e86732196008200fc00d218608dc0e78293052208e4184821d216a004c0d6801f03d607b4008815b0482001c13180290032348410e90fd0ce61a5486580130046009401b853b1ee23e6c3b68e7e804b14ec0128e570eda37fa012c0230a76015470e4007862a001c15b819902d5007e00c90c3046e348410e8239002606b487e86732196073c0ef8011003714fc6b291570401003e011801f024212e40de8221026e37e2006c00b09fa073c0ef80192186087411b82391a4206b487e867321960034004c00900490036861823704720064690821d035a43f433c86490036430c0068291039e004492e8293059e0ad4131805f02b63ebc007400d839e0064006821d052208dc11c827f052634840d690fd0ce6432c013802b015a0132015c1df003200ac3e287a522ae1e8a015c1df004b42d40124027803208dc690821d047206b487e86790c9200ac00dc011039e013416782b50002006411b8d2104c600b401f852f039a06d41ad8027003500b60298412805708dc11c82b5039e0064690821d035a43f4339867d219600042f586b10e9219fc00480a3001208740ef801924ba323c015805f09da0c6403a80451b7500ae000895f13de072c0a585af04e200dc072400d801a01cc001802300320522014c0191bc9009e29d8d3704de4a9c6c1402580320082011c00b056a1f02010cd2b1b66455c6bb401f844a0bf200dc1d328de17aa00cc8e90015004600b81f5003e004400f80190036008401280ae8043000402493db0125007e010801b004e007c21d80010286008c01285eb0d5e1d0c0c98a12804f009c00d8ce90041009e00d8023000e005a012d489000e03fa011c01b028600042f586af0e861ad432786fd030a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28826 : (runProg 6 (evenMask 217) (s28826,get4 s28826 0) p28826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h12 h28 h38 h42 h44 h56 h76 h84 h86 h88 h94 h104 h106 h124
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28826 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4318,(R Z7736 u44 44),(R u1 Z3 1)⟩,⟨Z1236,(R Z5267 u84 84),Z1236,Z1236⟩,⟨Z2319,(R Z6184 u82 82),Z2319,Z2319⟩,⟨(R u127 Z3251 127),(R Z6900 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z300,Z4530,(R (R Z7835 u44 44) u118 118),Z300⟩,⟨(R u94 Z1533 94),(R Z5555 u38 38),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2505 u104 104),(R Z6482 u28 28),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3512,(R Z7081 u85 85),Z3512,Z3512⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4775 u38 38) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1813,(R Z5756 u38 38),Z1813,Z1813⟩,⟨Z2700,(R Z6679 u44 44),Z2700,Z2700⟩,⟨Z3722,(R (R Z7229 u28 28) u82 82),Z3722,Z3722⟩⟩,⟨⟨(R u15 Z762 15),Z5109,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2025 u104 104),(R Z5966 u4 4),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3016 u106 106),(R (R Z6790 u4 4) u85 85),(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨Z3992,(R (R (R Z7432 u28 28) u85 85) u118 118),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4370,(R Z7754 u44 44),(R u65 Z29 65)⟩,⟨Z1297,(R (R Z5290 u84 84) u124 124),Z1297,Z1297⟩,⟨(R u42 Z2349 42),(R Z6220 u82 82),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3270 63),(R (R (R Z6977 u28 28) u44 44) u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z357,(R Z4590 u38 38),Z357,Z357⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5583,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),(R Z6562 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3575,Z7129,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z656 79),(R Z4824 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1858,(R Z5791 u38 38),Z1858,Z1858⟩,⟨(R u63 (R u56 Z2815 56) 63),(R (R Z6713 u4 4) u70 70),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,⟨Z3763,(R (R Z7265 u82 82) u104 104),Z3763,Z3763⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5152,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2121,(R Z6018 u4 4),Z2121,Z2121⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R (R Z6827 u4 4) u28 28) u118 118),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,⟨(R Z4042 u124 124),(R (R Z7573 u28 28) u44 44),(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4436 u38 38),(R (R Z7777 u44 44) u104 104),(R u1 Z104 1)⟩,⟨Z1341,Z5465,Z1341,Z1341⟩,⟨Z2384,(R Z6287 u118 118),Z2384,Z2384⟩,⟨Z3326,(R (R (R Z7017 u44 44) u70 70) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z446 65),Z4636,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5676 u38 38),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),(R Z6603 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3639,(R Z7157 u104 104),Z3639,Z3639⟩⟩,⟨⟨Z710,(R Z4870 u38 38),Z710,Z710⟩,⟨Z1897,(R Z5826 u124 124),Z1897,Z1897⟩,⟨(R u56 (R Z2882 u24 24) 56),(R Z6738 u4 4),(R u56 (R Z2882 u24 24) 56),(R u56 (R Z2882 u24 24) 56)⟩,⟨Z3832,(R Z7289 u82 82),Z3832,Z3832⟩⟩,⟨⟨Z943,(R Z5181 u124 124),Z943,Z943⟩,⟨(R u42 Z2155 42),(R (R Z6084 u44 44) u70 70),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3164 127),(R (R Z6856 u4 4) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨(R Z4156 u38 38),(R Z7649 u28 28),(R Z4156 u38 38),(R Z4156 u38 38)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4490,(R Z7811 u44 44),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5533 u38 38),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6431 u44 44),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3452,(R (R Z7046 u82 82) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R Z506 u76 76),(R Z4716 u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1763 u106 106),Z5727,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2645,(R (R Z6647 u104 104) u118 118),Z2645,Z2645⟩,⟨Z3688,(R (R Z7183 u44 44) u82 82),Z3688,Z3688⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5064 u38 38) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z5868 u124 124),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2956 113),(R (R (R Z6759 u4 4) u44 44) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3879,(R Z7377 u104 104),Z3879,Z3879⟩⟩,⟨⟨Z1141,(R (R Z5233 u84 84) u124 124),Z1141,Z1141⟩,⟨Z2238,Z6140,Z2238,Z2238⟩,⟨(R u94 Z3219 94),(R (R Z6874 u4 4) u44 44),(R u94 Z3219 94),(R u94 Z3219 94)⟩,⟨(R Z4210 u84 84),(R (R Z7672 u28 28) u104 104),(R Z4210 u84 84),(R Z4210 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4336 u38 38),Z7740,(R u1 Z9 1)⟩,⟨Z1260,(R Z5273 u84 84),Z1260,Z1260⟩,⟨Z2329,(R Z6195 u82 82),Z2329,Z2329⟩,⟨(R u127 Z3255 127),(R (R (R Z6910 u70 70) u82 82) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4545 u124 124),Z7841,(R u15 Z309 15)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5561,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u49 Z2524 49),Z6535,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3522,Z7104,Z3522,Z3522⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u44 44),(R (R Z4782 u84 84) u124 124),(R (R u12 (R Z587 u4 4) 12) u44 44),(R (R u12 (R Z587 u4 4) 12) u44 44)⟩,⟨Z1818,Z5762,Z1818,Z1818⟩,⟨(R u49 Z2707 49),(R (R Z6684 u44 44) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3737,(R (R (R Z7233 u28 28) u44 44) u82 82),Z3737,Z3737⟩⟩,⟨⟨(R u15 Z766 15),Z5114,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u56 Z2036 56),(R Z5995 u4 4),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u63 Z3023 63),(R Z6808 u4 4),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z4002,(R (R Z7451 u85 85) u118 118),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4388 u38 38),(R Z7759 u44 44),(R u65 Z34 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5303 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u42 Z2355 42),(R Z6232 u82 82),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3274 63),(R (R Z6994 u70 70) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),(R Z4602 u38 38),(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5609,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2541,Z6566,Z2541,Z2541⟩,⟨Z3596,Z7133,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z660 79),Z4845,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1865 u104 104),(R Z5802 u38 38),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u127 Z2847 127),(R (R (R Z6719 u4 4) u28 28) u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3771,(R (R (R Z7273 u44 44) u82 82) u104 104),Z3771,Z3771⟩⟩,⟨⟨Z879,(R Z5157 u38 38),Z879,Z879⟩,⟨(R Z2131 u106 106),(R Z6026 u4 4),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3124,(R (R Z6841 u4 4) u104 104),Z3124,Z3124⟩,⟨(R Z4123 u84 84),(R Z7592 u44 44),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4450,(R (R Z7789 u44 44) u118 118),(R u65 Z118 65)⟩,⟨Z1369,Z5499,Z1369,Z1369⟩,⟨Z2394,(R (R Z6302 u28 28) u85 85),Z2394,Z2394⟩,⟨Z3378,(R (R Z7021 u70 70) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z452 65),Z4676,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5709,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),Z6616,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3649,Z7162,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z727 15),(R Z4875 u38 38),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1905,Z5831,Z1905,Z1905⟩,⟨Z2912,(R Z6742 u4 4),Z2912,Z2912⟩,⟨Z3860,(R (R Z7295 u28 28) u85 85),Z3860,Z3860⟩⟩,⟨⟨(R Z966 u84 84),Z5189,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2189,(R Z6100 u70 70),Z2189,Z2189⟩,⟨Z3188,(R Z6862 u4 4),Z3188,Z3188⟩,⟨Z4172,(R (R Z7655 u28 28) u44 44),Z4172,Z4172⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4500,(R (R Z7821 u104 104) u118 118),(R u1 Z201 1)⟩,⟨Z1447,Z5538,Z1447,Z1447⟩,⟨(R Z2476 u44 44),(R Z6444 u118 118),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3460,(R (R Z7051 u82 82) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R Z510 u106 106),(R Z4732 u124 124),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1787,Z5738,Z1787,Z1787⟩,⟨(R u56 Z2658 56),(R Z6652 u104 104),(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3694,(R (R (R Z7190 u28 28) u82 82) u85 85),Z3694,Z3694⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5071 u84 84) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1977,(R Z5907 u28 28),Z1977,Z1977⟩,⟨Z2966,(R (R Z6764 u4 4) u85 85),Z2966,Z2966⟩,⟨Z3883,(R (R Z7390 u44 44) u118 118),Z3883,Z3883⟩⟩,⟨⟨(R Z1154 u24 24),(R (R Z5238 u38 38) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6148,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u63 Z3233 63),(R Z6878 u4 4),(R u63 Z3233 63),(R u63 Z3233 63)⟩,⟨(R Z4216 u84 84),(R Z7677 u28 28),(R Z4216 u84 84),(R Z4216 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4348,Z7744,(R u65 Z21 65)⟩,⟨Z1268,(R (R Z5279 u38 38) u84 84),Z1268,Z1268⟩,⟨Z2339,(R Z6204 u82 82),Z2339,Z2339⟩,⟨(R u127 Z3261 127),(R (R Z6920 u28 28) u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4552,(R (R Z7846 u44 44) u118 118),(R u79 Z334 79)⟩,⟨(R u94 (R u86 Z1543 86) 94),Z5572,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u113 Z2528 113),Z6546,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3542,(R (R Z7111 u28 28) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R (R (R u12 (R Z591 u4 4) 12) u28 28) u44 44),Z4814,(R (R (R u12 (R Z591 u4 4) 12) u28 28) u44 44),(R (R (R u12 (R Z591 u4 4) 12) u28 28) u44 44)⟩,⟨Z1830,Z5767,Z1830,Z1830⟩,⟨(R u113 Z2738 113),(R Z6695 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3747,(R (R Z7237 u28 28) u82 82),Z3747,Z3747⟩⟩,⟨⟨(R u79 Z788 79),(R Z5139 u38 38),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u56 Z2047 56),(R (R Z6004 u4 4) u104 104),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u127 Z3056 127),(R (R Z6819 u4 4) u28 28),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z4010,(R (R Z7470 u85 85) u104 104),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4415 u124 124),Z7763,(R u1 Z43 1)⟩,⟨(R u94 Z1320 94),(R (R Z5312 u84 84) u124 124),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2364,Z6254,Z2364,Z2364⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z6999 u70 70) u118 118),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z4614 u38 38) u124 124),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R (R Z1629 u28 28) u30 30),Z5643,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u49 Z2545 49),(R Z6576 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3616,Z7139,Z3616,Z3616⟩⟩,⟨⟨Z689,Z4853,Z689,Z689⟩,⟨(R Z1869 u104 104),(R Z5807 u38 38),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2855 u120 120),(R (R (R Z6726 u4 4) u44 44) u70 70),(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3810,(R (R Z7277 u82 82) u104 104),Z3810,Z3810⟩⟩,⟨⟨Z888,(R (R Z5163 u38 38) u124 124),Z888,Z888⟩,⟨(R u42 Z2141 42),(R Z6038 u70 70),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u63 Z3137 63),(R Z6845 u4 4),(R u63 Z3137 63),(R u63 Z3137 63)⟩,⟨Z4136,(R (R Z7625 u44 44) u118 118),Z4136,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4462 u124 124),(R (R Z7801 u104 104) u118 118),(R u65 Z129 65)⟩,⟨Z1382,Z5515,Z1382,Z1382⟩,⟨(R Z2400 u106 106),(R (R Z6330 u44 44) u85 85),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3399,(R (R (R Z7029 u44 44) u70 70) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u42 (R u12 Z463 12) 42),Z4690,(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,⟨(R Z1735 u38 38),Z5716,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2622 113),(R Z6629 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3665,(R Z7166 u44 44),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z732 15),(R Z4896 u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1918,Z5853,Z1918,Z1918⟩,⟨(R u49 Z2932 49),(R (R Z6746 u4 4) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3864,(R (R Z7336 u28 28) u104 104),Z3864,Z3864⟩⟩,⟨⟨(R (R (R Z991 u4 4) u24 24) u28 28),(R (R Z5220 u84 84) u124 124),(R (R (R Z991 u4 4) u24 24) u28 28),(R (R (R Z991 u4 4) u24 24) u28 28)⟩,⟨Z2217,(R Z6112 u85 85),Z2217,Z2217⟩,⟨(R Z3200 u30 30),(R (R Z6866 u4 4) u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩,⟨Z4186,(R (R Z7662 u28 28) u44 44),Z4186,Z4186⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z4516,(R (R Z7826 u44 44) u104 104),(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1471 u30 30),Z5543,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2492,(R Z6464 u28 28),Z2492,Z2492⟩,⟨Z3467,Z7062,Z3467,Z3467⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z4759 u38 38),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1796,Z5743,Z1796,Z1796⟩,⟨Z2667,Z6660,Z2667,Z2667⟩,⟨Z3703,(R (R (R Z7200 u82 82) u85 85) u118 118),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z752 79),Z5094,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2001,Z5939,Z2001,Z2001⟩,⟨Z2978,(R (R Z6777 u4 4) u118 118),Z2978,Z2978⟩,⟨Z3931,(R Z7420 u85 85),Z3931,Z3931⟩⟩,⟨⟨Z1174,(R (R Z5256 u84 84) u124 124),Z1174,Z1174⟩,⟨(R (R Z2293 u76 76) u124 124),Z6155,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u63 Z3238 63),(R Z6882 u4 4),(R u63 Z3238 63),(R u63 Z3238 63)⟩,⟨(R Z4230 u84 84),(R (R Z7681 u28 28) u44 44),(R Z4230 u84 84),(R Z4230 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4356,(R (R Z7749 u44 44) u104 104),(R u65 Z25 65)⟩,⟨Z1286,(R (R Z5284 u38 38) u84 84),Z1286,Z1286⟩,⟨Z2344,(R Z6212 u82 82),Z2344,Z2344⟩,⟨(R u63 (R u56 Z3266 56) 63),(R Z6961 u70 70),(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4568,Z7850,(R u79 Z343 79)⟩,⟨(R u94 Z1549 94),Z5577,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2532 113),(R Z6552 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3560,(R Z7115 u28 28),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z634 15),Z4818,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1848,Z5782,Z1848,Z1848⟩,⟨(R u56 Z2764 56),(R Z6703 u118 118),(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3759,(R Z7254 u82 82),Z3759,Z3759⟩⟩,⟨⟨(R Z810 u76 76),(R Z5146 u124 124),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2083,(R (R Z6012 u4 4) u44 44),Z2083,Z2083⟩,⟨(R u127 Z3063 127),(R (R Z6823 u4 4) u28 28),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z4020,(R Z7483 u85 85),Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4424,(R Z7768 u118 118),(R u65 Z65 65)⟩,⟨(R u94 Z1327 94),(R Z5455 u38 38),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2377,(R Z6276 u44 44),Z2377,Z2377⟩,⟨Z3321,(R (R Z7009 u70 70) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z434 65),Z4628,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5661 u124 124),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2549 49),Z6587,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3620,(R Z7152 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u94 Z703 94),Z4858,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1892 u38 38),(R Z5813 u38 38),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u56 Z2870 56),(R (R Z6730 u4 4) u70 70),(R u56 Z2870 56),(R u56 Z2870 56)⟩,⟨Z3826,(R (R Z7284 u44 44) u82 82),Z3826,Z3826⟩⟩,⟨⟨Z924,Z5168,Z924,Z924⟩,⟨(R u42 Z2145 42),(R Z6067 u70 70),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3152 127),(R (R Z6851 u4 4) u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨Z4144,(R (R Z7645 u28 28) u104 104),Z4144,Z4144⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4476,Z7807,(R (R Z188 u76 76) u84 84)⟩,⟨Z1392,Z5522,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6410,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3436,(R Z7037 u82 82),Z3436,Z3436⟩⟩,⟨⟨(R u42 (R u12 Z474 12) 42),(R Z4701 u124 124),(R u42 (R u12 Z474 12) 42),(R u42 (R u12 Z474 12) 42)⟩,⟨(R Z1759 u106 106),(R Z5721 u38 38),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2633 113),(R (R Z6636 u44 44) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3680,Z7171,Z3680,Z3680⟩⟩,⟨⟨(R u15 Z737 15),(R Z5059 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1923,Z5859,Z1923,Z1923⟩,⟨(R u113 Z2947 113),(R (R (R Z6752 u4 4) u28 28) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3874,(R Z7342 u28 28),Z3874,Z3874⟩⟩,⟨⟨Z1038,(R (R Z5226 u38 38) u84 84),Z1038,Z1038⟩,⟨Z2224,Z6131,Z2224,Z2224⟩,⟨(R u94 Z3210 94),(R Z6870 u4 4),(R u94 Z3210 94),(R u94 Z3210 94)⟩,⟨(R Z4202 u84 84),(R (R (R Z7668 u28 28) u44 44) u104 104),(R Z4202 u84 84),(R Z4202 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z4520 u38 38),(R (R Z7830 u104 104) u118 118),(R (R Z270 u22 22) u38 38)⟩,⟨(R u94 Z1527 94),Z5550,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R Z2501 u104 104),(R Z6470 u28 28),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3495,(R Z7069 u85 85),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z531 15),(R Z4766 u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1800,Z5749,Z1800,Z1800⟩,⟨(R (R Z2696 u84 84) u120 120),Z6669,(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩,⟨Z3713,(R (R Z7220 u82 82) u104 104),Z3713,Z3713⟩⟩,⟨⟨(R u79 Z757 79),Z5104,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2016,(R Z5960 u4 4),Z2016,Z2016⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R Z6784 u4 4) u85 85),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,⟨Z3978,(R (R (R Z7427 u28 28) u85 85) u104 104),Z3978,Z3978⟩⟩,⟨⟨(R u88 Z1216 88),(R Z5262 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2312,(R Z6164 u118 118),Z2312,Z2312⟩,⟨(R u63 Z3247 63),(R Z6888 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩,⟨(R (R Z4246 u84 84) u124 124),(R (R Z7685 u28 28) u118 118),(R (R Z4246 u84 84) u124 124),(R (R Z4246 u84 84) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4320,Z7737,(R u1 Z4 1)⟩,⟨Z1241,(R (R Z5268 u38 38) u84 84),Z1241,Z1241⟩,⟨Z2326,(R (R Z6186 u28 28) u82 82),Z2326,Z2326⟩,⟨(R u127 Z3252 127),(R (R Z6901 u70 70) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4536,(R Z7836 u44 44),(R u15 Z302 15)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R Z5557 u38 38) u124 124),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2510 49),(R Z6483 u28 28),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3515,(R Z7095 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u79 Z557 79),(R Z4776 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1814,(R Z5757 u38 38),Z1814,Z1814⟩,⟨(R u49 Z2701 49),(R Z6680 u44 44),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3724,(R (R Z7230 u28 28) u82 82),Z3724,Z3724⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5110,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R Z2027 u104 104),(R Z5968 u4 4),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z3017 u106 106) u124 124),(R (R (R Z6791 u4 4) u85 85) u118 118),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩,⟨Z3993,(R (R Z7433 u28 28) u85 85),Z3993,Z3993⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4376,Z7755,(R u65 Z30 65)⟩,⟨Z1298,(R Z5291 u84 84),Z1298,Z1298⟩,⟨Z2351,(R Z6223 u82 82),Z2351,Z2351⟩,⟨(R u63 Z3271 63),(R (R Z6979 u28 28) u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z368,(R Z4592 u38 38),Z368,Z368⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5586 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2538 113),(R Z6563 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3589,(R Z7130 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z657 79),Z4825,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1859,(R Z5792 u38 38),Z1859,Z1859⟩,⟨(R u63 Z2823 63),(R (R (R Z6714 u4 4) u70 70) u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3764,(R (R Z7267 u44 44) u82 82),Z3764,Z3764⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5153,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2122,(R Z6019 u4 4),Z2122,Z2122⟩,⟨(R (R Z3095 u28 28) u44 44),(R (R Z6828 u4 4) u28 28),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,⟨Z4046,(R Z7575 u28 28),Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4438,(R Z7781 u104 104),(R u65 Z115 65)⟩,⟨Z1356,Z5469,Z1356,Z1356⟩,⟨Z2388,(R Z6288 u118 118),Z2388,Z2388⟩,⟨Z3327,(R (R Z7018 u70 70) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z447 65),(R Z4642 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5678 u38 38) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),Z6608,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3641,(R Z7158 u44 44),Z3641,Z3641⟩⟩,⟨⟨(R u94 Z713 94),(R Z4871 u38 38),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1899,Z5827,Z1899,Z1899⟩,⟨(R u56 (R Z2883 u24 24) 56),(R Z6739 u4 4),(R u56 (R Z2883 u24 24) 56),(R u56 (R Z2883 u24 24) 56)⟩,⟨Z3854,(R (R Z7290 u82 82) u118 118),Z3854,Z3854⟩⟩,⟨⟨Z961,Z5183,Z961,Z961⟩,⟨(R u42 Z2156 42),(R Z6088 u70 70),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3166 127),(R (R Z6858 u4 4) u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨Z4158,(R (R Z7650 u28 28) u118 118),Z4158,Z4158⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4492,Z7814,(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1443 u76 76) u124 124),Z5534,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6432 u44 44),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3455,(R Z7047 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4718,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1765,Z5728,Z1765,Z1765⟩,⟨Z2647,(R (R Z6648 u104 104) u118 118),Z2647,Z2647⟩,⟨Z3689,(R (R Z7186 u82 82) u118 118),Z3689,Z3689⟩⟩,⟨⟨(R u79 Z745 79),(R Z5065 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5883,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2958 113),(R (R Z6761 u4 4) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3880,(R (R Z7378 u44 44) u104 104),Z3880,Z3880⟩⟩,⟨⟨Z1142,(R Z5234 u84 84),Z1142,Z1142⟩,⟨Z2240,(R Z6143 u104 104),Z2240,Z2240⟩,⟨(R u94 Z3222 94),(R (R Z6875 u4 4) u44 44),(R u94 Z3222 94),(R u94 Z3222 94)⟩,⟨(R Z4211 u84 84),(R (R Z7673 u28 28) u44 44),(R Z4211 u84 84),(R Z4211 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4338,(R Z7741 u104 104),(R u1 Z18 1)⟩,⟨Z1262,(R (R Z5275 u84 84) u124 124),Z1262,Z1262⟩,⟨Z2330,(R Z6196 u82 82),Z2330,Z2330⟩,⟨(R u127 Z3257 127),(R (R (R Z6912 u44 44) u70 70) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4546 u124 124),(R Z7843 u44 44),(R u15 Z320 15)⟩,⟨(R u94 Z1539 94),Z5562,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u113 Z2525 113),Z6540,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3524,(R Z7105 u118 118),Z3524,Z3524⟩⟩,⟨⟨(R (R (R u12 Z588 12) u28 28) u44 44),(R Z4783 u84 84),(R (R (R u12 Z588 12) u28 28) u44 44),(R (R (R u12 Z588 12) u28 28) u44 44)⟩,⟨Z1819,Z5763,Z1819,Z1819⟩,⟨(R u49 Z2712 49),(R Z6687 u44 44),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3739,(R (R Z7234 u28 28) u82 82),Z3739,Z3739⟩⟩,⟨⟨(R u15 Z767 15),(R Z5118 u38 38),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u56 Z2038 56),(R Z5996 u4 4),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u63 Z3024 63),(R (R Z6811 u4 4) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z4004,(R (R Z7463 u44 44) u85 85),Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4406,(R Z7760 u44 44),(R u1 Z40 1)⟩,⟨(R u94 Z1315 94),(R (R Z5305 u84 84) u124 124),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2358,(R Z6234 u85 85),Z2358,Z2358⟩,⟨(R u127 Z3293 127),(R Z6995 u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),(R Z4604 u38 38),(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨Z1606,Z5613,Z1606,Z1606⟩,⟨(R u49 Z2542 49),Z6568,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3613,Z7134,Z3613,Z3613⟩⟩,⟨⟨Z669,Z4849,Z669,Z669⟩,⟨(R Z1866 u104 104),(R Z5803 u38 38),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u127 Z2849 127),(R (R Z6721 u4 4) u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3773,(R (R Z7274 u82 82) u104 104),Z3773,Z3773⟩⟩,⟨⟨(R Z885 u22 22),(R Z5159 u38 38),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z2133 u106 106),(R Z6027 u4 4),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3125 63),(R Z6842 u4 4),(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨(R Z4124 u84 84),Z7596,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4452,Z7793,(R u65 Z126 65)⟩,⟨Z1375,(R Z5501 u124 124),Z1375,Z1375⟩,⟨(R Z2395 u106 106),(R (R Z6304 u28 28) u85 85),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3380,(R (R Z7022 u44 44) u70 70),Z3380,Z3380⟩⟩,⟨⟨Z455,Z4678,Z455,Z455⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5712,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),Z6619,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3654,(R Z7163 u44 44),Z3654,Z3654⟩⟩,⟨⟨(R u15 Z728 15),(R Z4881 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1906,(R Z5833 u124 124),Z1906,Z1906⟩,⟨(R u49 Z2920 49),(R (R Z6743 u4 4) u44 44),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3861,(R Z7320 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5213 u38 38) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2210 u44 44),(R Z6103 u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3194,(R (R Z6863 u4 4) u104 104),Z3194,Z3194⟩,⟨Z4174,(R Z7657 u28 28),Z4174,Z4174⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4506 u124 124),(R Z7822 u104 104),(R u1 Z213 1)⟩,⟨Z1464,(R Z5540 u124 124),Z1464,Z1464⟩,⟨(R Z2477 u44 44),Z6448,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3462,(R Z7052 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4751 u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1788,Z5739,Z1788,Z1788⟩,⟨(R u56 Z2664 56),(R Z6655 u44 44),(R u56 Z2664 56),(R u56 Z2664 56)⟩,⟨Z3696,(R (R (R Z7195 u82 82) u85 85) u104 104),Z3696,Z3696⟩⟩,⟨⟨(R u79 Z749 79),(R Z5072 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1978,Z5915,Z1978,Z1978⟩,⟨(R u42 Z2968 42),(R (R Z6767 u4 4) u28 28),(R u42 Z2968 42),(R u42 Z2968 42)⟩,⟨Z3885,Z7394,Z3885,Z3885⟩⟩,⟨⟨(R u88 Z1161 88),(R Z5246 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6150 u44 44),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3234 63),(R (R Z6879 u4 4) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩,⟨(R (R Z4218 u38 38) u84 84),(R (R Z7678 u28 28) u44 44),(R (R Z4218 u38 38) u84 84),(R (R Z4218 u38 38) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4350,Z7745,(R u65 Z22 65)⟩,⟨Z1273,(R (R Z5280 u38 38) u84 84),Z1273,Z1273⟩,⟨Z2340,(R (R Z6207 u82 82) u104 104),Z2340,Z2340⟩,⟨(R u127 Z3263 127),(R (R Z6925 u70 70) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4554 u38 38),(R Z7847 u44 44),(R u79 Z335 79)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5573,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u113 Z2529 113),Z6547,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3543,(R Z7112 u28 28),Z3543,Z3543⟩⟩,⟨⟨Z618,Z4815,Z618,Z618⟩,⟨(R (R Z1844 u4 4) u44 44),Z5775,(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u113 Z2743 113),(R Z6696 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3749,(R (R Z7250 u82 82) u104 104),Z3749,Z3749⟩⟩,⟨⟨(R u79 Z792 79),Z5140,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u56 Z2049 56),(R Z6007 u4 4),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u127 Z3057 127),(R (R Z6820 u4 4) u28 28),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z4014 u38 38),(R (R Z7474 u44 44) u85 85),(R Z4014 u38 38),(R Z4014 u38 38)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4416 u124 124),Z7765,(R u1 Z44 1)⟩,⟨(R u94 Z1321 94),Z5427,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u42 Z2367 42),Z6256,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3317,(R Z7000 u70 70),Z3317,Z3317⟩⟩,⟨⟨Z406,(R (R Z4616 u38 38) u124 124),Z406,Z406⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5645 u124 124),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2546 49),Z6579,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3617,Z7144,Z3617,Z3617⟩⟩,⟨⟨(R Z692 u30 30),Z4854,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1870 u104 104),(R (R Z5809 u38 38) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u56 Z2860 56),(R (R Z6727 u4 4) u70 70),(R u56 Z2860 56),(R u56 Z2860 56)⟩,⟨Z3813,(R (R Z7278 u44 44) u82 82),Z3813,Z3813⟩⟩,⟨⟨(R Z889 u22 22),(R Z5164 u38 38),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u42 Z2142 42),(R (R Z6054 u28 28) u70 70),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u63 Z3139 63),(R (R Z6846 u4 4) u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩,⟨Z4138,Z7631,Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4466,(R Z7802 u104 104),(R u65 Z130 65)⟩,⟨Z1388,Z5517,Z1388,Z1388⟩,⟨Z2401,(R (R Z6331 u44 44) u85 85),Z2401,Z2401⟩,⟨Z3432,(R (R Z7030 u44 44) u70 70),Z3432,Z3432⟩⟩,⟨⟨(R u12 Z470 12),Z4692,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1750,(R Z5717 u38 38),Z1750,Z1750⟩,⟨(R u113 Z2623 113),(R Z6631 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3666,Z7167,Z3666,Z3666⟩⟩,⟨⟨(R u15 Z733 15),Z4897,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1919,(R Z5855 u124 124),Z1919,Z1919⟩,⟨(R u113 Z2940 113),(R Z6747 u4 4),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3866,(R (R Z7338 u28 28) u44 44),Z3866,Z3866⟩⟩,⟨⟨(R (R (R Z995 u4 4) u24 24) u28 28),(R Z5222 u84 84),(R (R (R Z995 u4 4) u24 24) u28 28),(R (R (R Z995 u4 4) u24 24) u28 28)⟩,⟨Z2218,Z6120,Z2218,Z2218⟩,⟨(R Z3201 u30 30),(R (R (R Z6867 u4 4) u104 104) u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩,⟨Z4188,(R Z7664 u28 28),Z4188,Z4188⟩⟩⟩,⟨⟨⟨Z249,(R Z4517 u38 38),(R Z7827 u104 104),Z249⟩,⟨(R u94 Z1479 94),Z5546,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2493,(R (R Z6466 u28 28) u104 104),Z2493,Z2493⟩,⟨Z3488,(R Z7063 u44 44),Z3488,Z3488⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4760,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1797,(R Z5745 u124 124),Z1797,Z1797⟩,⟨Z2671,Z6663,Z2671,Z2671⟩,⟨Z3707,(R (R Z7201 u82 82) u85 85),Z3707,Z3707⟩⟩,⟨⟨(R u79 Z753 79),Z5096,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2002,Z5943,Z2002,Z2002⟩,⟨(R u42 Z2979 42),(R Z6778 u4 4),(R u42 Z2979 42),(R u42 Z2979 42)⟩,⟨Z3950,(R Z7422 u85 85),Z3950,Z3950⟩⟩,⟨⟨(R Z1181 u85 85),(R Z5258 u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6156,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3239 63),(R (R Z6883 u4 4) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩,⟨(R Z4232 u84 84),(R Z7682 u28 28),(R Z4232 u84 84),(R Z4232 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4362 u124 124),(R Z7751 u104 104),(R u65 Z26 65)⟩,⟨Z1287,(R Z5286 u84 84),Z1287,Z1287⟩,⟨Z2345,(R (R Z6214 u44 44) u82 82),Z2345,Z2345⟩,⟨(R u63 Z3267 63),(R (R Z6964 u70 70) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4572,(R Z7852 u118 118),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5579 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2533 113),Z6555,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3561,(R (R Z7116 u28 28) u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z645 79),Z4820,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1852,(R Z5784 u124 124),Z1852,Z1852⟩,⟨(R (R Z2778 u22 22) u38 38),Z6707,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3760,(R (R Z7255 u82 82) u118 118),Z3760,Z3760⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5147,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u42 Z2084 42),(R Z6014 u4 4),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3073,(R (R (R Z6824 u4 4) u28 28) u44 44),Z3073,Z3073⟩,⟨Z4028,(R Z7487 u85 85),Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4426,Z7770,(R u65 Z70 65)⟩,⟨Z1330,Z5460,Z1330,Z1330⟩,⟨Z2378,Z6282,Z2378,Z2378⟩,⟨Z3323,(R Z7010 u70 70),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z437 65),Z4630,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u88 Z1649 88),(R Z5663 u38 38),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2550 49),Z6591,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3632,(R Z7154 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z704,(R Z4859 u38 38),Z704,Z704⟩,⟨(R Z1893 u38 38),(R (R Z5816 u38 38) u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u56 Z2871 56),(R (R Z6731 u4 4) u82 82),(R u56 Z2871 56),(R u56 Z2871 56)⟩,⟨Z3829,(R (R (R Z7285 u44 44) u82 82) u118 118),Z3829,Z3829⟩⟩,⟨⟨Z934,(R Z5170 u124 124),Z934,Z934⟩,⟨(R u42 Z2146 42),(R (R Z6075 u70 70) u104 104),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3153 127),(R Z6853 u4 4),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨Z4146,(R Z7646 u28 28),Z4146,Z4146⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4478 u38 38),(R Z7808 u44 44),(R Z189 u76 76)⟩,⟨Z1393,Z5528,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6411,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3437,(R (R Z7038 u82 82) u85 85),Z3437,Z3437⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R Z4703 u124 124),(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨(R Z1760 u106 106),(R (R Z5723 u38 38) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2634 113),(R Z6639 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3682,(R Z7172 u118 118),Z3682,Z3682⟩⟩,⟨⟨(R u15 Z741 15),(R Z5060 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1955,(R Z5862 u124 124),Z1955,Z1955⟩,⟨(R u113 Z2952 113),(R (R Z6754 u4 4) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3875,Z7356,Z3875,Z3875⟩⟩,⟨⟨(R Z1046 u22 22),(R Z5227 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2230,Z6132,Z2230,Z2230⟩,⟨(R u94 Z3213 94),(R Z6871 u4 4),(R u94 Z3213 94),(R u94 Z3213 94)⟩,⟨(R Z4204 u84 84),(R (R Z7669 u28 28) u104 104),(R Z4204 u84 84),(R Z4204 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),Z4522,(R (R Z7832 u104 104) u118 118),(R (R Z271 u22 22) u38 38)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z5551 u38 38),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R Z2502 u104 104),(R Z6472 u28 28),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3496,(R (R Z7070 u28 28) u85 85),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z550 79),(R Z4770 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1808,(R Z5752 u124 124),Z1808,Z1808⟩,⟨(R (R Z2697 u84 84) u124 124),Z6672,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3716,(R Z7224 u82 82),Z3716,Z3716⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5105,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z2019,(R (R Z5962 u4 4) u82 82),Z2019,Z2019⟩,⟨(R Z3013 u124 124),(R (R Z6785 u4 4) u85 85),(R Z3013 u124 124),(R Z3013 u124 124)⟩,⟨Z3980,(R (R Z7428 u28 28) u85 85),Z3980,Z3980⟩⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R Z5263 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2316,Z6168,Z2316,Z2316⟩,⟨(R u127 Z3248 127),(R Z6891 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩,⟨(R Z4250 u84 84),(R Z7686 u28 28),(R Z4250 u84 84),(R Z4250 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4322,Z7738,(R u1 Z7 1)⟩,⟨Z1242,(R Z5269 u84 84),Z1242,Z1242⟩,⟨Z2327,(R (R Z6188 u28 28) u82 82),Z2327,Z2327⟩,⟨(R u127 Z3253 127),(R (R (R Z6905 u28 28) u70 70) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4538,Z7839,(R u15 Z305 15)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5558 u38 38),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 Z2514 49),(R (R Z6487 u28 28) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3517,Z7097,Z3517,Z3517⟩⟩,⟨⟨(R Z562 u76 76),(R Z4778 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1815,(R (R Z5759 u38 38) u124 124),Z1815,Z1815⟩,⟨(R u49 Z2705 49),(R (R Z6682 u44 44) u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3733,(R (R (R Z7231 u28 28) u82 82) u104 104),Z3733,Z3733⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z5111,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R Z2028 u104 104),(R Z5991 u4 4),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3018,(R (R Z6792 u4 4) u85 85),Z3018,Z3018⟩,⟨Z3995,(R (R Z7448 u44 44) u85 85),Z3995,Z3995⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4378,Z7756,(R u65 Z31 65)⟩,⟨Z1308,(R (R Z5301 u84 84) u124 124),Z1308,Z1308⟩,⟨Z2352,(R (R Z6227 u82 82) u118 118),Z2352,Z2352⟩,⟨(R u63 (R u56 Z3272 56) 63),(R (R (R Z6980 u28 28) u70 70) u118 118),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z4598 u38 38),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5600,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2539 113),(R Z6564 u118 118),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3591,Z7131,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z658 79),Z4827,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1860,(R (R Z5794 u38 38) u124 124),Z1860,Z1860⟩,⟨(R u63 Z2826 63),(R (R Z6715 u4 4) u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3765,(R Z7269 u82 82),Z3765,Z3765⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5155 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2125,(R (R Z6023 u4 4) u118 118),Z2125,Z2125⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z6839 u4 4),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,⟨Z4048,(R (R Z7576 u28 28) u118 118),Z4048,Z4048⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4440,Z7786,(R u65 Z116 65)⟩,⟨(R Z1364 u28 28),(R Z5471 u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2389,Z6290,Z2389,Z2389⟩,⟨Z3372,(R (R Z7019 u70 70) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z449 65),Z4646,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5700 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6611 u44 44),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3642,Z7159,Z3642,Z3642⟩⟩,⟨⟨(R u94 Z716 94),(R Z4872 u38 38),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1900,Z5828,Z1900,Z1900⟩,⟨(R u56 (R Z2884 u24 24) 56),(R Z6740 u4 4),(R u56 (R Z2884 u24 24) 56),(R u56 (R Z2884 u24 24) 56)⟩,⟨Z3858,(R Z7291 u82 82),Z3858,Z3858⟩⟩,⟨⟨(R Z964 u84 84),(R Z5185 u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R u42 Z2157 42) u44 44),(R Z6091 u70 70),(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,⟨Z3175,(R Z6860 u4 4),Z3175,Z3175⟩,⟨Z4160,(R Z7651 u28 28),Z4160,Z4160⟩⟩⟩,⟨⟨⟨Z194,Z4494,(R Z7819 u104 104),Z194⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5536,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2454,Z6439,Z2454,Z2454⟩,⟨Z3456,(R (R Z7048 u44 44) u82 82),Z3456,Z3456⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4720,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1782,(R Z5730 u124 124),Z1782,Z1782⟩,⟨(R u56 Z2652 56),(R Z6649 u104 104),(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3690,(R Z7187 u82 82),Z3690,Z3690⟩⟩,⟨⟨(R u79 Z746 79),(R Z5067 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z5895 u85 85),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨Z2961,(R (R (R Z6762 u4 4) u82 82) u118 118),Z2961,Z2961⟩,⟨Z3881,(R Z7379 u104 104),Z3881,Z3881⟩⟩,⟨⟨(R Z1151 u24 24),(R Z5236 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2241,(R Z6144 u104 104),Z2241,Z2241⟩,⟨(R Z3224 u118 118),(R (R (R Z6876 u4 4) u44 44) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩,⟨(R Z4212 u84 84),(R Z7674 u28 28),(R Z4212 u84 84),(R Z4212 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4340,Z7742,(R u65 Z19 65)⟩,⟨Z1264,(R Z5276 u84 84),Z1264,Z1264⟩,⟨Z2331,(R Z6199 u82 82),Z2331,Z2331⟩,⟨(R u127 Z3259 127),(R (R Z6914 u70 70) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4547 u124 124),(R (R Z7844 u44 44) u118 118),(R u79 Z328 79)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5564 u124 124),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2526 113),(R Z6543 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3525,(R Z7108 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44),Z4799,(R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44)⟩,⟨Z1821,Z5764,Z1821,Z1821⟩,⟨(R u49 Z2718 49),(R Z6688 u44 44),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3741,(R (R Z7235 u28 28) u82 82),Z3741,Z3741⟩⟩,⟨⟨(R u15 Z768 15),Z5127,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2039,(R Z5999 u4 4),Z2039,Z2039⟩,⟨(R u63 Z3025 63),(R (R Z6813 u4 4) u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z4006,(R (R Z7468 u85 85) u104 104),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4413 u124 124),(R (R Z7761 u44 44) u118 118),(R u1 Z41 1)⟩,⟨Z1317,(R (R Z5308 u84 84) u124 124),Z1317,Z1317⟩,⟨(R u42 Z2360 42),Z6242,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3294 127),(R (R Z6996 u44 44) u70 70),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4606 u38 38),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R Z5621 u38 38),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u49 Z2543 49),Z6571,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3614,(R Z7135 u118 118),Z3614,Z3614⟩⟩,⟨⟨Z671,(R Z4850 u38 38),Z671,Z671⟩,⟨(R Z1867 u104 104),(R (R Z5805 u38 38) u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u127 Z2850 127),(R (R Z6722 u4 4) u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3774,(R (R Z7275 u82 82) u104 104),Z3774,Z3774⟩⟩,⟨⟨(R Z886 u22 22),(R Z5160 u38 38),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z2134 u106 106),(R Z6028 u4 4),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3127 63),(R (R Z6843 u4 4) u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨Z4130,(R Z7612 u104 104),Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4454,(R Z7797 u104 104),(R u65 Z127 65)⟩,⟨Z1376,Z5505,Z1376,Z1376⟩,⟨(R Z2397 u106 106),(R Z6310 u85 85),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3395,(R (R Z7027 u44 44) u70 70),Z3395,Z3395⟩⟩,⟨⟨Z459,Z4680,Z459,Z459⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5713,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6623 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3661,(R Z7164 u44 44),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z730 15),Z4890,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1911,Z5834,Z1911,Z1911⟩,⟨(R u49 Z2921 49),(R Z6744 u4 4),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3862,(R Z7330 u118 118),Z3862,Z3862⟩⟩,⟨⟨Z969,(R Z5214 u84 84),Z969,Z969⟩,⟨(R Z2212 u44 44),(R Z6104 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3198,(R (R (R Z6864 u4 4) u44 44) u104 104),Z3198,Z3198⟩,⟨Z4176,(R Z7659 u28 28),Z4176,Z4176⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4512,(R (R Z7824 u44 44) u104 104),(R u65 Z233 65)⟩,⟨(R Z1468 u30 30),Z5541,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2478,(R Z6454 u28 28),Z2478,Z2478⟩,⟨Z3463,(R Z7056 u28 28),Z3463,Z3463⟩⟩,⟨⟨Z512,Z4754,Z512,Z512⟩,⟨Z1789,(R Z5741 u124 124),Z1789,Z1789⟩,⟨(R u56 Z2665 56),(R Z6656 u44 44),(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3697,(R (R (R Z7197 u44 44) u82 82) u85 85),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z750 79),Z5088,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1980,Z5931,Z1980,Z1980⟩,⟨(R u42 Z2971 42),(R (R Z6772 u4 4) u104 104),(R u42 Z2971 42),(R u42 Z2971 42)⟩,⟨Z3886,(R Z7397 u118 118),Z3886,Z3886⟩⟩,⟨⟨(R u88 Z1162 88),(R Z5247 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6151 u44 44),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3235 63),(R Z6880 u4 4),(R u63 Z3235 63),(R u63 Z3235 63)⟩,⟨(R (R Z4220 u38 38) u84 84),(R (R Z7679 u28 28) u44 44),(R (R Z4220 u38 38) u84 84),(R (R Z4220 u38 38) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4352,Z7747,(R u65 Z23 65)⟩,⟨Z1282,(R (R Z5281 u38 38) u84 84),Z1282,Z1282⟩,⟨Z2342,(R (R Z6208 u82 82) u104 104),Z2342,Z2342⟩,⟨Z3264,(R Z6931 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z340 79),(R Z4556 u38 38),(R (R Z7848 u44 44) u118 118),(R u79 Z340 79)⟩,⟨(R u94 Z1545 94),(R Z5575 u124 124),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2530 113),Z6548,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3553,(R (R Z7113 u28 28) u44 44),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z621 15),Z4816,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1846,Z5779,Z1846,Z1846⟩,⟨(R (R Z2750 u85 85) u118 118),Z6697,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3756,(R Z7251 u82 82),Z3756,Z3756⟩⟩,⟨⟨(R u79 Z793 79),Z5142,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u56 Z2050 56),(R Z6008 u4 4),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u127 Z3061 127),(R (R Z6821 u4 4) u28 28),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R Z4016 u38 38),(R (R Z7479 u44 44) u85 85),(R Z4016 u38 38),(R Z4016 u38 38)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4420,(R Z7766 u118 118),(R u1 Z45 1)⟩,⟨Z1324,(R Z5429 u124 124),Z1324,Z1324⟩,⟨(R Z2372 u38 38),(R Z6266 u104 104),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3318,(R (R Z7002 u70 70) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z414 1),(R Z4618 u38 38),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5654 u38 38),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2547 49),(R Z6583 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3618,Z7146,Z3618,Z3618⟩⟩,⟨⟨(R Z694 u30 30),Z4855,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1871,(R Z5810 u38 38),Z1871,Z1871⟩,⟨(R u56 Z2862 56),(R (R Z6728 u4 4) u70 70),(R u56 Z2862 56),(R u56 Z2862 56)⟩,⟨Z3816,(R Z7282 u82 82),Z3816,Z3816⟩⟩,⟨⟨Z917,Z5166,Z917,Z917⟩,⟨(R u42 Z2143 42),(R Z6062 u70 70),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u63 Z3140 63),(R Z6847 u4 4),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z4140,(R Z7632 u118 118),Z4140,Z4140⟩⟩⟩,⟨⟨⟨Z174,Z4468,(R Z7803 u44 44),Z174⟩,⟨Z1389,(R Z5519 u124 124),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6336 u85 85),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3433,(R (R Z7034 u70 70) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u12 Z471 12),Z4694,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1751,(R Z5719 u38 38),Z1751,Z1751⟩,⟨(R u113 Z2624 113),(R Z6632 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3668,Z7169,Z3668,Z3668⟩⟩,⟨⟨(R u15 Z734 15),Z4900,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1920,Z5856,Z1920,Z1920⟩,⟨(R u113 Z2943 113),(R (R (R Z6749 u4 4) u82 82) u85 85),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3868,(R Z7340 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R (R (R Z996 u4 4) u24 24) u28 28),(R Z5224 u84 84),(R (R (R Z996 u4 4) u24 24) u28 28),(R (R (R Z996 u4 4) u24 24) u28 28)⟩,⟨Z2219,(R Z6124 u28 28),Z2219,Z2219⟩,⟨(R Z3202 u30 30),(R (R Z6868 u4 4) u104 104),(R Z3202 u30 30),(R Z3202 u30 30)⟩,⟨(R Z4194 u84 84),(R (R Z7665 u28 28) u118 118),(R Z4194 u84 84),(R Z4194 u84 84)⟩⟩⟩,⟨⟨⟨Z258,(R Z4518 u38 38),(R (R Z7828 u104 104) u118 118),Z258⟩,⟨(R u94 Z1480 94),Z5547,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2496,(R (R Z6467 u28 28) u104 104),Z2496,Z2496⟩,⟨Z3489,(R Z7066 u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4762,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1798,Z5746,Z1798,Z1798⟩,⟨(R (R Z2694 u120 120) u124 124),(R Z6667 u118 118),(R (R Z2694 u120 120) u124 124),(R (R Z2694 u120 120) u124 124)⟩,⟨Z3708,(R (R Z7215 u28 28) u82 82),Z3708,Z3708⟩⟩,⟨⟨(R u79 Z754 79),Z5098,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2003,(R Z5958 u4 4),Z2003,Z2003⟩,⟨(R u42 Z2981 42),(R (R (R Z6781 u4 4) u28 28) u85 85),(R u42 Z2981 42),(R u42 Z2981 42)⟩,⟨Z3954,(R (R Z7424 u28 28) u85 85),Z3954,Z3954⟩⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5259 u38 38) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2295,Z6159,Z2295,Z2295⟩,⟨(R u63 Z3241 63),(R (R Z6884 u70 70) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩,⟨(R Z4238 u84 84),(R (R Z7683 u28 28) u118 118),(R Z4238 u84 84),(R Z4238 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4366,(R (R Z7752 u104 104) u118 118),(R u65 Z27 65)⟩,⟨Z1288,(R Z5287 u84 84),Z1288,Z1288⟩,⟨Z2347,(R (R Z6215 u44 44) u82 82),Z2347,Z2347⟩,⟨(R u63 Z3268 63),(R Z6968 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4574,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5580,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),Z6556,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3566,(R Z7117 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z646 79),Z4821,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1853,Z5785,Z1853,Z1853⟩,⟨Z2806,(R Z6711 u118 118),Z2806,Z2806⟩,⟨Z3761,(R Z7256 u82 82),Z3761,Z3761⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5148 u38 38),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u42 Z2089 42),(R Z6015 u4 4),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R Z3092 u44 44),(R (R Z6825 u4 4) u28 28),(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨Z4032,(R Z7568 u28 28),Z4032,Z4032⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4432,Z7775,(R (R Z87 u70 70) u82 82)⟩,⟨(R u94 Z1333 94),(R Z5462 u124 124),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2382,Z6283,Z2382,Z2382⟩,⟨Z3324,(R Z7013 u70 70),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z440 65),Z4632,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1659,Z5668,Z1659,Z1659⟩,⟨(R u49 Z2551 49),(R Z6595 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3633,(R Z7155 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u94 Z707 94),(R Z4866 u124 124),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1894 u38 38),Z5823,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u56 Z2873 56),(R Z6735 u4 4),(R u56 Z2873 56),(R u56 Z2873 56)⟩,⟨Z3830,(R (R Z7286 u44 44) u82 82),Z3830,Z3830⟩⟩,⟨⟨Z939,Z5178,Z939,Z939⟩,⟨(R u42 Z2153 42),(R Z6080 u70 70),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3154 127),(R (R Z6854 u4 4) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨Z4152,(R (R Z7647 u28 28) u44 44),Z4152,Z4152⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4480 u38 38),(R Z7809 u44 44),(R Z190 u84 84)⟩,⟨Z1421,(R Z5530 u124 124),Z1421,Z1421⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6412,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3439,(R (R Z7041 u28 28) u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u42 Z478 42),Z4708,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1761,(R Z5724 u38 38),Z1761,Z1761⟩,⟨(R u113 Z2635 113),(R Z6640 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3684,(R (R Z7176 u28 28) u82 82),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z742 79),(R Z5062 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5864 u124 124),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2953 113),(R (R Z6755 u4 4) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3876,(R Z7357 u44 44),Z3876,Z3876⟩⟩,⟨⟨(R Z1048 u22 22),(R Z5229 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2236,Z6135,Z2236,Z2236⟩,⟨Z3215,(R (R Z6872 u4 4) u118 118),Z3215,Z3215⟩,⟨(R Z4206 u84 84),(R (R Z7670 u28 28) u104 104),(R Z4206 u84 84),(R Z4206 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z4524,(R Z7833 u44 44),(R (R Z272 u22 22) u38 38)⟩,⟨(R u94 Z1530 94),(R Z5553 u38 38),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2503,(R (R Z6474 u28 28) u44 44),Z2503,Z2503⟩,⟨Z3498,(R (R Z7075 u85 85) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z551 79),(R Z4773 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1809,(R Z5753 u38 38),Z1809,Z1809⟩,⟨(R (R (R Z2698 u84 84) u120 120) u124 124),(R Z6675 u44 44),(R (R (R Z2698 u84 84) u120 120) u124 124),(R (R (R Z2698 u84 84) u120 120) u124 124)⟩,⟨Z3718,(R (R Z7225 u82 82) u118 118),Z3718,Z3718⟩⟩,⟨⟨(R u15 Z760 15),(R Z5106 u38 38),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2022,(R (R Z5963 u4 4) u82 82),Z2022,Z2022⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R (R Z6786 u4 4) u85 85) u104 104),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩,⟨(R Z3982 u84 84),(R (R (R Z7429 u28 28) u44 44) u85 85),(R Z3982 u84 84),(R Z3982 u84 84)⟩⟩,⟨⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R Z5264 u84 84),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨Z2317,(R Z6170 u82 82),Z2317,Z2317⟩,⟨(R u127 Z3249 127),(R (R Z6894 u70 70) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩,⟨(R Z4251 u84 84),(R Z7734 u104 104),(R Z4251 u84 84),(R Z4251 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4326,(R Z7739 u118 118),(R u1 Z8 1)⟩,⟨Z1259,(R Z5272 u84 84),Z1259,Z1259⟩,⟨Z2328,(R Z6194 u82 82),Z2328,Z2328⟩,⟨(R u127 Z3254 127),(R (R Z6907 u70 70) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4540,(R Z7840 u118 118),(R u15 Z308 15)⟩,⟨(R u94 Z1536 94),Z5560,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2515 49),(R (R Z6488 u28 28) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3521,(R Z7100 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u28 28),(R Z4780 u84 84),(R (R u12 (R Z586 u4 4) 12) u28 28),(R (R u12 (R Z586 u4 4) 12) u28 28)⟩,⟨Z1817,(R Z5760 u38 38),Z1817,Z1817⟩,⟨(R u49 Z2706 49),(R (R Z6683 u44 44) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3735,(R (R Z7232 u28 28) u82 82),Z3735,Z3735⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R Z5113 u124 124),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z2029,(R Z5992 u4 4),Z2029,Z2029⟩,⟨(R u63 Z3019 63),(R (R Z6806 u4 4) u28 28),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z4000,(R Z7450 u85 85),Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4384,Z7758,(R u65 Z32 65)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5302 u84 84),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u42 Z2354 42),(R (R Z6228 u82 82) u118 118),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 (R u56 Z3273 56) 63),(R (R Z6981 u28 28) u70 70),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨(R (R Z376 u4 4) u24 24),(R Z4600 u38 38),(R (R Z376 u4 4) u24 24),(R (R Z376 u4 4) u24 24)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5608 u38 38),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2540 113),Z6565,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3595,(R Z7132 u44 44),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z659 79),Z4838,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1864,(R Z5795 u38 38),Z1864,Z1864⟩,⟨(R u127 Z2846 127),(R (R Z6718 u4 4) u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3769,(R (R Z7272 u82 82) u104 104),Z3769,Z3769⟩⟩,⟨⟨Z878,Z5156,Z878,Z878⟩,⟨(R Z2130 u106 106),(R (R Z6024 u4 4) u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6840 u4 4),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,⟨(R Z4122 u84 84),(R Z7577 u28 28),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4446,(R Z7788 u44 44),(R u65 Z117 65)⟩,⟨(R Z1366 u28 28),Z5484,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2390,Z6292,Z2390,Z2390⟩,⟨Z3375,(R (R (R Z7020 u70 70) u104 104) u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z450 65),Z4648,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5708 u38 38),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,(R Z6612 u44 44),Z2594,Z2594⟩,⟨Z3644,Z7160,Z3644,Z3644⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4874 u38 38) u124 124),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1901,(R Z5830 u124 124),Z1901,Z1901⟩,⟨(R u56 (R Z2885 u24 24) 56),(R (R Z6741 u4 4) u104 104),(R u56 (R Z2885 u24 24) 56),(R u56 (R Z2885 u24 24) 56)⟩,⟨Z3859,(R (R Z7292 u82 82) u118 118),Z3859,Z3859⟩⟩,⟨⟨(R Z965 u84 84),Z5186,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R u42 Z2159 42) u44 44),(R (R Z6095 u70 70) u118 118),(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨Z3177,(R (R Z6861 u4 4) u118 118),Z3177,Z3177⟩,⟨Z4168,(R (R Z7653 u28 28) u104 104),Z4168,Z4168⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4496,(R Z7820 u104 104),(R u1 Z200 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z5537,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R Z2475 u44 44),(R Z6443 u118 118),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3458,(R Z7050 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4730 u124 124),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1786,Z5731,Z1786,Z1786⟩,⟨(R u56 Z2654 56),(R Z6651 u104 104),(R u56 Z2654 56),(R u56 Z2654 56)⟩,⟨Z3691,(R (R Z7189 u82 82) u85 85),Z3691,Z3691⟩⟩,⟨⟨(R u79 Z747 79),(R Z5069 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z5903,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨Z2965,(R (R Z6763 u4 4) u82 82),Z2965,Z2965⟩,⟨Z3882,Z7387,Z3882,Z3882⟩⟩,⟨⟨(R Z1153 u24 24),(R Z5237 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2273,Z6147,Z2273,Z2273⟩,⟨(R u63 Z3232 63),(R (R Z6877 u4 4) u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩,⟨(R Z4214 u84 84),(R Z7675 u28 28),(R Z4214 u84 84),(R Z4214 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4346,(R Z7743 u44 44),(R u65 Z20 65)⟩,⟨Z1265,(R (R Z5277 u38 38) u84 84),Z1265,Z1265⟩,⟨Z2338,(R Z6200 u82 82),Z2338,Z2338⟩,⟨(R u127 Z3260 127),(R Z6919 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4550,(R Z7845 u44 44),(R u79 Z331 79)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5565,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2527 113),(R Z6544 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3536,(R Z7110 u28 28),Z3536,Z3536⟩⟩,⟨⟨(R (R (R u12 (R Z590 u4 4) 12) u28 28) u44 44),Z4813,(R (R (R u12 (R Z590 u4 4) 12) u28 28) u44 44),(R (R (R u12 (R Z590 u4 4) 12) u28 28) u44 44)⟩,⟨Z1824,(R Z5766 u124 124),Z1824,Z1824⟩,⟨(R u49 Z2719 49),Z6691,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3742,(R (R (R Z7236 u28 28) u82 82) u118 118),Z3742,Z3742⟩⟩,⟨⟨(R u79 Z786 79),Z5138,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u56 Z2040 56),(R (R Z6003 u4 4) u104 104),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u63 Z3037 63),(R Z6817 u4 4),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z4008,(R (R (R Z7469 u44 44) u85 85) u104 104),Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4414 u124 124),(R Z7762 u44 44),(R u1 Z42 1)⟩,⟨Z1318,(R Z5309 u84 84),Z1318,Z1318⟩,⟨(R u42 Z2361 42),(R Z6246 u28 28),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3300 127),(R Z6998 u70 70),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4608 u38 38),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),Z5628,(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R u49 Z2544 49),(R Z6575 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3615,Z7136,Z3615,Z3615⟩⟩,⟨⟨Z682,Z4851,Z682,Z682⟩,⟨Z1868,(R Z5806 u38 38),Z1868,Z1868⟩,⟨(R u127 Z2852 127),(R (R (R Z6724 u4 4) u70 70) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3794,(R (R (R Z7276 u82 82) u104 104) u118 118),Z3794,Z3794⟩⟩,⟨⟨(R Z887 u22 22),(R Z5161 u38 38),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2135,(R (R Z6035 u70 70) u82 82),Z2135,Z2135⟩,⟨(R u63 Z3128 63),(R Z6844 u4 4),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z4132,(R Z7617 u104 104),Z4132,Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4456,(R Z7800 u104 104),(R u65 Z128 65)⟩,⟨Z1381,Z5513,Z1381,Z1381⟩,⟨(R Z2399 u106 106),(R Z6311 u85 85),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3397,(R (R Z7028 u44 44) u70 70),Z3397,Z3397⟩⟩,⟨⟨(R u12 Z460 12),(R Z4686 u124 124),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1712,(R Z5715 u124 124),Z1712,Z1712⟩,⟨(R u113 Z2621 113),(R Z6624 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3663,(R (R Z7165 u44 44) u118 118),Z3663,Z3663⟩⟩,⟨⟨(R u15 Z731 15),Z4893,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1912,(R Z5837 u124 124),Z1912,Z1912⟩,⟨(R u49 Z2927 49),(R Z6745 u4 4),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3863,(R Z7333 u28 28),Z3863,Z3863⟩⟩,⟨⟨Z974,(R Z5216 u84 84),Z974,Z974⟩,⟨(R Z2214 u44 44),Z6106,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3199 u30 30),(R (R Z6865 u4 4) u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩,⟨(R Z4182 u124 124),(R (R Z7660 u28 28) u104 104),(R Z4182 u124 124),(R Z4182 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4515,(R (R (R Z7825 u44 44) u104 104) u118 118),(R u65 Z238 65)⟩,⟨(R Z1470 u30 30),(R Z5542 u38 38),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2479 u44 44),(R Z6455 u28 28),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3465,Z7058,Z3465,Z3465⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4757,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1791,Z5742,Z1791,Z1791⟩,⟨(R u56 Z2666 56),Z6659,(R u56 Z2666 56),(R u56 Z2666 56)⟩,⟨Z3701,(R (R Z7199 u82 82) u85 85),Z3701,Z3701⟩⟩,⟨⟨(R u79 Z751 79),(R Z5093 u38 38),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1989,(R Z5935 u44 44),Z1989,Z1989⟩,⟨(R u42 Z2977 42),(R (R Z6774 u4 4) u44 44),(R u42 Z2977 42),(R u42 Z2977 42)⟩,⟨Z3923,(R (R Z7416 u85 85) u104 104),Z3923,Z3923⟩⟩,⟨⟨(R u88 Z1165 88),(R Z5248 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6152 u44 44),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3237 63),(R (R Z6881 u4 4) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩,⟨(R Z4222 u84 84),(R (R (R Z7680 u28 28) u44 44) u118 118),(R Z4222 u84 84),(R Z4222 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4354,(R Z7748 u104 104),(R u65 Z24 65)⟩,⟨Z1285,(R (R (R Z5283 u38 38) u84 84) u124 124),Z1285,Z1285⟩,⟨Z2343,(R Z6211 u82 82),Z2343,Z2343⟩,⟨(R u63 Z3265 63),(R (R Z6943 u70 70) u85 85),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4558,(R Z7849 u118 118),(R u79 Z341 79)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5576,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2531 113),(R Z6551 u44 44),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3559,(R Z7114 u28 28),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z622 15),(R Z4817 u38 38),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1847,(R Z5781 u124 124),Z1847,Z1847⟩,⟨(R u56 Z2755 56),Z6700,(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3758,(R (R Z7252 u44 44) u82 82),Z3758,Z3758⟩⟩,⟨⟨(R u79 Z794 79),Z5144,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2052 u38 38),(R (R Z6011 u4 4) u44 44),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u127 Z3062 127),(R (R (R Z6822 u4 4) u28 28) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z4018,(R (R (R Z7481 u44 44) u85 85) u118 118),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4422,Z7767,(R u65 Z63 65)⟩,⟨(R u94 Z1326 94),Z5454,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2376,(R Z6274 u44 44),Z2376,Z2376⟩,⟨Z3320,(R Z7006 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z426 1),(R Z4620 u38 38),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1645 94),Z5659,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2548 49),(R Z6584 u44 44),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3619,Z7151,Z3619,Z3619⟩⟩,⟨⟨(R Z695 u30 30),(R Z4857 u124 124),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1885,(R (R Z5812 u38 38) u124 124),Z1885,Z1885⟩,⟨(R u56 Z2865 56),(R (R (R Z6729 u4 4) u70 70) u118 118),(R u56 Z2865 56),(R u56 Z2865 56)⟩,⟨Z3817,(R (R Z7283 u44 44) u82 82),Z3817,Z3817⟩⟩,⟨⟨Z922,Z5167,Z922,Z922⟩,⟨(R u42 Z2144 42),(R Z6063 u70 70),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3151 127),(R (R Z6849 u4 4) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨Z4142,(R Z7643 u28 28),Z4142,Z4142⟩⟩⟩,⟨⟨⟨Z180,Z4470,Z7804,Z180⟩,⟨Z1390,Z5521,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6339 u85 85),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3434,(R Z7035 u70 70),Z3434,Z3434⟩⟩,⟨⟨(R u42 (R u12 Z472 12) 42),Z4696,(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨Z1757,(R Z5720 u38 38),Z1757,Z1757⟩,⟨(R u113 Z2632 113),(R (R Z6635 u44 44) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3670,(R Z7170 u118 118),Z3670,Z3670⟩⟩,⟨⟨(R u15 Z735 15),(R Z4903 u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1922,(R Z5858 u124 124),Z1922,Z1922⟩,⟨(R u113 Z2946 113),(R (R Z6751 u4 4) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3873,(R (R Z7341 u28 28) u118 118),Z3873,Z3873⟩⟩,⟨⟨Z1037,(R Z5225 u84 84),Z1037,Z1037⟩,⟨Z2223,Z6130,Z2223,Z2223⟩,⟨(R Z3203 u30 30),(R (R Z6869 u4 4) u44 44),(R Z3203 u30 30),(R Z3203 u30 30)⟩,⟨(R Z4198 u84 84),(R (R Z7667 u28 28) u104 104),(R Z4198 u84 84),(R Z4198 u84 84)⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4519 u38 38),(R Z7829 u104 104),(R Z269 u38 38)⟩,⟨(R Z1499 u85 85),(R Z5549 u124 124),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2499,(R (R Z6468 u28 28) u104 104),Z2499,Z2499⟩,⟨Z3491,Z7067,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z525 15),Z4764,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1799,(R Z5748 u124 124),Z1799,Z1799⟩,⟨(R (R (R Z2695 u84 84) u120 120) u124 124),(R Z6668 u118 118),(R (R (R Z2695 u84 84) u120 120) u124 124),(R (R (R Z2695 u84 84) u120 120) u124 124)⟩,⟨Z3710,(R Z7217 u82 82),Z3710,Z3710⟩⟩,⟨⟨(R u79 Z755 79),(R Z5100 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2015,(R Z5959 u4 4),Z2015,Z2015⟩,⟨(R u42 Z2984 42),(R (R Z6783 u4 4) u85 85),(R u42 Z2984 42),(R u42 Z2984 42)⟩,⟨Z3970,(R (R Z7426 u28 28) u85 85),Z3970,Z3970⟩⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R Z5260 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2300,(R Z6163 u118 118),Z2300,Z2300⟩,⟨(R u63 Z3242 63),(R Z6885 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩,⟨(R Z4240 u84 84),(R Z7684 u28 28),(R Z4240 u84 84),(R Z4240 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4368,(R Z7753 u104 104),(R u65 Z28 65)⟩,⟨Z1296,(R Z5288 u84 84),Z1296,Z1296⟩,⟨Z2348,(R (R Z6216 u44 44) u82 82),Z2348,Z2348⟩,⟨(R u63 (R u56 Z3269 56) 63),(R (R (R Z6975 u28 28) u70 70) u104 104),(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨Z353,(R Z4584 u124 124),Z353,Z353⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5582 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2536 113),Z6559,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3572,Z7128,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z648 79),Z4822,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1854,(R Z5788 u124 124),Z1854,Z1854⟩,⟨(R u63 (R u56 Z2814 56) 63),(R Z6712 u118 118),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,⟨Z3762,(R (R Z7260 u44 44) u82 82),Z3762,Z3762⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5149,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2109,(R Z6016 u4 4),Z2109,Z2109⟩,⟨(R Z3093 u28 28),(R (R Z6826 u4 4) u28 28),(R Z3093 u28 28),(R Z3093 u28 28)⟩,⟨Z4034,(R (R Z7571 u28 28) u104 104),Z4034,Z4034⟩⟩⟩,⟨⟨⟨Z88,(R Z4434 u38 38),(R Z7776 u104 104),Z88⟩,⟨(R Z1338 u82 82),Z5463,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2383,(R Z6286 u118 118),Z2383,Z2383⟩,⟨Z3325,(R (R Z7016 u70 70) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z441 65),Z4634,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5671,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),(R Z6596 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3635,(R (R Z7156 u104 104) u118 118),Z3635,Z3635⟩⟩,⟨⟨(R u94 Z709 94),(R Z4868 u38 38),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1896 u38 38),Z5824,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u56 (R Z2881 u24 24) 56),(R (R Z6736 u4 4) u28 28),(R u56 (R Z2881 u24 24) 56),(R u56 (R Z2881 u24 24) 56)⟩,⟨Z3831,(R Z7287 u82 82),Z3831,Z3831⟩⟩,⟨⟨Z940,Z5179,Z940,Z940⟩,⟨(R u42 Z2154 42),(R (R Z6082 u44 44) u70 70),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3162 127),(R Z6855 u4 4),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨(R Z4154 u38 38),(R Z7648 u28 28),(R Z4154 u38 38),(R Z4154 u38 38)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4484,(R (R Z7810 u44 44) u118 118),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5532,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6423 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3451,(R Z7043 u82 82),Z3451,Z3451⟩⟩,⟨⟨Z502,(R Z4714 u124 124),Z502,Z502⟩,⟨(R Z1762 u106 106),Z5726,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2636 113),(R Z6643 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3686,(R (R Z7181 u82 82) u104 104),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z743 79),(R Z5063 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5865,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u113 Z2955 113),(R (R (R Z6757 u4 4) u82 82) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3878,Z7361,Z3878,Z3878⟩⟩,⟨⟨Z1129,(R Z5231 u84 84),Z1129,Z1129⟩,⟨Z2237,Z6136,Z2237,Z2237⟩,⟨(R u94 Z3216 94),(R Z6873 u4 4),(R u94 Z3216 94),(R u94 Z3216 94)⟩,⟨(R Z4209 u84 84),(R (R (R Z7671 u28 28) u104 104) u118 118),(R Z4209 u84 84),(R Z4209 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),Z4529,(R Z7834 u44 44),(R (R Z273 u22 22) u38 38)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z5554 u38 38),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R Z2504 u104 104),(R (R Z6476 u28 28) u44 44),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3510,(R Z7079 u85 85),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z555 79),(R Z4774 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1812,(R Z5755 u38 38),Z1812,Z1812⟩,⟨(R (R (R Z2699 u84 84) u120 120) u124 124),(R Z6676 u44 44),(R (R (R Z2699 u84 84) u120 120) u124 124),(R (R (R Z2699 u84 84) u120 120) u124 124)⟩,⟨Z3719,(R (R Z7228 u28 28) u82 82),Z3719,Z3719⟩⟩,⟨⟨(R u15 Z761 15),Z5107,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2024 u104 104),(R (R Z5964 u4 4) u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3015 u106 106) u124 124),(R (R (R Z6788 u4 4) u44 44) u85 85),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩,⟨Z3990,(R (R Z7431 u28 28) u85 85),Z3990,Z3990⟩⟩,⟨⟨Z1235,(R (R Z5266 u84 84) u124 124),Z1235,Z1235⟩,⟨Z2318,(R (R Z6176 u82 82) u85 85),Z2318,Z2318⟩,⟨(R u127 Z3250 127),(R Z6898 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩,⟨Z4314,Z7735,Z4314,Z4314⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28826 ok28826)
