import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s36477 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 8707809066472044118084) (lf 57349)) (node (lf 1318945) (lf 1135026965952036954) (lf 1318945) (lf 1318945)) (node (lf 972888033719779464) (lf 981894682144096310) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577880243) (lf 118756383326216) (lf 16577880243) (lf 16577880243))) (node (node (lf 13490069641) (lf 878297594512916496) (lf 13490069641) (lf 13490069641)) (node (lf 11142328850567594819598) (lf 1134986279256752144) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 46734814781461) (lf 1080969471202066496) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056315) (lf 8707709956493916209164) (lf 2056315) (lf 2056315))) (node (node (lf 10035172900632860393480) (lf 1080971123422527516) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 100617327796375) (lf 981897974504865816) (lf 100617327796375) (lf 100617327796375)) (node (lf 778327) (lf 9150566958536455831630) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 118758396592166) (lf 1958079) (lf 1958079))) (node (node (lf 1946378251) (lf 1080969474624847936) (lf 1946378251) (lf 1946378251)) (node (lf 1135012671898730652) (lf 981870486714220572) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15906726059) (lf 13556768842) (lf 15906726059) (lf 15906726059)) (node (lf 3309863) (lf 16375513192) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335431) (lf 3195235) (lf 1062964968028962898) (lf 1335431)) (node (lf 417827) (lf 981863889643962384) (lf 417827) (lf 417827)) (node (lf 8043708269824413548682) (lf 900825491073138746) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139104933028069) (lf 945830695518486536) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624500363) (lf 1080953530431176720) (lf 13624500363) (lf 13624500363)) (node (lf 1581201) (lf 837765192095219736) (lf 1581201) (lf 1581201)) (node (lf 135804250415315) (lf 138552156946556) (lf 135804250415315) (lf 135804250415315)) (node (lf 2072701) (lf 91269397528596) (lf 2072701) (lf 2072701))) (node (node (lf 10403094675) (lf 95668451049518) (lf 10403094675) (lf 10403094675)) (node (lf 12953526455) (lf 918829991964557340) (lf 12953526455) (lf 12953526455)) (node (lf 1990887) (lf 9298276023513268551766) (lf 1990887) (lf 1990887)) (node (lf 2105585) (lf 107764085456946) (lf 2105585) (lf 2105585))) (node (node (lf 1286173) (lf 131954818023459) (lf 1286173) (lf 1286173)) (node (lf 12953559225) (lf 9150404811357684154414) (lf 12953559225) (lf 12953559225)) (node (lf 139104127639757) (lf 909832139498405930) (lf 139104127639757) (lf 139104127639757)) (node (lf 3359031) (lf 6936777505910978658346) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3178869) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 819734302656217104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 1117004870257147962) (lf 5302214727) (lf 5302214727)) (node (lf 16577880247) (lf 108861046964236) (lf 16577880247) (lf 16577880247))) (node (node (lf 7526974222789667537028) (lf 113262784528408) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 133603213631667) (lf 981884780365135896) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426865689) (lf 1135026966287581274) (lf 66526426865689) (lf 66526426865689)) (node (lf 139105067180221) (lf 6789167512429386874900) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10182981044251920580612) (lf 963877534855512118) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103916399648923) (lf 8855274910680699322396) (lf 103916399648923) (lf 103916399648923)) (node (lf 16443613413) (lf 666609717040283660) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 134152767569976) (lf 3326217) (lf 3326217))) (node (node (lf 10805813397) (lf 117661435977814) (lf 10805813397) (lf 10805813397)) (node (lf 11953940565910645915652) (lf 981894681607225390) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 110620845065368920025317422) (lf 945866978798223434) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3506497) (lf 8707709980683172020280) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 1053944578863022218) (lf 109960827142160) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 22549495824) (lf 1117002671636545600) (lf 22549495824) (lf 22549495824)) (node (lf 113643491687329514818043960) (lf 7231925394598193938444) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 9731956871) (lf 109961632047132) (lf 9731956871) (lf 9731956871)) (node (lf 1098981675520901268) (lf 113263120072728) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 16846119115) (lf 1080981572004216918) (lf 16846119115) (lf 16846119115)) (node (lf 1056863) (lf 7748524305053594992660) (lf 1056863) (lf 1056863))) (node (node (lf 963870385950048390) (lf 1116994973108994106) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107771) (lf 981894680399265820) (lf 8389107771) (lf 8389107771)) (node (lf 15503777959) (lf 945837291984273428) (lf 15503777959) (lf 15503777959)) (node (lf 3522841) (lf 115462009143366) (lf 3522841) (lf 3522841))) (node (node (lf 778267) (lf 1135020368882270286) (lf 778267) (lf 778267)) (node (lf 127007486189767) (lf 7896044233139708969014) (lf 127007486189767) (lf 127007486189767)) (node (lf 8657969257) (lf 6936606350433440595976) (lf 8657969257) (lf 8657969257)) (node (lf 3244363) (lf 9003074058645175894072) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548869) (lf 3490135) (lf 1062957271447568452) (lf 548869)) (node (lf 2214797329) (lf 1135039060579942512) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 112162400534582) (lf 1663051) (lf 1663051)) (node (lf 9224480056519836713138) (lf 6936723444023752441864) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2885804043) (lf 864780748316999696) (lf 2885804043) (lf 2885804043)) (node (lf 11745419407) (lf 783712100156669976) (lf 11745419407) (lf 11745419407)) (node (lf 64327403610133) (lf 9150548936441364922432) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389615675) (lf 882782499758440460) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731940489) (lf 1135014318951071772) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 136347495596056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17181638816) (lf 1080981565829988436) (lf 17181638816) (lf 17181638816)) (node (lf 8658067569) (lf 97867943788586) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107389979) (lf 1135012670153392192) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 8043744272225569259548) (lf 516151) (lf 516151)) (node (lf 16846250155) (lf 14496292952) (lf 16846250155) (lf 16846250155)) (node (lf 3457325) (lf 6936741474914936373286) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3228009) (lf 1099008059235991656) (lf 1597579)) (node (lf 1368103) (lf 6715317483540607893520) (lf 1368103) (lf 1368103)) (node (lf 13758980293) (lf 9150449853951027707962) (lf 13758980293) (lf 13758980293)) (node (lf 1135043461982863588) (lf 81373255860236) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1946263563) (lf 1135014318145765392) (lf 1946263563) (lf 1946263563)) (node (lf 131954281660560) (lf 95663149137944) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804250415255) (lf 1117005970708299854) (lf 135804250415255) (lf 135804250415255)) (node (lf 70926889492541) (lf 103364025614356) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14161207443) (lf 1080959579020197934) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184567) (lf 6863008536317934354460) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925315) (lf 107764958093380) (lf 1925315) (lf 1925315)) (node (lf 3195139) (lf 118759201898546) (lf 3195139) (lf 3195139))) (node (node (lf 10478020867438799962132) (lf 136352865214584) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 565315) (lf 8043618181331607306286) (lf 565315) (lf 565315)) (node (lf 9298240007368016167116) (lf 1062950674377728056) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3309881) (lf 7748542331546732412970) (lf 3309881) (lf 3309881)))) (node (node (node (lf 13221666949) (lf 3342709) (lf 13221666949) (lf 13221666949)) (node (lf 12349390984) (lf 9297978747454954586128) (lf 12349390984) (lf 12349390984)) (node (lf 131405532717255) (lf 1080966172667183162) (lf 131405532717255) (lf 131405532717255)) (node (lf 9150697582724241866934) (lf 9396092940) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 918820095555379332) (lf 119857706909720) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12685090995) (lf 109963645501464) (lf 12685090995) (lf 12685090995)) (node (lf 14564384969) (lf 113263388557390) (lf 14564384969) (lf 14564384969)) (node (lf 141304224719037) (lf 828743702276407316) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537312389) (lf 864793393975787578) (lf 10537312389) (lf 10537312389)) (node (lf 102816351084699) (lf 918839887569354780) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892455) (lf 882782499154460684) (lf 1892455) (lf 1892455)) (node (lf 3375377) (lf 115461338054716) (lf 3375377) (lf 3375377))) (node (node (lf 103914386137229) (lf 136353133650040) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907571875973) (lf 927853685101936686) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175194287) (lf 972892974609006674) (lf 16175194287) (lf 16175194287)) (node (lf 3195205) (lf 882806689014251576) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7305658333200028598407) (lf 3539325) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315218445) (lf 1135017066924834832) (lf 7315218445) (lf 7315218445)) (node (lf 102158438002440724053245970) (lf 963882483328925760) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905775554745) (lf 7305739392490930634764) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13892706443) (lf 112160655302684) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 131954818023448) (lf 1499191) (lf 1499191)) (node (lf 1794253) (lf 1117012568046501978) (lf 1794253) (lf 1794253)) (node (lf 974943) (lf 7969939277134040809492) (lf 974943) (lf 974943))) (node (node (lf 31338296188949) (lf 109964049014848) (lf 31338296188949) (lf 31338296188949)) (node (lf 68723839311901) (lf 927853683893977116) (lf 68723839311901) (lf 68723839311901)) (node (lf 1621357445551800420) (lf 11140587558) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3440925) (lf 118760812511306) (lf 3440925) (lf 3440925))) (node (node (lf 86441664369572614215221262) (lf 131948912214051) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023109831) (lf 918839889314185270) (lf 127008023109831) (lf 127008023109831)) (node (lf 140753663541484) (lf 7231790284410349322248) (lf 140753663541484) (lf 140753663541484)) (node (lf 3211601) (lf 7748524327043827548220) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 8707809067571555745862) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 783705503086870544) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519691862294538) (lf 8043708257722201391158) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727329415253) (lf 7748479262460251439112) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9597722763) (lf 112161125957648) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 112160655245336) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544308436063486623764) (lf 9298239982621621616704) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980599003) (lf 7969939272735994298380) (lf 16980599003) (lf 16980599003))) (node (node (lf 1204243) (lf 878304193596047406) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 1135024762163740696) (lf 1515577) (lf 1515577)) (node (lf 942183) (lf 1135026961187029076) (lf 942183) (lf 942183)) (node (lf 8657969217) (lf 108863060230186) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550643867) (lf 13691846723) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 8855419025868775440412) (lf 1564855) (lf 1564855)) (node (lf 68727060930667) (lf 15838576703) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457327) (lf 7969840207837843128358) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1089541) (lf 3244397) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 702640712344371216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758980237) (lf 981894682412531770) (lf 13758980237) (lf 13758980237)) (node (lf 8121147479) (lf 8707529812508821061644) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887580933094851559428) (lf 102265520603160) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11289920813158002606098) (lf 1135002771930857496) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 972895731106496662) (lf 131954818023508) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14020102025499227619388) (lf 115458653700116) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 7748434236364146507923) (lf 1135014320159031342) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2039993) (lf 819740899725983772) (lf 2039993) (lf 2039993)) (node (lf 8929278100447367282850) (lf 9127583752) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 103366441533496) (lf 3293443) (lf 3293443))) (node (node (lf 86322065875085) (lf 138551888470140) (lf 86322065875085) (lf 86322065875085)) (node (lf 1614019) (lf 918839888777314350) (lf 1614019) (lf 1614019)) (node (lf 1135037413930598604) (lf 945863680263340100) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3440955) (lf 8707709977384637136946) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (node (lf 7181033515) (lf 9297996761853464100880) (lf 7181033515) (lf 7181033515)) (node (lf 113813011087502) (lf 9150566947541339553850) (lf 113813011087502) (lf 113813011087502)) (node (lf 66528306077785) (lf 6936723446222775697420) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3154255887) (lf 138549404860440) (lf 3154255887) (lf 3154255887)) (node (lf 16443220147) (lf 927847081589604376) (lf 16443220147) (lf 16443220147)) (node (lf 136354006221000) (lf 1117005970976735310) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980549869) (lf 7969840197942238478356) (lf 16980549869) (lf 16980549869))) (node (node (lf 3691192343) (lf 112162669617210) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 8043645193033766928412) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274535) (lf 972854491702034444) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 134153036005436) (lf 3490065) (lf 3490065))) (node (node (lf 6936696433977169445004) (lf 113262784577614) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8412634141899923931268) (lf 1117004869451841582) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911023) (lf 1098993770618060882) (lf 16040911023) (lf 16040911023)) (node (lf 3342661) (lf 7969939296925250109496) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1188963496369373188) (lf 3441023) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1351139265865924620) (lf 981896878617214992) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 981902380672499858) (lf 1135019269169315904) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905641107641) (lf 8707691942095406694412) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7600842263877932630150) (lf 927831143905607708) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 30239992635415) (lf 13690896408) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698520733) (lf 1135043459230433400) (lf 14698520733) (lf 14698520733)) (node (lf 2105591) (lf 93469628776486) (lf 2105591) (lf 2105591))) (node (node (lf 31338296188937) (lf 112163273834560) (lf 31338296188937) (lf 31338296188937)) (node (lf 139101174472891) (lf 1080976071224852508) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925227) (lf 12819300408) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 118761349382226) (lf 3359007) (lf 3359007))) (node (node (lf 1564833) (lf 138551552344148) (lf 1564833) (lf 1564833)) (node (lf 8486430125394151096454) (lf 8043645207327418089526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852679251) (lf 93467615510536) (lf 7852679251) (lf 7852679251)) (node (lf 3342673) (lf 972880880585080892) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 9002956974950468698186) (lf 1335429)) (node (lf 1581217) (lf 109960826650640) (lf 1581217) (lf 1581217)) (node (lf 129206375243915) (lf 1135007169977679926) (lf 129206375243915) (lf 129206375243915)) (node (lf 13724936101522781798484) (lf 9002857859474782650376) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11476787339) (lf 89619862028304) (lf 11476787339) (lf 11476787339)) (node (lf 1433745) (lf 1080949679992307736) (lf 1433745) (lf 1433745)) (node (lf 103367511432038939215151126) (lf 117661436018774) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846250203) (lf 8707836057283482812428) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570207763) (lf 112161864310830) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023577) (lf 1135039055815114776) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990885) (lf 8855419057754612645974) (lf 1990885) (lf 1990885)) (node (lf 17249050817) (lf 11409358890) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550627467) (lf 13423370324) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705601592) (lf 9298275991627431346204) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8389501029) (lf 16375513183) (lf 8389501029) (lf 8389501029)) (node (lf 3195187) (lf 9002893904764476096550) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1409392645) (lf 3408241) (lf 1409392645) (lf 1409392645)) (node (lf 11745419399) (lf 783705505637187600) (lf 11745419399) (lf 11745419399)) (node (lf 130305886822541) (lf 112162668970042) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130791) (lf 97865930522636) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321394720901) (lf 13423370264) (lf 86321394720901) (lf 86321394720901)) (node (lf 16308953267) (lf 112162400288792) (lf 16308953267) (lf 16308953267)) (node (lf 1777753) (lf 1117010368754810966) (lf 1777753) (lf 1777753)) (node (lf 139105067245805) (lf 134150351650836) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15944596496389) (lf 109964250497078) (lf 15944596496389) (lf 15944596496389)) (node (lf 94902964506261946789871642) (lf 7084387479601361141788) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7047258181) (lf 945860934235734024) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 115461069619256) (lf 3211529) (lf 3211529))) (node (node (lf 10537361549) (lf 13691543636) (lf 10537361549) (lf 10537361549)) (node (lf 1613893) (lf 9298023799943902789678) (lf 1613893) (lf 1613893)) (node (lf 7584210991) (lf 909835982755938374) (lf 7584210991) (lf 7584210991)) (node (lf 3375425) (lf 7453331383668640809016) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 129204361715851) (lf 7896071233846752313360) (lf 129204361715851) (lf 129204361715851)) (node (lf 7583948817) (lf 109964048367680) (lf 7583948817) (lf 7583948817)) (node (lf 66527500640313) (lf 6789167508031340363788) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3154239495) (lf 878301993364799516) (lf 3154239495) (lf 3154239495)) (node (lf 16443187349) (lf 1080969471201902616) (lf 16443187349) (lf 16443187349)) (node (lf 12765696389844702937114) (lf 131955086458964) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9445872513900345131196) (lf 7748515297854340235284) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14429642899) (lf 963877535123947578) (lf 14429642899) (lf 14429642899)) (node (lf 4362575931) (lf 112163609083932) (lf 4362575931) (lf 4362575931)) (node (lf 16040911047) (lf 860288693830090772) (lf 16040911047) (lf 16040911047)) (node (lf 3326229) (lf 118760409858116) (lf 3326229) (lf 3326229))) (node (node (lf 778273) (lf 1080977173353726030) (lf 778273) (lf 778273)) (node (lf 12027736550504854511682) (lf 1135002771931168814) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129856946281) (lf 1098997069152944216) (lf 62129856946281) (lf 62129856946281)) (node (lf 3293511) (lf 972878681561825336) (lf 3293511) (lf 3293511)))) (node (node (node (lf 110510650499207) (lf 89619861536784) (lf 110510650499207) (lf 110510650499207)) (node (lf 61026049777679) (lf 963849490866536464) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933972369477) (lf 9150512907644345892928) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445854497302812229816) (lf 7453331359479384997900) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1140973577) (lf 963877533110681628) (lf 1140973577) (lf 1140973577)) (node (lf 101717107957927) (lf 136353133035544) (lf 101717107957927) (lf 101717107957927)) (node (lf 2072733) (lf 1135020364117213262) (lf 2072733) (lf 2072733)) (node (lf 2056431) (lf 107763280150566) (lf 2056431) (lf 2056431))) (node (node (lf 84628054252196339615170568) (lf 107215269298240) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953559197) (lf 7896134290838605381660) (lf 12953559197) (lf 12953559197)) (node (lf 7181262891) (lf 13154115652) (lf 7181262891) (lf 7181262891)) (node (lf 3490079) (lf 14496366680) (lf 3490079) (lf 3490079))) (node (node (lf 1237135) (lf 1080983768276009050) (lf 1237135) (lf 1237135)) (node (lf 110514274869385) (lf 112163609296950) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846332147) (lf 107761266884616) (lf 16846332147) (lf 16846332147)) (node (lf 3375445) (lf 9002902928456405270596) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 90117) (lf 3408215) (lf 9002956971651933814852) (lf 90117)) (node (lf 2214830105) (lf 1117024659922944112) (lf 2214830105) (lf 2214830105)) (node (lf 110514207752328) (lf 1080973873946427446) (lf 110514207752328) (lf 110514207752328)) (node (lf 16846315731) (lf 9127657480) (lf 16846315731) (lf 16846315731))) (node (node (lf 900799099506311300) (lf 819744752043212816) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 9298122862643030704144) (lf 11745452199) (lf 11745452199)) (node (lf 64327135158293) (lf 1116998268757901376) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615731) (lf 9002857861673805905932) (lf 8389615731) (lf 8389615731))) (node (node (lf 9731956877) (lf 1116982328255512604) (lf 9731956877) (lf 9731956877)) (node (lf 135801968418983) (lf 1117005965339246616) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 9298140911126400680014) (lf 778319) (lf 778319)) (node (lf 1153058960071049406) (lf 11140923430) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 3959660571) (lf 1080971125838446656) (lf 3959660571) (lf 3959660571)) (node (lf 1564735) (lf 1080949679992766492) (lf 1564735) (lf 1564735)) (node (lf 16040943819) (lf 14094426194) (lf 16040943819) (lf 16040943819)) (node (lf 3326247) (lf 134156257230956) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597575) (lf 3342691) (lf 1098993765584797778) (lf 1597575)) (node (lf 1368227) (lf 1080943082922508304) (lf 1368227) (lf 1368227)) (node (lf 8634004080183119200394) (lf 918839889582620730) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980582645) (lf 8707809033486695284744) (lf 16980582645) (lf 16980582645))) (node (node (lf 7453250302387237781643) (lf 1080971122617221136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1974465) (lf 864786790262095896) (lf 1974465) (lf 1974465)) (node (lf 119311441748119) (lf 113263120121934) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727732084845) (lf 93468420816916) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013707411) (lf 107214061338670) (lf 12013707411) (lf 12013707411)) (node (lf 1515703) (lf 783712102706954268) (lf 1515703) (lf 1515703)) (node (lf 1892547) (lf 9150666044325327929434) (lf 1892547) (lf 1892547)) (node (lf 2105537) (lf 108863597101106) (lf 2105537) (lf 2105537))) (node (node (lf 33537050976269) (lf 131954818441328) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559201) (lf 7084387489496965791790) (lf 12953559201) (lf 12953559201)) (node (lf 139104396091621) (lf 1062954526829281322) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424567) (lf 6936804527508742930474) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3195253) (lf 13221568645) (lf 13221568645)) (node (lf 1515687) (lf 7896026197850478526480) (lf 1515687) (lf 1515687)) (node (lf 7449731147) (lf 1135019268766662714) (lf 7449731147) (lf 7449731147)) (node (lf 16577781975) (lf 111060070252556) (lf 16577781975) (lf 16577781975))) (node (node (lf 918813498284261508) (lf 13086916632) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 133602945163411) (lf 1080963973643681816) (lf 133602945163411) (lf 133602945163411)) (node (lf 1549304248486510676) (lf 1117024662405972080) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16980598973) (lf 7748398204264028389396) (lf 16980598973) (lf 16980598973))) (node (node (lf 10182981046450943836164) (lf 981891933365026870) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 138001394393267) (lf 9150422815860589019164) (lf 138001394393267) (lf 138001394393267)) (node (lf 15906676933) (lf 12818939916) (lf 15906676933) (lf 15906676933)) (node (lf 3457291) (lf 107764756545596) (lf 3457291) (lf 3457291))) (node (node (lf 103914654638221) (lf 119860459233370) (lf 103914654638221) (lf 103914654638221)) (node (lf 11953940565910645915652) (lf 1080973873409556526) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194347) (lf 972888576562495562) (lf 16175194347) (lf 16175194347)) (node (lf 3522881) (lf 9002857885863061717048) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208417415) (lf 3441021) (lf 11208417415) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 963880281084444688) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 1135017070146060352) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445145505848) (lf 8707664920497642422284) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11745239183) (lf 109962102800412) (lf 11745239183) (lf 11745239183)) (node (lf 134152768077972) (lf 13422460952) (lf 134152768077972) (lf 134152768077972)) (node (lf 14698504347) (lf 1117010369023246422) (lf 14698504347) (lf 14698504347)) (node (lf 1007735) (lf 9002902902068126203924) (lf 1007735) (lf 1007735))) (node (node (lf 13745439023113) (lf 1135009371618508858) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723570860061) (lf 1080973872201596956) (lf 68723570860061) (lf 68723570860061)) (node (lf 1108016365720617126) (lf 972858889748545556) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3244315) (lf 13288407110) (lf 3244315) (lf 3244315))) (node (node (lf 188431) (lf 117660831105108) (lf 188431) (lf 188431)) (node (lf 113812943986823) (lf 9150422830154240180278) (lf 113812943986823) (lf 113812943986823)) (node (lf 13577380161132323242088) (lf 7231754255613330292744) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3260747) (lf 7748515319844572790844) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 90119) (lf 3539287) (lf 1098986069003403332) (lf 90119)) (node (lf 4362346521) (lf 1135043456478969976) (lf 4362346521) (lf 4362346521)) (node (lf 12175328519692063694914) (lf 963882482657837110) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2007157) (lf 7231925392399170682888) (lf 2007157) (lf 2007157))) (node (node (lf 2885902347) (lf 878307490117713936) (lf 2885902347) (lf 2885902347)) (node (lf 16040452263) (lf 819740897712504856) (lf 16040452263) (lf 16040452263)) (node (lf 64327135043605) (lf 9298122889031309770816) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255135803) (lf 9002893890470824935436) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805715085) (lf 819750800632234030) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925142) (lf 138546787287064) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843877) (lf 1135024762163740756) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 101166478721066) (lf 8658067521) (lf 8658067521))) (node (node (lf 85232590957988797898440714) (lf 1135014321366990912) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516143) (lf 8855401011470265925660) (lf 516143) (lf 516143)) (node (lf 15772246187) (lf 852031) (lf 15772246187) (lf 15772246187)) (node (lf 3359023) (lf 6936804525309719674918) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335443) (lf 3309929) (lf 1335443) (lf 1335443)) (node (lf 30239724199943) (lf 7084252365015470014480) (lf 30239724199943) (lf 30239724199943)) (node (lf 130305886871749) (lf 9298023806540972556346) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023543) (lf 7231790286609372577804) (lf 2023543) (lf 2023543))) (node (node (lf 1140957189) (lf 89620666875928) (lf 1140957189) (lf 1140957189)) (node (lf 1466419) (lf 981880382318559256) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 1135020369217814606) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366077) (lf 107762072190996) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013756563) (lf 1080971124630487086) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 7084369465202851627036) (lf 16711622839) (lf 16711622839)) (node (lf 1925283) (lf 630578720997998600) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 11946229810) (lf 3219847) (lf 3219847))) (node (node (lf 10478020867438799962124) (lf 138551887888419) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 581699) (lf 9150422825756193669166) (lf 581699) (lf 581699)) (node (lf 1135039063399416036) (lf 1098983324787834936) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3326265) (lf 945849387216158762) (lf 3326265) (lf 3326265)))) (node (node (node (lf 882786900221427845) (lf 3252619) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1400875) (lf 900822189719633936) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 1116994970223018042) (lf 113813078204559) (lf 113813078204559)) (node (lf 2039929) (lf 129751768203276) (lf 2039929) (lf 2039929))) (node (node (lf 1171471) (lf 119859854393368) (lf 1171471) (lf 1171471)) (node (lf 12416606357) (lf 112162668757016) (lf 12416606357) (lf 12416606357)) (node (lf 16711885015) (lf 963883583645859918) (lf 16711885015) (lf 16711885015)) (node (lf 17249050861) (lf 8707691946493453205524) (lf 17249050861) (lf 17249050861))) (node (node (lf 85771907383428) (lf 878307492936286266) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001260109995) (lf 7600923335263932383260) (lf 138001260109995) (lf 138001260109995)) (node (lf 7449944167) (lf 891789698409218060) (lf 7449944167) (lf 7449944167)) (node (lf 3408145) (lf 118759872987196) (lf 3408145) (lf 3408145))) (node (node (lf 10537312397) (lf 138552156643452) (lf 10537312397) (lf 10537312397)) (node (lf 125907840311429) (lf 112161863663662) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040943823) (lf 115455701016658) (lf 16040943823) (lf 16040943823)) (node (lf 3227973) (lf 8707746009480191049784) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 7315365901) (lf 927853683088670736) (lf 7315365901) (lf 7315365901)) (node (lf 102158438020455122562727954) (lf 981896881838440512) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136905775325369) (lf 7748461250260765179916) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11745222791) (lf 112161126055964) (lf 11745222791) (lf 11745222791)) (node (lf 31339772796967) (lf 136352864600088) (lf 31339772796967) (lf 31339772796967)) (node (lf 2072795) (lf 1135026966556016730) (lf 2072795) (lf 2072795)) (node (lf 909407) (lf 945837292588253204) (lf 909407) (lf 909407))) (node (node (lf 31337759285257) (lf 109964048228416) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107741) (lf 112160655704092) (lf 8389107741) (lf 8389107741)) (node (lf 1621361843598311524) (lf 12819152934) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3473693) (lf 13556842570) (lf 3473693) (lf 3473693))) (node (node (lf 1319067) (lf 131954482479188) (lf 1319067) (lf 1319067)) (node (lf 127007486173319) (lf 7600923349557583544374) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990771) (lf 7748299118475156291592) (lf 1990771) (lf 1990771)) (node (lf 3244369) (lf 7748542341442337062972) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 9002956972751445442630) (lf 1106053)) (node (lf 1319069) (lf 819734300642705424) (lf 1319069) (lf 1319069)) (node (lf 120410416455883) (lf 9150512902146787754038) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727597867093) (lf 7969840191345168711688) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10403029131) (lf 112163273441296) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971407) (lf 927827290380009496) (lf 131403384971407) (lf 131403384971407)) (node (lf 12544308436063486509076) (lf 9298276011418640646208) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16980598971) (lf 8707809035685718540300) (lf 16980598971) (lf 16980598971))) (node (node (lf 1543675923) (lf 864786796906020910) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558553) (lf 1080983764853276696) (lf 35737953558553) (lf 35737953558553)) (node (lf 106994141370981130044981282) (lf 1117024657037197396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050873) (lf 111062083518506) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698127515) (lf 13691846851) (lf 14698127515) (lf 14698127515)) (node (lf 1564847) (lf 9150566931048665137180) (lf 1564847) (lf 1564847)) (node (lf 8389501035) (lf 15839256684) (lf 8389501035) (lf 8389501035)) (node (lf 3506479) (lf 7305793449980110340134) (lf 3506479) (lf 3506479)))) (node (node (node (lf 872488965) (lf 3211631) (lf 872488965) (lf 872488965)) (node (lf 10847144912192639614982) (lf 9150287701274697891856) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130305886871693) (lf 1080973874214862906) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147447) (lf 9002677717688710758412) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321394720907) (lf 107214866432024) (lf 86321394720907) (lf 86321394720907)) (node (lf 11289920815357025861650) (lf 837769590141796376) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1108004270019068054) (lf 136352864600148) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 14020102025499227553852) (lf 118757188632596) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1220629) (lf 837769597188259894) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 7896026204447548293148) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 882780300131205128) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 107764488110136) (lf 3326211) (lf 3326211))) (node (node (lf 103914386186389) (lf 113263389204558) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630403) (lf 864786791604420654) (lf 1630403) (lf 1630403)) (node (lf 1135039063399366860) (lf 972885278027612228) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3473723) (lf 882803390479368242) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (node (lf 32438747488267) (lf 900825488254566416) (lf 32438747488267) (lf 32438747488267)) (node (lf 130855776895118) (lf 9298239979323086733370) (lf 130855776895118) (lf 130855776895118)) (node (lf 66528306077753) (lf 7231871351402665394188) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5301739535) (lf 138551552344088) (lf 5301739535) (lf 5301739535)) (node (lf 16443138197) (lf 105558753935384) (lf 16443138197) (lf 16443138197)) (node (lf 1794139) (lf 1135020369486250062) (lf 1794139) (lf 1794139)) (node (lf 139104664527037) (lf 9002857866071852417044) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5838675991) (lf 112163273785402) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150619963546) (lf 8855301932278463594524) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7449927719) (lf 1062926485121916940) (lf 7449927719) (lf 7449927719)) (node (lf 3178773) (lf 108864805060676) (lf 3178773) (lf 3178773))) (node (node (lf 270363) (lf 963883583041880142) (lf 270363) (lf 270363)) (node (lf 1026930679425286276) (lf 1135019267961356334) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040714415) (lf 118760074444888) (lf 16040714415) (lf 16040714415)) (node (lf 3162439) (lf 945857083797553208) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188963496839159814) (lf 3506559) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 164933992415244) (lf 1080976070419546128) (lf 164933992415244) (lf 164933992415244)) (node (lf 1089988771729391762) (lf 927847081992372288) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303956054201) (lf 9002839847275296391180) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1187857) (lf 927848736091652124) (lf 1187857) (lf 1187857)) (node (lf 65424633258023) (lf 117661435084824) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980336797) (lf 963883575726997582) (lf 16980336797) (lf 16980336797)) (node (lf 2105583) (lf 97867675353126) (lf 2105583) (lf 2105583))) (node (node (lf 48932092846089) (lf 927847087293972544) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685107357) (lf 1117004868243882012) (lf 12685107357) (lf 12685107357)) (node (lf 7449976939) (lf 12819333180) (lf 7449976939) (lf 7449976939)) (node (lf 3408159) (lf 14093713490) (lf 3408159) (lf 3408159))) (node (node (lf 1269911) (lf 981902379597906006) (lf 1269911) (lf 1269911)) (node (lf 8486466154191170060422) (lf 8855301946572114755638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852679219) (lf 97865662087176) (lf 7852679219) (lf 7852679219)) (node (lf 3162451) (lf 8707836083671761879100) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 9002983996548232970314) (lf 1597573)) (node (lf 1335331) (lf 112159849906192) (lf 1335331) (lf 1335331)) (node (lf 129207314800843) (lf 8043744286519220420662) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104933028083) (lf 7748515291257270468616) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624270987) (lf 107212048072720) (lf 13624270987) (lf 13624270987)) (node (lf 1974447) (lf 1116978477548142616) (lf 1974447) (lf 1974447)) (node (lf 103367511432038939215052822) (lf 119860459274330) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846250171) (lf 9002983962463372509196) (lf 16846250171) (lf 16846250171))) (node (node (lf 3422773267) (lf 112163273687086) (lf 3422773267) (lf 3422773267)) (node (lf 1405158271937331224) (lf 1135043453861691416) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1876163) (lf 9150566962934502342742) (lf 1876163) (lf 1876163)) (node (lf 17249018097) (lf 129753781469226) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698111115) (lf 117661167542358) (lf 14698111115) (lf 14698111115)) (node (lf 96718788228421268288241696) (lf 7084369475098456277038) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13429788193594314408036) (lf 765703202493775910) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277107) (lf 8707755006783841157158) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630618117) (lf 3441009) (lf 4630618117) (lf 4630618117)) (node (lf 15503581351) (lf 7084369458605781860368) (lf 15503581351) (lf 15503581351)) (node (lf 15906480269) (lf 963882482926272570) (lf 15906480269) (lf 15906480269)) (node (lf 16712130775) (lf 101164465455116) (lf 16712130775) (lf 16712130775))) (node (node (lf 112709673787525) (lf 13691543576) (lf 112709673787525) (lf 112709673787525)) (node (lf 12550824083) (lf 927841584031383576) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882133) (lf 1135024767264325718) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980599029) (lf 7231871355800711905300) (lf 16980599029) (lf 16980599029))) (node (node (lf 46731190542357) (lf 112163273752630) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550665754) (lf 900822190524940316) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852630117) (lf 945830694914506760) (lf 7852630117) (lf 7852630117)) (node (lf 3227913) (lf 118759604551736) (lf 3227913) (lf 3227913))) (node (node (lf 12684861595) (lf 13690896451) (lf 12684861595) (lf 12684861595)) (node (lf 1459221260487139394) (lf 112163609231406) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7449960527) (lf 945864786217418822) (lf 7449960527) (lf 7449960527)) (node (lf 3408193) (lf 7748479288848530505784) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 837765199679471754) (lf 9150449830861283524624) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 22549495886) (lf 963880284305670208) (lf 22549495886) (lf 22549495886)) (node (lf 113643749955258445950943320) (lf 6936741460621285212172) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5301723143) (lf 837759151358033948) (lf 5301723143) (lf 5301723143)) (node (lf 16443220117) (lf 1116998268757737496) (lf 16443220117) (lf 16443220117)) (node (lf 14698569931) (lf 136353133035604) (lf 14698569931) (lf 14698569931)) (node (lf 1056891) (lf 7969876226739257507860) (lf 1056891) (lf 1056891))) (node (node (lf 12282159239) (lf 981886984287633466) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026781) (lf 927851484870721564) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040911015) (lf 882786897200971796) (lf 16040911015) (lf 16040911015)) (node (lf 3375385) (lf 13154189380) (lf 3375385) (lf 3375385))) (node (node (lf 221207) (lf 1117005968225271886) (lf 221207) (lf 221207)) (node (lf 12027736546106338197510) (lf 9150666020136072118318) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211049) (lf 134153237332072) (lf 7584211049) (lf 7584211049)) (node (lf 3342663) (lf 8707836081472738623544) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13490004103) (lf 734172510832263184) (lf 13490004103) (lf 13490004103)) (node (lf 11142112669538808283150) (lf 981863889644453904) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327403610195) (lf 9298086860234290741312) (lf 64327403610195) (lf 64327403610195)) (node (lf 1121531563521802424) (lf 7748479264659274694668) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1140957193) (lf 981874339434151964) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957911) (lf 138552156323864) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980222109) (lf 8043744299713359953998) (lf 16980222109) (lf 16980222109)) (node (lf 2056383) (lf 108862791794726) (lf 2056383) (lf 2056383))) (node (node (lf 84628054252200188107210760) (lf 963877535526600768) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980123837) (lf 8043708243428550230044) (lf 16980123837) (lf 16980123837)) (node (lf 16040960235) (lf 13289119814) (lf 16040960235) (lf 16040960235)) (node (lf 3522847) (lf 129756868477016) (lf 3522847) (lf 3522847))) (node (node (lf 1564823) (lf 1117012565295038554) (lf 1564823) (lf 1564823)) (node (lf 119310502125705) (lf 927851486615552054) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443662547) (lf 108860778528776) (lf 16443662547) (lf 16443662547)) (node (lf 3391829) (lf 7748542345840383574084) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 8707836088069808390212) (lf 155653)) (node (lf 2214830097) (lf 1117024662070427760) (lf 2214830097) (lf 2214830097)) (node (lf 118760746303624) (lf 1117002670965456950) (lf 118760746303624) (lf 118760746303624)) (node (lf 16846315699) (lf 129751499767816) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885787659) (lf 878301992559493136) (lf 2885787659) (lf 2885787659)) (node (lf 11745452175) (lf 9298140877041540218896) (lf 11745452175) (lf 11745452175)) (node (lf 64327403610181) (lf 1135012667535818816) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389615723) (lf 7748515293456293724172) (lf 8389615723) (lf 8389615723))) (node (node (lf 9731956873) (lf 1116999920441557020) (lf 9731956873) (lf 9731956873)) (node (lf 135801968320663) (lf 119852807913496) (lf 135801968320663) (lf 135801968320663)) (node (lf 2105561) (lf 9298276019115222040654) (lf 2105561) (lf 2105561)) (node (lf 2105473) (lf 129753513033766) (lf 2105473) (lf 2105473))) (node (node (lf 6107144219) (lf 1116998271643877440) (lf 6107144219) (lf 6107144219)) (node (lf 532543) (lf 1116978477548601372) (lf 532543) (lf 532543)) (node (lf 16040943787) (lf 14093639762) (lf 16040943787) (lf 16040943787)) (node (lf 3375405) (lf 6567806593440074252326) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204363) (lf 3178857) (lf 9003074072938827055186) (lf 1204363)) (node (lf 1400995) (lf 1116971880478343184) (lf 1400995) (lf 1400995)) (node (lf 8634058123378647646346) (lf 864793388674187322) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712114405) (lf 9002956938666584981512) (lf 16712114405) (lf 16712114405))) (node (node (lf 1155085) (lf 1116982327450206224) (lf 1155085) (lf 1155085)) (node (lf 1974417) (lf 109962840096792) (lf 1974417) (lf 1974417)) (node (lf 135804250415303) (lf 963883583377424462) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732019261) (lf 97866467393556) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14161191059) (lf 963865988708352046) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 8855220867485170778140) (lf 16711622839) (lf 16711622839)) (node (lf 1892515) (lf 9298276037806919712880) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 111062620389426) (lf 3162371) (lf 3162371))) (node (node (lf 85835946946058649289785356) (lf 131954818023491) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 17248559293) (lf 900822191732899886) (lf 17248559293) (lf 17248559293)) (node (lf 132507057823949) (lf 972882535221231672) (lf 132507057823949) (lf 132507057823949)) (node (lf 3506487) (lf 7231952432688632627242) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10000375941) (lf 3277173) (lf 10000375941) (lf 10000375941)) (node (lf 1368201) (lf 8043600150440423374864) (lf 1368201) (lf 1368201)) (node (lf 5302181903) (lf 963872580610719802) (lf 5302181903) (lf 5302181903)) (node (lf 16577781943) (lf 115458116829196) (lf 16577781943) (lf 16577781943))) (node (node (lf 918820095555379338) (lf 117658683621400) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 133603213598867) (lf 1116992771199516696) (lf 133603213598867) (lf 133603213598867)) (node (lf 12691900403601495457816) (lf 1135039060915486832) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 141304224719085) (lf 7231952420594004721684) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10182981046451145187332) (lf 1135007172595253302) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 103916399583387) (lf 9297996768450533867548) (lf 103916399583387) (lf 103916399583387)) (node (lf 16443547845) (lf 9396019212) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 108864268189756) (lf 3178765) (lf 3178765))) (node (node (lf 10805813389) (lf 131955086876784) (lf 10805813389) (lf 10805813389)) (node (lf 125907840344261) (lf 1117002670428586030) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175194343) (lf 1062960575552520266) (lf 16175194343) (lf 16175194343)) (node (lf 3547567) (lf 7748515317645549535288) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3473789) (lf 13355901063) (lf 13355901063)) (node (lf 4093992973) (lf 981894679593959440) (lf 4093992973) (lf 4093992973)) (node (lf 50033618231379) (lf 927853686309896256) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955257345633878072) (lf 6936804511016068513804) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 13892722831) (lf 109961632309276) (lf 13892722831) (lf 13892722831)) (node (lf 134153036513428) (lf 117661166649368) (lf 134153036513428) (lf 134153036513428)) (node (lf 138003407790235) (lf 1135024767532761174) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007727) (lf 7748542319452104507412) (lf 1007727) (lf 1007727))) (node (node (lf 31337759301653) (lf 1135014320964337722) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575901) (lf 1117002669220626460) (lf 4362575901) (lf 4362575901)) (node (lf 13282196226605860044900) (lf 81370840555540) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375389) (lf 129755660517446) (lf 3375389) (lf 3375389))) (node (node (lf 778263) (lf 119857706909780) (lf 778263) (lf 778263)) (node (lf 127008023060679) (lf 9297996782744185028662) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194349) (lf 630578721601978376) (lf 16175194349) (lf 16175194349)) (node (lf 3490127) (lf 7969876248729490063420) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 155655) (lf 3211609) (lf 9003074065242245660740) (lf 155655)) (node (lf 4362346513) (lf 1135043458626453624) (lf 4362346513) (lf 4362346513)) (node (lf 12175256455500754599946) (lf 1080976072969682998) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727597867123) (lf 8707691939896383438856) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5033517067) (lf 109962102702096) (lf 5033517067) (lf 5033517067)) (node (lf 16040452239) (lf 864776894657298456) (lf 16040452239) (lf 16040452239)) (node (lf 12544308436063486623812) (lf 9298140903429819285568) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16980599027) (lf 891789699013197836) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805715081) (lf 878301994572759086) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651826838) (lf 981902372551442456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942181) (lf 1080983764853276756) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 103365502009386) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361555) (lf 13691846691) (lf 10537361555) (lf 10537361555)) (node (lf 1581247) (lf 9150548916650155622428) (lf 1581247) (lf 1581247)) (node (lf 9224444023324234301610) (lf 1564776) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408175) (lf 8707691956389057855526) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597587) (lf 3342697) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 900805697044971536) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713566560397) (lf 112163609329722) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147507) (lf 7748299120674179547148) (lf 8121147507) (lf 8121147507))) (node (node (lf 1946296333) (lf 107212852920344) (lf 1946296333) (lf 1946296333)) (node (lf 32439284424723) (lf 1080959575597105176) (lf 32439284424723) (lf 32439284424723)) (node (lf 118211661586583) (lf 117661166649428) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025499227619436) (lf 108861583835156) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14161240211) (lf 1116988376039227438) (lf 14161240211) (lf 14161240211)) (node (lf 1581241) (lf 900819991501651996) (lf 1581241) (lf 1581241)) (node (lf 1990851) (lf 860268901815189512) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 129754318340146) (lf 3227907) (lf 3227907))) (node (node (lf 10478020865789331144716) (lf 138551888207996) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 614467) (lf 9297996778346138517550) (lf 614467) (lf 614467)) (node (lf 1080994218402152652) (lf 891820484734795844) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3359035) (lf 8707809052178392956970) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (node (lf 3959808043) (lf 918836588229115920) (lf 3959808043) (lf 3959808043)) (node (lf 131405532684431) (lf 1135009369000935482) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528440295481) (lf 134149814779916) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1140973579) (lf 136350381572120) (lf 1140973579) (lf 1140973579)) (node (lf 16443187379) (lf 109964048203800) (lf 16443187379) (lf 16443187379)) (node (lf 136903762043081) (lf 981897982155374670) (lf 136903762043081) (lf 136903762043081)) (node (lf 141304224653501) (lf 9002839851673342902292) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1237015) (lf 109963645575226) (lf 1237015) (lf 1237015)) (node (lf 7010609527555859234970) (lf 864776895999770652) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7986815079) (lf 909804096918732812) (lf 7986815079) (lf 7986815079)) (node (lf 3440913) (lf 12617318460) (lf 3440913) (lf 3440913))) (node (node (lf 12684861589) (lf 138552156905596) (lf 12684861589) (lf 12684861589)) (node (lf 1026932878649893058) (lf 981896880630480942) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040943791) (lf 1062964968028889170) (lf 16040943791) (lf 16040943791)) (node (lf 3260741) (lf 9002893914660080746552) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13745036271621) (lf 3383707) (lf 13745036271621) (lf 13745036271621)) (node (lf 164930771042316) (lf 112159850397712) (lf 164930771042316) (lf 164930771042316)) (node (lf 133605361377491) (lf 1080976073640771648) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303956283609) (lf 7969822179145682452492) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 13892706439) (lf 112160655564828) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796951) (lf 138551887888408) (lf 31339772796951) (lf 31339772796951)) (node (lf 1794205) (lf 1117024662674407536) (lf 1794205) (lf 1794205)) (node (lf 115457138689183988937637950) (lf 9002956945263654748180) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 48929945329673) (lf 109964250579008) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559227) (lf 963882480913006620) (lf 12953559227) (lf 12953559227)) (node (lf 1621361844068098150) (lf 12819185706) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3490077) (lf 129755928952906) (lf 3490077) (lf 3490077))) (node (node (lf 1319063) (lf 136352529055828) (lf 1319063) (lf 1319063)) (node (lf 8486466157489772093634) (lf 864791189650931766) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7986913395) (lf 9002677715489687502856) (lf 7986913395) (lf 7986913395)) (node (lf 3260753) (lf 7969939299124273365052) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 945866979402203210) (lf 1138821)) (node (lf 12953329809) (lf 837748699420622864) (lf 12953329809) (lf 12953329809)) (node (lf 129206509478091) (lf 981884780365381686) (lf 129206509478091) (lf 129206509478091)) (node (lf 13724936103172250681444) (lf 846751503716155400) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11476770955) (lf 927831143100301328) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 85767544340504) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 113263389507662) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 9002956940865608237068) (lf 16846315739) (lf 16846315739))) (node (node (lf 1812111379) (lf 878307492130979886) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023607) (lf 1135026961187029016) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892581) (lf 1135039055815114836) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 115460130095146) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550627475) (lf 113263120769102) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 9150666010240467468316) (lf 1581121) (lf 1581121)) (node (lf 68727060930661) (lf 15838576735) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522863) (lf 7748515307749944885286) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 6862972500923845558288) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15906480325) (lf 1117002671233892410) (lf 15906480325) (lf 15906480325)) (node (lf 7986667575) (lf 91268860657676) (lf 7986667575) (lf 7986667575))) (node (node (lf 112709673787531) (lf 105564055535640) (lf 112709673787531) (lf 112709673787531)) (node (lf 12550856883) (lf 864791188308672536) (lf 12550856883) (lf 12550856883)) (node (lf 1108004270018969750) (lf 138551887888468) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 14020088513050675347516) (lf 9932963860) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15944596496403) (lf 864791194952532022) (lf 15944596496403) (lf 15944596496403)) (node (lf 1531963) (lf 9150404801462079504412) (lf 1531963) (lf 1531963)) (node (lf 7315726437) (lf 891817738707189768) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 108863999754296) (lf 3350935) (lf 3350935))) (node (node (lf 10537361557) (lf 113263389466702) (lf 10537361557) (lf 10537361557)) (node (lf 1663171) (lf 8855301942174068244526) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 107759119622212) (lf 1957999) (lf 1957999)) (node (lf 3506491) (lf 7231970454783723536440) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4765048839) (lf 3506553) (lf 4765048839) (lf 4765048839)) (node (lf 102816082649227) (lf 918839886764048400) (lf 102816082649227) (lf 102816082649227)) (node (lf 130855776862350) (lf 112163609378880) (lf 130855776862350) (lf 130855776862350)) (node (lf 66528305946681) (lf 8707610877302113878028) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3154239499) (lf 783715955829489692) (lf 3154239499) (lf 3154239499)) (node (lf 12685090965) (lf 963875879145439256) (lf 12685090965) (lf 12685090965)) (node (lf 67626072629275) (lf 117661435084884) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980549821) (lf 7305793440084505690132) (lf 16980549821) (lf 16980549821))) (node (node (lf 5838921751) (lf 927843788759089210) (lf 5838921751) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 9150449837458353291292) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986798631) (lf 12819005460) (lf 7986798631) (lf 7986798631)) (node (lf 3277077) (lf 111063828348996) (lf 3277077) (lf 3277077))) (node (node (lf 270359) (lf 981897979403911246) (lf 270359) (lf 270359)) (node (lf 1026932878448541828) (lf 981880382318870574) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8855513644349823500462) (lf 118754235899992) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3211591) (lf 8707809059874974351416) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188963496839159812) (lf 3539327) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1433647) (lf 1117004867438575632) (lf 1433647) (lf 1433647)) (node (lf 1089990970752647314) (lf 7896134310629814681664) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1153058410315284696) (lf 7231970430594467725324) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 9346855575561) (lf 89620667334684) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 119860458373144) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2072781) (lf 981897974504915022) (lf 2072781) (lf 2072781)) (node (lf 2105535) (lf 101166210285606) (lf 2105535) (lf 2105535))) (node (node (lf 84628054144109948558278664) (lf 927848738507571264) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 16980091067) (lf 1135019266753396764) (lf 16980091067) (lf 16980091067)) (node (lf 7315742795) (lf 12617244732) (lf 7315742795) (lf 7315742795)) (node (lf 3440927) (lf 129756465823826) (lf 3440927) (lf 3440927))) (node (node (lf 1269903) (lf 1117010368419266646) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 9150449851752004452406) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7718199347) (lf 101164197019656) (lf 7718199347) (lf 7718199347)) (node (lf 3277139) (lf 9002983988851651575868) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 8707836095766389784658) (lf 1138823)) (node (lf 319523) (lf 79170474541072) (lf 319523) (lf 319523)) (node (lf 129206509461643) (lf 9150666024534118629430) (lf 129206509461643) (lf 129206509461643)) (node (lf 16712114419) (lf 9002893888271801679880) (lf 16712114419) (lf 16712114419))) (node (node (lf 11476885643) (lf 963859940119330832) (lf 11476885643) (lf 11476885643)) (node (lf 12953444497) (lf 1134992876326060056) (lf 12953444497) (lf 12953444497)) (node (lf 103367511432038389123694614) (lf 131955087179888) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846119099) (lf 1098955282677825548) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570453523) (lf 927837191689322542) (lf 5570453523) (lf 5570453523)) (node (lf 1405189058732695606) (lf 6862972507520915324956) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1876131) (lf 9298140915524447191126) (lf 1876131) (lf 1876131)) (node (lf 2105593) (lf 134151828045866) (lf 2105593) (lf 2105593))) (node (node (lf 14698373275) (lf 119860190535770) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705601568) (lf 918834391219093550) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 139104396091627) (lf 801734198536060970) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309875) (lf 9002956955159259398182) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 12282290311) (lf 900819990696345616) (lf 12282290311) (lf 12282290311)) (node (lf 1062962225558880396) (lf 981896881435787322) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712130743) (lf 103363488743436) (lf 16712130743) (lf 16712130743))) (node (node (lf 112710479126669) (lf 13691805720) (lf 112710479126669) (lf 112710479126669)) (node (lf 16308986035) (lf 100061195714584) (lf 16308986035) (lf 16308986035)) (node (lf 48934106603545) (lf 1080983770759037018) (lf 48934106603545) (lf 48934106603545)) (node (lf 139105067245757) (lf 7748380189865518874644) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10182728842672787832836) (lf 927848737836482614) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178124558541550600218) (lf 918836589034422300) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693637) (lf 972882532000006152) (lf 7315693637) (lf 7315693637)) (node (lf 3260681) (lf 12348883000) (lf 3260681) (lf 3260681))) (node (node (lf 88521223348365) (lf 13691805780) (lf 88521223348365) (lf 88521223348365)) (node (lf 1459212463387459588) (lf 927851486078681134) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7449960495) (lf 945864779774967878) (lf 7449960495) (lf 7449960495)) (node (lf 3440961) (lf 7969840217733447778360) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 1053944579064422562) (lf 9298023783451228373008) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 22549217296) (lf 981894682815184960) (lf 22549217296) (lf 22549217296)) (node (lf 113643749955258445950943288) (lf 6789203536828359393292) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5301985295) (lf 864780749122306076) (lf 5301985295) (lf 5301985295)) (node (lf 103366442500244) (lf 1135012667535654936) (lf 103366442500244) (lf 103366442500244)) (node (lf 16846119123) (lf 138552156323924) (lf 16846119123) (lf 16846119123)) (node (lf 1056887) (lf 882786897804951572) (lf 1056887) (lf 1056887))) (node (node (lf 14429642887) (lf 981891933633462330) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311931) (lf 109961632448540) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577781959) (lf 891794096455729172) (lf 16577781959) (lf 16577781959)) (node (lf 3424537) (lf 129755526299716) (lf 3424537) (lf 3424537))) (node (node (lf 221199) (lf 1117005970372755534) (lf 221199) (lf 221199)) (node (lf 12027736550504384708614) (lf 7084387493895012302902) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584194665) (lf 76974940848136) (lf 7584194665) (lf 7584194665)) (node (lf 3162443) (lf 9002983986652628320312) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9731907717) (lf 878287698908119056) (lf 9731907717) (lf 9731907717)) (node (lf 11142328850567594852390) (lf 1080943082922999824) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933972369429) (lf 963875879145603136) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058410315055288) (lf 7969840193544191967244) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 2214731789) (lf 981891931620196380) (lf 2214731789) (lf 2214731789)) (node (lf 101717107859607) (lf 113255335444504) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553096503452) (lf 9150548944137946316878) (lf 138553096503452) (lf 138553096503452)) (node (lf 2023663) (lf 111061815083046) (lf 2023663) (lf 2023663))) (node (node (lf 84628054252200188107194376) (lf 981890282822516800) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 139101174472861) (lf 9150512887853136592924) (lf 139101174472861) (lf 139101174472861)) (node (lf 16846266603) (lf 13288333382) (lf 16846266603) (lf 16846266603)) (node (lf 3162407) (lf 134154915053656) (lf 3162407) (lf 3162407))) (node (node (lf 1564815) (lf 1117012567442522202) (lf 1564815) (lf 1564815)) (node (lf 119310502109321) (lf 109963377279030) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443662515) (lf 111059801817096) (lf 16443662515) (lf 16443662515)) (node (lf 3424597) (lf 9002920942854914785348) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 286725) (lf 3473751) (lf 9002983993249698086980) (lf 286725)) (node (lf 4362346525) (lf 1135039058432458864) (lf 4362346525) (lf 4362346525)) (node (lf 118760746287240) (lf 1135017069474971702) (lf 118760746287240) (lf 118760746287240)) (node (lf 16309182643) (lf 134149546344456) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033271307) (lf 837759150552727568) (lf 5033271307) (lf 5033271307)) (node (lf 16040452267) (lf 9298275985030361579536) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 8043744292016778559552) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389615707) (lf 7969876222341210996748) (lf 8389615707) (lf 8389615707))) (node (node (lf 88520417976457) (lf 1134996726765027356) (lf 88520417976457) (lf 88520417976457)) (node (lf 7010591510958326464662) (lf 131948912214040) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777825) (lf 981902372551442516) (lf 1777825) (lf 1777825)) (node (lf 8658067577) (lf 134151559610406) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959644171) (lf 1116999922857476160) (lf 3959644171) (lf 3959644171)) (node (lf 516155) (lf 1134992876326518812) (lf 516155) (lf 516155)) (node (lf 16846250187) (lf 14497079384) (lf 16846250187) (lf 16846250187)) (node (lf 3391789) (lf 6789167522324991524902) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335435) (lf 3211625) (lf 9003074076237361938520) (lf 1335435)) (node (lf 1466531) (lf 1134986279256260624) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 8855301948771138011194) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980549861) (lf 1098953083654569992) (lf 16980549861) (lf 16980549861))) (node (node (lf 1140957195) (lf 1134996725959720976) (lf 1140957195) (lf 1140957195)) (node (lf 16174817425) (lf 112161863352344) (lf 16174817425) (lf 16174817425)) (node (lf 119311441649815) (lf 981897981886939214) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926889558125) (lf 101165002326036) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12013723795) (lf 981880387217866798) (lf 12013723795) (lf 12013723795)) (node (lf 12953526455) (lf 9150368772665060474908) (lf 12953526455) (lf 12953526455)) (node (lf 1990891) (lf 1564767) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 115460666966066) (lf 3187075) (lf 3187075))) (node (node (lf 10477894764999764770828) (lf 131954818703472) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9445602264933595545760) (lf 918836590242381870) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 139104396091597) (lf 105015709335608) (lf 139104396091597) (lf 139104396091597)) (node (lf 3178809) (lf 8707709972986590625834) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13221601413) (lf 3309941) (lf 13221601413) (lf 13221601413)) (node (lf 1515657) (lf 9150404794865009737744) (lf 1515657) (lf 1515657)) (node (lf 100949364644899552838074382) (lf 981886979388637242) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577650871) (lf 118756651761676) (lf 16577650871) (lf 16577650871))) (node (node (lf 918820095354028164) (lf 117660831105048) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8929061901273685835922) (lf 1135007169977434136) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549304248486510616) (lf 1135043458961997944) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 17249050869) (lf 7748461254658811691028) (lf 17249050869) (lf 17249050869))) (node (node (lf 10537312403) (lf 1135014320695902262) (lf 10537312403) (lf 10537312403)) (node (lf 138001394393259) (lf 900825489059872796) (lf 138001394393259) (lf 138001394393259)) (node (lf 134156258156740) (lf 765688908842614796) (lf 134156258156740) (lf 134156258156740)) (node (lf 3244301) (lf 111063291478076) (lf 3244301) (lf 3244301))) (node (node (lf 12684894365) (lf 131955087138928) (lf 12684894365) (lf 12684894365)) (node (lf 112713432342661) (lf 1135017068938100782) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175194319) (lf 1062960569982378058) (lf 16175194319) (lf 16175194319)) (node (lf 3178821) (lf 7969876246530466807864) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (node (lf 7315365931) (lf 1117002668415320080) (lf 7315365931) (lf 7315365931)) (node (lf 102158438020456222141603906) (lf 112163071623232) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905775554777) (lf 7231952416195958210572) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11745222795) (lf 109964250284060) (lf 11745222795) (lf 11745222795)) (node (lf 134153036562580) (lf 119860189937688) (lf 134153036562580) (lf 134153036562580)) (node (lf 1126020317460381850) (lf 1080983771027472474) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1007711) (lf 9002920916466635718676) (lf 1007711) (lf 1007711))) (node (node (lf 31337759301641) (lf 109964048203811) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389140541) (lf 1135017067730141212) (lf 8389140541) (lf 8389140541)) (node (lf 13282196226605860044900) (lf 1062930883168428052) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391773) (lf 134153707094086) (lf 3391773) (lf 3391773))) (node (node (lf 516111) (lf 119859854393428) (lf 516111) (lf 516111)) (node (lf 118210990497927) (lf 900825490804703286) (lf 118210990497927) (lf 118210990497927)) (node (lf 17248952557) (lf 81372987424776) (lf 17248952557) (lf 17248952557)) (node (lf 3178833) (lf 9002893916859104002108) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 945864780378947654) (lf 155659)) (node (lf 10805813393) (lf 702640708586242064) (lf 10805813393) (lf 10805813393)) (node (lf 12175328513094792527882) (lf 1117004869988712502) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66528306159701) (lf 7231970428395444469768) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 80396297311661228071944203) (lf 109964250185744) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 96218744414351) (lf 109961631989784) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544182333624451366932) (lf 9150666030031676768320) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16980599019) (lf 909804097522712588) (lf 16980599019) (lf 16980599019))) (node (node (lf 720655664502898824) (lf 837765199141748782) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653868811560468630) (lf 1117010363385823256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876647) (lf 1117012562409111636) (lf 876647) (lf 876647)) (node (lf 8658034753) (lf 107763548586026) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361547) (lf 13691846819) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 9298122869240100470812) (lf 1564859) (lf 1564859)) (node (lf 1941613) (lf 852063) (lf 1941613) (lf 1941613)) (node (lf 3440943) (lf 7748479278952925855782) (lf 3440943) (lf 3440943)))) (node (node (node (lf 7158066364012550996100) (lf 3178861) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 918820095554453520) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15906480331) (lf 109963645714490) (lf 15906480331) (lf 15906480331)) (node (lf 8121147495) (lf 7969660049559096819724) (lf 8121147495) (lf 8121147495))) (node (node (lf 1946263557) (lf 95668450738200) (lf 1946263557) (lf 1946263557)) (node (lf 11289668611578869858322) (lf 1116988373152940056) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1108004270019068102) (lf 119860189937748) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 114852675792889672658419772) (lf 111060607123476) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14161436819) (lf 1135002774548742190) (lf 14161436819) (lf 14161436819)) (node (lf 16711688377) (lf 918834390011133980) (lf 16711688377) (lf 16711688377)) (node (lf 1990819) (lf 12818907144) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 134152364916786) (lf 3285391) (lf 3285391))) (node (node (lf 10478020867438799912972) (lf 138551887888451) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 680003) (lf 900825490267832366) (lf 680003) (lf 680003)) (node (lf 1135039063399416012) (lf 909834883244310596) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3391803) (lf 9002956957358282653738) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1006706695) (lf 3408249) (lf 1006706695) (lf 1006706695)) (node (lf 3154468875) (lf 837748701165731856) (lf 3154468875) (lf 3154468875)) (node (lf 130855776895174) (lf 8043744288718243676218) (lf 130855776895174) (lf 130855776895174)) (node (lf 70926621122617) (lf 6272640659568023879692) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1140973575) (lf 136352529055768) (lf 1140973575) (lf 1140973575)) (node (lf 12685041813) (lf 112163071459352) (lf 12685041813) (lf 12685041813)) (node (lf 16711885001) (lf 1080977173957705806) (lf 16711885001) (lf 16711885001)) (node (lf 17249050813) (lf 7231970434992514236436) (lf 17249050813) (lf 17249050813))) (node (node (lf 1677910023) (lf 109964250529850) (lf 1677910023) (lf 1677910023)) (node (lf 9224227824150620029098) (lf 7896071240443822080028) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274567) (lf 945832893937762316) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 129754989428796) (lf 3457297) (lf 3457297))) (node (node (lf 12684861581) (lf 113260637093966) (lf 12684861581) (lf 12684861581)) (node (lf 918844288368394372) (lf 1080976072432812078) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040911055) (lf 1098993765584617535) (lf 16040911055) (lf 16040911055)) (node (lf 3293509) (lf 8707755016679445807160) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1188959098322862084) (lf 3408255) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 164933992415274) (lf 963882480107700240) (lf 164933992415274) (lf 164933992415274)) (node (lf 1089990970954113218) (lf 1117004870659801152) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 141303956283577) (lf 828739304229896204) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13892968591) (lf 112163273539612) (lf 13892968591) (lf 13892968591)) (node (lf 31339772698647) (lf 113263388508184) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980336845) (lf 1135039061183922288) (lf 16980336845) (lf 16980336845)) (node (lf 2105595) (lf 9002983966861419020308) (lf 2105595) (lf 2105595))) (node (node (lf 48932092846101) (lf 112163072270400) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115557187741) (lf 981896879422521372) (lf 106115557187741) (lf 106115557187741)) (node (lf 1621361844068098148) (lf 12819251250) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3522845) (lf 134153975529546) (lf 3522845) (lf 3522845))) (node (node (lf 1319055) (lf 138549404860500) (lf 1319055) (lf 1319055)) (node (lf 7896134315035445444742) (lf 7896071254737473241142) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255348851) (lf 91268592222216) (lf 8255348851) (lf 8255348851)) (node (lf 3293521) (lf 9002956967253887303740) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 8707809069770579001418) (lf 1204357)) (node (lf 1319057) (lf 864770297587499024) (lf 1319057) (lf 1319057)) (node (lf 113813212455051) (lf 1116992771199762486) (lf 113813212455051) (lf 113813212455051)) (node (lf 13724918087124272316500) (lf 8707709954294892953608) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13624254603) (lf 927848735286345744) (lf 13624254603) (lf 13624254603)) (node (lf 1581231) (lf 963856087935844376) (lf 1581231) (lf 1581231)) (node (lf 48934106587207) (lf 13691846740) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315707) (lf 972854492306014220) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422724115) (lf 109964250431534) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 1117024657037197336) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925349) (lf 1135043453861691476) (lf 1925349) (lf 1925349)) (node (lf 2105597) (lf 118758665027626) (lf 2105597) (lf 2105597))) (node (node (lf 14698111123) (lf 113263121031246) (lf 14698111123) (lf 14698111123)) (node (lf 11806208975238779568160) (lf 9298239962830412316700) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8389533805) (lf 16376127604) (lf 8389533805) (lf 8389533805)) (node (lf 3162419) (lf 882796793409601574) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630585349) (lf 3375473) (lf 4630585349) (lf 4630585349)) (node (lf 12282355879) (lf 918829991159250960) (lf 12282355879) (lf 12282355879)) (node (lf 13758931085) (lf 1135017069743407162) (lf 13758931085) (lf 13758931085)) (node (lf 16712130803) (lf 93467883945996) (lf 16712130803) (lf 16712130803))) (node (node (lf 112710479093899) (lf 107215269134360) (lf 112710479093899) (lf 112710479093899)) (node (lf 12282388627) (lf 109963377033240) (lf 12282388627) (lf 12282388627)) (node (lf 1108003719927611542) (lf 981902379933450326) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14020102025498824900668) (lf 129752305074196) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 46730922074131) (lf 878307492667850806) (lf 46730922074131) (lf 46730922074131)) (node (lf 33539064487979) (lf 9297978754052024352796) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852597349) (lf 909801897895477256) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 111063023042616) (lf 3178761) (lf 3178761))) (node (node (lf 103914386186381) (lf 13690896419) (lf 103914386186381) (lf 103914386186381)) (node (lf 1728707) (lf 9150449847353957941294) (lf 1728707) (lf 1728707)) (node (lf 7584211023) (lf 1062957271447494724) (lf 7584211023) (lf 7584211023)) (node (lf 3350935) (lf 7305757431078695960632) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3539321) (lf 9597689991) (lf 9597689991)) (node (lf 129205167055019) (lf 864770298930003984) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071970524325265550) (lf 927851487286640704) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 70926621024313) (lf 6567806579146423091212) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 5301723147) (lf 878297595318222876) (lf 5301723147) (lf 5301723147)) (node (lf 16443220153) (lf 981890277923356696) (lf 16443220153) (lf 16443220153)) (node (lf 12765696389844703002650) (lf 119860458373204) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980484285) (lf 7453367392674450538516) (lf 16980484285) (lf 16980484285))) (node (node (lf 12282159251) (lf 107214866645050) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 9298023790048298139676) (lf 1548349) (lf 1548349)) (node (lf 6912794663) (lf 9932890132) (lf 6912794663) (lf 6912794663)) (node (lf 3293461) (lf 115461874925636) (lf 3293461) (lf 3293461))) (node (node (lf 270351) (lf 981897981551394894) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 1080959575597416494) (lf 1630279) (lf 1630279)) (node (lf 1974385) (lf 1062968266563772504) (lf 1974385) (lf 1974385)) (node (lf 3227975) (lf 9002956965054864048184) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9731907719) (lf 89619861889040) (lf 9731907719) (lf 9731907719)) (node (lf 61026049810471) (lf 1135019265948090384) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206034056095482002) (lf 8043708263219759530048) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410315284664) (lf 7305757406889440149516) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1140973581) (lf 107212853379100) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407757334) (lf 131955086458904) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1679517) (lf 1117005965339295822) (lf 1679517) (lf 1679517)) (node (lf 2056439) (lf 103365233573926) (lf 2056439) (lf 2056439))) (node (node (lf 84628054252200188107210772) (lf 105564055699520) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 139100906021021) (lf 927827290783072284) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315742763) (lf 13154902084) (lf 7315742763) (lf 7315742763)) (node (lf 3473695) (lf 134154512400466) (lf 3473695) (lf 3473695))) (node (node (lf 1564827) (lf 1135024766928781398) (lf 1564827) (lf 1564827)) (node (lf 119310502125765) (lf 9298023804341949300790) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577896691) (lf 103363220307976) (lf 16577896691) (lf 16577896691)) (node (lf 3293523) (lf 1098981670956892220) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 9002984000946279481426) (lf 1204359)) (node (lf 352291) (lf 963849490866044944) (lf 352291) (lf 352291)) (node (lf 8634058124478226456770) (lf 9298276005921082507318) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16980549875) (lf 9002902895471056437256) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624369291) (lf 981874338628845584) (lf 13624369291) (lf 13624369291)) (node (lf 16174669969) (lf 819750793317302296) (lf 16174669969) (lf 16174669969)) (node (lf 119311441748167) (lf 136353133691000) (lf 119311441748167) (lf 119311441748167)) (node (lf 9298289549712696230074) (lf 9003074034455920082956) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10134659219) (lf 927848737299611694) (lf 10134659219) (lf 10134659219)) (node (lf 1405189058732695576) (lf 900815593455075356) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1925351) (lf 9150666042126304673878) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 101167015591986) (lf 17249018049) (lf 17249018049))) (node (node (lf 8043618171440365453450) (lf 119860190797914) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705568800) (lf 7896026214343152943150) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 132507057873101) (lf 828755796300333098) (lf 132507057873101) (lf 132507057873101)) (node (lf 3326259) (lf 6789203553321033809962) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9463472261) (lf 3539313) (lf 9463472261) (lf 9463472261)) (node (lf 15503646887) (lf 918834389205827600) (lf 15503646887) (lf 15503646887)) (node (lf 1695823) (lf 1080976073238118458) (lf 1695823) (lf 1695823)) (node (lf 16577880279) (lf 107761535320076) (lf 16577880279) (lf 16577880279))) (node (node (lf 702640716170477700) (lf 113260637044760) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102816619585683) (lf 963870381587218456) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426882073) (lf 1117012567778066522) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599021) (lf 9002758786880050085908) (lf 16980599021) (lf 16980599021))) (node (node (lf 10182981046451145187346) (lf 107214598209590) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 103916399648939) (lf 837755298235498524) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852564549) (lf 1062924286098661384) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 129754720993336) (lf 3293449) (lf 3293449))) (node (node (lf 103914654638229) (lf 117661435084835) (lf 103914654638229) (lf 103914654638229)) (node (lf 1459221259480481796) (lf 109962840408110) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449731119) (lf 1062958370959122502) (lf 7449731119) (lf 7449731119)) (node (lf 3473729) (lf 846777891995222072) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 1053937981793255562) (lf 112163608985616) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 184725470298128) (lf 1080973874617516096) (lf 184725470298128) (lf 184725470298128)) (node (lf 113643749955258445950812216) (lf 6936777489418304241676) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9731956875) (lf 878307490923020316) (lf 9731956875) (lf 9731956875)) (node (lf 134153036562610) (lf 13691846680) (lf 134153036562610) (lf 134153036562610)) (node (lf 14698569883) (lf 981902380201885782) (lf 14698569883) (lf 14698569883)) (node (lf 1056879) (lf 9002893894868871446548) (lf 1056879) (lf 1056879))) (node (node (lf 14429905047) (lf 1080966176089964602) (lf 14429905047) (lf 14429905047)) (node (lf 4094124061) (lf 963880281889751068) (lf 4094124061) (lf 4094124061)) (node (lf 16577781927) (lf 909808494965243924) (lf 16577781927) (lf 16577781927)) (node (lf 3490073) (lf 134153572876356) (lf 3490073) (lf 3490073))) (node (node (lf 516123) (lf 1135020366734786638) (lf 516123) (lf 516123)) (node (lf 118211393167559) (lf 837769591886659638) (lf 118211393167559) (lf 118211393167559)) (node (lf 8657969261) (lf 6789032397843495747592) (lf 8657969261) (lf 8657969261)) (node (lf 3195211) (lf 1062950674377801784) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13490004101) (lf 783715955024183312) (lf 13490004101) (lf 13490004101)) (node (lf 11142328850567594852366) (lf 1116971880478834704) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158341) (lf 981890277923520576) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153058410180837560) (lf 846753702739410956) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 2214731785) (lf 1080953531236483100) (lf 2214731785) (lf 2214731785)) (node (lf 135802102669463) (lf 963883575726948376) (lf 135802102669463) (lf 135802102669463)) (node (lf 778331) (lf 9298122896727891165262) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 115459861659686) (lf 2023615) (lf 2023615))) (node (node (lf 1269787) (lf 981891934036115520) (lf 1269787) (lf 1269787)) (node (lf 16980091037) (lf 963856087936303132) (lf 16980091037) (lf 16980091037)) (node (lf 15906726091) (lf 13557555274) (lf 15906726091) (lf 15906726091)) (node (lf 3260711) (lf 15838576744) (lf 3260711) (lf 3260711))) (node (node (lf 855771900466610318) (lf 1135026963804553306) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 118760746303684) (lf 963880283634581558) (lf 118760746303684) (lf 118760746303684)) (node (lf 16577880275) (lf 115457848393736) (lf 16577880275) (lf 16577880275)) (node (lf 3539285) (lf 7969939303522319876164) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p36477 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bb23bcc86b0dd9170641985c08a2720842894777903e144a3bac8230a2507a63bc81e88ee31ddc0f447638ef607a23a1c77503d11cce3b881e883171d8c0c5408f8e86023a008c73300211cc639880108e5b1cb400847298e520042392c7250021447602487d286730e1c19c433b870e0cea19ec3870679135e27f84d68933140424c449d8a02127224dc5010935111e2818446881b0eb42064411875a1042205c3ad081511ae1d7846aa213089488450518762414287cc38f21f10f4e1d883d2a1cb0e348725071876241c2878c22521e1439e1c790e6a1db0edc87650a5876a429223bc60708ed426e1da909a87870ea41e15097870e425a84ec3b5213942361d5908ca0e7011c8395065871e419214ac3930529096e112825a84bf089412f425d844a0972815c3b520550f461d883d0879b0ec41e64427876a109a210c3b50841107e1da841e86130e44184430d87220c32187c391061d11be1db846e86ab0e3c1aa434f871e0d3a1a6c38f06990906111824084c308941305039813240e281fc225207d11c61db847087e70ecc1f9430787220c1a185c39106150b1e11382c684c7089413143f587660fd21f8c3b307e10fb61d983ec87df0ecc1f74423876a108a212c3b5084911d61db8474874f0e341d350438b8e410a7cac3b31f29435e11290d6a0f30e4483c511b8092412a85ac2b1216a050a88cc4350b611d76429875ca22f137c0ff47738ee607a288ad0c50781444e3d28809903a20223d1c8530f45444602f81fea21f185c886c3c122171f3c4234ebf822e3e7275dcebb1d7d4426142809904bd441e3ab8846a20b157c33b50518a8641427ffc59d0b4614c27cac0670ac20fd2774c2270d261a3416340eb81d6039c01743c187520f0276dd0f70bd13af675e847b0912121476c4ebd9d7a120c23f8eda9d7b3ba42458ffe88e70edc2394ebb9d763af42458f949d77120c23f8ebaa207081c1ad9101830606a287fc1830a0243ec2328811102621b44308765100606a40ea84988edf1f143b750fd835209ac0d350fb83121a2c23284d6a1f31a4c1a743d380860f4a87bc5c50b8614c2428c85310a143d676f900708fa400a7cec3a9007a050486283c088e7181c2394c2998522d541ac8b429f33190c1f284b49d7f3afc7ce84811f3143ce7698fef09023f9a239c12f08e543c61da858b0a6143be0229068a0e3011c8384351871e0d421eac42907a943b60928474a1d7157c2ad8702856308841584c2986be0d9461450e9876e049423950e78d260d42849c7152125439638c83a6a1c70edc23950e18a9e014c2b590df80e24376415873f90361cfa7fccff908823ff286dc0d105010d4e1c78352a1b30e3c3498352a1af162c0508260a1ab14e42b550d38ba2173429843bd87520ef2868c7210a11433e52f80ad16b1433629c83c0a1971bdc377867ca1931c2435850c7871e17e42fe834e8f9f206c3e7475790361d5a862c7d10eb31edc3ac50c38a3e148434f50c18a2e146434f50bf81ca114a85ec38d0e4608641d350bb8b720e2c068827e9073217c4308838a1731c2c1cd50b7875214f41df50b58f2e1d4a859c0c90e261c0a857c723215d42c60b684890281417e2f98489022e186482f82b28f2f21643cb50af84321422856c0e5021d11de097847685eb0e2417a50ab8e721f22854c037077d429e1d9806101de0fd2161c02f208a0b0c18550a5812e1082851c5b3005e06340ff50a18f721e2e436878aa13f07c40fe810e8ecf21843b340c98d1e1a3429840c5818a0054064509d812e108a827c0ef209d426e04b8424a1330114830802ea12f1a2c0c4833aa12b0e3c34d90938b861c0a848c38f0d3a1c0a847c48b022e050a846c55700aa0f7239cc85b0e7119fe34987028cf719fc378867aa11705dc844c80110da1d6a843c7270f8d421601f81090185420e05f81b1037a07fa418c34503fd070e4258830820f070c08380bea103070c0db81fea0ff1aac30c507d8a9e41ee2ee85688e5f1cbc4228618a0f3191c0af830a8fbb1f7442c87c6a0ef00a400a83d2a0eb072c0a543c38a7e00f424583c2a0e714b428c9071886e0f52837c4830232050a836c64702be12ca3aac8350ea941ae0f4881310c21dca42ac75f103a2152834c095017d419e1da858b0142108a832c69b069d418e04a828304bd4186090811f03fd417e3cb8859108141662a880070ad61df682c877ca09f174c2294f138ba6115a3c1cf1304ce3d1a1e7c3b1079d00260048003209d1cd639a87828fb31e0440d87d8a0bb21643ee47d387620f52393c7270fa5001e00380010aa208c282dc7d320b32164412504b8762412a82bc7d50fbd1eae39a87aa8feb1cbc3fa505580120004829c54f07b5414621a83d4904f15ac395c72b104d1e6e397879a8fab1cac3ea504f8aea103a826c3b107a5412e2a283d4a09321643be50478aa215aa3a7c83d0e9d16ce0ac815d005d16be2d985170b5d41160ad8157005d410e209845283cf079c0ee8689067a1acc820c7ad10da21721cec385073940fe04c828504c540f603b807d005d40ee0568100a073088c147825aa06f06d40e081fea06b19640b98af8a06711944e050318dea1bbc0c883509f833efc2ee8fc0a05f017c03181fea057011c815502da05a40bc0198e28a05f379c816c03500723772815c42d07a9) (ReplayFast.packedGroup 6 0xe4c6d3c56100ce09026d2cda51b4e37643298dd29b4f196432a8dda9b4b36946d386511b55497628f801d0481496e2bf909aa4b30fe41e952578f9e0efa92ad18503510f662a783d8a4a7136c84d5251893e493e02e83f2a49b02342bc8410a4970d6c1b48c4ca493073c1c052478ca2122430b52458a8a41c2921c39107260e345cdcb9b062e2a8a920c5fb0c5148fe1c78391247b04bc30382c687a3010c1e8523b808e1f4a91cc31715b92fce647831717e548de3ca86eca46b0e3c1c9922ea4670e3c1c99170a46305048838616a45f025412d522d8a8610d41e6522b8a9e014c1ee52298a8a0f4a913c54f21a948961c9838d0551488e24f90e8a443151490fc3fd07a54876889849aa40712fc901517b870e1a243bc47a18f421ee2302c60522f5486e34486b2a433085c868521783e6139a90ac63102a6126a909c09b012210f2908c051006e01c485583bca41f0f5c201520d8e3a19e2905c0df01c200ba904c853224b44941cf520783061a2419d5205842e14228bac36b049a45d2901c1530c621262900c7a30f6147fe3d78820a3fb0aac8fdc60b05c9454e1b19152a3f3411401782b70615426604a8225213140a618b81510c660bda7f0cfe11fbe19548144fe18ca219647f051f78b2e1ada8fac15f096d47ce318865e831b06340e851f1825a04a40ff51efa0c247b6020814aa3d705440a98c0aa3d306441b981d0a3cf1a1c86451e5871e06440ff519181da171c8c851e383220d4a8f0ca671986116465451df846e0a528cdc25f0b96466a8eec5d301de115289bc0e9226d46f60aa91bca3b70d64126914ea3b306fc83051d7867a0e748eac7af0f75474e04a917ea35346a41df517f8b02097a3dfd0a104fd1e161bb917e8dbf09341ac82710f0a1e243c587bf04fe1b7c1ce51d18322439a8e7c68b217547360aa863503d21e9417a51cb807e02fa8e4c0510465471e2c48260a38b1a1c3595157a2ae06ba8e1d1b9035147060208082a37f055c18351b782be12d20f3c24d03cd42ee12690bb236e0cf28dec63505e946ee8a881aaa3731db43da51b78f5e1e328a9c1830d12454c0d551b58eba1d0a8d9c539077d46c68a886b0a35f011405f51ad830a135a8d5c72b0a2546a62b591a78e561f228b0d161073d46960239050a3470f7c2274ed19fea3b442458fe4a343010c1e7519f8eba46763de839ea337162c229519987c611428cbc767035546560ce8350a3270a942d7519187c611528c7c4c908dd463615185aea3171be42f441a78276069a8c4c39d230f06ac8c2c76d0f81460e03584028c03180432450a38172428a8b9c18322e5063e0c6818f005d45ce1b19172a30305440bd517f832243628bec63f0e0545ee3008702a2f316fc13f517783060d6c0d5514186d245028bac18322e71a2419e51718b0209728b7c70b22db0e748b5c6b322d320cc3dd5167849a0cf28b2c047079d458e1cd9161a1ea05ea8afc69d09cd457609d8176a2b718d48acc15509350b1634b8195058a0d528abc7690eba05da8aac7670ee5454e35991518ede21a28a7c1890d160cf215fc2bf060d45363b687a4a297097c1aa51498b9217a28a3c54307994516892839ca287054c0bd51418e160e7289fc56107e544f60fa810ea277061434384d8a2731edc4335137882e028a86dc8370f161eb486d827e83cf1a2435981e710ba1e2c13f5135827606a2899c3df08aa44c637e84b4a25f05d43b08818a25b081c895c711073944a62da827ea24f093413f51258ea21f02891c39d04e61e243df5121830a06aa88fc097018d443e36d839c907f1f0c41f50fb8e4a1f1a87ac75f0f81436e0ee833ca19b061434390b988ca135a858c5bf050142a63fa87cca1271a1c26b508f90661aca841c15302ed418e1fa8402a0bf02640508452a0a7015c02c81fea07707a440f48758b8e1152439c53f221d21c62e385e890df0f7c25a486d9bce120c703486b8d6214ec3594861808a420a161c3910585217e110905e90b73af487a4859806a42c2429c2052075212e27f90fa908b00dc866468f8d1e424a1eac3b507a920f61c590da906b0e1485c481d875242a240dc3ab20a5041e01f8106902f00f484747c5844a418a157c221055d0e7e1c2839e84ff0e2c13f43d987560f621eec3ab07b90bde1c482f6846708741194231843a08c2117c21d045d08d610e823485030e2c140427b871609ea207c3ad081d09f61c5827c85670884159439b870a0e6a1ccc38507310e5e1c28396877f0ea41df43bb87520eea234c3af08d10f6e1d583da88cf0ebc23344d989fe13623b1c7c50ec51f0e3e287c28f2b1f143ca47618f8a1d820f4c81d03d11db640e876c8fcb20743f247b7903a205a3a8c81d0ea11d7e40e875e80231edc00847418f6e1d023cfc7b70f3d1cc640d87308fdf206c3f747f790361fda047c83d011d1e4641e87908f1320f43c447fd90a61ff2402c853100920ce430885e9027218440947fb90c21fea3d7c8610f5d1e1e43087868ef321b43bc473390da1cca408c86d1021200643688008f5b21b43d647a190da1e82411c8351089203e41a880e8317212c0c547eb90961faa3f0c84b0fc11d1e42587468b83216c2e0480d90b620323f4c85b0fd11dde42c87768e4b216439247f390b21fca376c8750dd9208643786ec903f21cc376477b90e2)) (q (ReplayFast.packedGroup 6 0x349e18882e317bf0114594c12502952ace23f86d51b2d05a66b7843905d605a418c924307220e341c78bdd246a09346b641698c9608d40228d6f08720bac0b48d9704a711fc6c1812520e905a60e5816905b635cc12983371ada497c222c5170707149c3144253871e0e441c68bdd17ca0da45944169871e0e4436a8d73246a05a46b64235862235542458d97046a1b5416e423586220e3c1c6924905b905a619b8ab2811f35bc21c82eb1a86023c286853d0a7e364c6cb92771ada0e3c1c68169066e35cc369838105b606846aa8117007a42d20b4c38f07222f7a047cd6f08720bac6a1838f07220e340478d5502d22fb45ef8319182e08d416d86231ae60d7460c42359ade10e417580450622365c16f85f30c2e0724420814b0f2e0444158416988720bac1c88abc811f35bc6a18117252e3e7401e811708720bac6a18d2702d205bc0b2816b1b0e34bc01f823525360fec6bd8055011d08d621c804d00ba35ec2ab92a8811f10e42ab83a9043a0e0c1e087c70e4e41243cb872507b608d4157818708821114129808f0ee14aa61e08233254b1cd43e84dd18a220ac2235c38f072248fc93d8d771a86360c2358d9705a617f46aa82c71ba2120400b8025254a02fc94bc43901e6042494b8d2ea54b355401e9115834244540a1529b82d6020c697527186c6309283fd2351ad911ae6bb927b1a8611ac9388d55007a0e3c1c882c7022248fc6c1847f0be24aac30b92a508760f0c6c987d120fe1d646b9814105924a6c6b852a5a47e49ec6a18d7708d649c46aa838f07220b1c00b8111004a360c23f92a5007a1d540a181a1018d11ae91f8d8308fe17c41d4852724be35b49548d93255e10ec958861910821fcc23584d3213635fc2bc92aca55f4aa46c9923f1b0611fc2f88005255e1f34411861925631a8421d926aa55f360c23f83c0a55b10e410e87770aa23632954c52724be35b49548d55059e099c6b952a9a47e360c23f85f12552211c30c86a1071e0e3435592491ae54aae42392a98f9e0f0a953c7c7209208c2952c7cd07854a8e00b802501854a8601f8083253f00740614dd18222374294ec017004a031a94dc391071a4a6618b831917d94a5e0289282a0ff120c2f8907ea52b048c94a4a9f862a0c6454f526b8a3249aa92fc38f0726497a94ac04520e94a4623f8616a51b194c30b525b845201ac12444338866496a93bc38f0726160492f46fb80a61bea82bc54f00a6177482ac06f1b8b43742b44dab8ec6202c9014d6b8cb215aa37dc44107b510e66b582450872371469780331a850026220800920ae415221cd2771b8a000437d8d6b1b5636346bd92891aee10e49484dc59b8a4a3437d8d6b1b5649746c68d7b1aee35b41228d2f00a610e2949c54f0ad137166e28d431b264a4c1348d6ca52749746b54dc59ad63714948d25d1ad9371694686fb1ad636ac6c68d7b1aee350c21580851afe11042bc840f0fbe1f5440d80531b8910e621684391afe364c2ba8441011a206c947d057081d4a366c685391ad636ac12283bf0f921cac3e887410f8e1c9c6bd8d2f1b43014c2a78da0a51717ec8715289806e34ba943cbe7062e3182942c52704c5374608c838f072248fc16385fd1ba14a0e01b83c1215601ba940c49521c549fe01b87d10f921d043958071062e435293ec51f0b6149761c783910726368e12e925d04b51bee37d8da324f7363429c8d769b471bec6d18d6aa4f31e8c3a145678e56159a93bc2451ad549d62a086290a4e16a2939c5150a3e16b2938c38f072249be09182c6a4af054c8f9885590aa05da6d1cda31aee363492b926f24e249b46cb52719b5635ec93882431ae149c63299226a4df20ac3e783bf006e3712936c5410da218a4935c5270b6149a62a086d10c51495e3258dab1af636346e28037244e495c4154ebf89163afa933c05300e149963e390b6a4c7014c0b580709b47368c6c6525f812a098a8d5c7cf1039368e6d18dc5848a34ba6d1c06b1b561c0437a8d930bd2100c2ee8c9c9b43206c03784590ad134f62c580a104c534e6404881e8df735ac6d5839107261bec28a85330a2e14642a285430482013400e801f1b2e0e3c1c882c71ade35ec6c683ab0be608841c7839304c6153c69e87270eee34e440d8da3087e15d42118da09a7b20942b485dd1b2534e62a783ab0e4e1ddc40d85790aee10fc2118dc49a6b46ac2b54d2d8aee1dda37dcd6b0df634f437f8dab03f612e425a839107261f4c00980170092010c1208d2d1a6a14848718d39092e11f466a4d3d8df635ac92f8d3ca4c31d5c0a1525f879a0ff469752478af2103a69ec2451a7936ee57c8da5a4be303a6acc0351aa91bee6b58dab0e0207f41c8839308aa1bec3e98013002a090428f84228df735ac6d581fd0e0211546ac849500d61bec0fb839107261f4c0098017008e090484f852121c6350c2738d7f248e36ec07d8a6d08ca29c26accd5900d635ac1c7839107261f4c1e68013002e01240238241213e14841638d431b4a133412182e305ba1b54314525f86260c5c637524781f611045354da581f629ba6accd870dfe35ac6d581fb096a2bcc0b681731ab23354260833119c5356637a86ff0cfa3564671911b1b49376608b8dd9220e21626ecc5371bb1376e28180dd03d1284e5098315142d37662f992469ba705b45754dab8722) (q (ReplayFast.packedGroup 6 0x47120d7c33f05c506b60d681d3035d05f637c86f3221905e60be81d502f14e560ed81a8a7271e8c17a539195be315418c8c9ea71f0cfc1c04c0398be300c1898ae8a71b065481e538b8e1e458e1059162a6db024c9b653898086020a9c3ccd90b2e33729c2c59718e14e0e2cb8ca0a70306741aa50aba15601d29bfc16907354df6782937b80a24d6a9bcc55124924dde3be85688f431c3c10587a0a6eb019425383f2a6e71cdc03753718c66054481d40db8026036a9b7cd2d10494db60db80bea6d712fc8a15351802a4d423d0d0290f420e6a9b4c6f30dfa189433b5367806a37e29b2c1cf01894d8e86e806ea6c3009405f51578406455a9afc23706194d7616581d0a6b700dc0379359a15620729abc19106a14d563e79330a6a702540615351803a020a9a7c05124924bc6978806ea69b00fc061534b841e07429a4c05d07e1001e2a88569104a20ac82487cf000e0efa9a3c5f3022e0aca9a2d2b3077d4a9695283bea687045c98353418ef24cfe426865ea67b027412f52e9875e4ba2883c483220d46a629c91a8a41308349045257897e495a8e6c50123990b0e29682c2a51b14dc946531d841a4c728fbc70923ed4cee08491caa5f7150497d467f871e19fa83ec53520f9376e1c58ddaa63f056c98f533986ca44b2903c363240d45061039140908b0ea44225337a66e4ce44b1835b120d4ce61ae836911b54cde4a4898906c6237299ac19106a94cce7838ea109163be2998c53910394cbe023842d223d4cb629f83c0a657136c2125329882e03a422851b78c8e46da17ac63305e94c9e03283eea64b160c21353238ab20fc2990c06103fd4c7e11e830c888f03742df8446a63b0e5c850883ca6371544118531981ca07fa98bc20b02ed4c5611183b30ac20322463c8c5118e14c2989c207041a082c50753118b9614c2987c5fd0c51138e04f84e308494c3604a8260a6171c4c33a530984220e9a8bbc20722ed333e2208ccea60f17cc15853058a8a48ea981c74100dd4c0619f830aa5ff15042c092faa5fb20044265263806a498a97dc6d30b554be62418616a5ef00f41e087c70f2e045c15890291f394bd63e592f38386166a978d0490e6d4bbe04a825e8fb71d043ed52ed808e4132975c8250ac934b610f85351a594ba608e85f517c94b9e15285aaa5cb009400a814aa5c70aa41218294a5c3110496b45678ace1f2283dc53520f54b7e5c280ad14fd4b762a885689087160413047478e8e02c2413c82710854b6e2c085aaa5b321443bd47478e8e01ba96bc0550aae0f6a883c5f1220e41ba96ac72d25a71f8491a472f8e5e1f3293ec51524f94b4621a92cf8a864472966c3a1070105060a087d0a59702842c5842681b7007405f40d781ae036c3925107a20e1862964c30b061a0ae411f8530a58f03748bc480d901a1f223dfc0dd0b7e1efa3a3c7470e754b163888398a58745a435852c1824a11c25f1c5f3022e0f043e387d10f9a1e5c3ac8be288ef0edc23b4da18f921cac3e887410f8e1c9c6d052bf8afe107a95ec05d07dd4aee34e819d06a545b6385868722d944fe033913ea5730dd487352b78e3619f233fc7150cfd4ad61dd92b3a34e15a2958d1f121c544f60f5913ca55f015411847f78fee1e72956c71b0cea4aae37e85e8a553133c868529b8ca2130a94bc5810b6149de2c085aca4bf15fc211486d8e4217a23cdc58b08491dfe0238043009215142a183cb0792325c43680150f361dfc2418e4c8eff00543cd84831f02046428b8f8304d209ac78e8f5104c2097c19a833f04ea0a0c7978f070bea1544028877f04611e6e75a8de71c523adc75c85170be209a4135925f1d463aa4750826104be15440288335067e09d47528231023a1dfe3bf879b0565498638b86d8a4bf09a475192538506097a924c55100a208c291ac0872469490e2a7805307b548d62ba840e8df7153c37d51f58d261b628c4c551239144562a7856a82831d640a0510d8c4e1b6285ac64723e941fe1f683f500ba101a83ac4db21d92f8e41182b3102e0d8c30c4841873605a432f4757a2821ccc3dc450d840e4622235c2070e22462219bcddb103d094e0b68070846b15fc2d841698f86215a047c46b1aee350c04781691ade14346aa907f1ae20b646cb82530a7e01146b98235022241d211ac3370be60acc3cb88410469094e0228252846b186435081cb046914366b98d711ade04cc1728757034200f408b8be31b0e121c0a187530eaa1e5c3e692351ada0cdc159850d07812f8e33892351ada099c6c986d117c5349e218925297cb0acc3bac79f0ee92f8e01e811724ee15046b68629066e17ac2fd82b31b061e7424092608eaf1d5c6b94bdd8e1e2ace32f88570f860e7a423c70f073d1d5e91a8d6d066e099c11a86d11b2508d61c7838d046a2d141b38b38846b0e3c1c6836506d630aa0b4c46b1aee023c6b88d6f02d20e3c1c682d505ae35546cb8117007a17cc55988470eae050c0d0823507012ace29f803d071e0e3430c86a1222a0e0211acd970be614fc01e86a1221a18620b4c2d505ae35542458d96811f350c047823502d20e3c1c69248846b05a46b7843905d60e3c1c8838d1ae648d46b6833717ba0d9c5f2416982d235bc21c82eb06220e3c1c8838d046a35cc16e82df0c462f8c5fa835b03962cd211acab31b060dfc69382db0469) (ReplayFast.packedGroup 6 0x69c55a8ad50c6605540ead21d2379069e0d381d504062cac5a78633243a4ee20d3c75f16562fb45f781a70c62054c24d88050ed11d7e319815127721e94404875f093605dc63e813b169d45366308acd17ce2d1c8a68c58a977080c0d3514da772080c8a681a695170dfc3138299054a51dc0728519041e0c8c12390ad25de072c3c28a8aa97310ec08754b78de61bf4a59c6230ced52c63118678907f1c442f1883f225518265948608a8df02d405d9044a5930c8ca1092c8a72743e49c990e6a42b07b40fc810e966b2d8459d91db163d2a5e19193c304920b7c022830128de031a545d49505c90bd615282990af61be4379821709ea16b428c947726d2189c072920509f212e436b84eb296a42b405292ef2136515ca58845105ca0b9c9e184c907ae0aaca4a831106a605fc17a94ab152e33b41cb87110f7a14343d18a8a952f52aca598711073e1ef43d1836515172cd48de8b8c85eb1c3c17a839f296e1ef4286921485eb0754105820715162a5c319921d05e952de387839f0f7a0d9490ac7a3242a2a2c54b815505e948563d188052772485459954b5848e01f4a0582e6a9630a64152857b0b5a51dc07293690a2a1c04052909b28ae114417282e727864dd41558311263205fca5894ab296a0e5c3e0876d03562d92a5ac36516c952ce1b28b94a9631c3ca57839f0f7a1e8ca59850d296152ce387839f0f7a1e8c1b294b1951e4ee459654af8416081c54751518d12060c8a886b2a95b2cd41898a9aa92b525416354ab8416081c54d54a9858e0b92a53c76d16e631440d54c1f96360c4c60f54a582d21982a51c055046552867cc8530a93f0f7c25b4a2b8416080c515549d90661ab2a42d495005d4446380948522220902a2dc12f08e94e7e15a945b06a12a1e9cf8508948f00fc0414a13948e284c18c83171475291e52d8a250626291a519ca5b144a28cc543883514fd526e1098508a9330da48865497951a0c54545535d83224d741a854958e02524e09393aaa71b06649c654918e220e6aa47c5250a561752a46c70f0735521e1d99486a9170d7459d54898ab20fd2a43c3b528563ee607284509f6f3ee46678fb6983b03840344ac395860c5456c4bf3983a2fcaa42c06328e5520e62f8cc306322ba2a40d31f23f151fe26084bf195951f65718ae509762baaa3bc51528ed51ee010801d002608f48228068984f32445a98363184d51e60cf931897ff054c0a88bfe8ccb4ff433254778a2e1752628c18503063142a3ac53d26b550ae291942aa8e71c0437c86f328c551c62c18422a8df1c04a36c093012207faa35c047017d51a638093e127d220c2030c06107e1519e2c2825ea8cb02740ff5463a1d60902a30c1b1018d43fe31890fea8bf14bc23a545d856a4ae4a2dc1f306155166009801d018d515e0229455818e00940a55453857a4e02a21c31728855146112822712fa4e044a4544f8e1e513618c9446a8970c64a255437a86e1d6aa25c4c110694f862c2825c981b0c6409d93e11819512640487c0a88f0d949cac13b2729215642a8662a88b316409d8b46a8871c1c10184c10276184ca195441840645729abc373057a4d5aa1fc61f0c1150f683f83fea87705a4a06543982fe0d52a1bc1850e6550d629085270ba94e56101939507354f86105870f0df21bcc0a89433262e182c9f048358276082c1b48835272b1ef43e0875d0eda4e52a19c1510c664f62a18c1ed0965465615e9194a67b0d3c99e8350a727066412f4743a7261d0aa13d427061d50be0a88633066d50b638086f90de61bf4a10830d23f243aca15c5290ba94ba611092e8a853133c902542783e60d52a12c57b0b55508e0c88373056a0d42a10c223044e0c22a0fc58525dd4e569ca8176a83b130490184910ff6200aa0dc85d0d61506628090cd0d0e505e4098820a82b1c040da8149241607faa09d20706c6060c8e154118af616b2988c5cf2621503e15e8350a81b1c1c309865ea8171c04a04d0610295501e198861d241950160ce8380a7c34f8436c5401864608dca005403808a052aa00c2b906114ffe37986fd0662187433b415d896612bc0ae83f0a7fb0edc1d984aea7f7089c1db86070a614fe60dc80c6a7ef0ae418553f58d16062426b46658b6612d2330c6650dba19829f9c01304814fc60c98474a7df0d7434493ed8c261ac29f5c0f103fd4efe25a93bf095d4fa604c825ea7cf438c27353e58d0e06143589151a2a206a29f1c15322c51dce3d78772a41f01ac90753e18eba0d5c3de839aa7bf04ec0d6536986624da29eec32327a14f6e3d69174a7b3215432f53d7867e09729eac025003e03c29e9c4c921a14f4615a9078a79f057c18753cd82aa1262194c3290ced1f6e029922b0fb601ba9e5c46509314f2666184c11961307618c831318394f1e844817aa78b18d424d53c386460b9a9e0c4c9236d4efe0ac8474a77b0ad495c53bb83e60c3a9dcc15105e91ce603787298e721ca29dbc63109354ed67ca840285ef1e8c17b536380a64d8c94953b385c60aec1c053b1a0c205829d7c34903fd4eb631983170cc546d68da8176a75704ac0ff53a981ca024c04b931926ea11429d3c82520924aba9d2c15f06194e8e265867ca743007c04152af8aae4aba9cfc1ed09694e760f68508a737081c1b48834a733204c3dd5397a3e211d2886c1852376)))) (q (q (ReplayFast.packedGroup 6 0x2faaa60c1cb28ad52fea538f4ea97b00fc88fc431223d52b671f82691e1d529ea5694a697d72faca5ac2691e3152b613582671c6d529ea2d8e3ca647017499154a590b63af424384791dd952560219050a91f150c1e9417b82f643d41cb51278ab211249a450ffa24e43fc1328e4508fe3932a43c4831d095216633836516d551fe71a82651de13edea398fb71d7151ce23f848b1d6150b6a168f7aa8e33cfc78582691c754bc601992f0a8b709a41358f0ca82b50546ee542d9e2e09a4723541584d237c2a05c14b05c5491e071810ea423023492351279e1e099471f50ff9e3a3c3c23f8f14a15709946f850278a865042812c53f1f013b1e7628ecd08fe3b1a806c11909023e72802c2e7152e0b7a17cc2e705f20b92800c53d0a723dfa70ec72725c137b659482e29bd737ac24584811fad37ae7e684831f8937a670e8de91bd611fc6f64e1d9c3a122c2408e249c3b38742418e1a9f6f12047bb4f9b9eae3aac2418f5e9d87189c761417d8df21bcc36c817d1d87187c87b4ce7992e327c5ac8c5515be1c3ca234c0d8b96426c7dc4abb862a2aea5f5c5dd1c910a46148946697c3121c9084bcd903a00dc8554b9f973e4014806847b20012e7e5cf8479090a40925cfd02708fe40725cec22729092e5602980511f3521ce01e848b10e52e2e303945a834f13d40d34b6f85ba1b541714b3588823daa593cc9715be130464f47a58c4e151a17ac2f5168e0d7c61041a78f4a069a17ac36506b22cea0d3c2a50532521c152829905ea07d40f781f901ca040ca4781a706fe07440a39414834f0bd40fa81f901be03840728105166a1be414c94671f820a94a3880cb0542069c3799205099213ac25c8b2718de2d246338acf184631ac634813b06be43fa5a1c31717d52c9e25c943508de5224a3b85b50dfa100c88e8b27049208a4a39830b05562dbc1ab8b43172a1ee48968b8a972b1e2c3d68281174e425c5e64b8b99b2339c61f8af7179e338409d824d08ca3b0a5b7cb4306ca3d3c7a685dd15ee33b418c8fb696870e145b48b3d16de2a445b694a70a06062410581530ee52cce09d9256964f0c441918b2706ae2d0c38883990f821ee43d694a7040e1db4599818322062e2c66b813b15e92e2e1c284ff23b607a4553815117392cce61c944715952c9e37c86f30b6a1b643058b430e222c9c1b2912d0f7a1ee442887ad16665292593cb2706b22cf25a1ccd916e22bdc6068cec9667197c8f9863318362e7c8ed8be0964f2e2c38883990f7a1ee4428878b16662c9c8938b429667197c8f9863316652e2e5c58b949f830dd41a94b35a6460a6415294350542069c37986fd240a13ac25c84d1096e516c23a92b9002e3154a578b35285a51fca5a94ad22552cd6a578311064652d4a56914c85eb0bd4086808100fa091412382990542069c37986fd09f24814a0584d109d64e947e0949506ae31549f08b350e1e2fd41cc94ad8f721eb46168bbb23b6326aa53cb3d16de476c5905497830a060c61854958df21bcc36c82dd0c3e52527e0c6fd05ea091c12281a701021bcc90284d1274a12e427c82a505421be41ba86d90c163f046378c6716922b3c6368be90e1a04ec101831728653f06a3f9497294a2fd47e094b4a94b33b457c8cdb181e1c441899446a92f4e5c7e08b70a8ff0d945ac5397a72e52b2a3ec7b30f224b1aa3cc5dd1e99445e380815f222e42d290ec70f294a0e7a17ac2f5054a0a640d386f3042e481426484f9021e5164275915723fe4872a22c35f18454876a2286d5243a51dca449071080548762e5909b08a20fdc2a39311243a0b2415c9473049147fe3808b91a3e211c25c5c70f070a2e445928b8b168213fc34591db0c6247faa22d15728b21be437986d902fa187c92293112912100a9cbc319292d455e00c8027018d0bd617a8cb89d8309349634cb9842e043a614d47d28fe32cc25e8cb8966b336c57c8b73181e31045e8813b0626093476042f58532507c08580a5054a0a840d386f30dfa13e490284d1097213aca2c94450daa189c30f939705ea4c8c25b90b5029a07cc86c8b3518c231646108acd168e2f9c1af813b22ad2cd6a5794b50e22529ca578c29166a0e7c18a836516592cd63dc87ad06ca2cd217ac5cb05ea51e2a22c4f928b21bcc27592050972134405286f90dfa1b641ab837528f250d49919397096e42d40a694bd17ce31845668b47288a455e18b9156a97b1be437986d906ea0d5ca5794a7a722529a9cbc701272d52d66618cb116c6303457454a7872e1f043dc876d294e1eb43878b350a1a45dc0c28c30a8f31c042e585cf21364ea422880c726ea005ca3c543f827605d290ec6f90dfa50fa8a6c711073d2fd618a831915712fbe1058174952f048c0a54a8b849a09f23d2c6f30dfa0cc4a59475f844609220d3c4f5034d0bd61ba939305ea089c98842f586ea0af49c941a789f2069c2bd82a50b5a189c14c9477042e1d7c85686d7152d069e2bd82a50b5a0a64a3b81a705ea1d7e0868299054a51dc07286270dae52d217ac24928e6004c00e80c703ab085c85641a785ea0a9414c82a10af60cc41918247034e2a2c27d85ac834f13d4188857b0b5a51dc07286270a321bcc10b9205215a12e436b84eb014a4bbc84d945708a20b941eb82ab292a43640bf914d0992069c56d8bf51912054431a81d4834f) (ReplayFast.packedGroup 6 0xfdc1e5921f0a0634c46be80fb07b21174aafc7eb0fad54f607d845ca34735e48d18d94aa7310246e6953909b6149c876953d1acd552601d95310fba0efaa9bc485091611fcab052518bca1c0a8d1c3cb1b32140c280955f24a2117422d80f30bae16b4a0885710a4e15fc27c80c52a6e02b48678b6923462db2a9bc537297a140c27f8d4d08161f7c82e87d50f8e0f641e195490775494629b94bd0a0613fc3f387e90e4e41743e483d9077e20741e183bb0062000c01d847f081a55842d6954724a234ae6958d4ea4a3025ca9b4d2baa7e352c69585211aa20fec92855479a9a551c6e055618a4e15fc6e08db91b86488c6af555f9b3214dca5e83cb0a0613fc2d885af0ae2149c2bf85d708b61f9c3f4872720ba1f241ec840b07860eec6dc8dc31abe11fc9118dc0aabb16bcaabc71724094c662e390be9a5313e415280c49a4f13ac64d44c382124a82094c05d1a52494424f8521257a11bc8718197002e04a4041821726310f2e69385171b32363c1e584c30bba555ca998d81213613b4a99932f1b0154ce28195332ab7116caacc7e90fbd555e2ee8503085a116c3f3905d2aab54cc6c055538e3617a294dc63b0ce9361628885649aeb1fbc415856e9aaf10dc8b247ed803e052a263c50125350f2e1e585dd0987150c6ca43cb8796150c29985030986116c3f387ef0e4e20ac1ec84c71b7e0fdc6eb86510add131e281845b0fce1c9c1ec87ed101e14046a28d7d07f20fdc6988d890ca2131c135816d1aea07346ab44c38986150ca9544c389ee0f2e2a185031b2a35142ee845b0fce1fb4393905d101e0f64a988d7d1b020f2c26184292a55130e28083f907ee34c46c48651098e130c0b6847b1aae2ca46c2552b8a0654aa1e5c5430a2a004c1e483cb07e23274224886ca5d71c9c975555188960182aa7c3f9079d55361fd91c09a4f349c6bc512787f6327489385050bd1550683a84c9192d36b61ec8dacaa5f025c06150a98a0654ba83ac50119a9349e6c78d990a3214cc693803b297a42a41df87c70e4e41741ec95311b0a35f46c08d8909b6127c2374d279b3214cc693847f08ce1fd43e683ba9a4f36646c78d450a32145c299850309fe41d421d8d851a4e3604a5e8d892a8235f41ec954b8fae1c9c3f087c7081a000c1df55418a02488c24f8d570916335283acd991b1e351428c85330a061404aa083d9297a41d424583c30f921fa422d85dd1b9a375c6df849f08de13a466a54bd8a02121432883bb101a130a83ac5190a66140c83a83bb0f921fa4a5e55418a2e14cc28184ff0fae1c9c3f587e10f8e116c1df85dd00061034a9c50758a32140c83a94bd88b617746e68d671bae488c6df50758a32145c299850309fe1f9c3f4905d0f924cc41df8003081a550483a94bd1b82488c6dc54bd8396145ca5e554988fe54faa5ecd27297a34eaaa3cbdf1abd551626490aeaa87010459455318a0613fca9855419abe349c6b0553f9a9e35046a592231aa154f6245953b8a0613fc2808caf19ea341c1ef84c907fd41d62428dc920ea370a854c47f078242a423355399aa6371c6938dcc88cf13fc28085f108cd35762458bdf1ab954de15280c2aa6b024404b8452aa67140c27f857508150f66281850107b132b624f8cacaa63021c206552f8bba116aa96c125005d52861d883c5294154ae64e9529992a549e3908870aa4b543422e55238bea0ac293fc6590add10462ba8410a39300cc037505f8aa201443e3927f209247223a1c5c720be45fa08ac1150226045c3a14d3da7c234f42295521872218f4381479b81421e6aa8cc0672a31547e31d8676aa3b006401380c2aa3740bc12055198ac20fc2a8bc6430969471e1a391c6a387060c8e191728bff180c2ff8702aa2b18fc3818603096d544e101820514354106820833caa2303ec40e950f88c254363f587caaa1717e42fb8702aa1308141b580ad0355541e34386acaa0b0834a81c367073954060a3814901d542c606e90b0a11304ec25e817721121262a7fc1a90ece1eec1cb54fd8c7218dc2984fdd8b7220f27e8c71f065e53ca30dc71b1ffe18dc30d86769f8f3f447ee847f1f8d53ee31884bf0cc553e61ef886f29ef07e422a54f582a618c4387839f0f7a1d744028851262e480c241865ea76f054c25f93b6a9c30aa407785d329c153ce1bc9308a1eb43d48a654f187be4772a77c6d7269553b60138424a617186c98540758c7612d2039c075000201caa75c37323c5057628a851902ba4efc23a801f07e153a62ae8702a9cf16dc2dc8bbca9cb150c82654e384460a52a70d04f29bf435c14a54dd8b2e2e7aa6dc20d07395366961839ca46f140c1c585bf246e0a0290ec20d24394516106914502010e0e2a083830b55535e2fd846ea9ab16e43bc54d38d120512a68c5150a3e16aaa67c2671e995336102836b015a4432a65c049079d53262c3841ea3af0dec0ebc32d217905161ac824d0e2216e40a2827f03ae07748eb41458f1a1e2c3d787b9067a074c895413f8e3a1422002c145000a04faa61c3b32985514e1ae8b9697bf072c5ef4fc18d263f02515c20914554fde32093f6a8031904a0053b9862e4ee2a14c69728a5465634e9194a74b1c74a1453578d2e4d5a8e8c64727490dde1bb91d097cb08845f254c785ba1b4c17154c58dae1b4417354c38ab214c25f5cf3f0bba)) (q (ReplayFast.packedGroup 6 0x1bf4988846d096536b634a870308a618fc20d853087b301d427485031992102c6b0807509d613a46a58d990a064a6c1ec4d6180ea358428184e9199201d42748d610e2e1c746cc850307b135862058d4b1ac235f637986f129f134ce290852507d234ca6b0c3cb00ea13a46cc80030816352c3798c971ac2113c1ef83cd1ab9352e03a85011a9635f438e8d9589d2338a6bec07509d2140466a840b00ea13a4a4d90af1afa36060f081d90a0231a45b68af306d245048c291349ac744746b14d7d80ea13ac2748d758a0233926b0cd611ae935e627490749a97192c6a580749ac737542448d649ac3104c3e9804909b6358424484831b9135866b1847b1ac1131e26387d2832f065c0174d759aea121423d84db1b6135d66d9847f09b637226aecd5d1ba934ce988844f08aa106c0fc95170a61340637c8449242e12ca42ac1f50896139a3f1c4b1095e07e437e84548253083c8564075881613fc280885500ea35f468e407590aa35e42058003079636643f18075182204a41ef8d32982304fc31d94308fc721542058d791b32304425984af03da04fc3f1439ba2d60e6a3f1c4ff1aea0f7c3f14c118816140c27f86f10dfa14240f78c1108a633d2608c40b1af21bc428481ed09620ecca4d86430c7618fc42a83cb18223662656d4ed0a61304627f8d7509fa27946ad4855881642bc6bc80031b3213fc27c87170a1213d40f68cad20da01d4259863b10aa0f7c64d48558a0613fc63b8cf516f62c046088d0102760c4c26088549af313fc2808d791b0234746c4c4f519bd3606205850109fe35e46becd990ece1c7468d86131a0d1d9e857850109fe321ca4d8b8906d235f43b387bb228135f627f8501161a07840ec91351a0d35e62058d79215e000c6cc850309fe07840ec807507be12ac63b8cf51afa35d4681813f241a084c580831116f604ec1b494fe9afb13fc2818d791b32000c205807507be34ee27a8ccc80eb42bc28184ff1afa07b40f78213096a01d437e845519ea31dc6808b0116f604ec2608d3a9afb04fc28486f10de61c5c25a94f71ae935e627f8c9b1b12102c6be8d79079614240f883b70a0613fc2808cb7194e267431d8d81280e4c426c4c4f51b3213fc3f14d81876e17fc22a845308de11d41f48415005614c26bec4f51b3213fc38e87e29af3102c6cc84ff03de04fc28487170fc535d628184ff025233d26afc4ff193535762428db49ab710542984d339b9611fc2418d329aa3113c22886fd1a9b07e425b4d45833a457a205c40b099e35342748d451a9f140464c4d4d8816133c6a287f28817351425c80031b3213fc2808d4d1a36102c58686131a3a13e438b8b89027621541888319190e08641bd83a69a9b35146a5cd990a0213ac2748ce319ca184c66a4d459b3213242658d4509ea13fc27487e28253140c27f81289a8b13246a284ff1a4d35162648d450996366464f86131941352625287029a8b13246a0c4ff195e1a662748c968d2b1a5434c85309a7f171c2294d3b8632215637481d903ca1b8442a4d3781ca1152699cdb51aca34c6024904c9a5717fc2374cad89fe140466f47f5a0c2500a3f9c4ff0a0232da3f1ccaf19821f563098cbe88cf0064015814a87b3334c3098cd0825334043098d0280070f646cc8003025235e21ecc3d908ce000c1e583f7079a10a42ee95331b0113be38b85e887b3000c2ee850308b61f9c39383d91af9131e021840488cf366400185dd0a6e140c6c486511aea116a206c7e908b504a62ee858f0a6e42a4a9994bd0fce1fa439387c907b20f0c1dd90b7103a11fc01d8d2b2a8e36241dd847f103a04a42068d3b0862449a206c49f09fe140421884db19bd04a623f8d5d1b79000e6cc85371a6234fc0018db7297a375c206848b08fe359c6e68467093e36fc1ec872702521f1c6e383bf007654e2233c12508e2136c5ef843c881b14dc6db94bd1bae0eec3e387270fe60f642338dbf1b9a127c274840b89fe140468340039a6210ec00141298a0613fcaa54003898e34fc6988d990a6e140c27f8d51025235e42058d4b07b21f5c39387e10f8e0efc001803b081a3532205cd990a6e11fc205848b0972140c1eb849f09de175c22d87e90f920efc40e803b1a5513be6cc853708fe102c24583cb0faa55246a0953f024a149c23884ef0b551f566cc848b079654dc6af85ab024a13bc238440b9a9e55246e041299a7e35442638d99081635246d795310fc61f7c3fa87d50fd2119c6a28db11a6604a46d6440b9a7e35442638d990a6e0f2c28184ff07761f1c3e4872720ba1fcc3f483d908ce116c2eb8d4b195a353420585712a7613ac2d54cad87761f243f487c720ba1404aa48d371b820fec6564d4b9a9655246dc4d51885e34c2094c3fb0251131e69f8d311b3210ec21785371aa252f46a48daf2a621f8c3ef880f0fd2131c6a2848908f634cc6ad8db1008213dc5944d519b663544aa48dc29a6f3514a988d369a8b140ca9e4cfb99f613246534d3f9a620f2c2818435086e10a46a98dc72a621f7c3ea87e907b211746df80fb24b234fa698d1a31a620f2c02187d29a63468c6ca8d311a8a451c6cc86e709fe0764280956319be42bc63484ed09d62db4672836922dd558e28184ff07be332466684eb19a6184c668871d253555862bf85309a8b34c41e58405079934c68d28d45228e) (q (ReplayFast.packedGroup 6 0x65a236c13b09824f62226c6d30b610f2e3b386ae82d346ec358407582d2141403a416982d213a403a87230e2e14041e5844d09da215466a444d879605a427480750e3a140467143cb80ea1c5c0b484e91afa1c8c001860b0dce07840ec86e109da2d6462a8ca115be112464b416980ea1c8c0b48ab309fe11b41e584c9089911b603a872302d22acc27f83cb0e4635f4226cae7063231720b4c4ff0a0211b465b8ab30a0201d439084ff08da34643918c8702d21c5c325844d0006182c56084b9108218a416685411b512b06559850100ea1c8427f846d1a321c8c643816900062b042a285411b522c36123840688db01d439084ff08da32f42648d7c88db01d43918ab30006182c37484ff0dc211b425c84c90cbe215c3e18c5d03b21b841cf446d80ea1c8c559844d000613fc6be8c5d158215142a0816908da32ba0b4c0030c161ba40ec86e10bba05a2560c0750e2e2acc325844d0c52000a559c075156613fc280871d1a352ace03a84ff0e3a2acc6be8cbe956701d438e84ff099232fa226c0750de61bc4001860b09fe17f42fd844d0e3a1c5c3918b0d0972210460d83df197e2c34001860b00ea17f4226871d0e2e1c8c25c884109fe2acc188907917120c6418a8ac097132b5c18b8bf0956701d438b871d00062c3430585fd089a1c8c25c88410de21bcc2fd8c1b07be13fc5598c5c90831ba427f81d90dc2140468e8c871a362e241e58840961b01d4391871d089a30045864b8989fe14041ab836906ba2e248188c4e961b140427f8d1b190e2c341e5850109fe32b42608d06995b000c559c60b0dd207643708ab2980301d438b87210e3a113400185fb0de61bc460d83df20da000c30586e90dce13fc3708caf197e32f46608c0115ce0c5c260865f1baa213c2ee949c90ab34045b6444d89d201d400186c70e46113427690750a023604672444d80ea000c36385fb0de61bbc3788c1b07be215422984130a0a41b438e84ed089a325a60dcd4d08a916a62a085a880eb306c656850903da07bc89980751a8132b6264807509fe32bc2749540983701d427f85011a0e01d46bc43cb89fe14046438319161901d61e5807509fe14042758d88879701d427f8501079613dc2768cde879701d46568c1b09d20f2c03a850119ca140468080030c161ba437381e103b207943708501215e12e45798d4b827634cc9ec8357062242f260dc003079601d430586e709fe07840ec86e10a0234746a58c87161a510c6998c1b06ae0c8485e4d4ba8962c32680cc6919ca512c5794cad89fe14045c484e916d91fce0ce869d06a11d9e43487c307390f2e03a80030c161b9c27f81e103b21b8428083cb0fe642bca4d8cad1a021d9c3118d1c9a0301d428084e909d635d4579807500061b9c0f081d90dc214045b6860b06d634ca656cd1b161e32245c684eb089234823f9c4ff0a02133c6ca8d1a879701d41e584e91a9d11261b48d3287971fcc03ac4ff00ea07bc22483cb0a1213242658cbe898f131c1ff43cb80ea07bc28484b909921124001860b0dd213fc0ec81e50dc22b9c1e593d902762d8427b8d5e889301d40f780030c161b9c0f081d90dc21124274850909da132426584eb195a113c25290911a9532b622584db216a11366508bf915be2d64a218c9e82d30e7c0b4865c889301d40fc86fd089a12d426584e90dfa01d40fc844d000612d425c81ef0c161ba437381e103b2079437084ed099213ac56f8c9f16b2328409d944b1a664f6462a835706220e9a205c51d0a5e18a203ac07500063404264840b09da13a430586e703c20764370844908a2127c6a28d4a98230a84517444980ea000c6808cad081613a426484ed0972182c37381e103b21b8422484551822352e6508b5915be30b41b18d33a36244d2224c00309d2182c37481d903ca1b842248ca116b22b7c09d944b27b2315418b8219222e2fe2680c4eb081532b603a840b09d213242658c9e98231294224909090df15141e6440b80ea13240018075097213fc2658cbf15ce102c1e5c31107960c6462e821905a20e9a205c4ff197e000c30586e903b20794370840a8fc7091c0ea440ba7b204ec5b084f719350f2e188831720f2300203ac00300ea0f2c37e840b0bf64e74259440b8dfa4ff42e58003277e0f7c224840b0a8a413400c94c28817000c65693110a82102c23643cb80ea000c27f845308aa0f2c1ef83e910de1f8c2c785e92936326c27a90af09fe2b9c62e8b61197a330409d85dd2896359465f90ed182132b627f899c90df0ed42a2904d079a00646ad47e3876a000c23685410afe10bc656446d9b6e375c24384791ace43b46e643d9876a1504ab043cbaa1617ec1ec407580ea114c209845507be0f2c22a83e907be114c20d8413076a000c26d898f0a6236b41ecc5f703f612ca1e5c0030a8a15042f483cb07b236cc6da85dd09b62ba460893c887b3000c2a28541079654ac2ee8dd509b611e46e543cb9b6e375c23c84db1b9901d61e5807509b60f6203ac003079617ec37e93fd0b96173c03a853087b30f64205d5550fbe1fa48548d8e87b3000c2a085450a66371c6db8dd7090e55246b38bdf1aa50f2e37e8d010fc501d69ce86fd10de13a44c740039b320f2c001840b00ea13a41ec8d631ab90f661ec840b1ac214240f881ef03da01d42748d4b079626f44dc8d331b5a) (ReplayFast.packedGroup 6 0x3ee44ba49838102100a465c299130522ce4658d451165530e1da83b7129e35144cf54bda16a24ea90dc59724350df62cb8f3e842308441be90e493070a5c4c154ad91b242d447c549d865e42f2a44c8190ede44d445b546587660edc3198631126e42d44bd545f856a0b7a4c1c29b111650c44ba84591305514e31d84cb27f950c62e99430a86f252c3438d4512fd50c61d983b501de115aa0dc1ef0529503e1d983b50b8e115a9ecc3b3076a16d42db845713a14f3e2e3844ea78f0ecc1db815102a624fa789c0ef1e25278e15a8ab2927f24fc85a89e2a7630a6c12f53ab8d0e433438386131022506a9d4c613098250ca0d7c1af05cd4c8e19293d0a4f31b2c35f87029fa710bc2294fc9aa1a117a764cec91f9212047e952598c4a19ea918c35d243548662ae863b249d485e26e869ea41b171c99151f1842e04fa8acc31322b13b462bd857d0e05314ea3693ea984f18942a34b41984e3b445a0836918a53b461ad945282b305648f88ed10a11456631a8153278e45628facdc1237704bc83651b18e3a526a8d1cf591ee21204759519f8bf611d28c0c6fd0de619f220ec0e90839457e8008f5d0a6a3d6a769cf790ca63df2768c6f109653b3e768915f1d9e1214769515f890e12247f351338e3247d27e2cfc508f63f32893cc1b1d2211fc74d511784be096c854c58906a141d61dd8551256540962ae863b07e9407601d83be9fc34c3c16e4ecb807a0efa763c0e501be108a6ebc5f30565001e29c80069bab00ec6e6c5390aa24d126e5cf3d0ca23d02569cb0515a5107620e84529b9312fc0a993c7276d371e2e394888eff0f3c3bf83cc9b871c742659204907320e42f146e78be61b9a6e0c647279d36fe26d8b8a9b7b1a6c1aa4d6b8aa235aa6dcc275255d36de2b0824320f209026dac58709c210922c5c0a10b16097a6d9c5ff08e936c627094c89b5f17ec6d6c4db08e936a60a89279277136661ad912c9b2b060c1b181aa9a7b096c0748d3c9b1f0c4c8c04d89a48a07426c0c437223935e630282c68673060c19c4d758be204649184d6786820b1a6b2c217012e42fc37987010b9e4ea49024d6397e62c5a6b0c0412a59357e1c481510ec535760f983509ab71c2c6a9c1850a19353626790ae960b2c1458490af099e2b8a582cb0509ea2bc2582cb0b0e0e35341508a1d00ea2a542cb8af109d253345824d4f8d2e503a6a6c2a3160d352e12d8d418132519269dc6230cf5347631e867c9a3713742374d199d9612047e54d039bd63b1a680c5cf249d33fe5c590b499f70ff48d0496f92e225bc01748bd917a22ec0174cdf848e32de12291d082f305e4105919e990f191c2684c77823a548a627c57f08492e7e9d881fe971314ac28e85b096f731541b38ca0824b084c28484ed0de21bd403e8b7b171206d4092815f09da2e2410984f9027e486485784f70a121c1403e86f116f6313c0e681cb0dea06d4092814d19f643b412385af00d6337c65b8629190e33fc5cf938718ee3f6a5cfccfd173d33fe5fa836719e133f61358e3a996f084c27c813f0a12486485784f700fa1bc45bd84ed189e2e240e681cb0dea06d40928705029a33ec8768cdf0b5e1bbc65b835105a6151a66fc2470b5e33f416986292062145c66f8f3b18de319c2608ace99fb16bc6338c7129ba31b267dc06b26ae32dc6438cf398e20d846114cdf81020a6412e94a7285a3dfc32c8c60996f01ac6438cad86ce0d646214b8989da13dc10985090de201f45bd86f50e0a42bc90c813f09f22e240af810903e6053403581d106ae321e2d78c87270e319c5788cd719ba082c8b64c87990e31bc6388c6d159e165c2608f7a990f321c6768ce915f233c41058ca58b2e45b2643cbf507321eec4198c8715ee2bec30991f6990f13048b14c778b5e4e1c7f08cda97134ff425984b500ba2e24096945f031d049625981250a5e43b2092d3fd096607fc092920a98eb14e48124c4fa3421f4c1fc8519277d2dee0408b7a983711e42428e949803300425d84c11621300668584bf16152fc65f88c0119c612f457c4c01897613045794bf195e2335425f8cda971304140ff4b7ba43213dc27c82130a121bd4276813f16f611c408291f096f716bc64c8c9f192e327464d84bb2706119480e4b01844a538a57fc3930e4217243814ac18722055c9d58ab38c7a0c2a42ac2b7060d21060c781d08ff352b47ae46e98776442c94646e78aa20bac2b5882520921e5c119800d0561087e10f80850e491b7610990d0889320443fc41e58dba1b6c232849909ae0786409880283b350dc0bb407586f2075a001c8410a0213fc03a850319f613a4001419b85a241e2001c84100ea000c30586e90dce140c0f081d903ca1b8428084ed09d611240cd84cb1949066e00185010dc207940ec81e10a061b9c374860b00ea210427684eb08922d6c275819b1082000c37081e503b2078428186e70dd2182c03a84b915de33246698d4b19a1112625c84c9099e33fc5bc8cf315fe33f46a5844918e9210685780750006182c373850309fe07840ec86e1108231dc42a8d0319ea2acc27b8b7b08922c02559c0750a0613fc666485580ea140c27f8d3a833701d4001860b0dce140c0f081d90dc213a40cd4841800613ac85780750c161b9c28181e103b21b8427684e916d2066e6328cd315de112466441978336))))) (q (q (q (ReplayFast.packedGroup 6 0x3b9246bc52d0a3618a4016801b076a0edc46b48d993361194a6148d7a03212040a58ee68dc318cc18a865e853f233c37087070d1214b428d89dd0c520e1c7f783b3076e235c27688d9137a270c30984ff053e42d44e0863108ca212c80f88110f6e141442e89f5103e1ab44e385b51203163c2f4429f91b226f437088d7053e233c7f784ed138624ec31984ff0e0e1a241c394e3062e5034426884f0ef220cc4c593ef126e271a46cc4f711af233c3708707053e3fbc47788f72866235c445835d115a0c64105937f2819235e016801b02960a7c47b852d0a36277431488cf07620edc45688d711b20c5c1968d0291af0a7c47b839511961b8446786130e0e1a241d983b7216a0c8447c90bd0a020d5c27482a30d62235c42e489b83a64102434c92b13b2247a370c29f13ba2424281c4f713990a9e4f094dd14110a7e467838713ba21a444d89f10306068419a8fef005a00a41d983b70a060a7c370870d0e1e2824465888b29ba24c410c89e109d203740cf8a01054e27dc85a894711a60c5c4a58203027646d2153c38d1fde008c01481e5029a0a9a281c68b09d2280214fc8cf070e2774434889b13e224041d983b5076e0a7c4f0943129ba13a44988a091aa227cc50085b9140a27da14fc8cf13ba21a444d89f11202060c76a8a0909d22804281893111960a7c1ad94b11151140e2818183070e0ecc1db85bf01ba1bb440f87b7109627dc85a894711a6080c6af4ed58a06233c1c389dd10d2226c4f889011fde0ecc1db85b70dda207c3b087b709d2280442589f7216a251c46983171296510244dced51136230a4f5c3b3076a0edc2748d51089e27cc2da903a91373b5449f8363119e1c1c3448183070e440c491943111962744a7b94b10a061ee444d877901c64f6414f89eaa2074f1c101818322ea1ed43b68ddb2a12274448a889a9dab0d8c4678869034214b428d89dd0c520cd401683b100360edc309814b21e60e0428d80290a520ec400d83b5054616ac15080bf087921a64ee88690d122732434c9dd119e27344de870706c6184c358885d10d21eb43e19141119645d448d49dd89d62772394c72900e128363188a05a82e212a4fec20b229927b638783192729277627c84f513ba062434588cf13da271c47794dd136a27f448d835f049a51f419e49fd89f213d447788cb053e1c3c1ad94b1112527b627a89ed137924fe46783b3076e24fa4f6c4f509f223bc4ee88cf13da232c38684f503121a2c27f8387005a008c014801b07660ed41db898b123627d43db884b138242d46a888bd127626d4101942e93eb1c341d983b71316207c3188633297a27024f6c35b09ea00b40118029003644b43e0876d220604ec45e49dd89ea270a4e4c465279924fe3188633127d26a62db85b9112e50c4440492b8b6e16fc4954979a0b64452482c4411209233e296851b139213d4274862913fa25e446789f492f3272427b89ed1fde00b400d814b12f213244d4490587620ecc771847f1da9233e50289c909ee24144f694dd13ba11945068ee10276233a770c3b3076a0edc77284411dc128364e484f7252128164e484f529da28341b584f5141a13a44fe94f929da281428d852907620ed42d58597087a02948868203119d548e2c7916ea7fb0ecc1da93fc92230e1c1c5891090fb080c104887c92030ecc1db8631120154361b794a2a9ff08a485854f98e121c1c50249f38a0213fc4f954f786324e6a459c3b5076e22ca170c36d06420ad4170494386da0c4418b945f128553561b1910093a70ecc1db893d216a274aa56c6332772375c32f494b87660edc0a9815112952406319894a91af241446b88fd120250cc1c5868729a950ce1d983b70c6218cca5643378b7e0cda92bcfef07660edc92b943313e642d44a150e586f64392a4cc2070e2252627ebc3691ab53f167e2848508f23f5a9fec0e508ad203640683bc9fdf3fbc9fe88b9097a26629fec4b928313fbe9fe84b92832266a7f3cfef08f23f9aa76c90509ee272292ad25529b5538e01680230052006c45684f711794ff625c93fd0de20ecc1db84b1a73a12c24ecc5b913b15326103818503514fae343870b0d610a9e15393eaa3ab475490354b1815a1432948c02d0036052a424d1271d0d1e7e29f85f318ee1e7c4249290a94b18f418454a383220d32a44cd4509f9519622784510de650de0f78508a8330ec41d983fe9abb0ad418483070dee35729acc3352985417e82f9330a19b14e499891a72525401e1b690bc9ddf42bc154498b8b7216dc48d94311369261e9ac807092ff1c4ca58497b8aae528a4bcc3b1076e3af480389759dde120480f49718cee25b637b86d89297251c85a89f6926f0a8c445491587660ed47dc488b9116262c27a897091bf12e4a5248b786c2079a445c88b11be13dc4b8488ba19a232c48a838b12e225b44c394650e0e25d444588b710421ebc8ba48b789fe13a44bf488b9116080c45b488ba19a0edc1da894b1a8a25fc0c2896d130e1c1ca3288cb122a0e2c4ba84ff0dda222c3b1893712f650644bc493787660edc85a893702a222da866c3b5076e1a24a1b4975919624541d983b50b6a16fc22789749117232c48a83b3076a034406e94c9111525b64b8945312f625e4274897f219a25b444550cd830a0814866836b291125b69d2896ca9bb0ecc1da93cea993) (ReplayFast.packedGroup 6 0x14a414c825f1102175c011851b010204245f5899309ea16aa440c2a7134e2664151888b117222044c948859fde008c14f83311e7522060118fef09ea13dc4d8883511cd2066a018d028eb718d44e4402380460ed645c82a7876a0a7a148c6d10b61008e0118291053e4e94153429180460a7c150888b062624549d2871d0522175c4a78939053250ac48b95210d0205121d9c71b0ced008e01183b107660ffc01184cf053d14b61d983b1080500b638994b28047008ca18888f132e0a6c22c89a680473fbc14883b3076e244401690b50046253c4478917133614b410480d10a02054c39987630eb620640ba89990276239c276884b133d1d5ea0a8e048047245c011822902ce05c41d983b7005a42d41488911129e223c4cd80d10a0214b40f48793049a09ea296c1890306267c27688e68047008c00d80830a470c4412445038e3e1c6c154402d911e245c1488503111624e414f80230a460904016852d058e00a429482630036253c7e888e7017e09340568e5705d6393a281c31312710a4614f8291076b133ca0c42918a060c4c49c82b506220a7c31e945d13c607cc2818291294a08dc1d983b7216a20541da80290a52097c1a6835506e61a04484870b053e18f438e82b5294a08dc4f181f3041600a4294825f0cee0d34305835729b10ed61db83b51a8a27cc9ac89b1041605343ab48158e3a133c33e4757870a06143ab42918a06082c1898311053e0a44a18888101a6205449e48818a060c4c105829111020a6444248818a060c4c105829106220a7c40ac2b5046e5292148c311053e224c31e881528ba0a4240ac0cb053e00a429483b3076a0344069891f13c60ad445642919126032c1888291102a503c152888101ba225a40ac89301960c4414f80290a520ecc1da88a91102228c4d489e3056a2054456c1f308ae1be48a548a9853e224c48a8869102a4e9448b48158e160a7c0ee83b7076a351406e89d713a6278c15a81f3294a274411484652126205440c87910f8609f41ce824b06ae0d32148c29f005224c445480dd13c60ad44f081f3294a4ff437c829106a9224e1d983b5121a034406e88851f7224f243ec63d06191a0e39987650349144e06891552a110dbe1b793088a070c44803888a89af18f433b41d989fe0762258c037130d0a9e15289a6853f0ecc1db829f054e1c5c26b84c90961076609d81d889af0a9c221c4f513250a7e15384f509f2110c14f89b511de26f401680230052006c45e814b02763b8214fc2a709ea0a7c27c88ef030a110c4e084eb13e6233c01680230052006c1d983b528623ee4228891b1126032c1c58205117a054c6d54443937a40cc14f43378d0a1a0c289429f853e0ed41db89531a8a270a170c4650932076c84942a7854e27c44de800309ee23dc4cc83b7076a0a7c4ab8d4513ce061434388cf0e0e24fc4de8fef07620ecc46193c704060b844e883371246232c1b4831923064e2a19bc38b066d0b8610193c707660ed4a1884511246032c1c589ea854f14b428d8629119e235c2818443120a22b426b848109d2234c22088c105c21c3438382a685c314b428d8629053e233c1d983b505c2275c4ae88fd140222cc7dc944b10fa495c4a1888a85c300b400d814b0a5a146c314829f119e14a4291846513ee256447c88c72896510c44582e11281234e240802d00360ecc0a58ee289af233c469850307662414296851b0c520edc80988d70882110c45688c109ad22b614f83b5076e24aa26bc3b7005a006c0a58eed007a233c38383b3202611046e7829f0a520ec41da84e911e61a1c45684d710222174a83858f216e10f43e3872720ba4b5c9088ebb0f8a3eba479c8fd027622ca456c70700060ecc1da81850d0e23cc456943311f2113c90185b51a71234e1d989050a5a146c31483b72026235c2208443053e233c1da896512123514500818511a5241622188cf0c2624241db83b5053e25946a28a01030a140c245847f005a006c469814b1dc1234e484800307660ed446089e113ee50c47dc8451126222a4065838b040a234c4a58daa8887068448284f711ae000c296851b0c52233c7f783b3076a0edc4e689c30e0e184c343893708ca270485a8d51127626d4a7183890c660c5c2219340926f000c46783b3076a0edc8098dcf088226d4a6e8d51138e2704a7189f51012480a482c29f076a0edc49b4503853e0ed41db8905126e24144678503120a14b428d862907620ecc1da83b71ff2400c4a38465131626d46a889c0931713dc482494789ee270a482c29f076a0edc482892ba912254a482c52d0a3618a4467802d0762006c1db89052006184c484814b11a604ec76c4905876214b428d8629120a0ed41d98ff9053e233c016801b09d223044a3846511fa052c49588b2928f0ec4296802d0a3614a4291801b11f2052c463892b82763b7a460c3b3076a0edc24a8d5113a6278447994431181241646b852d0a3618a414f88cf005a006c1d983b5076e184c24189651a8a280423289f71aa227840a5890491af14b428d8629119e00b41d8801b076a0edc46b8ffb1ffa184c24189cd1dae13dc0a548d7853e0ed41db88d7125624de2788d4512a524ae296851b0c520edc1da892b20323fbc80d88d709ee270c4c9846509922702495c8d7119e140e309850291af00b400d83b5076e235c23f848b0296)) (q (ReplayFast.packedGroup 6 0x23d4112870b040e1434a2d916c84ef089c112834d0322235c05282f304ee23d4385817f069e1a041d888ad0a1a22ac15288c2915745bc10588aa91af23dc179c27711ea1c2c1138225069a0d3c3408191115a009c00c80bf11ce529c8b54277844e08941a6817f0322235c1d888ad11ea075c0d4838b004e088c00c897d126a237427f8277111202fc15380ad0a2639441788e5e84ef075c1138225076225f427f88d7126a0d3c34088ad044623dc47c8ef7115a23d40eb822504ee3e9c2cb82a5130109de0eb81a9115a23d41c5822704ee0a944c087090b2e1acc7d882f310b923e61138225069a064421d915691ef22b428e852b044a4b9ca5f48ad91ea075c113822506ce0dac45694a311b923d60eb8227044a262447a835906ca258ca51890691eb075c4c488f506220c8c198894511a2282c105870f291a1ef432f84c113dd23d61138225035223d41268963069a064446748f583ae26241138223044a3e247d08fa305d6251446c8a0b06322342479c93311b22582477c6810d0e1a24a2848e78e16536c8a0887a85e70bcc3bc48df844e06b435a813323f523661138223065652923f0c7e1242120e6384883891af089c1118225069e0d3437b93ba864f089c111832706120c1c37881ed074d20e641c91c491ab236c056888691a72e24a5f48cf88ce0b72466c323060d225e918916d112d231e3859504918b2224443835b10f50df61138225266906a60d4829906f9230e46188ff140e356c4fc48c38e22165c4838d5313fd23061ac836511b5222e106914c86fb222c27b837c915b26241b0894886fb0df40138019017d0df6456822706fa1bbc112822303521bcc14a81f506aa1c8c38b888b053613dc99b851d0a5608942d594be915b222c27b822706fa1bbc112822303521bcc14a81f506aa1c8c38b838088172284444887b114e22644528887225a45a49f7437d8352222c14d84f7115a0a5c27a88c30762231c1ab840b06fa222443d88a7113221e4a2588a48817088c11284cf066214248c0941a86fb13dc14b88cb05360df4233822708160b8c12388c10972132446248cb93ca23d44bb89ef015a356a462c8cb119a22ac46288d127562322465c8cb08b2260447f89ed1405232e4b988f113da276a463c227044a0d341a781f50df22c02461c51d0a5616ac00c8027017e089499b8381297d23061be852f005600842928509080a13a40f681ef07ea11d458086fd096522e62748426915b0df414d8995111a11644d14897913e0ec4443489386ba536a445c1a9053222440d4888b05362712445c1a906fa11644d9437d81de174c58041e183c2212a0d4c91909ea13dc497889706fa23541c083b106fa244c4498927030a22b4297802b044a248423a9141111645b43e087bb04d21db44198f150352120c9f548af8e2a21c2456c37d1226082c45748979172235444988ad112e147429588bd06fa244c45c88d5040e225c2c7889309ea24bc8b684e9124d22f615285ac917313e444b84f71711225e4498225297e22e444b88b911260894a5f80bd123122e61128893297e029446a9157111613d449748b3854a02fa445c89306fa244c3858d5b124e0ec4445890e912f13dca8e489386fa244c1ac8367121e223c497437d86fa224c44b48a3a77248049034897912e242c457837d125a0c5c459887f865a3cc21bec897121622cc11380270446006438f8333054221fc1be930911aa02fc0568e511cca0bac72f437d854221fc11182a31252225c48582270a3a009c295801906fa0dec7e8892f0b56235405f8597015a39541758e6286fb0a8c49483330a3a14ac1bd892f0b560df2449c92d112e242c457837b06f224bc44988d4912f0c9c11382231b822494a528309060e18ac37886fd03da07e41d3889706f624ba44bc92d1166228c44b890f0d121c1c1518929219222bc2808897121e0e1c431885d100a1de49db85b707ae115448e48b3865a0d5c44b890f044e0b7c16e88b3125e0d8c46a8fd1081522ce10884669147228c46a860b044e0de445948a38c16089c451892f06f622ce19682de915b0684013801910fe02fc0568e3c91470684451860b044e119c19782e291531c2490d48a3925a184c4904897844e0894a8688d506da0d340f5834f0dde0e9c457822303e61bdc187890b111e24bc197892d1127510c49043b1833a0ec2447c227044a0dd487c488b840e0d6c1ce87b90f5a060c27a892f0d1245cc286826922dd1ade2e682948d6b1adc36d86b486430c84a794885849a16e486d85e28cbf18cc0a8875d0f4621440bb93b90cbe04cc8fe488186a20d34434c58925dd216e00d871b1db514b6a7d92fd276d14a6333866d0e05146e28792f4888718e42b143b79d7a216c46f8974876b1c2c96183988763089c112869d06a90a9e103820511110a7e9898396805344f40e84023841643d498b401b910a0a7c26780290a520a9c465825f1116110c28d8023053e006c1db888f122e3f4405f88e7015a514c7358e591332093446c42a78a36220401182a7076a082c8a687bd0f761d7441988810e22008c14f8fef07620edca29899b1332054c98b8deb0276182c31188e7136213b42cb9507133d146e198829e88870a7c198851b0a5a0a64150888b088622042eb891510d21c4445c89171362082c2cb836703ce45b4a61451b8052) (q (ReplayFast.packedGroup 6 0x1b6e1348f828a5f1a1c1da437d897e4f8a153c71d08a6113c0f78509099e132c1f9425186fa09dc128888f06fe0a9c27a89b2854f0a9c13b835703521b6c12692c70f261db429788ab11ba081405688b5034914be153820d0a5d1b6e27a89508a5f09dc1ab81a9111a093436d92c70f1a1ebc8b391db0306102e27588fa84a30df413b825106e6102c27b89ca881706a4153840b12e6255444987b90f5a476c27689d488170a9c0158021004e006427b896f12a20834385888c84a30df4001827706ae06a41c5852f044e00ac0138019081623c446e89070b7e1c2c47387b90f760e0405f878b10660cd41d890b1258e23ec23a82510d0e47143bc886b04d2155471c92e91c89102e153802b004e006420580bf11a227bc0a580ad027638a2205c2a706fa09dc1ab840b076222543e088e7004e006405f82a706fa00ac05688b5029638a244ac20504ee0d5c3b68751112a25f40569120912b06a4068827706ae088c05688531fae01ac12488c90662232ca2589fa88170e0413b437d88160cb485782a31346133c48a42a7854e102c15188a0854f0a9c4448899114e225420588a106fa082c43c437d91121c2c446888706fa1bbc37c88890e1609dc1ab839d0f7620cc4808896854f222444c88a7112a09dc1ab81a910f60a9c1c083b111ce227c3dc8fd712ea45b244cc4f51121223613b8357035209343df839c881722fc448888d081613d4453440b84ee0d5c4c388891132102c45284cf236221e443d88e709d204ec3e0889f0eda5322205c64b130e184c20584f710f5102e44485d70e121a8413b83570342450420587bb076220cc8f3889e930f09dc1ab90af09ee13a426784c9113221ec44f88a52756227245fc27706ae11644d9899509ea277c384898712e642bc27b84e9099e273c47889d513b622fc09d8613040a4f924c3c27706ae536c3e0876d117e09dc1ab84f7139e23c4274813b299227524c0c24d28fa45d24bac78b04d24b1a4b4c065264125960ea90bf12ca3ee437983fb2409259607281d5217e340422849618dde462a4aec0ed005d256604994608adf1bf437986768adb02d4087450b8ade142c2b64253806a094a2acc55929d1255e3ec92ae83c307843ad401b8036358234ac01b0d29065e00d81969083006c42049538036428a0c7c01b031d186e00d861a929f006ca7e494b803654024a3c01b1739250e00d8ec282fb006c0be4941803651ba49fc01b259124f600d938c9277006ca3d49398036520249bc01b262124ce00d920a9263006c8fc492f80364262496c01b21a524ae00d8ffe9253006c87b4927803642ca064c01b0191249600d90448b67006c2d94923803640f2017c01b005d14c600d853092430da49cd891fa2d21ad248ec42f257d22d645a88dd027625da48dc3a9203a00ec87d49199c6a3c141348ef0922f045c2f98be491c7238c4ce89691fae26b20bdc20b02f5245613b837906f614bc113802b0a3a0064314940a92270894a3849118c76133495b490f83ee1c0a486c20d073d224e3858892921703947e9490980ce36da460c28711810b0e29782c2920b0c944f148fd8c06346a47cc12b1acd21560ab885491ef10ec9b248f58c6e4c2a20ec5cb083903ae00d8275035203aa46fd39119cd235e1c4937091ab0d8c8a848d3981a34da467c395272d2316101913491870dcc9ae48c18b0a51a2459c5fb256122b61c491cc85871904161487f8ab644423d0c637280d0c9e18987a085e706248e7427785e613e413b42f384ee0bcc27a88ad0a3a14ac112915711850bce45681a904ea0bcc43f832d05510bce1798027003202fc19348ad844e089413b90f905e6075c46088dc85e722b4113822504ee43e40d48275004e006417988b3118a02fca5f82a90b4e2242459c27709ea455c1798227044a43e428e852b1166252446088c3917a52fa459c225294e06a428e852b049a0d7c45e8fa685e70e5415088ad044e089413b90f90352009c00c82f3110d22b60eb88ad01e6089c112827721f2009c00c88c3017e22cca5f85a712a122ce45980f3004e006405f82050352034411280ad294e1b7a461c1a901e6226a459c0f3044e089413b90f9129206a4013801905e702fc12682f2915b0d7c113822504ee43e40eb88c1129122ae4a4818311b922a60d4889b84ea0aa243fc227119d0c9e13b8225297e169c47542f3844e088c112835f1f123e8472d80ad11120c9c44182eb10fd09de13b82f3113613dc4a8489b915a06a411288c289b30a944e242f384ee22b447a81d70352009c112801905e6237446d824d0d12051447f84d91166529a26cc6890e1648c444d916e85e70bcc13b88ad11ea075c0d488d3129209340c191750f6a1ecc3d6876d0f222174a8488a91112260426c88aa91a70bcc11288d3294e13a48ab48d3835223d48a087b90f761eb48ba88330f821db413b88ad11a6235446f48d3915a147429582a50b563d3a26cc8ad044a006407293192086447c46942f383ae23d4456827705e606a446e88fb11b61a1c12691db031205143da87b30f5a23fc3db87910f72136496388e708124c6447842f384ee22b40d4822505e6256c461c24d1e190bce13b88ad11ea075c0d48687030a0bcc4a4824d22ea1ed43d987ad0eda1edc3c8885d2a12136445488890812260498c88aba58e25ca179c185115a) (ReplayFast.packedGroup 6 0x69ca1249c3813203c24e0c9231266028a4d8c9b113823fdc32a8ff09383194c32c8ff4937b2e841898aae8d1b16c4346853090534bcc41449b5929e19da4d9c0ad168d26c67e18fbf0ca23ef2373c6530a6e1b9a4d6ced124f216c24d4c4a10c91269e324927893470254440825a933f024c05f48278be61944413499da4722fda4cdc229087218141818ed10a61266604993f8932f08a421c81ff124a546a4cac6230e261b624c9c6f70dde19da4b1c98b12c62d1a4c5c36706ca2d9a4c4c1c5037207fa4c3c4a9060a05824c2c98506ce0d945c34985990a0dac5a6497daabe117a4bcca7514da184c53b497782c207fa148c541052125d62a7895e92e71b14a85496f9e8e11047a2496386d6318a4afc5392689256e29c92b320392556028855120a9254673c84411ced25265d78aa506322f124a2d46d018524e695b867b0a82253a49ace490ca6393248ac123005d244e085810303fd241e72585351c91240e9c782e29203049c0b048ff97e62b0c6b148fb98f20c4c60948f3816a00ba478cc5708b2317a477c587084d239e7208f6504d23c4246ec19911b7065401748d1813e1092466c3130632303a465c933021d23262dc8a8a917f4aec5c548b581f63862458d0f10b0210f2457c1850e120dac455d1c52272424a454c6130d69229e0758294914b0a0c2c548618a6e411a03cc05900f2015c43048a1821a07fa40bc48b102e4314996489f836207fa44ec4c122b90ca631e832891334e0c64e4897864624e244ac19d06a60d4483393fb1a89224631d84cd0cf9223e38393ec9113413c8cd48278a6e209c30b48878e3a132c94d48838a1e103a43dd08725c121e62ab877690ef416c970486ba5c2110496987d6902314fc75f4809804a09823b9c16f1f39050e01e8143218a0ef2177c2ef16cd1276404849c8e971dcc8b346eb8a4e14642d6452380264a7a234d5230bd1102e1e783cd002614541f843b181a645e2178d47f1ded0bbea458b4683370b5c0cd42e190ce1edc431880505c10bb631a93cc855b179c92842518b3e1694298421b8c4a1874298418992f248aa0b4c119090211a208ec2c705a24aea06ac2c705924aea015c43126c9008613b83570352008401588a706f6223c1bf8889110e21ec103818301aa1ed43e0910f22cd03560158021114e223c4438227044620240b480d5055a04744418dc111b2227443c9203114905a60158021114e06a44478887049a089c1128f0881ab086c0158021114e09dc1bf887b044a21dc0138019017e06a44478887049a05a406c80d5031238dc05787310f3a1e044488251005609dc01088a706f606a44478887049a09d41128f1b0b4e0aa2128c223044a163c778891305d63744119418980560084453888f110e09dc1ab837f10f606a41bd8889040e0c441cb87b90f5a476c44f81690196094413a889120860aa20b4c02b04ee0084453837b06fe21ec4478887030606a41268889040e0d5c1c5881102d20c44191839710f2220c3dc81510f1607a4375827e82d300ac13b8021114e0dfc43d888f110e060c1bd88110352093444482070716089c111822502d2220c0c48f851b3a3e7c17781e8831306a41c58223044a06240f482f105da3e1a0c4c223044a366c1758d9e82d300ac13b8021114e0dfc43d888f110e060c1bd88111112081c0d4838b044e088c6e08307113a053428081e8805706a413b8357004e00640b4837b111e0dfc05f83b10312236c01594db0f721eb48ed840a805709dc1bf82270056006438789030662188ca05418984ee05a41bd888f06fe009c00c80bf07620624291886b0f821d2c0c284eb12b521ae13b835729b60e5c38788f3062622c23a5c0ad0352034413b835707161db43a881a510a6000c0f481631161148e056827702d20dec447837f004e006405f83b1031206a4068825104ea1b7c2c788af05510ec60c481a901a20e2c1138223044a22ac46e8949015a09344088d471cae393c0f482f1029a233449a4189841a081446e4169804209dc0b4820d040a26241bc890682d3008413b816912c60ec41b9836d13fe241c0c280ad131206a4068827706ae0624429806b230e09dc1ab82230a460e5a0c4c9ff120e0614056827706ae465c3a54169804205a40c18189120e13b44ff416983520344408800303520e2c113822303d205340b488cd128920460d4824d04ee0d5c3c987b503cf09fc372916682d305444684021804205a40d48275055205a445085970e1206a42dc827706ae0db40f3888682d31a84128889505462224385825104ee0d5c27b84e90e42239c44f87bb0d0e20cc44b402184ee00841bc82a310d609dc0d4836d02d21c2447f895f040a02b48ba91b91b2905a640884e902d120460d48811299a06142cb950912be4f6c3b2481184ee0d5c0d488ff05e6236a0b4c27706ae06a44fc895b0b72165c0f34021915221ac12884e909ee171c13b83570042149444c88ef11ba25f410280ad030a54243b288112276102415389850e0e05a43098976913309dc35083810e420d5c1138225041a1c2c1ce87bb1066226447d94b1112e05fc3408354912f225c3594899841a09dc1ab872122da225e2c78870912b2e24a93486b84ee0d5c0d4886b05460db41bc89c512a223ac344888d830642ea435c6a1171209440d482752a4e0aa233cc63b0cf1)))) (q (q (ReplayFast.packedGroup 6 0x2742898c3910c7a3b427d0d1311f414486890858a9f131bf43798f88936b1c4c4da5135834e49e26dacdb50e0544b61a49285058d22c628f85170a4e22c22b3c5110acd44868ee90669b570b9c6d582e29f3b00ec7ce42638322098a33ac6f70dde19d24f8c9f10879274e4e98702952f0da46104609952e1822888cb3f170e0d745a6466f805a5342334c66f0cd1443e28c85aa895f18a492084ae91ab080c09d88d4a20b15043628ed10b59430e2748505218640621bec70f06f9440e75980391c8d43ee0f681d0930f018c4c34079803a01e21bec31906f943ae38390ea908309dc42050db8416436a844c20321112b0e1478ac2938b0a944e24817807a205a370c70f0dc104762fe811c8adb037c2b650958d2e425215fc157057d094612882a5004143e626d84290a2e1094012851908e943de03f807b0102008401750f58b46167415280210a61406611490188a27081428950f1840a49520ecc20303b134ce1018d328dd314fc374446d840611b2875c317275135d62418d749b530e246d450db897653d208ac389022942260a99088a1a70d94a5849ed898227b2864c363238524c6a10893082fb09dc0be50c5a80a3b9a85dc9290ac542ce6378c710c26319a851d22f038a47920a0c03d02820ef245cc8b9087942767aa8ef91ea6397c78748f985c623e4173463f998e2bb418c8c62895f18fc257509986320c545635095857a0d3a499c2771265421e103839b8e160e6a834d1850359416e0478dc4a0ab16cc259435b86b630da131c09d04c524ae2d18715125603248be4e338e2a08a421c82231c6527fe4ff870298f302cc05c802e8327064c63c5047840e0e7a716c6931c592276101889ca08b051c0a4802ea087054c8b04c7983ee243c0c88c78a0831e2c858503d8b6a11a2819c48b09063f8a70dc70f0731382e70d8c771c15407e4ee85629d87063c761501b8b86171410d856ea03310e4875485ba55a188442d50138ab22e72801c5e910e24c927ffc0470a5508d621582349ffb14dc4aa4ffb83e6028c4924ff9804a027c4bb4fb1831e2e7a1acc35906ca2cf21a6c2b5069919a63348fb09fef15043144fef8d3a4f9a7e9cf4b1c8e099478b4fc98a823e8a7dec0dd246d3ee617291e9058d05ee0a8817a9f633b4410d4c0fa27a427c8568c0e939323e44e44977a0a625da7d7cc63198e2bb465a944f16cd25064a092149f4f1d0c8bf8fa5803a0fd27d1d50b0c513e86a8a95170a613e7e4ad8e3a8acf14e42b383ba9f3b00f471446438c86158a4fbc64313ed0666051818f03320e021e8c54307a13e2633a82d723013e1e2a8937723113e1637892aa9ddb147c1fa4ee787020ad41aa4ee5885a42723a2d50f203902c63a280b09dc719dc910867c9dc30d9c8914edf9be2099c6fb4edba99e3c6276cc1b706820e0276bd4bf1c96099478d4ed584d63d12761c8dd07013afe28a85210c513af604f8197084d3aee28b904c9d2b3f2485b445f8882117caac92109cf33d1c72f8f4492fb4b84220897c9cbf15e472f4e6d87020b246734e639de2099c77b4e5f811a110494792e09cb72ce4a5f4b458b12097259ccc2b168a2ce41b08b569cb33f2c73382691f49395e22092352ab2117a72ad4b51c91394612d89cd1a95393e9eb82e2861f057c32382b5061d33ce28f825e968b0d641b38b44995b32b46794c2b86ca0dac1af8c2a9c6708fc5574e2b9c56318c1b08c209c5b1c5436c4e2b86ce0d6461b4c05980a2bac55b831515993716a85860505c92abe2ce85a301922aba6ddc6c10afa16c2602d28706260c646024da59b8a01ca5facaed159a2a3c7eb8ae6919b36ec4668bf5159d23364668da4864f294c53383271479386602494e49ba313a49654dcf89561c0a6adcd5b0701370604e82609b6f0d5434b89f492b301144ac4dab856a0e026cfc2c905aa04c2457c597115d367632388969b3746ec83c4d95871e1c0c500d0951401359e37f81fb0969340637b8d00906320c46a54d63929e19d26b0c715181a1c0a6adc2c906a9354636985411a8f3b442d54d1ba20a19dc31e824092a702cc4a94bf38b122fca680c58d13b9339e34e938098f33b4434f452ba8da031a0cac19503fe049c1aa451d8a5614742d54c13a0d202541b9825a939b00744e64c0f92d20fd2606c55907e618fc4954bf3868e09725f5c5ff21c52f9620b845297433a5c3298e9a86531c7c1944b9d92d20fca5c4c5150c912c06875951a93cb1b0c4f24ac3a4ba07bc9f4851f2a352afe2ce87150b461b04557c9dd0e052a2e37b83430615282e1928a09843619da503c63d064a00b2502cf3508823cda501c57d14031a5c29849ffa2fa190c29849fb8e0e53324fcc48b1d35182616d8608933b267464949f787ca158a0c4c5370ca606224fac69b0a6127ce16283550d3a11ba4e9c51f13a527c626d92ca93df3a2c3298e8893d712042458e9493cf38ac719847f1c592796367870293c739b43288e6e919b233418b8be893c3477496549df8ab20fc24eec6450c8214c24edc4a51f2927663198abe93af098429382c68b0f161c38149d58982503219fc27503520cfc12b821b05c5274e293864893a319a43378702939f192438149cd804a0582456c1851159272e8ec81bf036625da366c6c10d9a1c0a339c66b0ce61c0a4e4c90103fd271e1b58adc938b) (q (ReplayFast.packedGroup 6 0x120c7484e7b899e46c2708ce1101f639eaa3dd0a71f2a0a52669ccef08b2334a8e6d1cd18d9348e00b80492951347e69184651a3d11ee23d8f7708fa3ae2a37c1fd0e02114a741c3e10b9e113a45ac8b51d0551a622984510b9e0fca9f9c4cf2856114a542c7d320324fca541ccd114ea11646764a51945a2d8c22c8b5a83c329445418a4903c22a120dfc45919a106ce0df81b320a54e8600b93a0a8c331d47af85371eb54efe37893bea8bb257422a5453832e1a52a28d3ed18b1513e9728b2920a92f96017895d17c918062ae8600a88b084c0e8544192d20fba682cd2508b2341225dc4bb143d45860a485b3206d3ec60a48fb09fcf45844ff4fe39fc63f9a6e7c5ff1b9d0c9e1938a18a8674c4ca46543185961fcaa17c71d1ac550ae0f7813e9b6b14146da5179a2f2100aa0dc037007a379a67ad0370fd92a5e89f906d1b4d29ee0fa81ef03a10d6e67a8a7b08b23432177c2ef06b62a5c19a836305dd50667a68f4b0ca23d424aec0e912b9505e22a80e9189d4656a498d78a0270fa432148fd91fa465480984df1721485e35f8603242d373e87684dd1b9e4f6aa07c1b50292502c0ff5111a22213f26f8ce3701f637c2518ca5715020da451848ad96d62f2c5368cd718123354a8980d11159444695d9110a817028c2d9540786ba0ed2a02c4e9171527ae56f8c9f1942297c4f58bf8a7fb03ec69753fb970628c422c8b76a7f3127c69553ef94d2331422c8caaa7db2b345a38c6128862f9a67ccd1519f2116454053e796ae2e6454e90db171d458637c916087df133c26583eea7c703ec71e53db8bfe43a29ecd449276d0d6e1ad8c62a79b11bca1a8d2a96ff2dfc5c253c79e8e484478653bb9e0e4b5c7b347d98fb225ea9d7c6f70dfa1bfc4ff48d18afe234245fc8bf2479314e2ac853093d708248754945837a25120e2c1c50372314a404c589069620246bc46958d2a139a4f3c9e713d6521c745519583ea07f4809435986b251145a44fefa57646548338feea75309742c5825b0a4e00949f353a38e2a05f42f44fef833a1fcc15d8fee9fdb01442a88fec9c2b03ec4aa4e099c2a38246ea8e0e9d3b195432c8e9ca72f2fe462a8315193d4e561c082cf19cd4d8600b9360a71f4fa4418538d99ce162c6a253458c764e8a4e3c9c7268a2a324e3c365138d4e2e2678406a70b03ec6f45381802e2faa5cec3f327022e729c1c4a524a14e0600e819ea6ff529415a8c2c9f4b10747d253778d020e6a9b8c21326bb13442844c17982e0c4c641535988fe3f324d9c9b314a54d566318aed0626301a1e5c70b07954d161b38a9ca6830a94010901b2aa54cde576836715994cd676f8e0493f327e4717532b8f8e0ef24abc95725ad4c9e05688cf919e2cac546831716a94c966598ae306323162990c09b08493fee0fc8ffaa6330dac1b2899ca62f026c0ff531187ca280c4ff497392e61ae42ac90f4a6170a6c2c553098ac6365297ec901275d4bd601b8dcc8a370efc28d895e909b213432d52f39eea120475b4fd59bf205ac7554d199a323f52973cf351e163bd472f8f36a4733cfc91c8f30a5a714f497a90b6a1bf073467e4feda1be15a27e3d46d01813f167e28fc69fcb3fd47f2847f1fd949be16f926f05cd4b2600983f2a20f1aac88352c381e24182959caf72557286c22c8aeea53f2dac0568a6ca53712d46145247842e491a5bfc4bf16fd45263909148a523072c06243edaa320fb2947c43b01891f763ee92109f9b3c5472282691ee9096612c82949d9b174c78980ef29bd23ce05d88f29d8b3b3476284891f994a1e2ee850aa50b277418643eda3a20fb4993855d061949c68bf8fd2a4bb49249aa87808efb49243be8860a4af174c92b4f179e2e3dea92bc0ef05294956698843ca4a31c0c2ac86488fdb004c3f6524b93ba0c22406c80d09891b6e72686db1e3948e61338f0aa46f14e429e8fde9d9b12142438ecca46b2bdc2cb8afaa4630734972411fa8064b94090811f122646ba67eccfd1e7d486e574859715d9482e9c28c6c9b470e941d18bf31b464f8481c8703060a20c2063c095018d33f667e8f30a40f165c900c7092999278e4f18e72a3fb0a1ca334f179e2e099c7a551fb926e42fa8fcc63b256d479607193e8a3b724dc22751d99c96068c75b48db869e0d4412a88daa39f13f40ce8b38915f119445748ef887a1384477510f8a4e443a888d1cf222249c464251b59ef646d47234dd19ba210f273ccf0d1cf23bda8e7d24b222129e653c8a1d097e29fa7cdcfb71f3511ee23d84891d61473652a845918c9470e8e18c68a38b47148e684bb097e2b4a8e6cadb097a320a8e2cc8915aa130463e51c3959e12fc63751bb8b2e32128dccf711d66120c7be51b584d63d2a76bd4a71dad465e6e385e8a31717747ad4e8588f63a127f1c48508f63f8a8c4ccc914da116466c51878f36413a801d00308794436383910ca3070f8420a8530a1f707cc87d5179a09e3e520ddc1c7037607fa8b9c19709cd45ae13b81c908cd45a6113818ea2cf0e44a4991be9a031bf46805105a20a16ba89ac2a5226a16ba8b0c9f70191457612891558b8a158a844c4632111347638e8d1ca2a3150476886b90b55452e2f98d2c9b5b4cac2938dac92b7153c4ad51398e2619da2c3d4352a15160e2c18586924f10a482546218c42249a4e8c5890b0a) (ReplayFast.packedGroup 6 0x3f24863905b09d234bc07d81e094bb18a47cd84e908dd296e60c8d171a160d5ca2494328c0713dc98983d70bce179414d82a30bae163c52d85211f4e180c188870b073e1ef440283231baa26146e28e6d22da341c8ad8c1494b70c8c2d285d70b1e0944314855d29460c449898dd5130a4ddc92846ada2b64edc55e4661864631fc27b84070992100c1eb84b90bce179414d82430546175c188908902660b6416a92e51c2a45fc356866119162fdc52e8add17722d5c2748153071203440ec8c8c8d5b4b948d7946107ae04cc70a87ed0a420fd421f84e925820bc487f845b1e9a1fbc2a8882b0ad1198627b84070992100c25c85d70b1e09442a483e10a0e19846bb928912be3632330d2e50fda03c41eb81331c2a49443408b43173e00c40bf866119122b6c52d8bb716aa1404a2646618c261ab443187fd10a2124c4af8660a11331fc27b840709921694201829b05460c4493d8629270a32146498c8b15ba2d5c7cd8631211149ee2f385e50bae163c2908fa729be180e0fb82d71f92416c6bb927b2a2234ba0fbcf9b0c0e17fc30182e503ee356aa6fcdd513f639b46e253858b4a100c1eb85e70bca0a6c15182510c520f842ae938529473e6c239846f05ca424496653858bae320c63e8c7317662b4c6ea87070a0218c49db85bf07160ab440286810ef5422e8ad8d2098ff4e2c63f4d0b9a2e2c2c9db8d0a98ff101c201829b04860a8c188832318fe0b5416584c924fa3e9c93586491fee12e494893852116175c2c78dd5295a3064156836726ed4e16948927d24d619240998ff707ae12e470a908ba4d6488ca30927d0bae43fc1788f4d1ae615442b4882b0fde422c27694a32709422e3f683f5087e116a70acc7d1906295c5698153276e08248454c7fa4d63fdc191840708060a6c12182a3099238524fdcc83190a295c63f89fb1699385693e8fa724d619241eb84b90bce17942c783111c2a029406281cf011e270c17282ad05561a047cd9113295a0e6c60cd4ad1a2e2a045858c190e1e197c3de890ca95b082c1068a1ca227320c63e8bed15a6444c9db4e158a0e49f493586490bae385488884ed23d237549c251119cda13f270ad02d0a0e518493e926b0c92179c2f285d705ca063423984fd212244446568e0905e238547a6511193ce444471e439b86ce0e6a889d1132771383e07d8e0ea94f0d9c8b74dd5887235dc6c68dd5011d51fe858883d14d5251606280451289314e7688c52a89b054c28949c38bfe270c9fc5403812203c29c2c5e70bca0ab486089aca5d34d84a0145798af24ba2568d31315192aee55d8ad0a68b4064120531987ee1142961c659235149d623c8eb09f7f1a243438c3c8d5b1c1c3564f8b9f7e3ed47328dd51f15449610691250201270e26e9250851f0a3c4e1525d929e0eca7f0cfe105cd0d8e1b18c3aa42f09142034afd95fa2c1c22c8a1c96874b94961814a8b5349d42d4866d0cce3b42557c0492009282e1c88aae91b3236450548fb968623ea518c70f146144b604e912c93e711cc4f950db8632436a8ccc0ed2331404e2e79012a40315f490b51338e3a4d1212cc70b2a05039e073825895870dc4899458583ea2b0a149c58505252456113891489b313640104199803a0662682c317295930363788c0c8cbf0c5c32f49c180fa2702289c38b0a252abe38a8aae941718f450549978446265a4cdc2271335225634e88948ee7121c3b94a31898251320bdc31302f527ce09689f287c70f8c5f2494b929628c4857494b9462313c21a8b0d0552341403f894b09f640124a5c2df05ce313c217904f072610ec21a8a3100425344887943d12964012682ca31189e10d42034a31946213d46274a33a632233a518cc4f0992075c15484f704ea443ca6884b90b1e10bc27484350876413c23793b529be529c18894ed048e0fd43f68a331a0a3e6c518925c9a0b4e1467c870728fd28ce51993851a0a2e1468792011a25529ea5382e6a9bf0c8ca6f8daaa8ff0d6ca6693fa96870c645a149bd937a2eda1f1c3e328b9503ea3f8f30a81707cc0fc940aa4bb49747a150aba15637da978d24900a2458607d92f0929707040a394b312960b1ca07825522c14e169c289e6852b08ec14a54e38486495c15454b5a3fa1c0a2d0c5a1272546261098840989f462462792cf29c64624a5a8c4f259e2c3480254e38082101a627c1d7099249cca7185af09d6462427c92e5189e1fb496794a729d20fd4a76c247080553a682782a8a94f401402094a6a9c716bc8c484f90646537e8028041299d53767fd830aa94f3a6c8bc8248a8ff529c7a8525d9bee3bdc92e8f4c9f73091c802418d831a3ee28c4c5af0e2e462417383230dd653742a192770fa6348ca3f8fc0a9bb462458682e6a3130b9c19192730dd616bc38b84c90c9246242a187d30b5a348c1c78ed09013202438151898dd60b9c26485af09d611bc19682a90486461c7cd9188a30f461c92b54d98d961afc9c1927899ef344c53f845919ed533e12494c3846e0aa2149c29327d152fe14682a8a62f234498b8c4ea97b147c32454b589f216baa59c23723a152c607d8e06a76b09149da54a98ca621829d7c6f1275d529e3298f4ca91b150c203548b94060d4aa44c2410491521e4ee893ea903004c828547f83d61422a3ec23f06193a6e2018e919b4e0922717ce2f1d36))) (q (ReplayFast.packedGroup 6 0x4fb4a5783970f7a1eec42888331352223c371940c93532bac41a8b6491c70a945718cb116ba31646578203194923065f988c10e05128e21084e906620cb41218421086e518417280bd0216040c25c83570622128ca7684c907ae2e4421d8f9b0f7f03cc4d482a51cc21efc3de83971c3652aa3dfc2a5100a342c2cb8b071a12344c10586c4894702f405d80b50216040c05284b906ae13443df891311c605fc24f80bd014a0a9421d84a31f5e1c242cb8c7f25e63d724d4cf5d26fa3812471c8e318311efe47185b28d9f2d946308cbf1fae331a251cc5f16c632f47eb8cc488430cc421084a3080e555c301c2a50b5e226475b8f7b1c0a3dfc3a28dd28947108414c82e509461b5c2a38603034e27941bf84b9065a0cc410b88df29da13242ae8c0e8c071b0c0d389e506ea0dfc36786d722ae516491781a706620c8c27586031a6e42fc25292510a4e426a301c331214a16344ff84d10c0653b2251c42104860a64172832d06620c8c251804b054a16bca3080f3042e141434e911123d2407c3fc875726b60144999469da27a48541128bf3271e2304465851f0a4e1c0c4d48d9e8947073c28283810216274c27e84c9271a06742518dd488430a64196833106461084aab82e50d3a485415285af05ca085c90281d50dde1efc8f48d4b285a22b41528eed0e8a33c46208bd118de534c67647bfa27a0a942d783570622356c1258e1d0b6f3bb42db8b7319e22f446378cd10f7e45022dbc5b709822b3c5488afb1e1b184c49045b7854a337466c8cc915e22dac63389210b6e082c328883e9ddb0a94786938709823e9a70ecf791ef60a947868fb50bba482c66c89ed19d91a76081810b008e26640e7915728b24a745ca81611dda1bbc902442184860a64172832d06620c8c81f83f70d3a1b5c1ba81a713ca34dc2104b95808e2664489442187ee03cc10b84c909d639445c4902d1972037c2104b89a0e62e24838469d854a16bc17280f3042e132428289d3205a48540ea8cb90d3a037c27691e904b6108621088e71f8624643ab8b950e6e38747b6469d870213f4673938d0d3a4e3c46085ff297a1c0a4e9c103039e274c888503f866203cc6ab83cf228e0f34268902d002a075428b84950816097c3ed406580ca058280fccdd18ce33645e594d318713f0e2c79415123222b44ec8fbb8bba25520bbc003054a3c3490591eb04160e141cc87bd0f821d740f481771f6a061409d8cd69f6b2dd42cb8b709dd33d8c7818f191cbe3daa36cc7171dd21b6260ccc1903fd1f6e47388ad0fb61d5a7d3ccf10b2e33b2786c2a52469274e5f98831139a47f44e9825e9ddb254c2d980951ab5307605989530b663072763c0e101ca3bb47634edf89464ac25ffc1170e712e565ca806e8e730eac0298738956f2ffc5728155156d3a5e2a882329d0b160c7634933839a24cc81b49a78dd649cc4d34e61a376320272ac2a51132258c7a74e53a7d242a46a54e178bba3a5a70acf790bba3dea708cf791e023dec2ee8ffc9c1f449c742490f8ab20fca272c2eb0f3d027e04f84e5121d382638b86d90b121a4c81f4dd5814a459404789129a0f11cc1714cffa32a0b8a67cccff20f1322629a85dd105241f2641c067049131fe62c850d16b931f67dd8fc308fe3ed2629c22300ce00ba612cf4f1e1a3d147a385dd08bd306660e8ec2982b4cbc98c4937a7fe4da449b4bed8a8a34c25dcc27729152ede72986e71cc1275e1358df689cb1394212434985a236da04ec09d29260d244eb4b9fa75e12da4e1d06513852b6e86e807294bb0bd4873896294b722647a7472f8a7e1cba034c0691d85296637b86ef22a128ee89f824894170d9c1b28b9893f727647bf853b1f01276629b85351f05270e84a8530916b09ac72448ad9caa3dfa3a2cf7b0ca23e0a36fc1ff292644b2362c75d100a450c90793b68d5b28ec8ad8a588d0b07e4098895c8cc3162c76b46038aba0fd20f1c1e302010eee76f8e16875f18c44ec41e1848e07821adc5a30b3a407c50541f78a720eea0f0c1e100420cb4191833103ee0d6c2a086c50d72187c1548b0d29da0e4c496938318a50d6e0fb81e106621b5c4a541f783c20cc48878ff7161a0784198894b05aa0cb426482a929da5344853839306ae16bc887858f062210bc28384e909ee413c9588f9b27f60d6c67c8687210e27ea0f0c1e1080617942eb802103ee0f946ea892a83ef07842ce85a70536090c15185d709f203140fb866128c2180c16a82cb27260d641d746618b3a169c14846039f3611cc36b82e483ef07842d38407066213e4191859d08060f5c25c85e70bca0a6c15185d70b1e0c446ea897303ee4c4c30182d505964e4c5368bcb1872034494f86de8c07100c4b985a70dae13e427582e5055622b20fbcc8318fa2ecc52b8ad317da444c70a8b4d0a021ab40688a2b055604cc40582e51abe0dd40c18c2483c34e2c63f84f7080e132420183d70972179c2f2829b04860a8c2eb8311064619840f082d905aa4b948bf91af03ee296c9f3946106ca0ebe71e8e0901f61d147a141f7a8c24c4c2eb81f706ce0bc46b98f4d043a270c2a88569104a20ac3f78461116a38443088469075e1a143bb41f7930a3d3417885510ad220ac3e787ef077611847078e7483c30c8c27b85a507ae179c2f2829b05460c443018a5b14ba14847d381f705ae) (q (ReplayFast.packedGroup 6 0xc945594e09806614d407d8fba9bdb15449249049104a41ea47bc8f708761b5c8c94dd58dae374e21a85ae914304144504dcb93fe243a6dfc5770aea3ea26cfcea71e66120479c4d7d805e08f4163496d8de225b26a4c3cd079e1454964423984720aa2687c2a91a170a241244d099f3a0f02679cf1324ae174c6a4913e994b3b7c0ff4c7f87da42d2108c2a906660842612c71b102521260ee80f7035516862d08848983b2e1468b92071a1d306e1b6819e8cab372c32c86551f0105260a4804a98331b447e44bdd97ba121c93a4bdd9eae11f475549a9a8f2177445a44c7898e0f323bdc9a90ef52f46267881524b2253a5cac185217118861148439044618825c4c2f521b2258a2e4c5c9284923c64788a528feb072c3fa4b35845209ea543c32326bd282e10584bf0c620c645ee49d3899e19ea409c6770bd218dc31c82508ef713241ef8d7d286e115234ac69509f9077e318868708ca480c401880510261dec0ef909293530f7c4d3c6f30dfa1324543497da13e018234ec69d0e0524ce93891b49257471ca5a4901a5fe1adc97d48e3887a162ca3848c1a3aa450245fd23f1bd9217e38586b28e970e1c068874a8f7f113c22a81f9262d1e0e53380ad16c91ce616a94308e0b327452f84591929190e24f86428d0b07d434246dfa02624aa36cccb10b6f328c22c8a608b43306c7078e8a82ef42ac6ee414780de437488a40618662018436c82d504ee05dc10781470292232a0bbc0610532090c15086d90dbe16dc3f6817725a22c3420182a509ea0754a6883f082ef0b2c16a80f31c3216840bb46e3817a047a2d0c9630b420bd236fc6d900c20b541658299227a485410b8cb91ca63b5a36cc5b7017a047c030469d8b12097a2dbc5b700c20cb490a86030d3a464c96787ed054a49cc0ea955707e212e420188de8d3b16dc14c913d00c20b2c16a8ed725ca445a301c147029224ca2dbd4c100c105dea3081771dee01446fb4579a74a355a0bbcf4326b637da032c09523350186032955700ca13d4030806502ee15e40d3833106460a9427589a71716132491683ba8af30b2465c8e091dad05de03284f500ca05dcaab442198b20d945ae417782ee01940d3806105920cc419184eb0e2e46945c58dc529b2100c1ddcf9b192d05de032806105920c8c10b86d90206524a032c061059201940bb80bd005105de032806105920cb419883230776089c1888217240a13a43788b8b02ee0a6490a8cb90966037c2108985095a0edc21a91b4884315e42028407181e10d428f84208af330a47a54177816a02ec21b9055080e30a40bb43bb8532019403082c9065a0cc419182a5042e0eec26485790b6e53446078435080516de65c80e103aa085c2b685b707ee0fc428f88b88b6f48541138403078e232c15d8d4b1cb515e6030832306620cb4032824307760c4421d84c908e612e42bc83d707ee3e6c4c294610f7d15e621b840288ef2cd47b143bb86220eea210c25f1dad0eee25c84e902ef258c3714029841e00a2032c323066201841648177042e481437883bb09da2e2c30184050052089c08180b901662624a49905500c90eee0bb92050dde1bc4188832306620cb403082c905320a942d784fd0776485489e8cb903aa180c202842109ce22fc1258477130a46d4256c9c70982128e5058c9306d62d5223bc5b71e9510867638dbf09650eee90286ef044e51642108405080e011c9978b9522e612b4480417780c20cb419883230532090c164821702ee00a41648177042e089c081949318f20eec0dc89688777089c10b80b909da0a942d780f311a6307485284770a0a134420187d3171251dc40483bb266a128c7828f1b1d6e3d947ba8f6d043a023408c80350e71128e76d8e6304ce1e0c2ee897d1e210eee0798f4f184a3b6a0bbc2c906220eec0ea81770842132459c8fef09f905de65c80df0196075415285af097239542648ed704b6519c12f82bd1fde147c32488090e0a05dc7a743bba8b20eec4b184c91202473c4894421854a16bc72a43bba8b2040c10b82c90842128c26483f712021b7c15285af059203cc77b83bb00a23d3ca3a8f4289470a942d78a5a87e30fc426483f48843516410b82a50b5e3954264840312023ffa030c42109ea10841218299065a0cc419184a30af213dc17280f307021a74a30840710be44f490a920503aa32e437886ef01be0184679835490bf3d64780937b1c011a7634e82e48e8b380c0b68eb48d3b0e0419a913d242a03cc10b920503aa32e421a86f10dde0d54112938f0a3e1a7403083c71196044442f89d9118217743a28e051f063adc0b684891611230623087e70fde1e5c41585690a2215441598ef290bf0a944fd8f7f1c063ad47c08f2b10be05b42448597160d1f6e2ee8e4a80c3018494d469da05a03cc7be8e111c0115e617283570622029405e8437080e13a45fa86cf0dc613044718cb489471084121829905ca0cb41988323094615e402584f71972038406f81d5042e44f490a84b906ae0c44152838109d2141434e835511de14740178d9f13e61324371457989ee13a41729215205a0a94079821703aa10d42828579279a125424f84a111821f6a2bcc2e5070214142148435042e0cd481684b906ae0c4407986e3078e0fdc34e891911ce22b42ab8fc313b23cb47e68f6d0af23c6a371cfaf11c6) (ReplayFast.packedGroup 6 0x37744eb8e04965702cc0d8892512252c462dc828090fb0c9443e43918722191c3474b0b80a642e256bc43726c9257687c87d3002a005c6d64423813625742114ad5914a22b2563c4ed231d0e3e8348ffe832b0e3c0ca4ab583fa3a124a2d069128901e68348078925f41a4497428f80be0a3a551c12b225915b6040856c913f160488440e78b9a039a092c2a5024902fe02280bf037a41a444f4a3f871e4c420ccc0150331146e29a851a939f1bfc6064973a8425372233c467289d254e5a293a89217083c4a948fd9ace3e8208fd069023d236e13b88da916f13d486147d98fb24b5a446c413217d1ac638e95208d5b0fb48db465d8662406a27dcd4104bd089696c865c82bb080c1028207142d04962c08217024a4794a5c86ac824b020411286ad09ea47c485784fb25b6481409286f10de613a4485815d1852258c7a546ad844a557227dc58123ca48cc10b82250d5a13d48578125048e47bc481422585320892131d45907e108962c093e923a608943568cb90b02097c9729171048e06ba112c581044a083c35892330532474c131825f22e24fa4a7781ff002a007427d8377226a0ad425488848d6313dc2d746ad8a821b4496d46618dae42f22e7c7170992273a2bdc1d70542463452f835706e230b414b82a3177632741798d268a4b42d42d742659ae6023c1328d6c8a031c2445b44699c923c641328f4c87d715ec2ea43e98cc210f211ac3791835084602183fd010507462a1823482ab3a0c28a83d30a02173c227855d28de147c28a815503a1008e189802283a349e42d541558b9e51bc74190bf089e0f5c2b083e908a6032c0748eef0a0207442eb85e7209e1d0c2ae82ad0d02091c28f851503f21494942925d127212e44b9821105460fac16884690b1e000c27489c702a911a68e5860b0b1e01ac51593a1023a1ab44b184688d5b258c515858f1f161ab418986b087d73bbc2e7844f07d20fac827946f1d0642fc2b0845303de14040e8855d055a1a04123851f0a2a07e4292928524ba24e425c85e712e623f48e082a30c16163c03580cb07ae0b741ab8381271a000c0aa8a2b08d21ab40bd86b1a2de301a356c6ad0d6a322c646901f19091ab64318867100a1d4442986ac88d311a45958b4d16ae2d3c5a886b50c6a0b82234c17b22de2cda0aac155153a2a34989846882ab055450b8ad5156a2b5c56e910d154505561c2931322de2c545888ac7161606145ca815520d50846a3785010b9e3bbc22785e70a4a145428f824724ba25cc2d841d18b9e113c1f58e83217e1404777845301d207bc0fa855d28de413c28a8211055a13dc8428dbb03a1084628f8515042216aa280c5cf089e0fac85f8e83148e3a0c28a85cf217e113c1f5845303de091c88885610a3e07e429292851dde01ac06583e90aba51bc82783d7027e1c7486c84b90e0619dc340860b0d76140485e836d29e60d5c3588c97147e310c5e98b7514ee22346774a3f8e1229cc5e78b7115ee30fc104824d02764322358c6b1100a444c8f58a3f19aa4f14604511395ee2a9c57d874d916e2b2a358c74d10c61ac45ba885314ed28fe8f5875d100a28fc5b693c5165d28fea89943e8a0334e42808adf18aa2fe464c820922b1140652a8a3714de28fc53983850a0134e669c87110e1633ba69ccc6d0e1231c2280c5010c6a16e469c915aa22314541e9843c83a347040e8510d830a055428950e7a3820b9a86cc721232d3bbe2e790bf08a6413c0f790d921a23bba86cc5cf089e0fa474184d0a18f432c8c0858ca1770b8c0d7923ca173021c01980fb07b64dca046c08d07b542d627c80c4a15700fca974781a3561e02854c1f10a111b7e15280210dbd3ff607d8ffca14b073427e4883a0f2266c8e843dba0ba1c9c029844111060f6a849c5a521760942844d3d1227e0c22843cf950611056e0ad8306a0f71c6c68d5069814a023c0e5843728ad41960e5928e9f633014a384e51854a486a6e0d30d1b8207425eecbdd234535d6227829308a133fe14182488e33073c21e42158e3208521d3c16d1ae9085610a83a691bb069c6e248859f625022357c2771ca2273446e92fd222d10ae2bf842a8c9b177479e438d8e3e0e342b7832919fd0d8600185970e1a16e41b086890d5e193444248b78b72165c45b505b9eae095415a86fd0df2509a357c6890e1a45ec41b885d0bc6194c35744ff870e13fa4e6c9cd1a81283633584d08d1717c497c44ff8d1613fc50650558ef62fc281fc623066244e280fc15304062e5409d912e9fff072c08f4d6388760a46368829124d649f42bd820124d11a56173929505bd08062a0868d0a51007e39082a50042080400f85a30da216746b1401f84021a54390850903e2526c15284fd09ba0cc468e918122660a6c5f5801f2742518c12446958e42526c28481eb0d2a3fbe198867a8d2b49f493582a5004215041ec8694840330a4390850903e20a9401082010b46167435f85e513fd3f0e6318c5d221a2d1a100d0af0e42526c4b182a5219e14241008fc3198e2bac6598c6116ca096409d90689f87258c5ac8adf192e27b462a4fb5a93613f27d7d417257d3ea69c087d28d1b15f43464f57804a005412a88a69ddb15149764edf921244fa730c2a90742092272dc04300ba0fe4041442b8a8610ac2d64e5584ea162a70ec24305c5384631e91389c1f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x493c9e74d7f8da6357a6bdc3fd07a135e675a803d1eb5173e5178b6908b22dc2047c08f0b9d2cae0478b2a8d4f023c35346af811e1aba442c08f110935de0479408939b023c4e64d75811e3fe246ec08f11b91b7e04786de8feb023c3fa41b3811e06ca6b9c08f1f5135c60478dca9adf023ca2048a1811e22826b1c08f1ac530660478c188523023c1484d6d811e368a371c08f0dc533ce0478cf29257023c4954603811e180a3dfc08f0f7d243e047890e9acf023c729409d811e02726b0c08f2799357e0478fc8957f023c55f45a9811e16a25a1c08f1685202604788089ab3023c7e34d57811e4f6a67ac08f19e935560478db49aa3023c9fc4d4b811e373a6a3c08f206d350e04791949a83023c7f34d2b811e34aa5cec08f1739071604781c49313023c4c44d2f811e49425f5c08f17d5349e04794928377023c0dd4d21811e351a485c08f121529660478a5893a3023c4e84ca5811e4ac263bc08f2101160e04785828b0f023c2c34c17811e3542606c08f22091b3604786cc93ff023c4ff4831811e20c25f1c08f1f45272604789c88cd3023c3344977811e25da5dfc08f1b89279604789e48a57023c29549cb811e272a5cac08f1ac1277e04789de9603023c5804673811e19ca5c8c08f205d26b604789ac9227023c4894559811e1562156c08f055914a6047852882b3023c0ac4b8d811e3b425bfc08f1b652c2604792789607023c6a54ad1811e35e255ec08f22f92aee0478b909547023ca8a4a2b811e51b22ffc08f0bfd2806047950a92d3023ca8d48b3811e22ca302c08f0c09241604790528d1f023c3474869811e4182381c08f0e0507fe04781fe8deb29840568b5c80472adc64e8c5517f2008c56f461d811e3292281c08f036241140de8968868b02545008cff0492096c1a2861d0a064bbc28f811f14562a8c16e4503940233fc04a825b25de147c12483450c3a0904031858521450d16977851f012a096c43491fd068a0db41b98a2b2a42241428181ed03f21bd2515c08f0482546c08580da940302542228cff04bd27d66868d1519023f5c5c1495d811e50d42ff48fb94c232c46178caf05e62efa45fc20b1b1d0ece37b8a008403023c95b82010765220e1038ace80c3023c0408060910312142438eb890eb369c8368f9486930d241c0485fa3ba162c6ba47c5885a54ba3b5c6511d711c064418da68dff023c030461d84ee18f46ae945f273e08fc312861d13e91bd6047902f048a090c0ff810f245e24bc3e28869283e025428f85170a4e265ca8d80b906020c1444087030dea1c5c48146f58d921c74314469d9c9a3d441358f8289f7023c27d45c18d0e1eec419859710bd10e6155943883c708140d687690ed61d743a781e302e90c5657a8af71522286c9038afa852719547698f3a83fb07f494c8abd062a2b4a0fecc17161107ee6cd8c5283e3023c149869c811f10e411485c1049207c404783d30a2a07f438091a10852114c9a492290b821bfc37a8ee3008621d40fd90a909a222fc25b48758b8207c40478439045213dc8d082488fef194c75c45c183e2023c2e09229011e07c43fb922d1b251fde3fb8d43011e07c45f68d2f1ab2363429a8d2f08724ff47dd47f7811e07c477645c1848e17040f88d57011d17066a18d971b1a10e42e08d2f10ea364c01987f690eb07c4a72808e8b83023c21c8031008e010c2e085d71a8634bc6cb8ffd1b191fde2ee8ffc8b83023c0218047213e48921d6c3ad010e4b5222fc8fb15762c0a0f8c6f503e2142404783fd0fee469484f92250bae10d40fe83f720a200542e092331af6350c6b68d7f27fa117a3fbc08f0dea07c428483fd07ee1c040fe85e9244a03cc65c906920e214cc6c68d931a5e35ec2ee8d5926c50e4e25e8d2082bb05745158ad084cb10a44ae416980ba4702047cd8d011e091c1c98d2e811f35c46bb808f007610e411482490aa205a46cb8653235105a66bb808f007610e42a892c31b0e14e413282db05a235546b782eb0fee05a46bd92a512f505a66bb83fb02d213423fbc4390aa235dc32591a882d3125424f8d8318ee17d43fb8168872710e40288d77006e01ac1328229072603cc03787410fa2092416a82d71aaa0f0c6cb43939aee09946c6887500d610e411483931cc121d621c80370bae3732132c8752466099243ac08f1b2609ac6b948598a72407240bc05101e651d2408c11702791cbe5bf84bd09822e32353c541127224a429446a3893e4a2a2e0c42b10ea497a2bbc711208d15ce329911484cf3adc1338ea28a772e547ae425380a2094c32890dd10c10cf6245853f17c509e6392932a809f14ec2f980350e5e0f0c43986a70d461f1c3e887c90eb2013a06bc03d09161cba044c3c10f921cac3e688230c2e144486a404f902e20441018797268e060c9a185f3022e0884245803d0752216406b833d0aee1ddc0278c0d0a96235a027c04f01121c9206bc6330712054408b8221007a0ea43d887b50f5e1e8c42881e910424bdc9d680d70a9617642b982790b8130fe12693468347279c0d18c1ba06643ca606cd5f10ae4eb2397c72f2659278629c9074828f014c0a34879a1ae162c3f989e0908b0eac43c46198c32442c4224bd39bae0acc2fa9022979f13e45ac4b959e1e099c7a142f785ee1e3a5a2c24b25752cde5528ae115da2a3c4c08ac893af) (ReplayFast.packedGroup 6 0x18d638d8f890bd10ebe1d78ac50c6a2c3a372c43d014d1b1e2f38d7e8d4f1bec22087e10fad186e01d80371bb9173e12890f5038d16562168047012e019c2b08223265e030c485818f02163b1c14c89968b2333ec173911d259e145428b851912c20a6c124859124de09048f1801d2761164617392cf223a145c2c883fd28be0b7c152829b0492097418089451dad164627b94ca89ab41e41fa855d210d111e152802122720bb44b643778f0a0ddc15d8255076743dc67f439f82a64f2a0bec5e502f90c560dc80b90166249448942c18d761b1c381415b847a056a153c9bd153e2e6a0f3c183049a079a055c6a10bae16bc2cb80a7159e45043dd878706d602ac50d80c5062a02b422c82711d022bbc154824b070203bc2e98e6d2852339ca38925723be0aec08e8239119a44cc33d85071391062e12386fe8157165c0538acf06d645043dd88330d6a085c578861315f204fc2678ade814f02ac5a48a91054e029c5b690db16d502ae60880ab065a0a9c0538b6d0c621c3485e829706da2c8459e85b901a2093413f879506f60e2c376868916e902ae1518b70814f2d64aa28595054e2d24989870f15220c641cf87bd0eba0ecc05393c1165e22fc2608b6a814f1654517877b16d2034c5a482a715220c6438783b3224a02942c893d303de07ac989839f0f721e2c3e087e50f860e1426488e911da0f5c160829b164216fc41e83b1088e029c05582290496093420480a321ee04448fa8b2f0c66054411586ed0e661cb426a818a858313242c893d303da3e640f587211692165498982a70e1e2a4418c839f0f721e2c3de87a30ef62da451788eb05810ece264859127a607b47cc81eb0e422d242ca9313054e1c3c5488319073e1ee43c587bd0f461dec5b48a2f11d601ac160c29b080e2c842df883d076208a4125824d167a0b044b0854307650b06153835506a60aac9dc8b2f20da47d477382c109d611d22c8c5910b2b0a9c1528b711522192c2648d9b2aae1c8c5ba8fa316910bb630d859d0b46148435389b4854f2dcc176859516b103b622980ed054d165647584cf0b2a216c2ce85a30bca253c5844595854a28bc14d8b2101a24aa410c8b49099e2a44104871d16ea09641b387b909fa1e2c2ca827f0dca40f22cac24b049a2cf495d8ce705a23fba2c8c77b0b9d0bb65b9833116e62dc45ac84cf15223e845a4871d11d223b433d88911a3a2db4597831313fa1ef440287a3237a188c5ba85af05da12f45b542ed9fb20bb48ad8fdb0a9e17d42ca85911a693ea62cb94a69f472d641058b73063245343de885116d6184c26090db0dc22db459784c906463cea7d0cd4d16b13c3e0568a609ddf0a5c2c54eed80ae016467a4ed3aa4219cc9a282489da3017ca014eb38dee18ec4874e85a45219ea22bc05708ad398e9a882ff2382015c05f4e619d66122c7be4be5854a00845f2410785c60dcc568403fa6a200fc523936d020e2412729ccfd2472373e04a91ca9b97398c78245d5853217526e2c4a51a5d36a6124829b26890a361468da9297d36c6142825a9b53171c078490b8206242a496c2a5004224a20d4c275035224b20b3c28727c1000e0018166844b000c112404f8006013a0efc00303bd1d2e001874a91af000c81d45138006144a410c0031b5104560018114903f000c46b477180061dc20f4c00303d11cce00187328ec7000c3b146ed80061bb23dfc00310411de6001881e8d93000c3bc46bd8d921af438144e38086412a211c3fd29950bfe02c91c0838f0bfc2bf82a50042138c6d88dc507f644840e382a300fe0e04773850706aa0aec87b8423099235d20e3c5e505fe37141fd81c709da1efa6e2cdc5038e43426e2c57f054a11340e881e10cf636c417f90ab09fa136c857829b0b164e5486283b703fa4a7c71d4db185fe15fc2f286ef09c236c4990845507f63ed217fc2a503a207842bf85b124fa49ac2268403080e09240338d6309c60bfc15684e121820dcc27e42ff849212944ed864908960bfc28381fe9ac70a6c83d47bf8f7e4afa226c54108991a9e35c86a68cd70cc415280210cd624e42cf91b1018919ae152866b0042358a409c5f9055919ae2f2866b05361c6c15282431a36204c291466b8cd60cc44c9466b854a0ab431b863904a20314335867b0492421426793508cd719ac8d84db580420a426d9d4250a520e0a6d6c6d10a523fda6abc6d10b5d2f6629c83c08393072408f453f8bfe355c87684a109ba1c0a044c53f011119e6265871d0cf12f5e01d90b682530394485812885ff0c1417f824885ef0bdc41e466f8abe19ba1edc08707b52f564ee82ac979747741544bb3a3fe4f542384b238536090247ac2751551216e47a885a94732f5c5d98aa914722f2c27b84f516462f640568fd709d22f525ebcbd715520aa25ebcdad17ad2ece1518bb29b5b1c8c5548a39065a53cc0eb8b2306f62f649038bd509d22f2a554c29915512ff61898bfc95532f2c6d682a517ae2aa410584f517b2165c1b384e922da2f526d6c2a105322eca6d1c311296607f26cdc4c9240921e643c8ed69b2f091c8164d9380420aa449692e29b1f3404185428b85160aa26c6cae915c2116450c4d87a64e284a6c1ce2904d23a8a14ac295055117465f98ffa852b174414a433ba12e0cec0c18b808d074d44124416782ce05ac341415582aa)) (q (ReplayFast.packedGroup 6 0x2222adc7710f2209fa1f5c55b07d514fe6b591a717b1111e22387c50a7d180612384048a7f111c96781e0888f0a942d786e301020b644be4433884210cc27a86d70d961b44a6281330a7e111ca8f867b097242f4011453fa17a3012219c6d704ee1afc21985a30b3a2f52219c2150cc2533c10a86d70da210cc4a590e71dda0b9a219c6d11c21085627a86d10d96098caab84210dae08542198c052a3e0a9425c8bcf192e2b7c09d80228867069c58482632aae0a9433a8c8684c7074404086d70d961b446cd821704c614542a184030d2a303a131c6cb1b3613d404084f90dae09dc36888bd0a3e149c2bf91fb04c6100c96882e684c7085c1318c0e884313d436884210cf613e4219853f219e4a3c4f18c9e8a7f1084aab443383a2108627c86010da21a9c2198e731cde1f9421086d70d42399c29f8e6b0be211fc30c84cf189d186629b80810c32377a29fc4330d4e399c3f284210dae1b2c368853f189e13243a9453f9cca39cc2b7951f0a7e11cc7538e5d067b00f419e4433818a1f940409459234a108493984eb0866100c0d390bf07e11f9691686a708421bac36b86d109d642f464b87e51cca029c1b28c548fcb4a7423a88188d4f12e421086d70d961b44353951f09f21f9410a88df09921a9e41784cf0d4d20be05284210dae1b4427c87530fcb313c8674753884249cc26880810a0e303c2018601a5a25312210c4f9084216742d186d704ee1afc15693af13ba1b4417682e705be4b44300812323da100a210c59d0b461b5c13b86bf055a4ebc2f286d10b4e0a94365922d0ea613e494790cf1ce639947338e6b08fe13e485e84208ea713ac69546a7a45a1b5c85e86d109d619e427a82770e2619ec2b78e1105da12e46958c971bd6008a33ac5af0c7a30347084115822a1c92331c70f0cc6215c3e1890c8c1f34340c290d28bab00f49b3452f959e2bec2978af48b931c3c3858d248b43360c75b440b8856409c22742fd8166249463b412d825a4fc20b0ccfb01830584205850709fa011ca2a90710a2e145483991a520960c3c060936511a614ac94e82a505fa17544f242fd930e0e9a060c04724c21a4c17e80c11ab2024417d440b839e072c0b090710a2e426c2999073234a011c8259165061e13242678ac709f2102c2d080351bf6381470180091bf9102e75c8ea91d6e1aac2058eeb19ba33ac2328ce488171aac2ee8eaf0aea33746758ce519de166c23282a5105e4d4c20545a1a136011c2d08f831f0217247b784411ecd17262ee845b0fce1c9c7b392431c0d16860d0909b0b42120c30785c9220e41bc3a9905d0c2325bc9e3460fa6a623d497745c9a0de1d4c3938f6d1efe381437d8f648b4317242d08f7519ba1aac7a445c9854a234c7ba85c90bba3dca2e4c5c91fd6333c7f445c98d5633ba2d0d3530b42405c80890211c461a9c7d645a1881620944178edb1b7e17747b0854f0aca184c2cd440b881640548078e21011a3eaa205cf610756153c2058d2d1e29102e308860f19e10bf637f82e682c313b40b042fb85ce0b9469382fb058d058606280471332011c8259455253a042c8b2891308162e44264816105fa0c04171440b808e412c1d3430f87ee45941fb85a1061e33ec3bf840b245a388c74981d507b116861fb849f1a910f6607d8a5e874f1bfc124430f87ee45941e683cf0efe33ec28a801307e6127c7228dff1ee603ec2ee8c9d054a297a0e8c5c9242e0e9c0e890d1048e084c187807f07b21b4480243d983a20e9c86887e500fe091c10985e50e420c3c01083d90b4a167c49c8be320090f660e883a721a208643f2807b00fe17241ff8247042607bc0f585e50e420c3c802926b24fa4a3c2eb80210a820f644d69297177234fc8128b3907ea3e2c8e888cc874f07443f2830f074e42f403d82a90b920ffc2d084f50da219ec3eb45a18b5e5344217904f07ea44cc2d045c9a92a07422d0c38312950e9e12381d0861f074412381d1292a1b5c857830f0b5e43441098381038e07bc69f85e50e4249f41ff943d09fa35142559090861f1b5c47b87e5215e008427b8435085e13a41c083ff061e175c2d290d10e4217942cf81ed03de24e451f8d3f18323e54695907f250a15241d385599e663e7c79e43a79b0e16840fe430f8dae1f9485784f7070210d41ff84e9085e23dc0e882a929a2443c827807f048a41fc187913324d20e9c28481ed0ab212ac2e48da31b0e16822e4cfc5052633da2acc46709664ecc23a43a780fe0e0437886f308ce3d5c9d990f683a3523420284070ab21c842f2843525a226b42ae81d121ea1b5c5df41d1880a52342038559086a43440f785e50e4226b414d81d11a7e1f8412484050fca42bca4684070ab210d486881ef0bca1c844d6829b03a234fc3f092970aba1bdc10980c503d64b442eb8d5b205a2ee459c8ea90cea40941fa926d095617247a883a70ca23d3233ad481080d0e9e7a685371bee0e9c7a445c99fea3e447f88e7d1ffa384a2acd0af0fca0aa42ac85c909ea409a2acc7e5215e0aa433a8dd50ab119d63f2842b215e0aa482786d10b5e4b6ca6883830f8a44cca3d45598fca10ac827802112961c74a1788870cea15642c0947a8fcb0204aab8407086a464a3f0cf95095621d23ebc5af1aae1b5c62747c5886a07823cac0470f891e1605a809501220a52396c3ed1275) (q (ReplayFast.packedGroup 6 0x1e2c2038403216212e426483d71f2a2bcc124863122b60c440f0866322be3e1a26cc2a51436083427684f915e22bd457d83670c260f521dacadf09b21c8456788bb093639ec267887110b64ab47c285e9014e2bec30592b70b8a170c1b4852f076a091c34484070c6a2b2c2a2889489b30c4456f849b1f0a205224dc4cf03a10dde0798acf0bae4aac2ee8adf0936029c99c87bb0f0e139c125837715f2133c15494e324ae004c90b43778bae03cc1bb449b81e6175c56f8e7b15f20dde44d8af70bba2b7c07992b30ef62bcc318864b159e2a9c8ee85d301de0f5c1f084d9046e23b48c394e10496126c4459339118e0c44053837715f5126e0ce87bd0f7620143c3849b029a139c0ff8213014d139e1b280ad04e1126e5f8849a89b3192c4668acf041a211c3de880501e62ae4553829b15be4acc8ee94f107ae2bcc82a915a898f286c55383b115dd0f3639082a30536004c1e884c702c217a47c289610b860f3467e8ed7119a4e7c12e43cd879a01241e88721098e17a42e1801305463e140b084d91256139c97244d9aa4e175c26c9471119a0b3c44b897325ca13b420f43cd87a21c8426385e90b8616d400982a3053633ec124822902c2549c15283cd0fa600549d888ad1dae132ca38835715f2286c5538acf0cae51fc85094da879b0f4439084c70bd2170c009829b19f605841e685d70a66151417382e30b224f5c45687570996239c2a780fb1b49164617193d7099651c449a8af8898f1c8414d83cd054a004c1e885e91f0a1424a4d84c70b8607b40628545096a2fc48da942d0382393a273d11b039a16421e6c3d11f0a0a6c1e68da700ce0a8c18785d709b2549c39090d92a3221d426a85e92936181c4698b8b125213ac1e484671b550f3612480432a9d004e1e684cf274a205438e9133027e39ec33d90cb2302496469d84c709fa00844a78d7303d6412c273801308364092265c75728e205ac2d043cf852e09021e6c6b910de532c0b084b90772132c38e83cd0efe0f3c33b85190ade005c315863d0a0e2b7c55b8c99192e126440187fb091e04ec053810703191ae6437867a87a31ae41e885e70a86175c26c87e105da16c4898857d0fa6004c0218da88fc30cc435cc95d07a2451c2f385430d7225b44b785b124d649f45c683230fc125be152829b0a861f4c00a917f002e48ec96782430546175c26c85e70bca16746a08beb130e2efc4b749878d26478c2af8e3d0abe52147268e29090639124becf511ffa38f24b7c3231a4525b61e885e70bca306235cc3d112ba179c2f2896d1402446c2a187d31fc2010c87a86b9203209224b6c95d259e0b9a2b1c5e5055a158c346495d87a2451c36b927d24d6150c2eb84d9083a36ec15687d30086092419183310fc319243b3c4c903a1157e05380ad253e286c52a8a7521b629ba20ec5431b760ab42f385e505460a6c20e8abf15091076122855f0a8636ec94b841d259e10143e9801304823b4c1818d7f1c39107693585430b621d9c6dd830f1b4e1f8403395210606107422981f51dce41149348e1c92170e8473643d18a860f341e881d091db429c8ef43d18b5e4b3ca6283d10042150c939868d08560c3c37591db282219cc3eb870487a3150c1e886eb282216b42be88ed11ea36b437f48f5842a464a476d55723250f4604083d091d70254a3546bd834e1af2474c109018922f679d84871d4d14fe29c853e916b534496d89c291230c6432d8afb0c262bc22e4c39d2256172226bc71d09ad221e37b82cf0615186e7628f3a892f18e48aa40838c3637e40198e3e8003365c8168f9d10d6000488192210ade264c01883fd079e413428c84cb0a0a13dc28395210106401417188f9120a04144e44083a05a3e744358001220648846cb89930ade0ff428295210062141c8268519010623e448242659b560b8c17389c9057a0e02000c4b9092e07447ce886b205a125c44883f9110e192c45e80010012099475780391c85125e6cb84b91f3a21ac742902c8003000444888b5117a221c24b85350bba153c97583dc91a715142fe892c917b392c01c8eb6916b3ac401c8e4491233ad401c8e48910f390401c8eac90d738fc01c8eaa90af153c8d4482f8f161eb40f347c5996a31645ae8fd7195d1d9e2bf86d70b6107ee8e881fb0cc918864ae84748a7b00dc29e92a48c231c4c89f8eb30c42547a1eac70b0ece4faa142c4f70fa501e603c87c507fa074203cc7c5010201e41e283d525221f141fe824700f2151433d89b1078a145c1ea83f901023b5c42f8a8303833e144b08aff21a2097c0e092e4837b448476b4079905e38f41ea87c500f240ac7a78f4d00860fe404081bd12de18442ee955a837b09dc8778095036206f448a802f13460a14434482f9e9e02947a6882f048e1f141fc85350bba3b5c67e8ed50cb2153c2b288252092091477b886b255e39547a3482f8f8a0ff47a547e59a0225ca1eac24700860f5417385450fca412a23ed1db08a217ec2fe868487ab1f141fe91b1048e3aa416e87c507f20ff41239181008619ec2a283d5089e412c82895530102394c417816f280a3d2423e8afc905f3c5c8da843726a520662d387d28887460422147e589ea3f823e2c04324523ee402184f7079d1d4e10981fe8d971e5c82482eb260e003474b46a79e9a19d645a8f7e88af017422b46198ca6) (ReplayFast.packedGroup 6 0x120409e811100e23df439a87ab001a3dc48cf84d31b5e3da49458f791e52003c78091d12636047413a831f0a823dec208905d24c90c7e16885fb063e49a492091b509e604246e7431f9e76192c311863b063e4adc1ca92db055204248da4071807a1d6409e800d000a121c3a08a3f00e2380251fc03d0eb204f4088800d000a12044088741147e00f40388e031bfe14e494586a3092a28a46fd4a3f8902122c01e8f2f147e01c47124a3f807a11cc24a849f00e2389c70f8a2f8a7228a62a783dd0e4e1f1c7654a1b967201e250ac037216d28460e590ee93f3082c9ec884687c74c9404081fd06220f8c4fc85d715fa116467b831918e50f8e122807f0102008442a90f707c64ca437e86f307f64e7418649f994fe287418c8a5693cb0a6c51c49cf98c20da45b249c9898232d24e2ceed2381270e28b85270afe476a4dec90305cd26d665b88cc83c3098c0f049b1a36a4c3478b49a39fc63f924ccd28b1a0d065649e819512ed25ce5498b4b16fa436c5bc434d869a2ce2131c263054a53444b98081086a10ec20180810ece085c6074987899a19ea4b9c2a50b5e098e13180810dfe1b442a082a50cd30b5c13b94d1221e19a431448d999860c6462f469b854a2ab45da831917b51a161b98d5d056a508c11f90310d362362227c689280d102e0258684862f0e8c15440f188160784228844f01d225cc4c385af07fe100c87b843b01e213a4227856f08060d5c37e845103f2477442f82e31716527c27b93b3048a0c34973836d134626644b68317148a290c5208a49275628a24d1cf9b1472344c68b8501189526667cd8b05126a0c5c0568b30930f113c36b8972881710d4205497392e610d4813497383c215bc4a5496f852e28e233ec94f0cf925b65118a27142a1404508495d8bca3eba494c1850a2523b618c8f3a91bf45049cc913a918b0fdc1e291550a6122ee02388eb133e0d5244dc1610805225628f8fa49123154482c91a8910715bc612486b9a862dba42dc8e712ea1fe2427d26321ba4a4a424c0fb26c5211627b8b3889cb4c7c498428d854a51dc4e240f1810201ec12282d5008207240e692e50296126c42a86d701e216bc0e382a3053645fc46692e681e3052c09082d510aa4b9459482cf05b610bc2838d77113e4b9c146829701e210fc2729461213a40743e387c90e4e417439593bb108a3bf49088ef0908b4b5ca548f6289cb21147228e4d1c7224d42728e34908b3a2c5db8e88818310dc060439f897a0e7a0f8c5c717c9026604c81f08ae714dc2b948138c7219f23fdc21d10891f861418d6c813f160c04f477f9f3a21aa3adc0991b611d361018882813b07d404e46c58b0e14c21c6cb2711bd0cbe197838c897f12fc362408f899e023a392c1d1003d06663f68b42804f009c0cc46b98a724ad2331c2271af9196e6b381fe8caf0d5c52e464d8dee273a31ac0331ff918ae15a90888137026c6ba4603840a21222d9c6032695164602e8c82858b22044fc409d83d60272146c89f00420e041468355058a113c37b90930abf284c22f845911fd14be15a83068a1b14341c043af8bce17942ff8475075e2faa286c34305c506ce0d987ec89cf0e0c7fb84dd8bee204a26cc6d1221e126652c8dac875f137425082ac86e3193479f429da49e28ea0d6c0cf019a1c920c8d14106d2461446240ab83220c4414e90bd0172029c0559513035a0ed450d8af715f61c242cb80ad22a60db4565429d835a0ed405c837115f502ae05c81ad15f60ed457b80ab035a064418883b515ee2bec38490bd053a0db43a68aa686ef1e2ca7f4191835a2bec05c8191076a0dc60558af683232b7c6a683b515ee06b457d870915f22bc4309819106e22bcc5f891f3109e20cc1bb835723ed0dde0eb819086e3551456f41918172029c0d68af115f62be430983b515ee2b3c2cb892081732b7c05c8acf15e206b457d8e7b215e55142768af909722bcc57a86310d0e0b840ed888e81732b7c1da8af7035a2bec38483950172286c46384590f7a2bbc428877b1cf62bcc5f88af915e218c4a068377112102e60d68afb06ce0ed41098adf15ee02049d28299154e534c56581910172485430191e881732bc457c8395035a2bec1da8af7117602e40598913124a16cc1d788cd17e250ec96241db86ae075a0e9d16d03a622aa0d6cadf076a2bdc1b88acf0e2213e438b80a706ca4ce43de87c1100a1edc0d695570102366c27584b915e62bd457881850eb6212c2868ab91596029489e93bc835b0dc456783b515ee13e405393390f821db43de8851100a0d9426c8af90e22286c05692b320aa1dec5798af10c620ddc32d90d3035a076c241849886e30ed419682a114362bdc85e835706e20a5c5658aa705e613ac57a44d989f24e942738acb014e0ed457b8a1b0c46126c2758ac315ea2b3c0c284d889cf029c9d28a1b03060ed457b84c7159e136638890d2898f0deca4e43b585462b3c1da8af90e1e0a9450d820d098e2bbca93858f15be1dec26c80a70abe0d9489144c7854a286c567820d076a2be427383cd0622211c3dc878b07a2034c21f870f0bae0a6c26c8aa7048e131c05380c52162092c4568ed7015a4824028890725ba20ac39f82d5205a01c2273c2a51436034c21f8acf076a2be438785d715be0a6c55384d9014e02b41b294db228a1ef43dc806b100a)))) (q (q (ReplayFast.packedGroup 6 0x18c429b92930a9e1834412872b0e4e1ddc19b881b0b761bb206ac49f01aa06340c086d706ae07842f382a3054a0c442c7949b02ba0cc419182c709d208ac336831e858f060424f85e7031a526c06a88f703c20a940d1c725219e391a0c6c33101aa078426880d5093e060416b82d50dae078414d82430bca0a8c15283110b1e0b240c6868117e6068c1b98ce70d2e13f412886430735068e2be81810dae4b3427b84ed24d61a7a0c6c0d503c2127c2f385e503020c8c16b82d5055a2af42548dc50942068c1dd4181893e17942f3859d177e0c8c19882f1030203540f0829b05460a94188858f09ee084c27684e7031a0b948e992a317160b1ca75868107373e6c62c8cb5295a0e6a2cec32306620bc40c0849f01aa0784152813309ee27ac64b42f189f2060624f80d503c217942f382a3054a00840c085a70b3a168c06290cf066238f417a86930cfe27fc5068c291c8d06060c0849f05360bc4223d2e522fd0bc624f82a301aa07844b18181054a4ba406a82470106090c24f85d708d20bc46e68f428347127c2d2859f054a00849d782430bca179c551915c8303068c0c0849f01aa0a9494781e1085e106a0d1c49f01aa078415189628303091c24f80d5054a4a3c04181e10546057414d82430bca179c2eb858f0e3e19cc2c0917f04ba00940c083af16fe3b3c34c41819d52351411581a3063d035606a85810cfa060206ac0d5002e414206ac67d0e3e127c300922d088e1c4c2f285e706462efc17280d50d451c7e24f85e50bce0cc46af4713893e0a6c389858122fe00540c085431032127a389c6010cfa242c351c43509f919f624f85a707a119ce0bb846912fa0bc2300d22d09f2127c21a927d0a860a94010868d0bce17944d6926b0cfa180426486730646192233ec49f07ee1b7231dc0db148d13ce9249049104a1944430449f893e13cc27a82470c761bfa334cacd11822b2231dc5410cd113ce24f8435065a127c27a84f28bf715448d444f389e607841988323093e0c442c785fb02ba18ec1ab86d914a219b6274866d27da24848b687d48cdb2bb46638a3118c518ee27981e10662127c188858f0876258c36c8a511c7a4fbc8f08f0d136517ee27b849e89e7127c154842f209d127e24f85af09f2150c0f0832d06620e3224fcd570316127a266c1d1099e252a24fc5af09f249dc93986eb099a13cc0f0832d1b2607d424f8bb905e913ce266827724e61a34a0886eb0b5e451c0e88323011d133636b85ae893f031420dd0cf1c790c7e5a38b6722da2d82115c6f50f8906062a19118823b0174487411b8e2625c2036cc97023608ac0368c67023a133c68e8f3b18120c4c055411d80da336c08e80aa80db01b466c81d706f60db414b8cdd1872140451c411d823a01b464b8a6d19b21164664877b19aa319c18c8180845704740368c9714da336422c8cc90ef63354188832d066202ac6338cdb030327e41eb8bca823704740368c9714da336422c8cc90ef6046c1988bf0823712e408e8a6d00da336422c8cc9192e26e408d91b11a7646049f98bd1083613f208dc11d00da325c5368cd908b24154664406d823a325c03683cd0546046c25c8181080e1b7448880c5253e26d471d411b992e02ac1518c6700da046c66a8911099223b466d4181879a12e420383ff00f6371c5f8849b2aa5046e08e8a6d041a01b41e68c971372046c66d829b0cba4d0405582ed19ba49f412c82010f7a18f43ae8c091d3601ac45f411b823604f618c80aa82370474536820d00da0f3464b88470f7a12fc055406d8bae04745368c9713760c441968331064602ac6338cdb1812082438788470f7a1eec3ae87a310a21e1c9dc902900da33545f88a0b13f24dac25f94fb0cbe14dc31a85f307ae153c03583d125260d5c2088e4b26de09b2036c9e501560cc466d832318120cb46338311023a29b410488470f7a1e8c9dc82ab20521ee43d6878b10a205443878385136e26ec068822b0e66046c09e80a7290a079c9048181030a30e4036873119ae1e7439c87f305ae34146eb816d1d7104f664b821327a5047608e82a5192e04f49c384c92aad04f61528cd9027a029c18f82a118ce4ce43dd8787290a029413944119136101208ec2a519b204f4053831f0542319c99c87bb0f0e1ef442880ab023a336c18c9485014a1c3466a94fb0bba09ca18fc2a519b204f40538c970542319c99c87b90f16020489e8aa9063e337420892c703aa3322208caa9049609347e08c38863f0a9466c813d014e325c1508c6726721ee43c580ab023a336c18c8081155216e413186a129a630e465c80cb04fe13f412592bb121651c209ec2a501560a84633820b09f233749c3836709da45b466b411da74a325a038d41f0bd1003e38f867c800b00f43ac813d001a0014245881102660ee400780711e5e3e6c2458473092a127c63a8f8114523d9a038c11d0eb200142408071001e00f44088f270bfa089c7b9831f24d2192c3368667171a086c2a491a8863f00f47ba85dd1b9a091477f411d801e00f43ac813d02220034408928b0d46125408e8f2b145e3c8a08ec00f0eb200f409e81112516467c038800d048e0b4408e824523a213b418f84cd151d0c7e85e88ce823b4a2c24a86a31e7a28bc79a400f807a1d640028487091620447be8f29059a01c41228759000a00f4408848b090e) (ReplayFast.packedGroup 6 0x3547f082d3200907c606a8ff705bd055e2d382a309ee0e0421a840300f601fc15280211d86167c0a48521048a457437b8157059e4b949d8835482af169c21a82a50b4a167c15181490a42100c12284970bca27dc8ae802113ba13dc27385490bae0354171847302ae23dc2ac415783fa361c21d89e682930a8c14d85e70bca167c2d385a5054a008406a85310c0a280417182df0292092403d807f1d8613dc1c08a03088e0d520a4c43501aa179c2f2859f0b4a0a9401085311402181416f82a30536169c122840308763a6c2c8856b07ea277449f8d9502ae0e040a481f08ba309241fd81d08b5b39bc4ba8e688af725cc5bb456b8ac203542f285e705361c0229cc49b09cd138e59c838112a101ce039845388a61cea047cdd30a86035427a871709c60744a0886eb0b5a49cc1fe92cf0afa023c1c1899b0491138e27a914689bf03542fe44d992123e521c1c0d505c648b426c849b0705136606a94c688f7035412443c385be2fb416e41f79e560f0c27a84d903ee035478f847b1e5e194c1e18e191e4210bc21d8e3910b21f2439594a91de619cc9138f2289b311ec26f41f783ee3c8421a83c283ef11ec26f81f7221e136471c826301aa3c7c797865309360b7c0e692df0772121423f8f291e4e488caa1840289bf035417144d988760f0a23dc3c308f610ec71c447b878610d479088590f921cac3e3905d0a7211ec792854103ee035478f942525b613647848f29242235ac21f84411de63c8c90b951888f715040fb857f0b550f0e1e88f210a7207dc06a8f1f08f616bc1e18e3910b21f343e488230e561b443508f2f0ca615aa1e1c1f7078511ee1e88f210a7207dc06a8f1f0af611ec71c85af24e6130c6f9803720be4cc46d08ef31e46546489f8edf00ce41e42e98611272d11ee06a84df042a11ea26fc1f70b5d11ee27c90ce8787098c29241f788f607dc1e88f2083ef11ec29c82a50042175c06a8f1f03ee37cc99887c90e56142c93f86531e520a4479741f789be3ca42eb80d51e3e1964285882b0f9e11ec1e185410da2138c79088591c7219ac9208f2708f207da1e1cf2f0786525479043c389be3ca42eb80d51e3e1964285882b0f9e11ec1528859078638e49488ea489bf11ec15285d701aa3c7c6bd8f211b6a3cbc329850b10561f3c1e188591d4a419471c447b886a10ec71c85e70bca035478f8f210a7221643e4872b0bae142c2b486530a923cbc500825088a71fac23043ed9ec63c6472f8f02874f060c0f4437d88f646e20bdcc1b1d5105d67b392e11edd038e3078e611eb1022e8e88473237e438a011c175020a114c64a8c550156082c1528c9d22561ee43c5817501c62eec8588229258e07e406587bd0f4620143e08385131a03cc1be8c9902a607a404583a723e212e443e8bf900460c4c0bd91bd22b600d45ff43a798aa02ac64f8a0b0c160e9a1becc551b86327c03680ab04160a9464e912b0f7620cc4f686e5179e13b46508c9b0c26479a0bac45318aa32e412381751932370c9c8837d164e3cea1bec06b01560a9464e8711097205ec8b18bf9029a0fb463f88a109be33e20bac6f3197201ac62a80ab04160a9464e912b0f7a1d744c7837d02a6327c38e91f1097201b40bd817502762fe409986e52a420a6403e8077048a21f42e891888de732e4123806b042e3154055898f0dfa1bcc1228509097205ec5fc8309061a459c0f989c1056a059a229c21718aa02ac072845303aa25943f186f300d609148e8850917f212e40bd4713865651f212ac25512551bb6055813b014d1b861528c030b2e4d52351c4f923d21a7a30ac4c921b115ae2b585110c291376aab92908707150c31484dd0705078615081e08d33012421b8d810396145c27e9291240a03645ef87ed0dde3b948b9467faaa6234c956467d888a27441a2434b9c361ef442886e0868f0d2c1a382de8ce75464336d04f1dbd05c621d88f4800705c40014669814a03ec3ab4643854a2e5c1b28c908c1f220475584891ebd180652c85411b6517f6a8c82488bf30b9c171836d2479175614c8da68b77073c0e582dc897712ec512459d8cd22bb2034c1f303ea01a2293c5270bf217f499e45378c4646c409f90af03d60d22263c757285a05cca3844a98daa0d141a4449f8e5e2a249638a9284cf099c75443ad8baa3aaa19bc13b1d4d0bc6260806c858f0dd471640f581ea06920f0c2f1098e058ca4e836d03c22a04527850112dd078626381e11a9a32d20f0c1e1293a0db405682c71a9a30ba163c16303c20e5456982030b2e1c248a941e19a9a2d720b1c2f117060b1c53e80ad02c60cc419b8cb1099e34ec0f0439b86621a4c1ba843313290cde0b18d4d1961058e19b8163058e29f41788b83015a1a840f0c1e100d9058e19b8b0705e22e0c1b582c714fa02b410281d706da0a5c6248a3903061a248ba80d10e961ed43b68751034a058c42943379a2a344c19b91d719010cde68a870f05e22e0c1638a7d09d6183a0c0c7bd0f861d74402885113f24dac029818085e313dc03642c7815e01b20a7c2d70dfd036607282170fea35dc02081d4815f0a8427484f709ea34345c1818519020d945548b0704160e2c4f48d1513ea096446f80af0f821ee48b6876d0f1609a487e92c7026a0eb40a780d903d1078627489f4831b4da40d441818e160e14a7d93b71416)) (q (ReplayFast.packedGroup 6 0x7e06a80fd0bce0a94219850903d6526c94782a312c604b42cf857d0b02007c8678f3b1cfa3b9c602412d813e03f42f3850901aa0a940f6949b251e00840968f3b003e169447e8c28825b03f415282a3032616940d140fd825a10ec07e41938042521c60240fd825a13dc09685a70546258c0c982a50b1e10bc27481b50bca0ab434081fd01fa33048b78c5c81fb169c15189630b1e0a940da81fd063e03f404f93cf05361c842d2802103e206146558bc70356138c3b28377261107f6102820d168d07c634085a701aa0a8c2c782a512c606d407e809f279e0a6c2d28021063e45bc7e1818518ae2ebc63084e30a2644cc501814d0e262ada0daca2d14a629a4532820722d903f64b180fd015a0c7a0c9c12d0b3e16941528021275e253c268412d87a2027c06a82a3054a008409680c5219e064c0da93cf10be13ac27084db0522258c71e9395218a279c5718c5917fa38ea0dac2a3013e04b415280c5219e064c2f281b509d649ac0e384e31929071e390819d2122351428384a10c3a0ebc44f89f2836b0f4406a82a3013e04b415280c5219e064c2eb912124be00749a88249038e4aec0da82f51ced071e04f91210afe035436b9395089a49f46d58b22836b4aec17a8e7f1bc2433473a419381aa10cc27e4157813e171c7d793ce825b027c276895d02ae0a94010829109f249ac10984ed07a2027c06a82a3279e325c09681b521da07345c8819316f631f20c9c4ed01aa0a8c04f8d6309a205ee67c8c04825b0354152815700420a44122812d11ee0b9a096c0d5054a13e41e88c9700420a4493584ed042605ec09684750c3a342c9ea417b9bd20f644f34157854a008414884f924d613b41e880d504924e844e28475077505562a785511f2504762e382a501aa0a7412440e981a2034c5de409f813e04740a482c524fa07f406a83fb01d2092208ec09f01aa5464124809f269214540fe921f058a49f42ae805d054a553406a82a3055a04740ab82e6823b027c9a481fd058a01741f78ebe820f1584074c06707e1027e04f824503fa027c1fd85c7058a179c074857d020e09440aa842f0b61041e08e901301aa47442f381fd0b8e027c07482a3054a0174aa683fb058a15f437b802101aa282406a8d5f21ce041c286411d83fa027c15283fb274103a61fd8703094a047204fc0d5049207f40bd913f094a15849ba85c7058a0a9401080d50536179c151856b055a1d0c6d38b8d0a3216942a08201013e03a42868a8b05d903a617c809f8ac24dd403382a50042221c4a2809f1a7e07d40749045069a106a04fc56126ea44fc25285c72aa2027c6a3834d27223cc20bdc5e701aa0924151829b1b4e07c40c982a500420f840a4868d0a82035437b857d058a49ac0bd81c705be0ad4270869e82f70a940ae814901aa171c0fe83e1004208041ef83f7058a34fc0fc830b05560edc23984fd21220e0459c817b281e04cc0538cf1282631021dbc14900d9064e0a481f101aa1bdc2be82490536369c162926b032634fc0fc830b056a0bb6276869e8327171c162814924d607c437b8193054a00841f0868d0a820354124829b1b4e071c22582df06021d4a0f8c0d503fa092414d8da70b8e1d0c15182c523221c0c769830305da15040f882a5004234fc0fa80e906aa0b7c1719045070107c6162814924d6071c0f842ed81aa07f41fb82490536369c2e3870306061d0c0a482c50b6215fc69f81f507be22548c88ed3054649ac152802105da3b9c0f842ed81aa13b46a885bb208a102a162c0d5058a171c17682491c660eda176c2c50b8e168c0fe82a50042035402e83fb172a0bb498a86df09a10b160fe871501aa0b14124805d07f61afc4ef42c583fa168c4ed9315055907f60e881fc853b54d49a641fd81aa07f489f829d04924af42178154853b03540fe82510bce179414e855d1359094606a8515053907f614d81fd04a211ec16285a508390b16128847b00ba0a948e081fd04a211ec14d82c5083b0a94950801f26a224ca162c1fd01aa47e42f385e50b4e2f8c17342518536179c2f281fd0ad6369c54b85411a960be20fec1d1058a0914162805d241a0944a4781fc84a30a94010864d0d9907f62f3949b088e0a94062841d04a203548fc82c5241a017415291c103f9111e20e80d523f2179c162920d0546017415280210b4a167c6b88be302ad10762f382c500ba243c95e924f0d820554217927c858b0a6c20e80d5049244fc1628a96883b101c06a824902920a94010841c84a3035412484ab088e094428a83d30956111c12882a324fa145406a92b7055a49040ab444781aa1b34906824884a312ac06a82a50492017490685e705460ab42ff8b8d04a211348e0949b0a190ede14d8da6858b12ac14d82ad1dbe0d0c90041fd81aa07f4124829b152d07f68369147054a03549d081fd0bce35fc08383b7253d07f615180d5058a41b40fe86c7076d0b1615180d509561b3422381fd24d63fdc16287251d0d111e06a8cb683fb07f471d41698276078a0abc6f90dde1bdc1ab81490b4e1694152802101aa13dc1c0850d1b2a1a5c441815707ea09142b08229054a175c11f8c0502d20c9a1fac4f7023d05a60418df51e6603ec2d6415782920a9406a824902d245720a4c0d50292055c2b085d082af13dc2d38435029214842018245092e055c0f885a500fe) (q (ReplayFast.packedGroup 6 0x3cec8e287210bd2170c86881eb22920a9412593e10382353c7538357053e1f043dc876d0ea21e2c24f810114f204ec25d41018c06214a02dc2a502ba117c1538a1301a6361c08084e30e920af43c58355049644a202cc3cd09ee0a8c390808b054a4e249a8805b00b2036c7c285e9061a056c8fe8fb083271c840c7c08b10e10596245804e82b71c6c771414583760e02090c43d0155047629e924881ef022c2d740eb811616aa06ec057180a0c444a481450b72064c090863f09f203ac08e80f705d22b345a38203184209340c180dd05560ce43d887b3100a1e4413e92c704521f648e893b718b50376126907902b6316c0a980dd18ae04b40688a53034e34dc89f83f30aba0c22096c38b0ab503761c580dd1d821e443b840eb824218fc6028311056a4ae40f980eb16dd04860a2805703261c344a485b90716048460283110d420d842cb80f718424f44a118c5b12c618c40968c5d0d0e423c3df412d89d24e42090c057180a0c4437b86810df2252409093d1056a1a4c315830b061218fc0fc8229025a064a0a2c01f290504b638380f718b618c47de845518ad04864a4838b0d02007c60283110242047409688d9063216e43868c21049a0d8431f869118ba453c3d987af0f221efc46486310452474462d412d98c2330c5e28145186904865668ae9028a2b2208ec2f509f238aa075cc05062203ac08e875f025a0114489810b0206024c4ac81b102423674272802f0dfa191411e893b0e5a22342978b9c825b04b4188811d0ebe03ac60293f700ae44f40b2932503aa32e414680df01c241140c784d120f2191c9ee82cf05a62c2417a8f510c7e184c0c9c0f718c1063e70c9557240a1ab4874926912c61bbc77389a282cb30141888ed7059e03dc83c8acd09a2131a096c311023a03ac02b8c05024a162c096913d02ca083c0c7851725ca097a0c7d255272105962c5812509f62c0c28b8589056a508c69892550cae008a096c10302160194396892e823b03ac03e8077180a0c4412281051142043418391691aed03ae02b801f0551015e1888c05023a015c11b88550532092417f804126be14bc07586fd23be4d44130411d980a0c4411b8855053252cc00f851f0b9a039c02b824905fe01049278e63060e14bc45382cf05a63b34421869d0d4e194c8f040578622301411b811d053204b4124938900864c7c0ad80570dfa0ad48ef8ebb04c104b61888c05046e5004a598311180a215499284d121c62f7208ecc05046e0a641888682803f4e4407b811d18b62b340a982a514a6082400f83110536549c27b894918ae2d1c1c580d10b7e04b46ed87710f261d3c41e925b10a504b627b8b47030a13a462e411d81ee30149ee8311296625248e88229054a294c5668c21041204b462b90b10f261db49928c5509ee2d1c17a80ad030604ec0d240f7870a3014188811d01ee0c643878aed02ca28640c78ac906ba1a2444987b90f5a068c55294b303260aac2ce9097151e13b457341a38f16301418880d103462ba42dc8b110d9208a431891d115c9068e0968ec115c1063e07b8319023a059450c8aed180a0c449e882b50326063c4a44193846e0c1c18481ed0de24d720c7c8c70f721e2c10683190622063c574801f025a3e1457094ff0611063e1b385970b72063a0b2c31915da301418882a505322ba44a485b902ca2b249e88e5106ce063ca5794230dde4dc20c7c70f073a20fc3dd865310661ad20b2c319054a2ba414c94d3129103de08e8cc701ee299c9c882a519862bac10584f7139e165c8b6814989d232fa07bc11d198e0d9c5759391023a13a427b8cbf198e1c2c105839d0f720e145b286cf030a03dc87881650e6504b600f9526823b13d49c840fd86fe4e8a04fc54101161b4c97f94d10691023e047808b854a027c00f814901160f446da83fe8117007c0a483d1023a03543b3849b00da108404f801f02920a9401080fd034609142b1807f00f6175c06a926b24fa16c494b86490afe022ca298d030326419487f8f8a823b068c07e85e5003e052404f82a5004203541e882a3053601ec12285630dee126c03688cd06b6277432092970afe270c045811d031e04b20d1c01f0292027c1e88402823b0314a01821329d60e3c0e288f705f503f607e801f013e150c20182a3048a14640a480d5093604740c7c40300da2334045885521ee055e9188f9a823b007c04f8543080601fc0a480d5200a01b408e801f013e150c3b3840300f60a6c03f82450a32145c2f2814901aa13b41098faf08de04b488491710d5e0d1ca11412da1fe39e208ec01f013e150c3b3840300f60a6c03f824502920a9401080c5254604740ab40fd803e027c2a1840300f60a6c03f8149054a00843b3812d01fa03149518157a806063c109838f11ee4f0c4bb40fd81fa007c04f854307fe1d9c15185a30a3217940a480d500da055c0c984ed038e0e020c9c46f214a340a0abc01f013e150c1ff814901fa035403682a30ece100c03d807f048a168c28c85170bca0a9401085d71f1632b40e3846f21fe340c28391091aba221207ec01f013e150c201807f0a3214542f2814901aa03f47d7412d803e027c2a1840300fe146428a814901aa4f3c0ab80fd8b9e13b4802401f8bce03f4152802101aa0a8ca4d928f0866258c00f89390cf6204c28b859f0b0214dc39290cf1cf9) (ReplayFast.packedGroup 6 0x485489e82990dfe0b3410b865a81c3028c2ea8323014601dc0ca81b100ee485405185d527ee44f42d980e1035e0fdc2a295570c5106c603b80a3274a06560ea9518824b24dc69b40a38486028c03b913d242a09dc10b8cb9248e2e4406f812527ee521c0d88195274a038410282dd05be446c27a8628840b09dc15b8303005e01241738fe1034e0b020d8c65b056a2c0a0cac077217a485489e85b3032a037438e91311dad049603b8217048642f489e8b91248e32e490a85b3054a09042c28125032a30143378ed6832b2e24798412584c63b5a051c243032a14540d88541024a01dc90a913d0b66085c85e81d511ea491c4b4828d09ea028c1a680dd1e6106c60d885170a2a01dc89e821703aa32e4923896901be22e461380d8836301dc90a913d0b6615140d785450315065603b9215227a16cc4c1854500c206520d7caaf05cd065620183c9078a412c802410f8bba142c29a88288217083c1b98b02821313242034105808a21a4595814a81b30a8403b8217021e032c92390ad11ea0364070c077042e043c07090ad242a1d7c201840707e2145428f85612509036615280f301ba02ac64e8c551776327ca73820b13fa1ef43dc875d0f160a0413f82290496474472c8c99246e4dec9b540a393261ac2040cd190bba3b2203bc24700ed01f62ee8dcc80f348a421e4077842e036427b807d035e02040518217027e036427b84f5054201dc899871d054a03cc03c810502120914000810b032a199c60b82d1087a457ca528583013622e421f845d0fd21f240d883bf0dc23d720cac0a301b2085c27b84f50542041403c83812266264c6d589bd05c6089c0ca410ba442099203cc0810146036427b84f50542258c03c8217027e1c7415282e70212199c31282991a420fa206cc0d909f2020405182170e3a01f40828d77296e0e6c503886a81b30914051864b0102468447a82a5113203641508299054a32740558ca118aa2eec18994d326fe2fe206ccfdf1f9604241228e711f1a00ec2fd40a3854a028c06c82150b5d036605182a101b2020415080dd054a226479f40a381020a8406e80a3054a13d408594d1221e08149a48f3b240a30a427493be8217020415080dd0216042414c88e2840b04240518081054a13d428e81250542037403b807d09ee13a4268891d12c6502c4508ec31e6106c675381b11e65028e0728081054a0a8406e81090532081427a80a3233608f428e9470840b020406e82a501b222642d78f3e81b3020410240a3810201dc072810b054a13d420b9469087a337c092910f09ce13dc06c88f9014508f604080e5042e042415080dd087e042c079892310d21dfc22e87e90f923cf48d98f32840b13e41c64201a7ae3b9a0d7c1051aed0436274823482170a8408681090215043604080dd0212041408688690086020470c90df0295042e04080dd021601e414c804329ca48a41e9947105c6145c9eb410b80ee04341ab827700860204420896305ea24f43498353245206ba059c11f0dc602cc2818410818f088c08182fd02160b4410081f3060a250435e80c7069108064188d8e83fb042431d41c7838e023c7a741c784023d3429a81c71e9601e46fb93e30bba07f4798817315b649fa0fecf4d040238f403c8df71c1207f2100c1c704ee491421b820109ba1a62100cf511e9a071c7a580791bee3aa4173825303fb090c77b41c7838e38f40f8c43702c1071e0e381f1086a3d3a0f8cf4d014a01e46fb858f1c123bdc0f88f47114a3b5a0f8cf4d00f237dc7048ef70bba02949f18e571e8a516c2b083f7227e019ca8c82830486129469e862b0481071e187807907a202946fb93e31e9a3d140198f4f0a6a415a0e2c24700b1070600684b0837705b475441b5811613ba07ec08b01f906c691b8eca83471c6c1528021011619742f4415b811651c2080c08b12c1016e1ab8b39273e28ca02cc08b2682016c02c872101160a94a9385e90b86040427b863b01160a949a888b88203040404587210bd2452402d82a3054a315452f8bbb193e4a8438780d1121a51c43dc824b0f1644a2080c05b05461c841528021011617a432e801e80b7040402d805905461c8415280210116175c14d82451f0a17a440a85c50b8623344da8309061a0ae415a81ed03f214c412e8ca50a8e1e9403682d305a232b429d8dcb1d52120401e8dcd1ee504060c9805905461c841528021011613dc14d807b00fe09144b085e90202170c264815b21ee484c0d18dd1087a13d475e850712ee3b9c1f441a389ee13241fd82a525de267c04b84f50a0e25dc773834d1cf1016e02d807f09ee01640c98721011617a42e1815b21ee040426483fb12c2091403d829b05460a9401085d70a0e13d40d18dd1087a3af404d8ee7069a3e2a0d1d2ef08624b9a0adc4f701160a94012936111710406390808b0bd217147c284f7054a4344274943d03da119c2598b8b05c6467c01293612005016e036819300b21c8404582a5053601fc7c285e90b8a170c02d84c9020213b41098bb31b3e022c152929121bd040603680ab01160a9406280a728e204ec9d892e51d4d016e03680ab293650f40538467066d016603582a3079a13dc27a805907f2064c045896122921c842f48f85102a0ff486881eb086e10a41e2892d048a0a9401085c303da4a1402d89a728e2022c7c288150546))))) (q (q (q (ReplayFast.packedGroup 6 0x1b446680a3277a1b543ad88e70eae22b436d81890ca63f342328ce881c301dc65c81d501b206bc02f822711ea028c1ba875b28e103660d7807703aa32e402f822701b206bc07081af00ee32e402f88f501be0a641118077242a411408580770457132c05542279f2a54641f283f081b301dc65c80df227a485415081af01b2028c11588cc81b3036447a837081b301dc47a8cb901be06bc116947124a6161428b8227223a0362116c0771972037c89e9215054206bc15288ff014608ae06c838100260ad45458dab06aa447428b9252821b02ec27a81af0446085c17182e71a4e00bc5c8810d1db1020613180f30102346474a8f32844f3a9c376806c820b040c8b5810481a701dc0698df500a63cd20f2c11529ce258c0f2807709962b9a0f2d4710dc220e49aa40d380ee03cc79994751be900a66008b1b0726345a00cc387074d004e0558545002618a41139357088a412c00a822b02c2487c88d801904c2132a00cc545002618a41139357088a4904036904b003200540b0921f061e12e488d83b90c160c4416b802914f643ec5cf84ed042614142128d8917c611440bf85b5045a08240f28ce319ca30ec6658707089e3efc0698c69103e0c8460541e58412054c1268c3d1882310c0f281de849b0e1c1268ccd19d2034c3188ceb1f7e1c1c46b424d88ca212c224848c845b29dc53a8a6f149a29c438384fe844f1514009930f00da412c00a822b02c2487c43784b922360ee430580a709fa132428280ab0276080c24987ff0ec208b418882d7044e1fcc754836319c908b62a286290bee446c7f0892b0995004e33880128457022c2d4421580ee01040cc41e9947a11645fd4181890e00f429f415b8b2e045600f819081d313d4694404f8a6a3d3a00fc08b12c203a40c0815b003e3b5c0f482131185007e0ad82430116091c0c080e90346013c1ca801f0bae0dcc16a82d7205a07a44568757123216844ec8051043a3fb49bc92dd12aa3e1c6f88209049e09340688825186a253408a41e98116059c436415b830203a4045829b03d2068c0278395003e056c67e837304ba096c10a851720ee22c20c0c1e9009e0d9c0d18395003e060479881e9009e0d9c0c08f4d014a03a40d18395003e1c2c1cc87bb0f0e091c12181cb1d5208ac125826c8457022c99a8dcb006a3d3c0e3807d0a75085602785d7042a0ed20c0c1cf01d3013c15281a303d203a45338a19145a512c53040e9809e0e54152808b0e4217a42da95270346007c0f4870b06ce0e643dc878b0f821db414d86a101d206045b2878327be32ca074c0e9072a2a945478b3704fe0a0490480ad049608a4035825117e906060459527053607a40d1804f072a007c15285d7045623944708b5d030213041168b5e845703a4385836707321ee43c586a1072a4824a25806b194628e411590b1258e2604114824b185e0946124890b257508b6385836707321ee43c58b5b163e2d74760861316760d2c9ee8b2c83d308b40f484f5009e0e540d1838c83d308b4045829b2a4e068c0278395003e0e14152898b14d2331c5b38bc71956386c10680ad01d21c3c2df87bd0f821ee4892931d0f461e2c417806b04520ec461b89610492092c1918c0715da05449dc843903d108b627c807189ee3282027c251054609945a382a514a6096463181a318c2022c4b0829b175e0a34068804f055608b419182c917ce2b344518821184205fc390807106a508b602782a504ca022c12882a30346007c14d828d01b625844b1805904923cc41c082b50e424d12027c08b05360a344b0804f04fa0f0c148404f84a20a8c5d7808b04ca258c63181a318c20a94529896b12ce007c1c083351176457c14882d50646091c12182d717ce2b349f68633053a013c80590091f2e3ecc76e860d268e164c1168774809f3e047bf8e031d6a013c795429d82a2175c14e89e10d72152c17b429d81163d747558ef91e423d7c2c9822d122d0a460d182a3003e175c02c82491dbe3cf47998df5219a3cd2146c2a304ca068c00f82a5136638ec13ec251054609940d18c6306465142132c2a309ee315212cc2091599094615184f518a908f60458f84842b08540d18190842b08540c88395003e082c12c87bd10a2327c5fc863313aa325a10ac20b04b21ee43c58191054a0854191829b00b2297c5dd824901a2093459a421583220e541058215003e26344c88c2d193e06049ee8c98842b064412c87b90f160a6c1958059049208a40c8808b177642c4a944191993a064427b8b62832308546628ae9040a058c0d0813b0406064462f90bd06da30cc864824d052e2f0a113c4bd2105064610a8cc503222ba210ac4f5193908161988cc3042a058c1028c5f044e0dfc5b18a3115d1089e10a82d70592330c0b18cc50c263cbc16a8eb9022e0c441ab820518be386c3de885113422694113837318662ba434493c9041627541e5834b0c5e18b42c985990eea0ac2113c21505ae0b546618163198a184c75c8b6302762ba2102c21502c60dec1bc8ae9040a331210ac22715d20cc46618215198a13e45b18a3102c5089e1968c5e842b327457484f70322317ca4e82148303082c0c08846842b330c0b1820596c60dac10187070c2604ec9f28205197906465b18205197a06140c88162840b13a464e41b181c206540d7c0770491065606a80771dae) (ReplayFast.packedGroup 6 0x37dc00b80d522be03cc9ad8f4280c3005c9d2806100ee3afc83140bb805e018c02f8709002e4e9403b81b1042e0354079843f01ca1dec22e87e90f9202642b680bb086210dc85f91991112457c37c8947069e30ac6fb80b5903a3d0a04cc017062231bc3a680ab216601b45998c6880c7017c0d88063014e4e945aa8a8d0e12005c188807709d210dc5a68b510c2613042cb950710c621448f98109169d018e02f8597274a026454d805f002e0c4454a8613138e018a04cc05f014e082c9d28017062213a42cb836722da018c5c986131701017e9d280770362085c13b805f16ae2a745cc80a7086e2e1c86d8103171e13240ac840107ce23ca02fd3a500be324c3868c7115ba080c9d28c93002e06c405284e9190a3234260818529761da432f832317ed017e0d880a50e22017c04c84e9162a271c6a940998156017e00b80770362017c04c84fd06b21fcc16686fe8133005c0d880a5040e0c44a4887c10f721db43c5917727be06ac0ee84fd155231342dc8b4504fd017e0528207002e0c4427485770f821db41b293df03560614688402f802e0c44150802f00be13dc04c8c6315da2d9c2bb87c10eda13a465a8cc102760614a6494bb06ae02940d840b38646301a057c01705ae062c00b4099802e0a84017896301aa01dc2cb86ff05ae3d3a02fc02f054a026444c805e813300bc6504081a7be01b202fc05f002e0c4403b83670dfe182c03140658d0e3ea2031c91f2589017e1508c54805f13d4aab84b9002e0a841888bcf015631540368711288d00b60a781948047190c1b5836716a5005e10b81af04460a6415080170046369c081802f005a1654023805f07ee555c18a8d77248a36aa02fc10300ce085ca8c8edf1aca251c85f402f804601dc9d28dc3147500b60d7801700ee085c14c81030046369c03382a1044600b4a8c8a3b1dbe03746b2812900ca057c6938c53122602ec47a92391db20d04275819e805b06bc10b82990046369c0338017242e089c082802d005e2dbc0d38303217e54d46aa402f835e485c26482170532008c6d38017020a088c0338315005a4a744cc8227087e0a846d584fd00be0c04168852b006200ba02fc2dd271a0e02017c07705ba0ad459c8ea91bee01b4055816b010100b600b8103035e008c2b080670542085c14c822309ea15b405d8c53132e349c76182dc8047008c08a8023054200b400b817101ba0dc2011c017020606bc0168023054201dc10b82990452088c1318411080602cc27a856d017602f40868c15085a0f147f0860b1d7e0d5c0638241009a00bc1b8845f054e233c858878d0f1620cc3dc933923ee2672017c077054a03cc23088ff1bea1fc47538035260500b60118217053206bc38e802d0dee18f431b8667268a2c04031805f19ea23e2016c0170af2085c9d2871d05420a640d78103071e19dc08a802f013204543058171014a08a41118077005a0b7409285bb068a0d5c1c08ce7016a3cfc057935523ee1a1c42e8bc12082329a05ac6e101a502be79f93550e121acc051c8650f1209ca04cc1710446349c01682d10092258c63c8063131101267a685dd1e9d00be1c781710532088c98f823f005e02ec02482a5140e0ad41688e2b14b5012618a838f00ee2acc0f9862509520b72017c1031582088c18a8171005e447c515830105ba01dc31280c68047005c90286f12aae085c09f82a1035e088c0818077080a05c415280f30fea008c8b2915f01ba22647e78e0d1f96014c45e9282804701dc20280bb016a19940514017854201dc14c81af03aa32e490a805f01be008c27a8099002e48143788049096a1014051cc2901ba3cea00bc0a3042e01dc0d78023002e075465c805f044e100c1e38263013213d406f829901e602bc06c85350bba11843f7882b2526239c498858481b301dc06f805f227a03cc79f893112d2161475f86db11ce1d5c4ec8653028e00cc72540af81be088c44b85851159028e10b8077035e088c011801703aa32e402f822708060f1c4658111078a0ee426482630972026427a80cb227a4854150829904520a9437886f70dfa2f8c9a284e908520ba41818d610fca04c4125903902660cd405180f3015e03647958bd30f3a1fbc23b845c81b3177479682af0f321cac7c185731ec902be15280f3015e1a6c230827b0fce1e3c3cb87fd055e124c2478f2b0ca6347a051c0f31e7e3cf42ee84610fce1e5c1578f1e802f02640d780771972017c14c80170de21bdc26886472689005e28281af00ee075465c805f044e026401184f501be44f490a821705320a9426884e9096e33e431089691602005c28a94d1209a23ba04cc02309ea06bc03b8cb901be017c89e81d50542085c14c82a50e3a4e948f88d6f1a3613a427b86670b0e026405183eb0931028e03b913d242a045405182d107020b6c7078dbd084e07942ee8e4b1eda38145858f64804706bc03b8cb900be0a8414c88f501b21c749d291f11a36199c4378099156a008c1ab8ed681b301dc0d78cb901be017c0ea82a105320364aab92050de20384024840501b901261118f952a32369c43a84d503f6485c5c583c9009249042768daa81c3036490286f100ee23d40d78cb900ee4854a3890390b0a4c0467e40d9835e01dc0ea8cb900be089c47a82a10532036438b84eb01c2042c264817a82170a946b08077227a)) (q (ReplayFast.packedGroup 6 0x68c09841d998aa0a6c63684cf0936057c6348049236202ac05380c5015a01b425e8e171d31057e62a80ab00da0c9463781d9099241b4231877b18ca1d9c1c480a702be012409d84c107620ecc3b487fd091e11641dc8c6d07221e9411643b380da0e24053813b03b24f74053874d18460d6488043b1864a31bc03684c10712029c09d81d9099241b4231874d18e242cc24887ff0ede53549ee8c22864b01b40ec80ab09920e24053874d02be191c09d93231c1e0c9461182ab12fe504c63841d983b20e261098c550ef64f4c10741d9871231b402483b11762034411e8c5500da02ac053874d17d20ecc09d8c6f21d6076463883af89d631aa1c4c5d7075d07661c480ab119a054426081d887670cc440a43b185360ebe62a877b041d0d862e980ef046e477c827818901420afc1d942539c9239347148ddd04a638d21aac3610ff1046e19886230236126c1aa409f84da027a087c575021d078615181e0867b0cf40b243ad86561a121d3c0d51dad0e760458d2084b3083412c42c781160b1a154c08b05510e6e06a856e8733022c96d4393811650920fbc1f71e590c2e04585e880bb0174185438d811610aa1c3c08b14b10dfe04594d086bf0da42e041e786be079a1bbc08b21b1077e38381de86c7022c48043618b42122c36d43218116374a17dc0d51e66022c19089ef05f637e21aec08b1ba64ed21a0ccb305ee0d021adc1e9077a1f1c3e8905d0f560d6c79b92111e150d6e0f4831d06360c840b58e030c32381a17dc0fb02d60bea190c3211d6903b62b780ec86ab035421943538da20cda1a7d42b0d6d0d3604586ea8697022c887434999fe04c20d9c1b304ed0d1e09882450d6d0d163f682768683278c74e8ba08673029c05680b485ff022c17f4337811618020e3c1c71e850c9e1fd91dc805b1c1c01643218fee3a9a0dec38b01a21d8a058c0b5015e012425f919c811f13b42c486a2806309a471c4013811e058419386a7011e058418783270062392c00986a11c8232242ba81bd1c8500c61938545243e058404789d700620c9c0b0808f0d4e004c04785dd016203ec030817b09dd02c61938545243e058404789d680630c9c43783f7011e3d9407d904b00624c1488d81c7064247647b6808707b602c2193c6d500250c861fb808f03790c7e27a84f9018907a6a0d83ac802f005c0f44317802e23c214ac0171175027e00b82948043008404f4315802e2842186c0171b1901a601080688617005caa64309802e2712007c021001d0c1600b84cc85ff005c29242fd802e157a078c01701e10bee00b896c85f3008436242f7802e1bd217ac017062d0bb601088c4858b008423e42c1802e23aa15cc02111690ac600b93d4855f005c3ca42ad802e4b7a154c0170fad0a9e00b8f0e807f005c01f42a5802e304a150c01728050a7e00b8ed0853b005c6c3428b802e0a2a14cc01725650a460108348851f005c47d415d802e0572146c021208902fe00b80be8503005c382427d802e2b5a13dc0172985084600b821084ef005c8e04273802e51aa136c0171a1d099600b8e5a8473005c11c426380422f42130c0170db1096e00b832684a3005c3c1424f802e16da126c01729c5066600b8198847f0084925422d8042521a113c02122e5088e00b8cf68437005c1474217802e4e82107c0172399081e010945c840b005c5284203802e4fba0fdc017219d07ce00b936083cb005c4d941d58042460a0e5c01712f106e60108db68363005c29141af8042476a0d5c017253d036e00b80da834f008476141978042086a015c0170055006e010801a832b0084a50418b8042065a0c4c01729c105ee010894282e3005c9b24159802e4d420a7c01723c1032601080c8828f008449240c3802e030a062c017018904c600b82a88253005c50e4125802e288a086c0171469042e00b8a4a821300842984105802e28da081c017144d03ce00b8a6081cb005c52940e1802e29a206fc0171431036600b8a6481a7005c53140c7802e29fa05ec017149d02ee00b8a6a816b005c53a40af802e29ba04cc01714cd020600b8a1e80ef005c5074063802e28b2030c01714e5017e00b8a16809b005c5264049802e2952017c0171441008e00b8a708043008400bc02309ee00bc0248023015e083c00b80770362072c0dc86ff1b122c32024c049099200ba024c02309da013405784f9041e005c06a80770362072c0b0810322be2aec37f8299048611149778048809b4e94017402d8c2634ca011c077004600b400b40238046005c03b86ff2aae0b5c27a816105b21aec3388717005e132420181a7064623746974049802e035403b80f3266a14ec6e58051102e4bcc94140238542008a017c017054a00bc1024023815e008a01ac50509923582011c2a5006a008c017803500be018c1b4804c806b00d4030801701aa0122030c0771bee005c06a80f3036210dc8af84610fd21f2405a403580c20a940408b4100ee37dc00b81b1054a081410b80d501e61bfc16c92451e9a3aa4203915f048600d4264895502063d0c0b188b309023e3a040c01700ee1bfc00b82cd0fe613f2030c04d002e0c44017805f00c64e6c1b487c10eda06c405280810155013605d802f00c6017c38493a5002e03540268c6f015601b404c859706d613042648ff2809b01dc0d8843702120dac030804d00ee) (q (ReplayFast.packedGroup 6 0x22c2eb8047009e3bdc96e882b0f9e3d3c50a81c6808f091c00a8243003e016c04585d705ae27640238f0725ba4bd44128f5f0e4e0fdc1578174808f05c400f82d70116016c4ec82d50592004c1238015048603a4080829b0bae027496e92f5104a1e5c07e83f7008e01a415280ba81fb3aac7909347066a073c966409d85ae022c02d89d90592090c2eb809d2526009204ec9d9104a20ac39387cf103a3be401282af0df63bf2009c01f099e091c00f81930e420c2c2e280130182100c07e83f08027040407487210616170c1ab829b00260b3499e816080271c8418585c306ae040414d817b04ba004c165933c80270a6c390830b0b8603a400f824702ca05ec12e832307ee004c1ab8243047a0b9404e810f288a0af425189c7130a0bb486d804882f70d5c1d341658e420c2c2e283570326022c201854707e224b400e91fd212a058659c84f71959043e127805a80270d5c074808b0536016c29989d922be19c400986290a4e2112012cf071e0a3bdc7798efb05aa0fdc750833d1df100560d1801f021e1c8418581610b86064c080823d01160a6c02d85d7002a0f1c1e284f7125a17ac3ab89d727c218249eb83351bce37cc08b82b30f321cac702853520fa4b746fd84d91bdd00560b28015021e05847008ddd067206ac26080aa802b05ec012801f0992043c00a87d30a32438c0b2801d01d20584080808b05361d5c2c5822709f905ee087872106160584045817a82cb007c087872106160584080808b0536526c10984c902ca05ee8fe875682cb1d5c9f09423139905863908437018a0584a4d410f803e022c20384030e421854185801d23fa1d5c07ec1b109ee036a074c1b501d2016c04585d702f605f416389d902ce03f4121824705920b5436d89190eae168496e93790c6a209471b8e390f2e30fa07ec4f5036a05ec163816701fa08f481f8715031e1a3c07486a100b6022ca3886db0ca60ce4275841f1c86043c725406f93b251c436d875711ce194c870405b80de016400f819300de092402d8407010f13249da405b810e007c15184f509ee01bc79e823d0202205402d8f4d07021c841858e0304920a6c0c983c5125a0af426c82951ec639245858f6b2616021c2168324817713dc6ad406f8176021c21b8e49048e380c1218f0300a200cc03740bb81163dfc7ad82471c0604147ad80bb048e380c01b829b01d2175c7a68edb25de15c496986ab0cfa3e02082c35705aa0b5c1648eb51f02059479540bb810e022c21e829b0b160c92043c01f0626021c05d82470362022c17040bb81760c4c586801e81770d04043ce4906260c9412382430326419c05d81a11c063dac781808700a203ec019874681770a8c053874d00920c4c123823d01160a6c00f8193062222b435386750496162c1cb87b90f1602ec0568de51d1e03e439080ab061624ac2da801d04fe2f242208e8d0c2a3de416a87448177041496380ba868303140b086dc864b022c456431380b2007c1e6808b080e100c2c8861485c31854208406f9c0639242eb80fb08a601ba127c5d7049e3bec7b38dfb0c6a3902127d293104a1c9c915908d1bdd04ce0998f3b117a05b403c42179e2e099c0b79238823f047c05b828c8423084465585d709ea0a02108c5d704220814a2582608423175c27b8280841f481c6534201852e2f1a0f3c1df097203540f384d70402022c186819183220c5c00bc313002d0806045819101ee13dc18b8203049e081441a830c83cf022c06a80dd1e82053c101861304c1077e19080d5215e03dc1a5815f09ee13a433d80dd0682186c8768fc482bf10ec07b40b9807638ea03ccf33001737d40ce815f001601e42148f3b0086412c32a40798086077c82580b903be1514305864b1e76010ca4a807907f242bc02c828509d213d40ae84af005247142cb836702c60f542608b1283bf195479d40b99e7610dc47482f10171002e6fa800b033906f6493867a8017002c79b8f3d250e2094824949506e204541fc8f35292a0abc12294711dea36e42c5400ba92a15d41b88f3d0a6a06f42048a051e6a153c20685650fbe209420787270016206a0ecc3cd19da06fe0df80b4837b0fe408a415f80860ff4826851919f6057c9108211042e056427484f70a0e24140cf82e3056a23e20cecdf5292a3cfa0afc3fd0611034638890f0809331540ce84f9014e057c63481d918de02ac0a981df10161d84068874d0092079c036889d062223341b08bb1037a05fc0c193bd1845079e068820e83bf01b40af8c6901560764637819d0c62077a068c0ab033a057c63481d918de18c403680d103bf0e7c1d740d18092057c63480ab032631940ce829b176216fc068815309f2029c3a68803100e202c3d78791037a079c13f817f1846092c7e0419d83be029c170819318ca1c8414d8bb103b231bc638870702be31a4318823d0616040405585c302a626046118325033a01b48599443027611b4a0e8be90622118c9cf820127190c960538c71009224a463541df85c20a6c5d8819318ca16fc63881d918de057c63480b909da01b40ef8c6a85c30e2419280a7017207640af91c318da31bc6388c6900da0b842768c6a85c31c1c318839f03be0b84a8388010bb221321c4c1d921650c960ec80f700da42cc055813b034231c402480c524160dac0568e811d3e0b6c71841d983b2) (ReplayFast.packedGroup 6 0x1f24824872b26363bec78292270ca60d4c783409b8bba10bc0588f051eca153c42c87c70e4e41241ee897b092a0ba410c809a810b091c1fd83fd1eb63d8c79e81271c9204e480e87c70e4e41241228f03026a423496b897b052e125423b82e90b16021408890f708d20e8c04d408587f60ff47ad8139024e39241238f3d1ec609140428f02827340041a98c74810b015410e901d12361f1c04281351dde3c62093c2471e7a0fec03d8065048a025604a90f7267610c47818f6308ee3dac3ec895707da0bac13a885f1e560a8409390a2812b025c04a8ee8826f3bec4ad8e34826b1c9c82480550aae4b5c119843f05d2133c10240b99df63c1483e8f028163462c7ae406982aa15a2032c247003a01ac25c84cf00d202ac0368135099201ec03f8065016202e439190bd29e60a5c2ee835706da0dec05384fd0276062c4a985a105b63e0c0e586530672078a09ac06100e60c640248723217a53cc1ab80a7015a05a205cc065099201ec03f80b10e4642f4a79829706da0dec27e818b12a622b2058c4cf00d202ac0248319016a11646688327024901a603580790992133c03280ab003a0dc4030807300d208246e480b912ea3cf2032c24700ca05c485e4065818a5304055804904160ff417f824700da132426780a5097201ac27c819300ca01e4753904301620ea491b8ecb007a04dc4df9125035a1f1a032c4ed09f2133c055804904160c640398cf100ca33a2099c1bf00e502de94686531b09011e0928095016e06ac1c081b906860af40d4804681eb3a0c99491dd035e4664161948881830304201404f8c3e013a002cecb0fa200145e640e181c206c2002c0ad0009038618c8160819f07440ef40cd8206165c08740b3a74e41f2038c15b00332bb405983110032401c00c80b30622038408a8c630c7e4d541d682b516ce529499c8229046e1ee45e3878b1fb9006605980e10412045461b807116ce0974631863f26aa0bbc6cc87bd0f821ee43ae878b196a03d409d8cbb02a612f400c8bee816703341988cc7139202ca066c0b3097242bc0388b6701c20454631888b0f821db43dc80b3097208244d789ab015a11646558125029a05440ee80cd019e06940b68133027204d413c807882a30e143998185209e32842098cc081670384104811502a205e461b80b318c61c4444590430f7a32ec3ae88bf27ba301a059c0b302f2401c61b417982f202ce196815101c20454631888b0f7a1d7445f80b282f30544070811500f209746318711111605e43e087b7194232d4274848127ea330212ec29704c22f1a0a8c15104ba318c130c0e1022a075c1ab836d186e0bcc66084e9194109760a88395040309d4092415181c22f1c1008c6300b203e48278ca108263304070811511161ee41c28209029a1ccc0c284f716cd05360a6815102a6301c65d8647150d06965b38963034903d6070811506564744a5982291fba2f1a00cc76d030603d400c42539c0617747024191863e13d4275879b0daa1b4476b401180220642127c011069109360088346813f004404f423d80220a3a11cc011062d00d60088034844f0044186422380220c120b1c01102c5086e0089386840b004417e40f1802203c2101c01105f107ae00882f4838b00442e441b580220ae20d8c0111f4d06ae00887848347004414541a180220a620cac0110501064e0088d38831f004413d4189802209b20c3c011047105f6008826082f7004412641758022088a0b3c01119a50596008820482c30044905414f802223fa0a3c011113104c60088188825b00440a74125802204c2087c011024904060088aac81ff004458b40fd8022323a074c011153103260088bda80c3004403040bb80222c9204ec0111625022e0088ad880e7004467640698022338202dc011163101660088202809f0324023c58d021100960a38306803f028448a401d89360aa200ac85f2595004e45e807880230a8c14d810101d2007c0c98011038a005420384050e421b74284830b03d6170c0128013003a47f49eb92e509b240b412482d7008e094c72340478116016c4ec85d701f6255423087ef1056142c78386511e0100766ad8ee71d21004e008801f038a101c36e802500260072012c437018900760458ed680271c8418585c3002214240f681eb003e1b740e28405080e00540748101047a022c02d82c102ce47f41a8801d25ca19fc46983770966181c0ca91b5002605b405540139d523ae432884a28023004402c8011003e064c1248013020e100a009c0c10022004c02c80148027007c035801308060044124819301160a6c2eb802501f6011c79a8f65079a0f1c1348f1104363b540278ead02d601ca027c1cd0a0e35da023c29b002201ac009802501f6175c02984532391009602d808b0bae241c71d8e4b1c820eac949854f00a6213c4128e290e4e1bec1ee8e43092a162c71b8d2d0bd643a472285f10bea39341698e38802700441248193020d004600f805b0116175c1218247002a004c023804f05920b5416b902d13b2009410e855126f23e1c96e80511fda2554412882d02a203fc07c80fb1c9638e472687971c5201f408b85f3268e38fc1fb8e4107561fec0088d2d0b7a061c09640258116016c4ec85d71c6a2124012404f808e004c12380150486016c0458ef71e9e382471e40478026091c00a824300b6)))) (q (q (ReplayFast.packedGroup 6 0x114133816b015500ae121803d012e030c022802b05cd00f603488a51dae1b6c0398065115a09143ab82cf007a239c1d580530a9e15cc412882b0e7e01dc33491c880ef392c71b914b1c7100f603288a500d23b5c03986db115a194c01e801d039a06c403483391c9500f6452806900e600f40c3818f00ee0c4433d951f1326133c48740778e3a233201ec8a500d23b5c1bd83790db601cc4568653007a0ce40d88e4a807b2294032829700d201cc1888ed7074a00f2032c24500d22294456807306221d5c81684cb00ca01bc187942d0cf640d2039c24328e101a600e80f680cb40b44528ad50db61fe41aa861880c300240fe405f86da075a02dc02f02c6007402d805501d202b41b58061013a1a1c7eb818501165424000876d01fe219c447405589ee02aa017c06500d2043c02f805500c200bc03b835f228101a600e810280cb015403b8061005e0614087801d02060334384836b115604a423280812a8a037a030c4e90155015627b806103ae007402a810280c30074081837900ab04a402a80df0ef6068202ac06101020154276802e80ab043c2cb846500a901861b3805e80ab043c38481d300bd0136274832d05c62e2c7cd4001866644cc85e801d052e35340f0804d09d213dc0008435086e015400c8071022a018458f850106da2cea030c11500c2034c45780d880c3045438480ad299a38c409d8ae68003013427b84e903c235341999133217a0d5c00e8055000202940f98471003204540388f9b0c16028c8fb400180aa000402690af0e460a5c325801d00c20cdc333843d0b16160c3fc88ad235215240cb406180aa01340f0872306660a5c10c90bd003a01841bf842f06da0b8c197839b01da0ac41948ad080c310f42c5835480ab35343918333052e42f4184803d049101366a6801d028e0ccc85e8171003a03dc6a68fd103f6392a01ecfd105b61fb468d403b8106239c45688570ff100d667880730e120db41bc8c41014e06c446a402382b2092200ec4f5003a008c36880d50cc204941a684eb209e03bc2e9879b11a2477c7e086d724dd0076011801d0329008e27a802303221b5427c81d70c46049482780a700da02ac024836513da04ca011c4f509d600ec930835706ea0dec27c815d014e01b40248035066219e44e9803d00c202bc026802322564e64425403d815a0454a4b846a806b01b401a80aa80771b0c08d869309ea13e4275806d0156075c01ac0a7027601241ac89ed00e602d462880d0803f2e2c8cf82e28037267484c8c1e802b006c00483ff07ae038c0e88293002600540588162802b007c07180151d723adc2ee85670dd1005600f80e313f600d400a8f82806b00f41e087c90e561f3440788230d16185c05b85ed0bde38542ee85db0bc21dcc0b78d910ef2044c24e84c4803f038c4fd8f791eb63ad47c08d790ee621cc0b7900d101a04442f592811ee5006e00f8009052619ec01a8eb500363e0201ac00903a200d475b8f830037122400d403585c60fe400980090bba058c1be8473236e17e40a7401f80120a4c0e8867b1ef63de42ee816307f2002400f80351c5e015400490af0026076401d84f509ee36aa02ad1dd215e049201dc1d9215e13dc14e403585c600240e8812f133246dc85d942c803f09f4173401b801242bc1fc812523ba05d200ac5dd02c5004e009800903a20dc40b1401380d601e40048f3b090a3d04035807900123cec23c801303a20b6c67e8bdf1e71003608b8772801301ec123806507f60ff4122801b00123d8c79e8f030aae015404a8f5b22be392421e88ad203a00ec2c5400980360034122807b00fe091c03283fb07fa0054004843d02c6007c3bf885b0b16217c05090d713e247f414b88ef21ee0afc6cf8529029d007e16d8ed7003e21e2004c01b001a091403283fb07fa10c41c78008802b006c006824500f601fc123806507f60ff400a8035086200268af80091ea601a477c88771ea900260048ecb0f9200f43958dcd0171002675b8ea11d5a3abc004807c806b1dfc42d885f1ba100560b18035200a047c21e8ed709e2005201ad15f010a072496e88251056073439390490f9e00d496b92af087e09d40f58214806b3d947a98bd71c81006e006824500f6091c1fd83fd02c60d4c1119461010a006c96e8035104a3cd47a98f670d96122c79182cf1d59006e7ad8f81091611fc75a8f732462006a01ac3fd07f60194006824502c60d4c111808500aa518494988250e4e412496b931b087e09d40f584f7042a13a401a8f9a810b3be47819333039204da006c08500ca0fec1fe85dd001a026c8af843d01623d947b6838f048a3adc782887b1d95026e006824707f61d9c1a9822301363cd450282451dea4b9c4ab87d90b0209d417481eb139a097a04dc00d07f601941a980f1044602141fe824501360a5c27b821906da10ec2748035042a45c43bf8f9b213a18647b38f071ede397c78e409b87fa0fec0328247001a126c1a980f1048a088c3b3812507c6081442a940121ee438c0ab400d848e0194006842f06e100ee13a92a6801b02142ee8065013600342188e4a801b0fec04285dd01363d941228f0500aa0ff403281390752003401d88590f8e04d410f82970b163c6a04dc42f00c9003612280850bba01941fd83fd001a044487b809b024a09d40938139885e02c2093c8590f8e) (q (ReplayFast.packedGroup 6 0x5e0078ed7003a00ac01c8245048606240138187059e0a34339818f024a003c039801d00563c4c0388115044e392c00b81e4807300140078073115a194c76b801d00020de403882511c9500161228039001e090c01880530056001401d84cb024100160078243000a014c022403980a6003c1218005003a00f412180050062003c02982450eae00e4473802b0076132c81692670e6e390c0468e368073003c121803100a61b6c12285451dae00740338561007200ec1fb84cb015642bc27b83c7034e0a4201cc0390056018e827951880a7090c0028053003a1504075802b0072413c29c951906420a24018800f1c76392471f8e410a9e0d4c72390af258609340414053848600140078e4c8073090c002800f1c9a049401c801d0002139a01cc243024a42f43918001000a00c400e800f00561b6c16d8053007242bc21e84451d7e15141e383f7058a080a029c00f008b007401ec0711c9500c6121804e800b003c002803d009e00c201ec04f000a00ec00e800f0056091401e82db05a615041c390bd02ee06d41c98125209e38ac79880570a52089c0b98fd2807b001401d8f41008a00f485e80dc808b0074067802b0a0a00044c9812519e6079a01ec00500760b3c122802b007a19b426f403d805609147b78e0716163d9a01dc01d001e00ac027803b0a721d9c0e8800906423d7c04193b528c210fc78e8f6f0fba0efa01dc00f0063011436d4005801e013c0028245006100e6007824504550016002801d0a723ae4190801d0a723d7c01c81d100121d9ca3083bf276a1f2421f87e929621172002c04f001e001401e803b0db5001600282d1009e0074007802b1dae42f407b8125031e13dc827811503ca258c7988017044d013e141804f217a049201ec005007a003c01582e71d72013c7af8c7500a634243e3905d1e3a3dbc92684d317163ddc08c82a70285014e173804f001e007436d80f71ebe13a45c58fb6807b0074007803d05ce0c8402786da807b00740078545261e0b4419b80010e3a199c76b81a3031e2022002c2e305ba003c122803d0096013c0298005003a03dc8578187034e13dc010405385ba013c01e82e3048a007419b8004809f0a0c092836d0fc100168af800f0b421d5c26580050ff100f616e8245001e0e0c01e812506da1f84018403d807a0e0c0078245205a00ac14185a10996013c8278106809f003c3ab807311ce0eac02992630e7a007c3aa8221022e20440548728807b0e0c122800f215e04941418031899619a4017401f9e1200c40fb400f80d205c4034804f00be00f400f807900561c640f982d1001e018406d87e107420e540e4800109d222dc8cf83cf05d2066c26891790806136421f81e922be018c02d845b02c61fa43e483bf1faa367a031c1e922be0dc4031831b0f521f3c1df80b080c707a48af80b1077e094c3e3816b20ba3a8c9088eae809f003c0348357003e00ac11481250346063c027801d0a720e1c82782390a52045412d812d044e1164108404f80d205c4034801f024a0b4411d8283034600f4052802b01021c640278ce7024a018c042c115024a007482780710032021406c949901c9021608a8459041d018e08a806308b2413c5ad4081824a0914007803d005613248bc404f8702189c027400f801e00f490b400f80f20914121800f0506093c02f922e801f0914121801f005602048639259032e003c04f408180d2090c00f82db215e020406e8ea68103091400f8069048642bc16d803d22be03746fa8f331e7622f40b681c1028101a612190bd00d201e600e815e80d300740928283247209140c7803d0056413c102913322f201c400893371e9d00f6922801f84861a540e781c9003d00ee00e80ce803f090c171801f024a0a0c11d81a3005600741c0850d057a23dc13e858d0a8e042200fc243052e0e3c1d283a305c600ec0fa81f9053e024401e801f0b96073c13988f70a8e08b200fc37904860e3c1718297074a0e8c01d81f5007a0c0c38186810122032c155805f06ae08a406281f304e6439400f84e902c628e4588878d0f5e0cec6268c47017a481c59f401f89d2007c7cd403d80be21fc1bc81f315a100ee121838f05c60e8c1d2805f052e00ec0ff830110fe350a01dc243071e0b8c1d18d2700be024c0db819f09d20312015c02b085e00ac21888a5007601cc1888245099600bc02d86690fb622b201dc38f005600f420a8413114a01a43bd80791dae01cc01d80670896020485792c105b610a400486db0ff2020c45693590c31020603983111dae1dec0c789cb115a098c0a7829d0fb501e6217802a80d300ac217802b007a105c20988a51dae01cc188803b0ac2112c89f913300d2063c6024069843242bc4349375046a07fa01dc8a500e63b5c015824505b610a445686db0ca600ea01ec02b114a00f4217801d00d201641c780011dae0b6c09686db0c2605f2034c187114a00ac01e842f023e063c0398011044d00f601e801d00cb1d9c1ae403d80ca00f44528069024a090c1229217276a342c20184a7130e01dc04b80be80ef063c102807280d30194aa293b480cb10a4015403d8056229401e838d085a011616d8ed6807b021c90b402b914a0114062802b048a00f412182db00d208aa022c03d048a090c03488a5039e0734115403d848a090c03488a5266a3b5c91c80970186) (ReplayFast.packedGroup 6 0x3d8c0289161255d008601080b31bf5009e00180091df237bc7818e3507ee14d40198efb01f6415a003c017000e071a00bc0070046049413a8003002e009c7a6811d1ded009e00b800300460024124812504ea009c08e8104804f000c16a8ea105923bcc19e82d71e0d005e00480071bee000c00482491c0600240018def07720b540f4807c800f008c0928275001e000c004802703e2005c6fc8def1c06094c0034017801e009c0f880171eba005c007802703e2457c011812504ea00c47bf80358f024922018c00f00063c1200bc02703e2000c0048249062212e400b8f031ad23be42ee8037216e146c4af87c90d561aa4352854d0a961cac364933f250d005e007802703e2457c011812504ea01440159475096200dc0138009004603041eb800f03e2457c001824906220d5c0928275097201f485b8edb1b161f1c3e583152092070c75a822f0462143c28885550aa6005c2cd85df08b200c4a78803502c2322c27b84cf0a5a128a01ac3111116035c3de8331243a201484540318046059c63d84cf099213dc1b2857a802f0c441b386ab0d521a941128331002d00ae8af8f5b01624de2013c023024a09d41ab8027001e000c71a800913ae19d448393791352392a013c3570046049413a800f00060024052826b13ae3c1401980fb269e19d2011c009065a0012010c5dd26f1007e2cb801a80230a5c008801f06ce00aa00fc01d0022008408a800312c6007c27b91870045007e27689628023009c0108259003e004411c904f003a012420984f703ca3f0a013c0270057007400c40278022008408a864b00ae222c3dd8787003e116412c870d0006009c137824b24ae325427b8164804f02b47704021803e0044325805701ca007400c83671c361eec419801d003222a4079401f803a01c200bc0fd0b2e324a008c115003a006400b801100021c8c00f836f186a0a5c2808bc4803f00440008099003a006408a8b65240e052464f4011802e0074038801f0022009c015802109ee258a015c1250006495c2e9801d001e130c67e802b042613b406e879b22661c747898457249e243c13b8521011d00ae038800f12c607ec74040278022007400c8071022a00841b380e50047116462b4021801e3d3a008c01f002e0d5c01080270046003c001803f044e51c400884d705a25292011c027002e0d5c010801f00d60074038800f004618f401f8227032a00440ce8dd0804f0d5c010871d004e007a011c71d0006008c4954027824a000c92b91dd0262486412a4021824a00740388115000602646308259038a11643dd8ca90f0e495c1258271193e13dc128401f800a005e00e8071001e005c1238e04802f0cc400b83a103ad005e04c801d003201c408a8c6104b20d9c0e284590f7632a43c3817b049603ec138400f803e0a5c010801d01ee003c27b8380801f003c010801d1c56005c325801f00ae03547984021803e003c00e80170c9603548038057004200ac4b18f308043035400e800f200e005c325801f00ae000c124801906e600840678f4100c2184c17b8e3a803f0354092801d001e03dc857833709d20c8485e835706da000c00f823c802f00741bf834b0006005c013818d00620e1c2a081970a520e641a7403180560074007800101aa000c01889bd068a0922018c00f003a057407b858f0006495c02c823902ca258c21784e922da021405680d8804f009c015c01d09ee03da013c017003a009c273800f000600ac92b812c80570074067802b001e03540018287137a092416f804100ba048c103812c8057003c00e80d500060924010802b0366240a015c00f003a000c92b81e68043000c01081f506c5009e14b8017803a03dc27480d5024a42f400e83790002005c007801d024a42bc19b832101ee000c00fc0d5217a01340d98248802f058c60e80c6801f074400480d5000b0924001c02b003a005c0018125209e0194015801d002e000c092904f000a182c0f34003852e00143058243003e007400b837f04320d2c00188f912d1000e12190bd06da0014305801f05c6007400b83570e46033c07b8303073a150c00184c909d2013411e4003800a182c121801f05c60adc00e8017069642f41b6800f048a1c8c181839d0a86012c33182e906f20d5c0008395006203dc067802b09a211cc9da843f226e05fc001802728e60d6a013c017003a0914002860b001e0bec7cd82ac80070e544f38b051c7628e449a835b0716031c5c28de301f2000a00fc243217a0b3c1bc8017048600741bf8245000200c407b80050c16033c1a5800f06421fb427490ed04820ba483c84d1276a100c21f83d7004e38ec49a801f1c8a1e7c71f4027800a182c00e80170642518400782450106090c01a80271bea3ccc07d95251039009e12190bd06da0e54013831c806b1e9c3d487970f9e1fbc1df845d01f6382a013c0050ca6193c7b9802708fe3d6a013c0170b1e08a45828163147216e42f1883b106e20143c593b71192311200bc243009e090c00b80050c16009c4e98125001e00ac8278076804f005c122800f0eae01cc002824300560864857802709ee10f41e283f7078e22b447380f50ae6209441582970e4e1cfc0cc86fb24c63aba013c0ab0002003c76b8073000a00744568653006a01b200bc005001e22b4122860b048600ac01c8125002e132c816806300dd))) (q (ReplayFast.packedGroup 5 0x140058125048a01fc0048fef05a2005403d8d3b034e004c16d915f001a0b6c92c8d3b024a205489980310c72086c5ee94d709da0e0419f8290802b00247f780332095002e0028245024a001c005807f0012004c00e8015059e0b6c1498547002e00440d88025047e0fd420c843c802f3dfc7c181f70dce3c1200ac01d22be01fc0048013002a0b440068011004a416c1c084f7001d004600f814e801b3dec0fb8f5d001a3ada005c005000e049413291dd00fe09140098017002a0b3c00584f70021005e00e82d10a8a0a141c0820520b60092008c26500260914020800925ca00d40128027040900160028007865a001c1968247024a090c13a801700220b6416a802d071e0cc4121812505b20b5413a801d005e00e427b86a705e206c47028f0509e63e0a017c01d015613dc4e3402d9e9a071c6fb94191ea200dc24280888023049412182750022005e7808f791ef637b470040118022049413a8243002e00440168331048600740178e05007613dc01c403b803a00f2017c745024a09d40b68eb71bda3a8200bc74505920b5c00b8de71bde37cc70385510912209a00bc74502da00fc750877d1d7100460928243002e004400e80ab080e13dc1dc8273078a0abc4e381c70126011a00bc05500b600bc00e89c700860b2416b80170075010e77b81c71e9637dc5f08ea8805b00b47a5403b8076377201fc74502da1daa01ec1b10982086a01dce291c9a38e47248dd91c8d00e62568984805b06ec6fb400b8846091c88d867b00d6002c132812523ba00b40ec403582962154466403387f2010c00481d10c4646048658443032e13dc09f81bd03da07bc2c68257028a286a018c3ff03a2309c40a87a1204a0754827402d827a0122015c2970003049402f801d00ea0004558802f020202ac544920709d22aaa000c001003a00cc00c4001805600c400080c903b61a2403a80bb1472060c01640318b2e28e4384802b11aa42bc03a8023163d00ae0188aa1003a2eb401a8ba300562eaca258a38806b2e94019c023215d00ae00e8001175a00ac018cb1d09ee2e9a015c10d17462e9c10684e9175228e48a087c10f6e1db41b4868707aa532424191ac804f10a4a324007800e0492010c0110249005e07d8252800f00740038010801f038405540078046049413a800f0006002400380171c963dfc78292f11c09005e0038003004600240928275001e07c48af8f7f1e0a3d7401a8e04800f000c01180090492049413a800f002e001c013802103e237e40158ef8804f0b5c4fd4021802e009c011812504ea003c0048021005637e2010c017004e008c004812504ea0fdc0108e031c92) (q (ReplayFast.packedGroup 3 0x13a461640039676140408a4001800e000c1248021002600540028001003a0024008801b1e9e0dac46784f71199002600e8001004200540028013001201fc1228201002e21546ae90f7001600344d8814b0052471427b8367001e3d3a006c85521ee002c6ae801d002a004c004801f005e2ce41098dc1042d00060108015000a004c004807f00f60914100864b0cf6432c69d8263001643dc01282d3051a00040068b3922be3d3477b8891038d009616e801f057604ac59c944509ee030a003c0d5000d007e7a58ea91e9a071c0c08ef6802b00240e84001802a000200bd4b30001003646d80008017039c0004005800e) (ReplayFast.packedGroup 1 0x1065a000485780010046007400c8001004600ac85e8379200e000c08a8001200e140408592071862)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36477 : (runProg 6 (evenMask 217) (s36477,get4 s36477 0) p36477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h38 h40 h76 h82 h84 h86 h88 h90 h104 h106 h110 h112 h116
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u46 := (R u110 Z2348 110)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s36477 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,Z7757,(R u1 Z3 1)⟩,⟨Z758,Z4708,Z758,Z758⟩,⟨(R Z1866 u104 104),(R Z5612 u36 36),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2953 113),(R (R Z6759 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3992,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1154 u24 24),(R Z4888 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2145,(R Z5735 u106 106),Z2145,Z2145⟩,⟨Z3124,Z6990,Z3124,Z3124⟩⟩,⟨⟨(R Z374 u24 24),Z4180,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1381,(R Z5031 u76 76),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5830,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),(R (R Z7183 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4542,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1550 u86 86),(R Z5173 u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2733 113),(R (R Z6203 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3505,(R (R (R Z7291 u18 18) u82 82) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3767,(R Z7840 u116 116),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4746 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1919,(R Z5653 u36 36),Z1919,Z1919⟩,⟨Z3002,(R Z6871 u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z239 65),Z4038,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4954 u76 76),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2218,(R (R Z5760 u36 36) u38 38),Z2218,Z2218⟩,⟨Z3177,(R (R Z7037 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z437 65),(R Z4342 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1421 90),(R Z5093 u38 38),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2531 113),Z5862,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R Z7217 u18 18) u82 82),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z671,(R Z4577 u36 36),Z671,Z671⟩,⟨(R u88 Z1643 88),Z5441,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2787,Z6318,Z2787,Z2787⟩,⟨Z3572,Z7412,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3842,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,(R Z4831 u106 106),Z969,Z969⟩,⟨(R u40 Z1978 40),(R Z5678 u38 38),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3057 127),(R (R Z6908 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z295,(R Z4092 u76 76),Z295,Z295⟩,⟨Z1274,(R Z4986 u76 76),Z1274,Z1274⟩,⟨Z2258,(R Z5782 u36 36),Z2258,Z2258⟩,⟨Z3212,Z7070,Z3212,Z3212⟩⟩,⟨⟨(R Z483 u26 26),Z4448,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1479,Z5135,Z1479,Z1479⟩,⟨(R u113 Z2572 113),Z6031,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3359,(R (R Z7237 u18 18) u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u110 Z710 110),(R Z4600 u38 38),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R Z1736 u36 36),(R Z5468 u36 36),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2829,Z6607,Z2829,Z2829⟩,⟨Z3618,Z7641,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1074 u86 86),(R (R Z4861 u36 36) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R Z5715 u36 36),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,⟨Z3095,Z6961,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z331 79),(R Z4149 u36 36),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1337 90),(R (R Z5013 u36 36) u76 76),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u110 Z2329 110),(R Z5804 u38 38),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3235 63),Z7139,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4506,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u22 Z1509 22),(R Z5152 u36 36),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2636 113),Z6147,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3439,(R (R Z7259 u18 18) u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z734 15),Z4648,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1797,Z5592,Z1797,Z1797⟩,⟨(R u40 Z2876 40),Z6720,(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3665,Z7687,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R Z7766 u116 116),(R u1 Z7 1)⟩,⟨(R u15 Z763 15),Z4728,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,(R (R Z5618 u38 38) u106 106),Z1871,Z1871⟩,⟨Z2961,Z6768,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z206 1),Z4006,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1161 88),(R Z4906 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2152,Z5741,Z2152,Z2152⟩,⟨(R u63 Z3128 63),(R Z6998 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4188,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1389,(R (R Z5040 u76 76) u106 106),Z1389,Z1389⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z5840 u106 106),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u63 Z3266 63),(R (R Z7189 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4550,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5178,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2744 113),(R (R Z6215 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3531,Z7296,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3795,(R Z7852 u116 116),(R u65 Z30 65)⟩,⟨Z917,Z4755,Z917,Z917⟩,⟨(R u110 Z1955 110),Z5661,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R Z3012 u106 106),(R (R Z6884 u18 18) u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u22 Z255 22),Z4048,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z4959 u76 76) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2225,(R Z5766 u36 36),Z2225,Z2225⟩,⟨Z3192,(R (R Z7042 u18 18) u82 82),Z3192,Z3192⟩⟩,⟨⟨(R u65 Z447 65),Z4358,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1427,Z5115,Z1427,Z1427⟩,⟨(R u113 Z2535 113),Z5915,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3319,(R (R Z7222 u18 18) u82 82),Z3319,Z3319⟩⟩,⟨⟨(R Z694 u46 46),(R Z4584 u36 36),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5449,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2800,Z6487,Z2800,Z2800⟩,⟨Z3586,Z7462,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3849,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),Z4837,(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨Z2015,(R Z5690 u106 106),Z2015,Z2015⟩,⟨Z3068,(R (R (R Z6914 u18 18) u82 82) u116 116),Z3068,Z3068⟩⟩,⟨⟨(R Z299 u86 86),(R Z4102 u76 76),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u90 Z1315 90),(R (R Z4992 u36 36) u76 76),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u112 Z2273 112),(R (R Z5789 u38 38) u106 106),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3216,(R Z7115 u116 116),Z3216,Z3216⟩⟩,⟨⟨(R u90 Z502 90),Z4470,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1490,(R Z5139 u38 38),Z1490,Z1490⟩,⟨Z2594,Z6063,Z2594,Z2594⟩,⟨Z3392,(R (R Z7242 u18 18) u82 82),Z3392,Z3392⟩⟩,⟨⟨Z714,(R Z4616 u38 38),Z714,Z714⟩,⟨Z1754,(R Z5473 u38 38),Z1754,Z1754⟩,⟨(R u127 Z2841 127),Z6655,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3633,(R Z7649 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z139,Z3879,Z139,Z139⟩,⟨(R u22 Z1086 22),(R Z4867 u36 36),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2107,(R Z5719 u38 38),Z2107,Z2107⟩,⟨Z3101,Z6973,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z341 79),(R Z4153 u38 38),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1341,(R (R Z5018 u36 36) u76 76),Z1341,Z1341⟩,⟨(R u112 (R u110 Z2376 110) 112),(R Z5809 u38 38),(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,⟨(R u63 Z3242 63),Z7158,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z577,(R Z4514 u36 36),Z577,Z577⟩,⟨Z1516,(R Z5157 u38 38),Z1516,Z1516⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z6169 u18 18) u82 82),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3454,(R (R Z7267 u18 18) u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z741 15),(R Z4661 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1808,(R Z5599 u38 38),Z1808,Z1808⟩,⟨(R (R Z2906 u104 104) u116 116),Z6738,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3690,Z7699,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,Z7785,(R u1 Z18 1)⟩,⟨(R u79 Z787 79),(R Z4736 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1896 u38 38),Z5627,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2971,Z6833,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z221 65),(R Z4014 u38 38),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1168,(R (R Z4912 u38 38) u76 76),Z1168,Z1168⟩,⟨(R Z2159 u46 46),Z5751,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u127 Z3153 127),Z7022,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z406,Z4324,Z406,Z406⟩,⟨Z1394,(R Z5046 u76 76),Z1394,Z1394⟩,⟨(R u49 Z2515 49),(R Z5846 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3273 63),(R (R Z7193 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4555 u36 36) u38 38),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5184,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2755,(R (R Z6225 u18 18) u82 82),Z2755,Z2755⟩,⟨Z3540,Z7348,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z35,Z3813,Z35,Z35⟩,⟨(R Z940 u20 20),(R Z4761 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u110 Z1959 110),(R Z5667 u36 36),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u63 Z3024 63),Z6899,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4074 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1259 u26 26),(R Z4965 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2237 u111 111),(R (R Z5771 u36 36) u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3200 u46 46),(R (R Z7047 u18 18) u82 82),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z455,Z4368,Z455,Z455⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5120 u106 106),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u113 Z2540 113),(R (R Z5963 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,(R (R Z7227 u18 18) u82 82),Z3325,Z3325⟩⟩,⟨⟨Z702,(R Z4588 u36 36),Z702,Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5455 u38 38),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2804 u86 86),Z6547,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3593,Z7586,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1027 22),Z4848,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5700,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z3085,Z6921,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z308 15),(R Z4118 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1321 90),(R Z5004 u76 76),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5794 u38 38),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u110 Z3220 110),Z7123,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4478 u38 38),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1496,Z5143,Z1496,Z1496⟩,⟨(R u49 Z2598 49),Z6083,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3397,(R (R Z7247 u18 18) u82 82),Z3397,Z3397⟩⟩,⟨⟨Z718,(R Z4624 u106 106),Z718,Z718⟩,⟨Z1761,(R Z5479 u38 38),Z1761,Z1761⟩,⟨(R u127 Z2850 127),Z6670,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3641,Z7673,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3883,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4871 u38 38),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R Z2131 u106 106),(R Z5724 u38 38),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3113,Z6980,Z3113,Z3113⟩⟩,⟨⟨Z349,Z4158,Z349,Z349⟩,⟨Z1355,(R (R (R Z5022 u38 38) u76 76) u106 106),Z1355,Z1355⟩,⟨(R u110 Z2383 110),(R Z5816 u38 38),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u127 Z3249 127),(R (R Z7173 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z582,(R Z4520 u38 38),Z582,Z582⟩,⟨Z1530,(R Z5162 u38 38),Z1530,Z1530⟩,⟨Z2700,(R (R Z6186 u18 18) u82 82),Z2700,Z2700⟩,⟨Z3460,(R (R Z7278 u18 18) u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z745 79),(R Z4672 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1814,Z5603,Z1814,Z1814⟩,⟨(R u49 Z2920 49),(R (R Z6749 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3696,(R Z7724 u116 116),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,Z7807,(R u65 Z22 65)⟩,⟨(R u112 (R u79 Z794 79) 112),(R (R Z4741 u36 36) u76 76),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1907,(R Z5637 u106 106),Z1907,Z1907⟩,⟨(R Z2990 u26 26),Z6838,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4022 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4918 u76 76),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2212,(R (R Z5755 u36 36) u38 38),Z2212,Z2212⟩,⟨(R u127 Z3164 127),Z7029,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4334 u38 38),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1413,(R Z5055 u76 76),Z1413,Z1413⟩,⟨(R u113 Z2527 113),Z5854,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3294 127),(R (R (R Z7199 u18 18) u82 82) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4564 u36 36) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1628 u24 24),Z5192,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u22 Z2771 22),(R (R Z6231 u18 18) u82 82),(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3555,Z7361,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3827,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z949 84),(R Z4806 u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1969,(R (R Z5673 u38 38) u106 106),Z1969,Z1969⟩,⟨(R u127 Z3049 127),(R (R Z6904 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z284,(R (R Z4084 u36 36) u76 76),Z284,Z284⟩,⟨(R u90 Z1265 90),(R (R Z4982 u38 38) u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2242,(R Z5777 u36 36),Z2242,Z2242⟩,⟨Z3208,(R (R Z7052 u18 18) u82 82),Z3208,Z3208⟩⟩,⟨⟨Z470,(R Z4432 u36 36),Z470,Z470⟩,⟨Z1468,Z5127,Z1468,Z1468⟩,⟨(R u49 Z2544 49),Z6006,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,(R (R Z7232 u18 18) u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u110 Z706 110),(R (R Z4594 u38 38) u106 106),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1712,Z5463,Z1712,Z1712⟩,⟨(R u63 Z2815 63),Z6571,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3614,Z7635,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1065,Z4853,Z1065,Z1065⟩,⟨(R u40 Z2040 40),(R (R Z5710 u36 36) u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3091,Z6934,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z317 15),Z4140,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1330 90),(R Z5009 u76 76),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2319 u46 46),(R (R Z5799 u38 38) u106 106),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3225,Z7131,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z551 79),Z4492,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u22 Z1502 22),(R (R Z5148 u36 36) u38 38),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2632 113),Z6122,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3420,(R (R Z7252 u18 18) u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z730 15),Z4640,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1786 u36 36),(R Z5493 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2860,Z6686,Z2860,Z2860⟩,⟨Z3649,(R Z7679 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z174,(R Z3974 u76 76),Z174,Z174⟩,⟨Z1148,(R Z4883 u106 106),Z1148,Z1148⟩,⟨Z2138,Z5730,Z2138,Z2138⟩,⟨Z3120,Z6984,Z3120,Z3120⟩⟩,⟨⟨(R u40 Z360 40),Z4168,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1369,(R (R Z5027 u38 38) u76 76),Z1369,Z1369⟩,⟨(R u112 (R u110 Z2390 110) 112),(R Z5822 u106 106),(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,⟨(R u127 Z3254 127),(R (R Z7178 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z589,(R Z4528 u106 106),Z589,Z589⟩,⟨(R u90 Z1538 90),Z5166,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2719 49),(R (R Z6195 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3465,(R (R (R Z7284 u18 18) u82 82) u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z751 79),Z4698,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1848,(R (R Z5608 u36 36) u38 38),Z1848,Z1848⟩,⟨(R u113 Z2943 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3707,Z7740,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,Z7758,(R u1 Z4 1)⟩,⟨(R u15 Z759 15),Z4722,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5614 u36 36),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u113 Z2955 113),(R (R (R Z6761 u18 18) u82 82) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3998,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 Z1156 88),Z4893,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2146,(R Z5736 u106 106),Z2146,Z2146⟩,⟨(R u63 Z3125 63),Z6991,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4182,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1382,(R Z5034 u76 76),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5831,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R (R Z7185 u18 18) u82 82) u116 116),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4544,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1553,(R Z5175 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2738 113),(R (R Z6210 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3506,(R (R Z7292 u18 18) u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3774,(R Z7841 u116 116),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4748 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1920,(R Z5654 u38 38),Z1920,Z1920⟩,⟨(R u90 Z3004 90),Z6872,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z244,Z4040,Z244,Z244⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4955 u76 76),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2219,(R (R Z5761 u36 36) u106 106),Z2219,Z2219⟩,⟨Z3182,(R (R Z7038 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z440 65),(R Z4344 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5095 u106 106),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u113 Z2532 113),Z5866,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z7218 u18 18) u82 82),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z688,(R Z4578 u36 36),Z688,Z688⟩,⟨(R u88 Z1646 88),Z5443,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2790,Z6342,Z2790,Z2790⟩,⟨Z3575,Z7423,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3843,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4832,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u40 Z1980 40),(R Z5679 u38 38),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u127 Z3061 127),(R (R Z6909 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4096 u76 76) u106 106),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1277,(R Z4988 u76 76),Z1277,Z1277⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z5786 u36 36),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u110 Z3213 110),Z7076,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R Z484 u26 26),Z4452,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1480,Z5136,Z1480,Z1480⟩,⟨(R u113 Z2573 113),(R (R Z6034 u18 18) u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3366,(R (R Z7238 u18 18) u82 82),Z3366,Z3366⟩⟩,⟨⟨Z711,(R Z4604 u38 38),Z711,Z711⟩,⟨(R Z1737 u38 38),(R Z5470 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 Z2834 127),Z6611,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3619,Z7642,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1075,(R Z4862 u36 36),Z1075,Z1075⟩,⟨Z2083,(R Z5716 u36 36),Z2083,Z2083⟩,⟨Z3096,Z6969,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z334 79),(R Z4150 u36 36),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R (R Z5014 u36 36) u76 76) u106 106),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u110 Z2330 110),(R Z5805 u38 38),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3237 63),Z7144,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z567,Z4510,Z567,Z567⟩,⟨Z1510,(R Z5154 u36 36),Z1510,Z1510⟩,⟨(R Z2645 u116 116),Z6151,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3445,(R (R (R Z7262 u18 18) u82 82) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u15 Z735 15),(R Z4652 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1798,Z5596,Z1798,Z1798⟩,⟨(R Z2881 u24 24),Z6721,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3666,Z7691,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3724,(R Z7767 u116 116),(R u1 Z8 1)⟩,⟨(R u15 Z764 15),Z4730,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1892 u38 38),(R Z5619 u38 38),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2965,Z6808,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z211 1),Z4008,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 Z1162 88),(R Z4908 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2156,Z5742,Z2156,Z2156⟩,⟨(R u63 Z3140 63),Z7000,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4318,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1390,(R (R Z5041 u76 76) u106 106),Z1390,Z1390⟩,⟨(R u49 Z2509 49),(R Z5842 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3268 63),(R (R Z7190 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z643,Z4552,Z643,Z643⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5180,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2745 113),(R (R (R Z6221 u18 18) u82 82) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3536,Z7332,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z934,Z4757,Z934,Z934⟩,⟨Z1956,Z5662,Z1956,Z1956⟩,⟨Z3018,Z6891,Z3018,Z3018⟩⟩,⟨⟨(R u22 Z259 22),(R Z4050 u76 76),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1235,(R Z4961 u76 76),Z1235,Z1235⟩,⟨Z2229,(R Z5767 u36 36),Z2229,Z2229⟩,⟨Z3195,(R (R Z7043 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z449 65),Z4360,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u84 Z1429 84),Z5116,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2536 113),Z5955,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3320,(R (R (R Z7224 u18 18) u82 82) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R Z695 u46 46),(R Z4585 u36 36),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5452,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2801 u86 86),Z6490,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3587,(R Z7476 u116 116),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3854,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1023,(R Z4839 u36 36),Z1023,Z1023⟩,⟨Z2016,(R Z5691 u106 106),Z2016,Z2016⟩,⟨Z3071,(R (R Z6915 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨Z300,(R Z4104 u76 76),Z300,Z300⟩,⟨(R u90 Z1317 90),(R (R Z4993 u38 38) u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u112 Z2274 112),(R Z5790 u38 38),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u110 Z3217 110),Z7116,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4472,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1491,Z5140,Z1491,Z1491⟩,⟨(R u49 Z2595 49),Z6067,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3393,(R (R Z7243 u18 18) u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u110 Z715 110),(R Z4618 u38 38),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1757,(R (R Z5474 u38 38) u106 106),Z1757,Z1757⟩,⟨(R u127 Z2846 127),(R Z6663 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3635,Z7650,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨(R u22 Z1096 22),(R Z4868 u38 38),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2108,(R Z5720 u38 38),Z2108,Z2108⟩,⟨Z3107,Z6976,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z343 79),(R Z4154 u38 38),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1343,(R (R Z5019 u36 36) u76 76),Z1343,Z1343⟩,⟨(R u112 (R u110 Z2377 110) 112),(R Z5810 u38 38),(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,⟨(R u63 Z3244 63),(R Z7160 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z579,(R Z4515 u36 36),Z579,Z579⟩,⟨(R u22 Z1520 22),(R (R Z5158 u38 38) u106 106),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z6170 u18 18) u82 82),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3455,(R (R (R Z7269 u18 18) u82 82) u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z742 79),(R Z4664 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1810,Z5600,Z1810,Z1810⟩,⟨Z2912,Z6742,Z2912,Z2912⟩,⟨Z3691,Z7706,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,Z7786,(R u65 Z19 65)⟩,⟨(R u112 (R u79 Z788 79) 112),(R Z4738 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1899,Z5630,Z1899,Z1899⟩,⟨Z2977,Z6834,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z225 65),(R Z4016 u38 38),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1171,(R Z4913 u76 76),Z1171,Z1171⟩,⟨(R Z2162 u46 46),Z5752,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u127 Z3154 127),Z7025,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4326,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,(R Z5048 u76 76),Z1400,Z1400⟩,⟨(R u49 Z2524 49),(R Z5850 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3291 127),(R (R Z7194 u18 18) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4556 u36 36) u38 38),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5185,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u22 Z2762 22),(R (R Z6226 u18 18) u82 82),(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3542,Z7353,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3820,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z941 u20 20),Z4766,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1960,(R Z5669 u36 36),Z1960,Z1960⟩,⟨(R u63 Z3025 63),Z6900,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z275,(R Z4076 u76 76),Z275,Z275⟩,⟨(R Z1260 u26 26),(R Z4979 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2238 u111 111),(R (R Z5772 u36 36) u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3201 u46 46),(R (R Z7048 u18 18) u82 82),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z459,Z4422,Z459,Z459⟩,⟨(R u84 Z1438 84),Z5121,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2541,Z5991,Z2541,Z2541⟩,⟨Z3327,(R (R Z7228 u18 18) u82 82),Z3327,Z3327⟩⟩,⟨⟨Z703,(R Z4590 u38 38),Z703,Z703⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5457 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2805 u86 86),Z6551,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3594,(R Z7594 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1037,(R Z4849 u36 36),Z1037,Z1037⟩,⟨(R (R Z2027 u104 104) u111 111),Z5706,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3086,Z6922,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z309 15),(R Z4120 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1324 90),(R (R Z5005 u76 76) u106 106),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2295,(R Z5795 u38 38),Z2295,Z2295⟩,⟨Z3221,Z7127,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z519 15),(R Z4480 u38 38),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1497,Z5145,Z1497,Z1497⟩,⟨(R u49 Z2607 49),Z6095,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3412,(R (R Z7248 u18 18) u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z726 15),Z4628,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1762 u106 106),(R Z5480 u38 38),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 Z2852 127),(R Z6678 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3642,(R Z7675 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3885,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R u22 (R Z1102 u18 18) 22) u24 24),(R Z4873 u38 38),(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R u22 (R Z1102 u18 18) 22) u24 24)⟩,⟨(R Z2133 u106 106),(R Z5725 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3116,Z6981,Z3116,Z3116⟩⟩,⟨⟨Z353,Z4160,Z353,Z353⟩,⟨Z1356,(R (R Z5023 u38 38) u76 76),Z1356,Z1356⟩,⟨(R u110 Z2384 110),(R Z5817 u106 106),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3250 127),(R (R Z7175 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z585,Z4522,Z585,Z585⟩,⟨(R u90 Z1532 90),(R Z5163 u38 38),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2701 49),(R (R Z6190 u18 18) u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3462,(R (R (R Z7280 u18 18) u82 82) u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z747 79),Z4676,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1815,Z5605,Z1815,Z1815⟩,⟨(R u49 Z2921 49),(R (R Z6751 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3697,Z7725,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,Z7811,(R u65 Z23 65)⟩,⟨Z811,(R (R Z4742 u38 38) u76 76),Z811,Z811⟩,⟨Z1911,Z5638,Z1911,Z1911⟩,⟨Z2992,Z6842,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z233 65),(R Z4024 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4919 u76 76),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2214,(R (R Z5756 u36 36) u38 38),Z2214,Z2214⟩,⟨(R u127 Z3165 127),Z7030,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4336 u38 38),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5056 u76 76),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2528 113),Z5855,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3295 127),(R (R Z7200 u18 18) u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4568 u36 36),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1629,Z5432,Z1629,Z1629⟩,⟨(R Z2774 u38 38),Z6235,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3559,Z7368,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3828,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z950 84),Z4827,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u110 Z1970 110),(R Z5674 u38 38),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u127 Z3050 127),(R (R Z6905 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z286,(R (R Z4086 u38 38) u76 76),Z286,Z286⟩,⟨(R u90 Z1267 90),(R Z4983 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2245,(R Z5778 u36 36),Z2245,Z2245⟩,⟨(R u110 Z3209 110),Z7058,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z472,(R Z4436 u38 38),Z472,Z472⟩,⟨Z1470,(R Z5128 u36 36),Z1470,Z1470⟩,⟨(R u49 Z2546 49),Z6007,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3353,(R (R Z7233 u18 18) u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u110 Z707 110),(R (R Z4595 u38 38) u106 106),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5464 u36 36) u38 38),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u63 Z2820 63),Z6578,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3615,Z7637,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1070 u86 86),Z4857,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R Z5711 u36 36),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨Z3092,Z6935,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z318 15),Z4142,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1333 90),(R Z5010 u76 76),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u110 Z2326 110),(R (R Z5800 u38 38) u106 106),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3232 63),Z7132,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4494,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1503,(R Z5149 u36 36),Z1503,Z1503⟩,⟨(R u113 Z2633 113),Z6131,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3432,(R (R (R Z7254 u18 18) u82 82) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z731 15),Z4642,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1788 u36 36),Z5506,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u40 Z2865 40),(R Z6706 u116 116),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3651,Z7680,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3978,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1150 u24 24),(R Z4884 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2139,Z5731,Z2139,Z2139⟩,⟨(R Z3121 u116 116),Z6986,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u40 Z366 40),Z4170,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1370,(R (R Z5028 u38 38) u76 76),Z1370,Z1370⟩,⟨(R u110 Z2394 110),Z5823,(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R u127 Z3256 127),(R (R Z7179 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z590,Z4532,Z590,Z590⟩,⟨(R u90 Z1539 90),Z5167,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2727 113),(R (R Z6198 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3467,(R (R Z7285 u18 18) u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z752 79),Z4702,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1853,(R Z5609 u36 36),Z1853,Z1853⟩,⟨(R u113 Z2946 113),(R (R Z6755 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3708,Z7742,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,Z7761,(R u1 Z5 1)⟩,⟨(R u15 Z760 15),Z4724,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5615 u36 36),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2956 113),(R (R Z6762 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4000,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1158 88),Z4897,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2150,(R Z5737 u106 106),Z2150,Z2150⟩,⟨(R u63 Z3126 63),Z6995,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4184,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1387,(R (R Z5037 u76 76) u106 106),Z1387,Z1387⟩,⟨(R u112 (R u110 Z2492 110) 112),Z5837,(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,⟨Z3264,(R (R Z7186 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z622 15),Z4546,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5176 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2739 113),(R (R Z6211 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3527,Z7294,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3793,Z7842,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4749 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1922,(R Z5656 u106 106),Z1922,Z1922⟩,⟨(R u90 Z3006 90),Z6873,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z247,Z4042,Z247,Z247⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z4956 u36 36) u76 76),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2223,(R Z5762 u36 36),Z2223,Z2223⟩,⟨Z3186,(R (R Z7040 u18 18) u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z441 65),Z4346,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1424 90),Z5099,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2533 113),Z5872,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,(R (R Z7219 u18 18) u82 82),Z3317,Z3317⟩⟩,⟨⟨Z692,(R Z4579 u36 36),Z692,Z692⟩,⟨(R u88 Z1647 88),(R Z5444 u36 36),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2791,Z6474,Z2791,Z2791⟩,⟨Z3578,Z7424,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3847,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4833,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u40 Z1984 40),(R Z5687 u106 106),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u127 Z3062 127),(R (R Z6911 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4098 u76 76),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1280,(R Z4989 u76 76),Z1280,Z1280⟩,⟨(R Z2266 u36 36),(R Z5787 u36 36),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3214,Z7108,Z3214,Z3214⟩⟩,⟨⟨(R Z485 u26 26),Z4466,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1481,Z5137,Z1481,Z1481⟩,⟨(R u113 Z2575 113),(R (R Z6035 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3372,(R (R Z7239 u18 18) u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u110 Z712 110),(R Z4610 u38 38),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1750,(R Z5471 u36 36),Z1750,Z1750⟩,⟨(R u127 Z2837 127),Z6622,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3620,Z7646,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3877,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1084 22),(R Z4863 u36 36),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2084,(R Z5717 u38 38),Z2084,Z2084⟩,⟨Z3097,Z6971,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z335 79),(R Z4151 u36 36),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z5015 u36 36) u76 76),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2341,(R Z5806 u38 38),Z2341,Z2341⟩,⟨(R u63 Z3238 63),Z7146,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z568,Z4512,Z568,Z568⟩,⟨(R u22 Z1514 22),(R Z5155 u36 36),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R Z2668 u36 36),(R Z6159 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3451,(R (R Z7263 u18 18) u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z737 15),(R Z4654 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1799,Z5597,Z1799,Z1799⟩,⟨(R u88 Z2889 88),(R Z6728 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3686,Z7692,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3726,Z7768,(R u1 Z9 1)⟩,⟨(R u15 Z766 15),Z4732,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1893 u38 38),(R Z5622 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2966,Z6827,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z213 1),(R Z4010 u36 36),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1165 88),(R Z4910 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2157 u46 46),Z5746,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u127 Z3151 127),(R Z7006 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4320,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1392,(R Z5042 u76 76),Z1392,Z1392⟩,⟨(R u49 Z2511 49),(R Z5844 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),(R (R Z7191 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4553 u36 36) u38 38),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5181,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2750,(R (R (R Z6222 u18 18) u82 82) u116 116),Z2750,Z2750⟩,⟨Z3538,Z7341,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,(R Z4758 u36 36),Z935,Z935⟩,⟨Z1957,(R (R Z5663 u36 36) u38 38),Z1957,Z1957⟩,⟨(R u63 Z3019 63),Z6895,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4052 u76 76),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1247,(R Z4963 u76 76),Z1247,Z1247⟩,⟨Z2230,(R (R Z5768 u36 36) u106 106),Z2230,Z2230⟩,⟨(R Z3198 u46 46),(R (R Z7044 u18 18) u82 82),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u65 Z450 65),Z4362,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R Z5117 u36 36),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u113 Z2537 113),Z5958,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3321,(R (R Z7225 u18 18) u82 82),Z3321,Z3321⟩⟩,⟨⟨(R Z696 u46 46),(R Z4586 u36 36),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5453,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2802 u86 86),Z6535,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3589,Z7477,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,⟨(R u22 Z1025 22),(R Z4840 u38 38),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2022,(R Z5692 u106 106),Z2022,Z2022⟩,⟨Z3080,(R (R Z6916 u18 18) u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z302 15),(R Z4114 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1318 90),(R (R Z5002 u36 36) u76 76),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2276,(R Z5791 u38 38),Z2276,Z2276⟩,⟨Z3218,Z7117,Z3218,Z3218⟩⟩,⟨⟨Z512,(R Z4475 u36 36),Z512,Z512⟩,⟨Z1494,(R Z5141 u106 106),Z1494,Z1494⟩,⟨(R u49 Z2596 49),Z6071,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3394,(R (R (R Z7245 u18 18) u82 82) u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u110 Z716 110),(R Z4620 u38 38),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R Z1759 u106 106),(R Z5476 u38 38),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u127 Z2847 127),Z6667,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3637,Z7651,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z152,Z3881,Z152,Z152⟩,⟨(R (R u22 (R Z1097 u18 18) 22) u24 24),(R (R Z4869 u38 38) u106 106),(R (R u22 (R Z1097 u18 18) 22) u24 24),(R (R u22 (R Z1097 u18 18) 22) u24 24)⟩,⟨Z2121,(R Z5722 u38 38),Z2121,Z2121⟩,⟨Z3109,Z6977,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z344 79),(R Z4155 u38 38),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1344,(R (R Z5020 u36 36) u76 76),Z1344,Z1344⟩,⟨(R u112 (R u110 Z2378 110) 112),(R Z5814 u38 38),(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,⟨(R u63 Z3247 63),Z7162,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z580,(R Z4516 u36 36),Z580,Z580⟩,⟨(R u90 Z1527 90),(R Z5159 u38 38),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z6174 u18 18) u82 82),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3456,(R (R Z7270 u18 18) u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z743 79),(R Z4668 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1812,(R Z5601 u106 106),Z1812,Z1812⟩,⟨(R u49 Z2914 49),Z6747,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3692,Z7718,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R Z7805 u116 116),(R u65 Z20 65)⟩,⟨(R u79 Z792 79),(R Z4739 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1900,(R Z5633 u106 106),Z1900,Z1900⟩,⟨(R Z2987 u26 26),(R Z6836 u116 116),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z226 65),Z4018,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1181,(R (R Z4914 u76 76) u106 106),Z1181,Z1181⟩,⟨Z2189,(R (R Z5753 u36 36) u38 38),Z2189,Z2189⟩,⟨(R u127 Z3162 127),Z7026,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4328,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1401,(R Z5050 u76 76),Z1401,Z1401⟩,⟨(R u113 Z2525 113),(R Z5851 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),(R (R Z7196 u18 18) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4558 u36 36),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1606,Z5190,Z1606,Z1606⟩,⟨Z2764,(R (R Z6227 u18 18) u82 82),Z2764,Z2764⟩,⟨Z3543,Z7356,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,Z4801,Z943,Z943⟩,⟨(R u110 Z1967 110),(R Z5670 u36 36),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u63 Z3037 63),(R (R Z6901 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z277,(R Z4078 u76 76),Z277,Z277⟩,⟨(R u90 Z1262 90),(R Z4980 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2240 u111 111),(R (R Z5773 u36 36) u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3202 u46 46),(R (R (R Z7050 u18 18) u82 82) u116 116),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨Z460,Z4426,Z460,Z460⟩,⟨Z1447,Z5125,Z1447,Z1447⟩,⟨(R u49 Z2542 49),Z5994,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3328,(R (R Z7229 u18 18) u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u110 Z704 110),(R Z4592 u38 38),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5461,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2806,(R Z6559 u116 116),Z2806,Z2806⟩,⟨Z3595,Z7633,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3863,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1063,(R Z4850 u38 38),Z1063,Z1063⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z5708 u36 36) u38 38),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3087,Z6930,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z314 15),Z4130,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1326 90),(R Z5006 u76 76),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2315,(R (R Z5796 u38 38) u106 106),Z2315,Z2315⟩,⟨(R u110 Z3222 110),Z7128,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u15 Z531 15),Z4482,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1499,Z5146,Z1499,Z1499⟩,⟨(R u49 Z2609 49),(R (R Z6102 u18 18) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3417,(R (R Z7249 u18 18) u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z727 15),Z4630,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1763 u106 106),(R Z5489 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2855,(R Z6679 u116 116),Z2855,Z2855⟩,⟨Z3644,Z7676,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3886,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1129,(R Z4874 u38 38),Z1129,Z1129⟩,⟨(R Z2134 u106 106),Z5726,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3118 u116 116),Z6982,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z354,(R Z4162 u106 106),Z354,Z354⟩,⟨Z1364,(R (R Z5024 u38 38) u76 76),Z1364,Z1364⟩,⟨(R u112 (R u110 Z2388 110) 112),(R Z5818 u106 106),(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,⟨(R u127 Z3252 127),(R (R Z7176 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z587,Z4524,Z587,Z587⟩,⟨(R u90 Z1533 90),(R Z5164 u38 38),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2706 49),(R (R Z6191 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3463,(R (R Z7281 u18 18) u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z748 79),Z4688,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,Z5606,Z1817,Z1817⟩,⟨(R u49 Z2932 49),(R (R Z6752 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3703,Z7726,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,Z7835,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4744 u76 76) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1913,Z5650,Z1913,Z1913⟩,⟨(R u90 Z2995 90),Z6847,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z237 65),Z4026,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1216 88),(R Z4920 u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2215,(R (R Z5758 u36 36) u38 38),Z2215,Z2215⟩,⟨(R u127 Z3166 127),(R Z7035 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4338,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5090,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u113 Z2529 113),Z5856,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z7201 u18 18) u82 82),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4570 u36 36),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1630 u24 24),(R Z5434 u38 38),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2781,Z6299,Z2781,Z2781⟩,⟨Z3560,Z7387,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z951 84),(R Z4828 u36 36),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1973 u104 104),(R Z5675 u38 38),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z3051 127),(R (R Z6906 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z288,(R (R Z4088 u38 38) u76 76),Z288,Z288⟩,⟨(R u90 Z1268 90),(R (R Z4984 u76 76) u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2246,(R Z5780 u36 36),Z2246,Z2246⟩,⟨Z3210,Z7062,Z3210,Z3210⟩⟩,⟨⟨(R Z480 u26 26),Z4440,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1471,(R Z5129 u38 38),Z1471,Z1471⟩,⟨(R u49 Z2547 49),Z6010,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3355,(R (R (R Z7235 u18 18) u82 82) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z708,(R (R Z4596 u38 38) u106 106),Z708,Z708⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5465 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u63 Z2821 63),Z6579,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3616,Z7638,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1071 u86 86),Z4858,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R Z5712 u36 36),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨Z3093,Z6959,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z320 15),Z4146,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5011 u76 76),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u110 Z2327 110),(R (R Z5801 u38 38) u106 106),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3233 63),(R Z7134 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4496,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1504,(R (R Z5150 u36 36) u106 106),Z1504,Z1504⟩,⟨(R u113 Z2634 113),Z6135,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3434,(R (R Z7255 u18 18) u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z732 15),Z4644,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1789 u36 36),Z5587,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u40 Z2871 40),(R (R Z6714 u18 18) u82 82),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3661,Z7681,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3980,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1151 u24 24),(R Z4886 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2140,(R Z5732 u106 106),Z2140,Z2140⟩,⟨(R Z3122 u116 116),Z6987,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u40 Z368 40),Z4172,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1375,(R (R Z5029 u76 76) u106 106),Z1375,Z1375⟩,⟨(R u110 (R Z2399 u106 106) 110),Z5826,(R u110 (R Z2399 u106 106) 110),(R u110 (R Z2399 u106 106) 110)⟩,⟨(R u127 Z3257 127),(R (R Z7180 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z591,Z4534,Z591,Z591⟩,⟨Z1542,Z5170,Z1542,Z1542⟩,⟨(R u113 Z2731 113),(R (R Z6199 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3498,(R (R Z7286 u18 18) u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z754 79),Z4704,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1859,(R (R Z5610 u36 36) u106 106),Z1859,Z1859⟩,⟨(R u113 Z2947 113),(R (R Z6756 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3710,Z7747,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3721,Z7762,(R u1 Z6 1)⟩,⟨(R u15 Z761 15),Z4726,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5616 u36 36),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u113 Z2958 113),(R (R Z6763 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4002,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1159 88),Z4903,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2151,Z5738,Z2151,Z2151⟩,⟨(R u63 Z3127 63),Z6996,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z390,Z4186,Z390,Z390⟩,⟨Z1388,(R (R Z5039 u76 76) u106 106),Z1388,Z1388⟩,⟨(R u112 (R u110 Z2493 110) 112),(R Z5838 u106 106),(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨(R u63 Z3265 63),(R (R Z7187 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4548,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5177 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2743 113),(R (R Z6214 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3528,Z7295,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3794,Z7848,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4750 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,Z5660,Z1923,Z1923⟩,⟨(R u90 Z3009 90),(R Z6882 u116 116),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u22 Z250 22),Z4046,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u88 Z1228 88),(R (R Z4957 u38 38) u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2224,(R Z5763 u36 36),Z2224,Z2224⟩,⟨Z3188,(R (R Z7041 u18 18) u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z446 65),Z4350,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1425 84),Z5100,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u113 Z2534 113),(R (R Z5887 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,(R (R Z7221 u18 18) u82 82),Z3318,Z3318⟩⟩,⟨⟨(R Z693 u46 46),(R Z4580 u36 36),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1655,(R Z5445 u38 38),Z1655,Z1655⟩,⟨Z2793,(R Z6482 u116 116),Z2793,Z2793⟩,⟨Z3581,Z7442,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3848,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4836,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2003,(R Z5688 u106 106),Z2003,Z2003⟩,⟨(R u127 Z3063 127),(R (R Z6912 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4100 u76 76),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1287,(R Z4990 u76 76),Z1287,Z1287⟩,⟨(R (R Z2267 u36 36) u48 48),(R Z5788 u36 36),(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨(R u110 Z3215 110),Z7112,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u90 Z491 90),Z4468,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1482,(R Z5138 u36 36),Z1482,Z1482⟩,⟨(R (R Z2593 u82 82) u116 116),Z6043,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3375,(R (R Z7240 u18 18) u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u110 Z713 110),(R Z4612 u38 38),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1751,(R Z5472 u36 36),Z1751,Z1751⟩,⟨(R u127 Z2840 127),Z6623,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3632,Z7647,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1085 22),(R Z4866 u36 36),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2104,(R (R Z5718 u38 38) u106 106),Z2104,Z2104⟩,⟨Z3100,Z6972,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z340 79),(R Z4152 u36 36),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R (R Z5016 u36 36) u76 76),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R Z2347 u111 111),(R Z5808 u38 38),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3239 63),Z7151,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z573,(R Z4513 u36 36),Z573,Z573⟩,⟨(R u22 Z1515 22),(R Z5156 u36 36),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R Z2669 u20 20),Z6163,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3452,(R (R Z7264 u18 18) u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z738 15),(R Z4656 u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1800,(R Z5598 u36 36),Z1800,Z1800⟩,⟨(R u88 Z2900 88),(R (R Z6731 u18 18) u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3689,Z7696,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,(R Z7784 u116 116),(R u1 Z12 1)⟩,⟨(R u79 Z786 79),(R Z4733 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1894 u38 38),(R Z5623 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2968,Z6829,Z2968,Z2968⟩⟩,⟨⟨Z218,(R Z4012 u36 36),Z218,Z218⟩,⟨Z1167,(R (R Z4911 u36 36) u76 76),Z1167,Z1167⟩,⟨(R Z2158 u46 46),Z5750,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u127 Z3152 127),(R Z7013 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4322,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1393,(R Z5045 u76 76),Z1393,Z1393⟩,⟨(R u49 Z2514 49),(R Z5845 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3271 63),(R (R Z7192 u18 18) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4554 u36 36) u38 38),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5182,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2753,(R (R (R Z6223 u18 18) u82 82) u116 116),Z2753,Z2753⟩,⟨Z3539,Z7347,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3810,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z938 u20 20),(R Z4759 u38 38),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u110 Z1958 110),(R (R Z5665 u36 36) u106 106),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R u63 Z3023 63),Z6896,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u22 Z264 22),(R Z4062 u76 76),(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R Z1256 u26 26),(R Z4964 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2236 u111 111),(R (R Z5769 u36 36) u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3199,(R (R Z7045 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z452 65),Z4366,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1433 90),(R Z5118 u38 38),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2538 113),(R (R Z5962 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3324,(R (R Z7226 u18 18) u82 82),Z3324,Z3324⟩⟩,⟨⟨(R Z697 u46 46),(R Z4587 u36 36),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5454 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2803 u86 86),Z6539,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3591,Z7478,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3859,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1026 22),(R Z4842 u106 106),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5693,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3084,Z6917,Z3084,Z3084⟩⟩,⟨⟨(R u15 Z305 15),(R Z4116 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1320 90),(R (R Z5003 u38 38) u76 76),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u112 Z2285 112),(R Z5793 u38 38),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u110 Z3219 110),Z7118,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4476 u36 36),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1495,Z5142,Z1495,Z1495⟩,⟨(R u49 Z2597 49),Z6079,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3395,(R (R Z7246 u18 18) u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u110 Z717 110),(R Z4622 u106 106),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R Z1760 u106 106),(R Z5478 u38 38),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u127 Z2849 127),Z6669,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3639,Z7658,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3882,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R u22 (R Z1098 u18 18) 22) u24 24),(R Z4870 u38 38),(R (R u22 (R Z1098 u18 18) 22) u24 24),(R (R u22 (R Z1098 u18 18) 22) u24 24)⟩,⟨(R Z2130 u106 106),(R Z5723 u38 38),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3110,(R Z6979 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z346 79),(R Z4156 u38 38),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1349,(R (R Z5021 u38 38) u76 76),Z1349,Z1349⟩,⟨(R u110 Z2382 110),(R Z5815 u38 38),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u127 Z3248 127),Z7166,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z581,(R Z4518 u38 38),Z581,Z581⟩,⟨Z1529,(R Z5160 u38 38),Z1529,Z1529⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z6182 u18 18) u82 82),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3458,(R (R Z7271 u18 18) u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z744 79),(R Z4670 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1813,Z5602,Z1813,Z1813⟩,⟨(R u49 Z2917 49),(R (R Z6748 u18 18) u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3694,Z7722,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,Z7806,(R u65 Z21 65)⟩,⟨(R u112 (R u79 Z793 79) 112),(R Z4740 u76 76),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1901,(R Z5636 u106 106),Z1901,Z1901⟩,⟨(R Z2989 u26 26),Z6837,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z227 65),Z4020,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4915 u76 76),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2191,(R (R (R Z5754 u36 36) u38 38) u106 106),Z2191,Z2191⟩,⟨(R u127 Z3163 127),(R Z7028 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4332 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,(R Z5054 u76 76),Z1404,Z1404⟩,⟨(R u113 Z2526 113),(R Z5852 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R Z7197 u18 18) u82 82),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4560 u36 36),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1627 u24 24),Z5191,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u22 Z2768 22),(R (R Z6230 u18 18) u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3553,(R Z7359 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),(R Z4804 u38 38),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u110 Z1968 110),(R Z5671 u36 36),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u127 Z3045 127),(R (R Z6902 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z282,(R Z4080 u76 76),Z282,Z282⟩,⟨(R u90 Z1264 90),(R (R Z4981 u36 36) u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2241 u111 111),(R Z5774 u36 36),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3203 u46 46),(R (R Z7051 u18 18) u82 82),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨Z463,Z4428,Z463,Z463⟩,⟨Z1452,Z5126,Z1452,Z1452⟩,⟨(R u49 Z2543 49),Z5999,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,(R (R Z7230 u18 18) u82 82),Z3351,Z3351⟩⟩,⟨⟨Z705,(R (R Z4593 u38 38) u106 106),Z705,Z705⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5462,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2814 63),Z6563,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3613,Z7634,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3864,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1064,(R Z4852 u106 106),Z1064,Z1064⟩,⟨(R Z2029 u111 111),(R Z5709 u36 36),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3089,Z6933,Z3089,Z3089⟩⟩,⟨⟨(R u15 Z315 15),Z4132,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1327 90),(R Z5007 u76 76),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R Z2318 u46 46),(R (R Z5797 u38 38) u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u110 Z3223 110),Z7129,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4488 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1500,Z5147,Z1500,Z1500⟩,⟨(R u49 Z2610 49),(R (R Z6103 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3418,(R (R Z7251 u18 18) u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z728 15),Z4632,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,(R Z5491 u106 106),Z1765,Z1765⟩,⟨Z2859,Z6683,Z2859,Z2859⟩,⟨Z3645,Z7677,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3895,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1142,(R Z4875 u38 38),Z1142,Z1142⟩,⟨Z2135,Z5727,Z2135,Z2135⟩,⟨(R Z3119 u116 116),Z6983,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4164 u106 106),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1366,(R (R Z5026 u38 38) u76 76),Z1366,Z1366⟩,⟨(R u112 (R u110 Z2389 110) 112),(R Z5821 u106 106),(R u112 (R u110 Z2389 110) 112),(R u112 (R u110 Z2389 110) 112)⟩,⟨(R u127 Z3253 127),(R (R Z7177 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z588,(R Z4526 u106 106),Z588,Z588⟩,⟨Z1536,(R Z5165 u106 106),Z1536,Z1536⟩,⟨(R u49 Z2707 49),(R (R Z6194 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3464,(R (R Z7282 u18 18) u82 82),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z749 79),Z4692,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1846,Z5607,Z1846,Z1846⟩,⟨(R u113 Z2940 113),(R (R Z6753 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3704,(R Z7731 u116 116),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,Z7836,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4745 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1918,Z5652,Z1918,Z1918⟩,⟨(R u90 Z2998 90),Z6855,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z238 65),Z4030,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1218 88),(R Z4953 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2217,(R (R Z5759 u36 36) u38 38),Z2217,Z2217⟩,⟨Z3175,Z7036,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z434 65),Z4340,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5092 u36 36),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2530 113),Z5860,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),(R (R Z7215 u18 18) u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z669,(R Z4572 u36 36),Z669,Z669⟩,⟨(R Z1631 u24 24),Z5437,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2782,Z6303,Z2782,Z2782⟩,⟨Z3561,Z7411,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3832,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),(R Z4829 u38 38),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1977,(R Z5677 u38 38),Z1977,Z1977⟩,⟨(R u127 Z3056 127),(R (R Z6907 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4090 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1273,(R Z4985 u76 76),Z1273,Z1273⟩,⟨Z2252,(R Z5781 u36 36),Z2252,Z2252⟩,⟨(R u110 Z3211 110),Z7067,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4444 u106 106),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1478,(R Z5131 u106 106),Z1478,Z1478⟩,⟨(R u49 Z2549 49),Z6023,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3357,(R (R Z7236 u18 18) u82 82),Z3357,Z3357⟩⟩,⟨⟨Z709,(R Z4597 u38 38),Z709,Z709⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5466 u36 36) u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z2826 63),Z6595,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3617,(R Z7640 u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1072 u86 86),(R (R Z4859 u36 36) u38 38),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5714 u36 36),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z3094,Z6960,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z328 79),Z4148,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R (R (R Z5012 u36 36) u38 38) u76 76),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u110 Z2328 110),(R Z5802 u38 38),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3234 63),Z7136,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4502,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1508 22),(R Z5151 u36 36),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2635 113),Z6139,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3437,(R (R Z7256 u18 18) u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z733 15),Z4646,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1796,(R Z5591 u106 106),Z1796,Z1796⟩,⟨(R u40 Z2873 40),Z6719,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3663,(R Z7685 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3990,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1153 u24 24),(R Z4887 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2144,(R Z5733 u106 106),Z2144,Z2144⟩,⟨(R Z3123 u116 116),(R Z6989 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u40 Z371 40),Z4178,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1377,(R Z5030 u76 76),Z1377,Z1377⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5827,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),(R (R Z7182 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z618,Z4536,Z618,Z618⟩,⟨(R u90 Z1545 90),(R Z5172 u106 106),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2732 113),(R (R Z6202 u18 18) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3503,(R (R (R Z7290 u18 18) u82 82) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4706,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5611 u36 36),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2952 113),(R (R Z6758 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3715,Z7754,Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36477 ok36477)
