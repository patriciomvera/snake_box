import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s38333 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506479) (lf 8707745989688981749780) (lf 57349)) (node (lf 1319065) (lf 1008908582051905594) (lf 134156257230956) (lf 1319065)) (node (lf 1495254456089477132) (lf 9150404811357684154414) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 139104396091621) (lf 129755190755376) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731907719) (lf 3391835) (lf 120957285662756) (lf 9731907719)) (node (lf 26941055131685) (lf 1135039058432458864) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002017000365523092) (lf 9150548936441364922432) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131093) (lf 14765514844) (lf 8121131093) (lf 8121131093))) (node (node (lf 87970662170760) (lf 878297594512916496) (lf 1098976173398310960) (lf 87970662170760)) (node (lf 30239992635415) (lf 8265096187314162008080) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853205) (lf 1099000913752653832) (lf 14832853205) (lf 14832853205)) (node (lf 16980599019) (lf 127552476479496) (lf 16980599019) (lf 16980599019))) (node (node (lf 12416393365) (lf 119857706909740) (lf 1062958376059502662) (lf 12416393365)) (node (lf 17248559289) (lf 837765192095219756) (lf 17248559289) (lf 17248559289)) (node (lf 15906676901) (lf 860285396368900132) (lf 15906676901) (lf 15906676901)) (node (lf 8658034753) (lf 8560199054298754662412) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597579) (lf 3522871) (lf 8707908119275567382548) (lf 1597579)) (node (lf 1400995) (lf 1008913531800387648) (lf 1400995) (lf 1400995)) (node (lf 50033618214931) (lf 8043735274921919152174) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194287) (lf 1062972119552196658) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033385995) (lf 3309923) (lf 7748515307749944885286) (lf 5033385995)) (node (lf 91277957943850287122169870) (lf 783705503087034384) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16711950551) (lf 8855446078252865290324) (lf 16711950551) (lf 16711950551)) (node (lf 1135043461982748884) (lf 1044956072647655516) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14161436819) (lf 1008913528579162128) (lf 1098987168514752560) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 783709901133545496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 1004410478438940684) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675347548) (lf 8707529812508821061644) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14698111115) (lf 819750800632234030) (lf 1099008063799459948) (lf 14698111115)) (node (lf 14295801989) (lf 1008906378532012076) (lf 14295801989) (lf 14295801989)) (node (lf 16577781959) (lf 1098983323445657636) (lf 16577781959) (lf 16577781959)) (node (lf 3187075) (lf 7231862348601457147924) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3260741) (lf 882795691481890852) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 1117005968225271886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929206032956583854226) (lf 9298239972726016966702) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13577380161132323242032) (lf 134153237889140) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 79174300680324) (lf 3539313) (lf 1098971775351783466) (lf 79174300680324)) (node (lf 62126769446959) (lf 7822203192758487072784) (lf 62126769446959) (lf 62126769446959)) (node (lf 51133398278171) (lf 9298276029010826690656) (lf 51133398278171) (lf 51133398278171)) (node (lf 2039929) (lf 6051198663690790535176) (lf 2039929) (lf 2039929))) (node (node (lf 1677910035) (lf 864780748853870616) (lf 1099008059235991600) (lf 1677910035)) (node (lf 67623924949035) (lf 7822203197156533583896) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892581) (lf 860278798225293332) (lf 1892581) (lf 1892581)) (node (lf 9445872513900345131228) (lf 93467883945996) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 990879889287708812) (lf 1008913530592428078) (lf 8560235113882099269700) (lf 990879889287708812)) (node (lf 13356277897) (lf 1116998268757737516) (lf 13356277897) (lf 13356277897)) (node (lf 16712016101) (lf 1062954526560845862) (lf 16712016101) (lf 16712016101)) (node (lf 3440913) (lf 8117333085738890510356) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10134560903) (lf 3408207) (lf 12349374500) (lf 10134560903)) (node (lf 127555698196616) (lf 1117010368419266646) (lf 127555698196616) (lf 127555698196616)) (node (lf 14295916741) (lf 8855446063959214129210) (lf 14295916741) (lf 14295916741)) (node (lf 16846332147) (lf 13289119814) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892968591) (lf 3539325) (lf 9002893906963499352106) (lf 13892968591)) (node (lf 133602945163411) (lf 7822257235954015617040) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029609626) (lf 105015709597704) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956283577) (lf 8707628889501600137224) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13745439023113) (lf 95668450738220) (lf 134152364916786) (lf 13745439023113)) (node (lf 16913006778) (lf 9298023787849274884120) (lf 16913006778) (lf 16913006778)) (node (lf 7315726437) (lf 14966489108) (lf 7315726437) (lf 7315726437)) (node (lf 2056431) (lf 882806691430170636) (lf 2056431) (lf 2056431))) (node (node (lf 1269911) (lf 1008906383028650038) (lf 120959835799626) (lf 1269911)) (node (lf 981897982089117834) (lf 1135024762163740716) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943787) (lf 1098983323848310826) (lf 16040943787) (lf 16040943787)) (node (lf 3178789) (lf 97866467393556) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 9002920916466635718676) (lf 77978150488493595035746308)) (node (lf 10805780625) (lf 1116994973108994106) (lf 9003074078436385194076) (lf 10805780625)) (node (lf 12322920488879339913230) (lf 9150422825756193669166) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 138554573168874) (lf 122607895986226) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 10268778629) (lf 3539291) (lf 8117513238520078680100) (lf 10268778629)) (node (lf 59926403964965) (lf 6420151563962208682000) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430134471) (lf 9298140903429819285568) (lf 14430134471) (lf 14430134471)) (node (lf 139104933028083) (lf 15570108511) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422724115) (lf 878304191582781456) (lf 120958627840048) (lf 3422724115)) (node (lf 11437512784544503578662) (lf 8855401004873196158992) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16980386013) (lf 738667311078342668) (lf 16980386013) (lf 16980386013)) (node (lf 16846315707) (lf 8707908112678497615880) (lf 16846315707) (lf 16846315707))) (node (node (lf 6789122479188201341064) (lf 123151745310764) (lf 1062960575082758218) (lf 6789122479188201341064)) (node (lf 581699) (lf 963865983540641836) (lf 581699) (lf 581699)) (node (lf 9003074085041038983332) (lf 882810541331480612) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17249050873) (lf 120955675049996) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1089541) (lf 3506491) (lf 91270471270436) (lf 1089541)) (node (lf 15369281669) (lf 1116998271643877440) (lf 15369281669) (lf 15369281669)) (node (lf 102158438020455122562727954) (lf 9298113871936450363438) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040911023) (lf 107764958822468) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476770955) (lf 3228009) (lf 127554489745446) (lf 11476770955)) (node (lf 131403384971431) (lf 927820693310373904) (lf 131403384971431) (lf 131403384971431)) (node (lf 1843413) (lf 9298239993616737894484) (lf 1843413) (lf 1843413)) (node (lf 8121147479) (lf 1062977068226936936) (lf 8121147479) (lf 8121147479))) (node (node (lf 46730922074131) (lf 1116982327450206224) (lf 1098989367538040880) (lf 46730922074131)) (node (lf 12953526455) (lf 927825091356885016) (lf 12953526455) (lf 12953526455)) (node (lf 12987084341976450695200) (lf 9396019212) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16980599021) (lf 6567779557548658819084) (lf 16980599021) (lf 16980599021))) (node (node (lf 1269901) (lf 864786796906020910) (lf 111063828348996) (lf 1269901)) (node (lf 56630687948871) (lf 864793387331960876) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 122606686961702) (lf 1908841) (lf 1908841)) (node (lf 3285391) (lf 8117306064141126238228) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 3211591) (lf 990882084149395492) (lf 11074117765)) (node (lf 12416508041) (lf 963886881576763476) (lf 12416508041) (lf 12416508041)) (node (lf 64327672045651) (lf 8265006136212335362102) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303419347177) (lf 1004413780731969604) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5301739535) (lf 3408249) (lf 8117369126630537445418) (lf 5301739535)) (node (lf 62125695672337) (lf 8855220860888101011472) (lf 62125695672337) (lf 62125695672337)) (node (lf 67626072694811) (lf 860264503768612872) (lf 67626072694811) (lf 67626072694811)) (node (lf 1693423836756623476) (lf 8559955857719852957704) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 5838921751) (lf 954870333587488792) (lf 107764085456946) (lf 5838921751)) (node (lf 11585104751532957843482) (lf 9297942723055982067736) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876131) (lf 81370236190740) (lf 1876131) (lf 1876131)) (node (lf 1056863) (lf 801717702841729036) (lf 1056863) (lf 1056863))) (node (node (lf 778273) (lf 1116999921649516590) (lf 9003002007648207601732) (lf 778273)) (node (lf 1908933) (lf 1080977167783411756) (lf 1908933) (lf 1908933)) (node (lf 1974505) (lf 105014769352746) (lf 1974505) (lf 1974505)) (node (lf 3293461) (lf 101165002260500) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355835527) (lf 3539279) (lf 7453367401470543560740) (lf 13355835527)) (node (lf 90067113590792198824411146) (lf 1080983768276009050) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510330785941) (lf 7822347334334842257472) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880243) (lf 1062972120894373958) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175837705) (lf 3441023) (lf 129753781469226) (lf 26939175837705)) (node (lf 1089971177395601554) (lf 9297996761853464100880) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510321755) (lf 891817738707189768) (lf 6510321755) (lf 6510321755)) (node (lf 17249018089) (lf 8560090965708674318344) (lf 17249018089) (lf 17249018089))) (node (node (lf 1261021641035644936) (lf 102265520603180) (lf 9003001997752602951730) (lf 1261021641035644936)) (node (lf 516143) (lf 8855392002071987912728) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 990873288258060308) (lf 7852630117) (lf 7852630117)) (node (lf 2023615) (lf 1062950676525318156) (lf 2023615) (lf 2023615))) (node (node (lf 1237135) (lf 1116992774085738550) (lf 9002956974950468698186) (lf 1237135)) (node (lf 6241738821) (lf 1135026961187029036) (lf 6241738821) (lf 6241738821)) (node (lf 9224444023324234301610) (lf 12819300400) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326245) (lf 9002812830075578630164) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 129752305074196) (lf 1335429)) (node (lf 15101075617) (lf 927847087293972544) (lf 15101075617) (lf 15101075617)) (node (lf 1071978770998051014) (lf 8043645202929371578414) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211051) (lf 1004411580500721714) (lf 7584211051) (lf 7584211051))) (node (node (lf 1187977) (lf 3440993) (lf 9003056033251550101540) (lf 1187977)) (node (lf 59926672416781) (lf 7600743184681767469072) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430036119) (lf 9150666030031676768320) (lf 14430036119) (lf 14430036119)) (node (lf 139104933028053) (lf 16376127604) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10134659219) (lf 878307490117713936) (lf 909834881834975280) (lf 10134659219)) (node (lf 101717107957927) (lf 9150566924451595370512) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 860280996711710732) (lf 794719) (lf 794719)) (node (lf 9298289549712696230074) (lf 666609713886167052) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107389979) (lf 131948912074796) (lf 15839199340) (lf 6107389979)) (node (lf 1630403) (lf 1116988373152940076) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 12819136548) (lf 7047274567) (lf 7047274567)) (node (lf 17249018097) (lf 9002956940865608237068) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 7453250307880231714852) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 1135014321366990912) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410819158163) (lf 9298122879135705120814) (lf 120410819158163) (lf 120410819158163)) (node (lf 62129856946281) (lf 111063493705802) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476885643) (lf 3244397) (lf 8707908129171172032550) (lf 11476885643)) (node (lf 1071961176664260774) (lf 1008885487811002384) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1745049) (lf 9298167937122211463254) (lf 1745049) (lf 1745049)) (node (lf 16712130791) (lf 1099008059235991647) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981044251920580612) (lf 1135014318145765392) (lf 15838576688) (lf 10182981044251920580612)) (node (lf 16711622839) (lf 1008889885857513496) (lf 16711622839) (lf 16711622839)) (node (lf 843877) (lf 1044940126306500620) (lf 843877) (lf 843877)) (node (lf 17249050869) (lf 8560027917512914272268) (lf 17249050869) (lf 17249050869))) (node (node (lf 14832378005) (lf 954870335063883822) (lf 8707773037675025088580) (lf 14832378005)) (node (lf 12027736546106338197510) (lf 1116994970222805036) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361844068098148) (lf 122607895887910) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3449251) (lf 747678905225494548) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 3342663) (lf 828760198977306660) (lf 13221798021)) (node (lf 15637880997) (lf 1080980466318344259) (lf 15637880997) (lf 15637880997)) (node (lf 64327135158293) (lf 8855401025763917086774) (lf 64327135158293) (lf 64327135158293)) (node (lf 140753663541484) (lf 1004418178778546244) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731956875) (lf 3539321) (lf 12349423658) (lf 9731956875)) (node (lf 11216124826914795126800) (lf 7084369458605781860368) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 104576584825607806998102042) (lf 860277697908342792) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136905775554793) (lf 90169080578056) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429659287) (lf 1008895936929988632) (lf 8117459203021131530290) (lf 14429659287)) (node (lf 12550758555) (lf 7822257240352062128152) (lf 12550758555) (lf 12550758555)) (node (lf 1892515) (lf 122607895740436) (lf 1892515) (lf 1892515)) (node (lf 909407) (lf 9395634188) (lf 909407) (lf 909407))) (node (node (lf 188431) (lf 878304194132918326) (lf 111063962566726) (lf 188431)) (node (lf 1663051) (lf 981901273039798316) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 122607895920682) (lf 7315742795) (lf 7315742795)) (node (lf 3424537) (lf 945837291111579668) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7305658333200028598407) (lf 3342675) (lf 8560172045895129923620) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 1080987066810892384) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443482325) (lf 9298086860234290741312) (lf 16443482325) (lf 16443482325)) (node (lf 9224480056519836713138) (lf 13556768842) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035244966473436872716) (lf 123156241842243) (lf 9003056036550084984874) (lf 10035244966473436872716)) (node (lf 7852154917) (lf 8043645186436697161744) (lf 7852154917) (lf 7852154917)) (node (lf 8389369947) (lf 945860934235734024) (lf 8389369947) (lf 8389369947)) (node (lf 2056315) (lf 1062950676256882696) (lf 2056315) (lf 2056315))) (node (node (lf 101715094462613) (lf 105557613084716) (lf 909834889216999492) (lf 101715094462613)) (node (lf 1564847) (lf 8855419023669752184856) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 1062972117538930708) (lf 7852564517) (lf 7852564517)) (node (lf 9445859000902036996286) (lf 7748515293456293724172) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8191210140627507527822) (lf 927843788759089210) (lf 120960372670546) (lf 8191210140627507527822)) (node (lf 6241738765) (lf 1117024657037197356) (lf 6241738765) (lf 6241738765)) (node (lf 68726792478765) (lf 122608834625584) (lf 68726792478765) (lf 68726792478765)) (node (lf 3309863) (lf 990893083024130068) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 9002956945263654748180) (lf 1335431)) (node (lf 352291) (lf 963877535526600768) (lf 352291) (lf 352291)) (node (lf 8781650092016033906830) (lf 9298023799943902789678) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 1004418177570586674) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885787659) (lf 3539297) (lf 11140464678) (lf 2885787659)) (node (lf 11068532859376786243596) (lf 8264825971336519286800) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1761493) (lf 8855392031758801862734) (lf 1761493) (lf 1761493)) (node (lf 1135043461982863588) (lf 1004423677276291154) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013723795) (lf 963877532305375248) (lf 1044942872669356080) (lf 12013723795)) (node (lf 135802102669479) (lf 9298167898639304491024) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843423) (lf 1004400582834143244) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672658419804) (lf 7453151215494289850380) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1532059) (lf 136347495456812) (lf 1062970470687408220) (lf 1532059)) (node (lf 6778691653) (lf 927841584031383596) (lf 6778691653) (lf 6778691653)) (node (lf 16577798375) (lf 990896932388569124) (lf 16577798375) (lf 16577798375)) (node (lf 17248952513) (lf 9003074034455920082956) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 8707628904894762926116) (lf 2483200005)) (node (lf 15503581351) (lf 1008919577168183374) (lf 15503581351) (lf 15503581351)) (node (lf 133605092909203) (lf 8855446057362144362542) (lf 133605092909203) (lf 133605092909203)) (node (lf 70926084186161) (lf 122610311954524) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1140957195) (lf 3441009) (lf 882798990016774186) (lf 1140957195)) (node (lf 35737416622125) (lf 6715398548333900709904) (lf 35737416622125) (lf 35737416622125)) (node (lf 2039961) (lf 9150666044325327929434) (lf 2039961) (lf 2039961)) (node (lf 16577781975) (lf 76974940848136) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295441557) (lf 819744752580083736) (lf 1062970465587003440) (lf 14295441557)) (node (lf 16711622809) (lf 6715398552731947221016) (lf 16711622809) (lf 16711622809)) (node (lf 942183) (lf 1098983321835044876) (lf 942183) (lf 942183)) (node (lf 139104664527069) (lf 8707610877302113878028) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1220749) (lf 981891932828155950) (lf 127556503011396) (lf 1220749)) (node (lf 14430036103) (lf 963875879145439276) (lf 14430036103) (lf 14430036103)) (node (lf 1908967) (lf 14966636582) (lf 1908967) (lf 1908967)) (node (lf 3211529) (lf 6567806583544469602324) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 97867541135396) (lf 2617319431)) (node (lf 127555698213028) (lf 981902379597906006) (lf 127555698213028) (lf 127555698213028)) (node (lf 64327135043605) (lf 9298239977124063477814) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679251) (lf 1062972120760156228) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222795) (lf 3391869) (lf 1098979475557613610) (lf 11745222795)) (node (lf 7717969971) (lf 8855256889685120040976) (lf 7717969971) (lf 7717969971)) (node (lf 138003407855771) (lf 860280996443275272) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775456441) (lf 828755799051681800) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429642887) (lf 1116982327987077144) (lf 115460666966066) (lf 14429642887)) (node (lf 1581243) (lf 7822284261949826400280) (lf 1581243) (lf 1581243)) (node (lf 1990851) (lf 909832138022010900) (lf 1990851) (lf 1990851)) (node (lf 2105583) (lf 1098955282677366796) (lf 2105583) (lf 2105583))) (node (node (lf 1319063) (lf 927848737836482614) (lf 134153707094086) (lf 1319063)) (node (lf 58829979607051) (lf 1135023662652096556) (lf 58829979607051) (lf 58829979607051)) (node (lf 16846266603) (lf 11409285162) (lf 16846266603) (lf 16846266603)) (node (lf 3359007) (lf 1098959680723877908) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1188959098322862084) (lf 3424599) (lf 9002902910864219226148) (lf 1188959098322862084)) (node (lf 1053944579064422562) (lf 1135030262339436640) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16443416725) (lf 9150539929242110165056) (lf 16443416725) (lf 16443416725)) (node (lf 8389566579) (lf 1098989372571549770) (lf 8389566579) (lf 8389566579))) (node (node (lf 720655664502898824) (lf 89619861700624) (lf 909824986230177840) (lf 720655664502898824)) (node (lf 169332575715348) (lf 9298023783451228373008) (lf 169332575715348) (lf 169332575715348)) (node (lf 8389369941) (lf 1044909887320743944) (lf 8389369941) (lf 8389369941)) (node (lf 8389615675) (lf 8560172030501967134728) (lf 8389615675) (lf 8389615675))) (node (node (lf 88520954912905) (lf 116553870237740) (lf 1062957276547874884) (lf 88520954912905)) (node (lf 1441222253865320480) (lf 9150666008041444212760) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15638241477) (lf 1004393987374891044) (lf 15638241477) (lf 15638241477)) (node (lf 8658067553) (lf 9002893890470824935436) (lf 8658067553) (lf 8658067553))) (node (node (lf 6509830169) (lf 963872585778118714) (lf 129757136912476) (lf 6509830169)) (node (lf 7315431437) (lf 7084369475098456277038) (lf 7315431437) (lf 7315431437)) (node (lf 7584194605) (lf 115461539381296) (lf 7584194605) (lf 7584194605)) (node (lf 3326251) (lf 107762072190996) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 9002893894868871446548) (lf 155653)) (node (lf 1319057) (lf 1008913531397734458) (lf 8707854110164899299410) (lf 1319057)) (node (lf 1695823) (lf 9297978763947629002798) (lf 1695823) (lf 1695823)) (node (lf 1135039063399416036) (lf 129757338239024) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10268778631) (lf 3440987) (lf 127554355527716) (lf 10268778631)) (node (lf 26941055131661) (lf 1135039060579942512) (lf 26941055131661) (lf 26941055131661)) (node (lf 1761367) (lf 9298122889031309770816) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 14764728412) (lf 8389566565) (lf 8389566565))) (node (node (lf 87970662154376) (lf 819744752043212816) (lf 107764488110128) (lf 87970662154376)) (node (lf 65424633258023) (lf 8855391997673941401616) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980353243) (lf 860268902083624972) (lf 16980353243) (lf 16980353243)) (node (lf 16980599003) (lf 129751499767816) (lf 16980599003) (lf 16980599003))) (node (node (lf 101715631349897) (lf 119859854393388) (lf 1098987173078532166) (lf 101715631349897)) (node (lf 1153027620231119008) (lf 864786790262095916) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443547845) (lf 1004400584444756004) (lf 16443547845) (lf 16443547845)) (node (lf 8657969249) (lf 8707773006888699510796) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1335443) (lf 3359035) (lf 9003056024455457079316) (lf 1335443)) (node (lf 1466531) (lf 1080969474624847936) (lf 1466531) (lf 1466531)) (node (lf 102158438020456222141603906) (lf 8265096203806836424750) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040943823) (lf 1098983324385181746) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 3342691) (lf 9002893904764476096550) (lf 5033517067)) (node (lf 91277957943850287122137102) (lf 819734300642869264) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15101255833) (lf 9150593983432754987092) (lf 15101255833) (lf 15101255833)) (node (lf 2023543) (lf 1062972122370768988) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 1080953530431176720) (lf 13556596784) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 819738698689380376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585337444088922204) (lf 1004411577950584844) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 14020102025498824900700) (lf 9002677717688710758412) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14698373275) (lf 878301994572759086) (lf 7453376426261984362564) (lf 14698373275)) (node (lf 15369543813) (lf 1080963973643681836) (lf 15369543813) (lf 15369543813)) (node (lf 16577781927) (lf 1099000915631702052) (lf 16577781927) (lf 16577781927)) (node (lf 3195139) (lf 7305649324896429572116) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3293509) (lf 891802890870849572) (lf 11074084997)) (node (lf 12416508069) (lf 1117005970372755534) (lf 12416508069) (lf 12416508069)) (node (lf 8929206034056095482002) (lf 9298276001523035996206) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132323209264) (lf 134155385372788) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 1171471) (lf 3277173) (lf 7453286339975785627690) (lf 1171471)) (node (lf 62125695688721) (lf 7895990169053459496976) (lf 62125695688721) (lf 62125695688721)) (node (lf 67626206978123) (lf 9298276037806919712880) (lf 67626206978123) (lf 67626206978123)) (node (lf 70926621122665) (lf 6567707497755597504520) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1677910023) (lf 878307490654584856) (lf 12349489202) (lf 1677910023)) (node (lf 67623924883483) (lf 8264925054926368129048) (lf 67623924883483) (lf 67623924883483)) (node (lf 1925349) (lf 1004393986301149204) (lf 1925349) (lf 1925349)) (node (lf 1056891) (lf 8560054939110678544396) (lf 1056891) (lf 1056891))) (node (node (lf 270363) (lf 1080959579020197934) (lf 9002956971651933814852) (lf 270363)) (node (lf 1908935) (lf 1135012667535654956) (lf 1908935) (lf 1908935)) (node (lf 1908965) (lf 1062972118746890278) (lf 1908965) (lf 1908965)) (node (lf 3457297) (lf 8707628896098669903892) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3440975) (lf 990893084097871908) (lf 11208302727)) (node (lf 1400875) (lf 1135024766928781398) (lf 1400875) (lf 1400875)) (node (lf 16443416787) (lf 9150593969139103825978) (lf 16443416787) (lf 16443416787)) (node (lf 16443662547) (lf 13288333382) (lf 16443662547) (lf 16443662547))) (node (node (lf 7600842263877932630150) (lf 3359103) (lf 111062083518506) (lf 7600842263877932630150)) (node (lf 133603213598867) (lf 8264979093723850162192) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956382669815962) (lf 122607895642120) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712114409) (lf 9002776794681489833992) (lf 16712114409) (lf 16712114409))) (node (node (lf 18143619751945) (lf 107214061027372) (lf 9002956961756329164850) (lf 18143619751945)) (node (lf 532543) (lf 7822347312344609701912) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 945860935041040404) (lf 7852597349) (lf 7852597349)) (node (lf 2056415) (lf 909828289194442764) (lf 2056415) (lf 2056415))) (node (node (lf 1269903) (lf 1008913531129298998) (lf 127556905664586) (lf 1269903)) (node (lf 1053955576127045770) (lf 1008926169741606956) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846250187) (lf 1099000916034355242) (lf 16846250187) (lf 16846250187)) (node (lf 3195173) (lf 7748434233061047418900) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3326257) (lf 115458653700116) (lf 1106053)) (node (lf 12953329817) (lf 1116999922454822970) (lf 9003074085033454960744) (lf 12953329817)) (node (lf 131405532717255) (lf 7600923345159537033262) (lf 131405532717255) (lf 131405532717255)) (node (lf 138554371817700) (lf 882810542271004722) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1122437) (lf 3318163) (lf 8560280132286187012132) (lf 1122437)) (node (lf 59926403964941) (lf 6715299469142098378768) (lf 59926403964941) (lf 59926403964941)) (node (lf 16577650899) (lf 8855446067257749012544) (lf 16577650899) (lf 16577650899)) (node (lf 136905641320661) (lf 15571083368) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5570207763) (lf 864770297587589136) (lf 129754720993328) (lf 5570207763)) (node (lf 11437512784544503578646) (lf 9150548910053085855760) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16980353237) (lf 1004392886252634124) (lf 16980353237) (lf 16980353237)) (node (lf 16846250203) (lf 9003056017858387312648) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269787) (lf 123158389325868) (lf 1098989372101787722) (lf 1269787)) (node (lf 614467) (lf 981880382318559276) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 891817740586237988) (lf 1892455) (lf 1892455)) (node (lf 17249050865) (lf 127552744914956) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 872488965) (lf 3522875) (lf 765702099828031524) (lf 872488965)) (node (lf 125355399856260) (lf 1116998268757762112) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410953392339) (lf 8265105211006091182126) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040714415) (lf 122608701341764) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624254603) (lf 3309929) (lf 129753513033766) (lf 13624254603)) (node (lf 131403384971407) (lf 954842291477250064) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711950549) (lf 9298276022413756923988) (lf 16711950549) (lf 16711950549)) (node (lf 8121147447) (lf 1099005865245966440) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677893637) (lf 1116971880478695440) (lf 14093533232) (lf 1677893637)) (node (lf 106115288719513) (lf 954846689523761176) (lf 106115288719513) (lf 106115288719513)) (node (lf 1585337444088922144) (lf 14966423564) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 16980599005) (lf 828752500785184780) (lf 16980599005) (lf 16980599005))) (node (node (lf 1810587) (lf 878307492130979886) (lf 7748542345840383574084) (lf 1810587)) (node (lf 47834057990151) (lf 954865381221548076) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642343) (lf 860285396503117862) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293443) (lf 8560027921910960783380) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3227975) (lf 1044925280483147812) (lf 13221601413)) (node (lf 15637880999) (lf 981901280086278228) (lf 15637880999) (lf 15637880999)) (node (lf 51132995624981) (lf 8855301946572114755638) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153054011731837160) (lf 13154115652) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5301723147) (lf 3424633) (lf 8707664936990316838954) (lf 5301723147)) (node (lf 62126769446929) (lf 9150368766067990708240) (lf 62126769446929) (lf 62126769446929)) (node (lf 67626072629275) (lf 1004379691844468744) (lf 67626072629275) (lf 67626072629275)) (node (lf 1693419988264583272) (lf 9002677715489687502856) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10268893331) (lf 963859940656201752) (lf 9002893911361545863218) (lf 10268893331)) (node (lf 12550824107) (lf 7822239225953552613400) (lf 12550824107) (lf 12550824107)) (node (lf 1925351) (lf 122605479002132) (lf 1925351) (lf 1925351)) (node (lf 1007735) (lf 101164465389580) (lf 1007735) (lf 1007735))) (node (node (lf 221207) (lf 1135002774548742190) (lf 8707908145663846449220) (lf 221207)) (node (lf 1613961) (lf 1117005965339246636) (lf 1613961) (lf 1613961)) (node (lf 2040041) (lf 122606955397162) (lf 2040041) (lf 2040041)) (node (lf 3326229) (lf 882786895388868628) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208417415) (lf 3162451) (lf 107763145932836) (lf 11208417415)) (node (lf 90068884532267570048622626) (lf 1080983770423492698) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 134704470319301) (lf 8265069192104676802624) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846315731) (lf 1098987173548294214) (lf 16846315731) (lf 16846315731))) (node (node (lf 26940249612297) (lf 3473791) (lf 134151828045866) (lf 26940249612297)) (node (lf 1089973376418857106) (lf 7600923328666862616592) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725987057755) (lf 1004411577682149384) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249018041) (lf 9002812823478508863496) (lf 17249018041) (lf 17249018041))) (node (node (lf 1261025489527685128) (lf 107214866432044) (lf 8707908135768241799218) (lf 1261025489527685128)) (node (lf 1581247) (lf 9150539907251877609496) (lf 1581247) (lf 1581247)) (node (lf 7315693637) (lf 1004423673115541524) (lf 7315693637) (lf 7315693637)) (node (lf 1958111) (lf 1098979473544347660) (lf 1958111) (lf 1958111))) (node (node (lf 1564823) (lf 1135014320695902262) (lf 8707854105766852788298) (lf 1564823)) (node (lf 7315480645) (lf 1080987063388209196) (lf 7315480645) (lf 7315480645)) (node (lf 1941613) (lf 14966784048) (lf 1941613) (lf 1941613)) (node (lf 3162407) (lf 882806691967041556) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 134150351650836) (lf 1597573)) (node (lf 1335331) (lf 927848738507571264) (lf 1335331) (lf 1335331)) (node (lf 999912930287337614) (lf 8265006131814288850990) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584211047) (lf 909832140035276850) (lf 7584211047) (lf 7584211047))) (node (node (lf 1253513) (lf 3473761) (lf 9003074047650059616292) (lf 1253513)) (node (lf 59926403915789) (lf 7822104113566684741648) (lf 59926403915789) (lf 59926403915789)) (node (lf 16577650839) (lf 9298239982621621616704) (lf 16577650839) (lf 16577650839)) (node (lf 136905641205973) (lf 16375513183) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10403094675) (lf 927831143100301328) (lf 13153894448) (lf 10403094675)) (node (lf 101717107957911) (lf 9298140877041540218896) (lf 101717107957911) (lf 101717107957911)) (node (lf 778331) (lf 105012756086796) (lf 778331) (lf 778331)) (node (lf 2072701) (lf 6567707499954620760076) (lf 2072701) (lf 2072701))) (node (node (lf 10404369013426299748362) (lf 131954482479148) (lf 16376070260) (lf 10404369013426299748362)) (node (lf 1663171) (lf 1135002771930857516) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 11006631972) (lf 7047274535) (lf 7047274535)) (node (lf 17249018081) (lf 8707854071681992327180) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 93469494558756) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 954876383787122766) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 133604958691475) (lf 8265123225404600696878) (lf 133604958691475) (lf 133604958691475)) (node (lf 62129856913457) (lf 122609103994954) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13624369291) (lf 3342701) (lf 9003056034351061729318) (lf 13624369291)) (node (lf 1071961176664260750) (lf 1080943082922672144) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16711852185) (lf 9150666042126304673878) (lf 16711852185) (lf 16711852185)) (node (lf 16712130743) (lf 1099008066416705644) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268876947) (lf 89620398571544) (lf 16375513136) (lf 10268876947)) (node (lf 12953526425) (lf 1080947480969183256) (lf 12953526425) (lf 12953526425)) (node (lf 876645) (lf 1044957718492545036) (lf 876645) (lf 876645)) (node (lf 141304224653533) (lf 8707601870102859120652) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319053) (lf 963877534318641198) (lf 9002920942854914785348) (lf 1319053)) (node (lf 12027736550504384708614) (lf 1135009369000722476) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145191) (lf 1004410480183771174) (lf 16175145191) (lf 16175145191)) (node (lf 3482023) (lf 7231871355800711905300) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7231862348606289805445) (lf 3162443) (lf 7231925407792333471780) (lf 7231862348606289805445)) (node (lf 15637717129) (lf 1080980471888609364) (lf 15637717129) (lf 15637717129)) (node (lf 64327672045637) (lf 8855446061760190873654) (lf 64327672045637) (lf 64327672045637)) (node (lf 140753663541480) (lf 1004423676336767044) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731956871) (lf 3187075) (lf 990893084500525098) (lf 9731956871)) (node (lf 11216124835161333661712) (lf 7822239221555506102288) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 121510733439179) (lf 738665112055087112) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130805) (lf 9002749773083725561864) (lf 16712130805) (lf 16712130805))) (node (node (lf 12282159251) (lf 1008913529116033048) (lf 9002902918560800620594) (lf 12282159251)) (node (lf 16845856939) (lf 8264979098121896673304) (lf 16845856939) (lf 16845856939)) (node (lf 1990891) (lf 882810540257738772) (lf 1990891) (lf 1990891)) (node (lf 115457138689183988937637950) (lf 990868890009862156) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778255) (lf 864791194952532022) (lf 120959567364166) (lf 778255)) (node (lf 6107553867) (lf 1008922871206674476) (lf 6107553867) (lf 6107553867)) (node (lf 7315742763) (lf 882810541734133802) (lf 7315742763) (lf 7315742763)) (node (lf 3473689) (lf 990873288056373268) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1122313) (lf 3424597) (lf 8707745998485074772004) (lf 1122313)) (node (lf 129205167055019) (lf 1080987068958376032) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832803989) (lf 7896161332227578953792) (lf 14832803989) (lf 14832803989)) (node (lf 2007157) (lf 14966931530) (lf 2007157) (lf 2007157))) (node (node (lf 10035244966473436872712) (lf 734170311808974864) (lf 9003074050948594499626) (lf 10035244966473436872712)) (node (lf 7852154901) (lf 8265006115321614434320) (lf 7852154901) (lf 7852154901)) (node (lf 6510321749) (lf 1004418174752014344) (lf 6510321749) (lf 6510321749)) (node (lf 8389615731) (lf 1098979473275912200) (lf 8389615731) (lf 8389615731))) (node (node (lf 10268893333) (lf 107215269134380) (lf 13154844740) (lf 10268893333)) (node (lf 1581121) (lf 8855446045267516456984) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 1098983322371915796) (lf 6778560549) (lf 6778560549)) (node (lf 2105473) (lf 8117450174931155845132) (lf 2105473) (lf 2105473))) (node (node (lf 1318945) (lf 927848738104918074) (lf 129756465823826) (lf 1318945)) (node (lf 7315480589) (lf 1135039055815114796) (lf 7315480589) (lf 7315480589)) (node (lf 7584194661) (lf 111063492804656) (lf 7584194661) (lf 7584194661)) (node (lf 3326247) (lf 1062950677062189076) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 8560280123490093989908) (lf 1597575)) (node (lf 417827) (lf 981890282822516800) (lf 417827) (lf 417827)) (node (lf 1728595) (lf 7822347324439237607470) (lf 1728595) (lf 1728595)) (node (lf 16175194347) (lf 990896933328093234) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033271307) (lf 3162467) (lf 1098969576328527910) (lf 5033271307)) (node (lf 1433647) (lf 8855121781696298680336) (lf 1433647) (lf 1433647)) (node (lf 16711868629) (lf 9150539936938691559502) (lf 16711868629) (lf 16711868629)) (node (lf 1135043461982863572) (lf 1062972121699680338) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14161207443) (lf 981874338628845584) (lf 1062957271447273520) (lf 14161207443)) (node (lf 100617327796375) (lf 9150666003643397701648) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827035) (lf 105015709630476) (lf 1827035) (lf 1827035)) (node (lf 14020102025499227619436) (lf 81373255860236) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1794203) (lf 136352529055788) (lf 1098999267706437724) (lf 1794203)) (node (lf 5704818693) (lf 954863182198259756) (lf 5704818693) (lf 5704818693)) (node (lf 15638257831) (lf 1044940127917113380) (lf 15638257831) (lf 15638257831)) (node (lf 17248821441) (lf 6272631656766815633428) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 9002776810074652622884) (lf 4630683653)) (node (lf 12282290311) (lf 1008919579315667022) (lf 12282290311) (lf 12282290311)) (node (lf 8929206034056162730178) (lf 9150593962542034059310) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 70926084153393) (lf 127556168122472) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 3020038157) (lf 3457393) (lf 11408900138) (lf 3020038157)) (node (lf 26941189365777) (lf 6862972500923845558288) (lf 26941189365777) (lf 26941189365777)) (node (lf 1117015867253227672) (lf 9298239996915272777818) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16577781943) (lf 8559919828922833928200) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408773) (lf 878301993096364056) (lf 1098999263142838320) (lf 14295408773)) (node (lf 1116998273120780440) (lf 6862972505321892069400) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 843843) (lf 1099000914021089292) (lf 843843) (lf 843843)) (node (lf 16980549869) (lf 9002758782482003574796) (lf 16980549869) (lf 16980549869))) (node (node (lf 14832279693) (lf 1008901980485435427) (lf 129755526299716) (lf 14832279693)) (node (lf 8486466157489704943750) (lf 981890277923356716) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803301) (lf 1004418176765280294) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293449) (lf 828755799856988180) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3440973) (lf 8117369123332002562084) (lf 4764803079)) (node (lf 127554490237064) (lf 1008923975214694486) (lf 127554490237064) (lf 127554490237064)) (node (lf 12544308438262509879316) (lf 8265006138411358617658) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852679219) (lf 1098986074036666436) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706443) (lf 3416479) (lf 7453367404769078444074) (lf 13892706443)) (node (lf 92487031319406406267060242) (lf 9150404794865009737744) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9224371956933029675210) (lf 105012487651336) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130745) (lf 7453250292487068925960) (lf 16712130745) (lf 16712130745))) (node (node (lf 14429905047) (lf 1116999920173121560) (lf 120958225186866) (lf 14429905047)) (node (lf 16980123835) (lf 8265006119719660945432) (lf 16980123835) (lf 16980123835)) (node (lf 1990819) (lf 1004413777510744084) (lf 1990819) (lf 1990819)) (node (lf 2105567) (lf 828760197366693900) (lf 2105567) (lf 2105567))) (node (node (lf 1319055) (lf 954870335600754742) (lf 9003002008747719229510) (lf 1319055)) (node (lf 99740291233317385788735498) (lf 1008923970718318636) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726091) (lf 1044940128319766570) (lf 15906726091) (lf 15906726091)) (node (lf 3440927) (lf 828760197903564820) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1188963496369373188) (lf 3490135) (lf 111061680865316) (lf 1188963496369373188)) (node (lf 1053937981793255562) (lf 1135030264486920288) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 134705007206597) (lf 9298113881832055013440) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727597867093) (lf 1099000918181838922) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 720655664502898824) (lf 79169333854224) (lf 11945787440) (lf 720655664502898824)) (node (lf 1387172460260261908) (lf 8265069165716397735952) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 139103322218715) (lf 1062954524547579912) (lf 139103322218715) (lf 139103322218715)) (node (lf 8255332411) (lf 9002893888271801679880) (lf 8255332411) (lf 8255332411))) (node (node (lf 101715631349909) (lf 116561319460908) (lf 1098986073566904388) (lf 101715631349909)) (node (lf 11806492703664705503264) (lf 9298239960631389061144) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 15638241445) (lf 860280998322323492) (lf 15638241445) (lf 15638241445)) (node (lf 8658067521) (lf 8707754992490189996044) (lf 8658067521) (lf 8658067521))) (node (node (lf 4362346513) (lf 963877535123947578) (lf 134155183489116) (lf 4362346513)) (node (lf 7315628045) (lf 7822239238048180518958) (lf 7315628045) (lf 7315628045)) (node (lf 8389500973) (lf 120959097602096) (lf 8389500973) (lf 8389500973)) (node (lf 3391789) (lf 7748515297854340235284) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 9002902902068126203924) (lf 286725)) (node (lf 1581217) (lf 1080966176089964602) (lf 9003002015344788996178) (lf 1581217)) (node (lf 61028197556295) (lf 8264979110216524578862) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135039063399416036) (lf 134153237332016) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1122439) (lf 3473755) (lf 129753378816036) (lf 1122439)) (node (lf 59926672416811) (lf 1135043458626453624) (lf 59926672416811) (lf 59926672416811)) (node (lf 12618104422856248672278) (lf 8265123235300205346880) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566549) (lf 14967079004) (lf 8389566549) (lf 8389566549))) (node (node (lf 1204243) (lf 878301992559493136) (lf 111063023042608) (lf 1204243)) (node (lf 65424633159703) (lf 9150539902853831098384) (lf 65424633159703) (lf 65424633159703)) (node (lf 139103322218709) (lf 1004384090159480844) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980598971) (lf 134149546344456) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416458905) (lf 123151745122339) (lf 13557497930) (lf 12416458905)) (node (lf 1597507) (lf 927837185984806956) (lf 1597507) (lf 1597507)) (node (lf 16443547813) (lf 105015709827108) (lf 16443547813) (lf 16443547813)) (node (lf 8657969217) (lf 9002920912068589207564) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597587) (lf 3391803) (lf 9003074038853966594068) (lf 1597587)) (node (lf 1351717) (lf 1080971125838446656) (lf 1351717) (lf 1351717)) (node (lf 102157552558725185994768402) (lf 8855392014166615818286) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040943791) (lf 1098976173398679602) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 3178857) (lf 108862791794726) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 837748699420786704) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 2040023) (lf 9298167936022699835476) (lf 2040023) (lf 2040023)) (node (lf 8121147507) (lf 1098999268176199772) (lf 8121147507) (lf 8121147507))) (node (node (lf 1220629) (lf 1080971122617221136) (lf 990902974870536240) (lf 1220629)) (node (lf 9076653869361651826838) (lf 837753097467297816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457348640) (lf 1004413776973873164) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 139105067245805) (lf 6272631652368769122316) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1269909) (lf 837765199141748782) (lf 108864805060676) (lf 1269909)) (node (lf 1026937276495052932) (lf 1116992771199516716) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 1004396186532397094) (lf 15503777959) (lf 15503777959)) (node (lf 3219847) (lf 90169885884436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 909817289648767012) (lf 13221568645)) (node (lf 11208532105) (lf 1135020366734786638) (lf 11208532105) (lf 11208532105)) (node (lf 1744981) (lf 7822284278442500816950) (lf 1744981) (lf 1744981)) (node (lf 13577380161132188991536) (lf 1004411581708681284) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 1140973579) (lf 3252619) (lf 97867943788586) (lf 1140973579)) (node (lf 35737416605713) (lf 8043564121643404345360) (lf 35737416605713) (lf 35737416605713)) (node (lf 51133398212635) (lf 122606687084582) (lf 51133398212635) (lf 51133398212635)) (node (lf 13872528070710259515496) (lf 7231790284410349322248) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3691192343) (lf 927831143637172248) (lf 990893085037396018) (lf 3691192343)) (node (lf 11585104751532957909034) (lf 8855220865286147522584) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1990885) (lf 860280997248581652) (lf 1990885) (lf 1990885)) (node (lf 1056887) (lf 8707628891700623392780) (lf 1056887) (lf 1056887))) (node (node (lf 270359) (lf 1080971124630487086) (lf 8560280149878373056580) (lf 270359)) (node (lf 1630345) (lf 954876376337989676) (lf 1630345) (lf 1630345)) (node (lf 16712081641) (lf 1098983323579875366) (lf 16712081641) (lf 16712081641)) (node (lf 3490065) (lf 9002776801278559600660) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 1062950678135930916) (lf 13355786375)) (node (lf 32438747504683) (lf 1008926174237950042) (lf 32438747504683) (lf 32438747504683)) (node (lf 14295916693) (lf 9150666026733141884986) (lf 14295916693) (lf 14295916693)) (node (lf 16443662515) (lf 1004418178912763974) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 3383707) (lf 9002920928561263624234) (lf 1187857)) (node (lf 837769598262853778) (lf 8855274904083629555728) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1810525) (lf 882810539452432392) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 9127198728) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10330320810210796666888) (lf 100066497314860) (lf 8560280139982768406578) (lf 10330320810210796666888)) (node (lf 516155) (lf 8265069170114444247064) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 945837291984273428) (lf 7047258181) (lf 7047258181)) (node (lf 2056383) (lf 12349177868) (lf 2056383) (lf 2056383))) (node (node (lf 1564827) (lf 1080963977066709046) (lf 129755928952906) (lf 1564827)) (node (lf 1053962173196812426) (lf 1080983764853276716) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250155) (lf 105015306240048) (lf 16846250155) (lf 16846250155)) (node (lf 3227941) (lf 8560090972305744085012) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 120956211920916) (lf 1138821)) (node (lf 12953329809) (lf 1135009371618508858) (lf 12953329809) (lf 12953329809)) (node (lf 131405532717199) (lf 7822284274044454305838) (lf 131405532717199) (lf 131405532717199)) (node (lf 138554573168868) (lf 1004410480989077554) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 10268844169) (lf 3375457) (lf 8707854084876131860516) (lf 10268844169)) (node (lf 26941055082509) (lf 6862873421732043227152) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134423) (lf 9150593972437638709312) (lf 14430134423) (lf 14430134423)) (node (lf 139104664576213) (lf 15838576735) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5570256915) (lf 864780748316999696) (lf 134152767569968) (lf 5570256915)) (node (lf 11437512784544503480342) (lf 8265123208911926280208) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1135030266232520916) (lf 860278797688422412) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846250171) (lf 9003074032256896827400) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959644171) (lf 131948911886371) (lf 14765457500) (lf 3959644171)) (node (lf 680003) (lf 1008901980485435436) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 1004411579561197604) (lf 7449944167) (lf 7449944167)) (node (lf 17249050849) (lf 129751768203276) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 6567806592340562624548) (lf 1409359877)) (node (lf 1368103) (lf 1116999922857476160) (lf 1368103) (lf 1368103)) (node (lf 118211795902611) (lf 8855401021365870575662) (lf 118211795902611) (lf 118211795902611)) (node (lf 8855513644349823500462) (lf 108864470450246) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476787339) (lf 3342697) (lf 9002956955159259398182) (lf 11476787339)) (node (lf 131403384938639) (lf 963849490866208784) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101239449) (lf 8855446079352376918102) (lf 15101239449) (lf 15101239449)) (node (lf 7986667575) (lf 1099005860212703327) (lf 7986667575) (lf 7986667575))) (node (node (lf 46730922074117) (lf 1116999919636250640) (lf 14764703792) (lf 46730922074117)) (node (lf 136902151184567) (lf 963853888912719896) (lf 136902151184567) (lf 136902151184567)) (node (lf 17248821469) (lf 1004418175020449804) (lf 17248821469) (lf 17248821469)) (node (lf 141304224719085) (lf 7231862344203410636812) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10805747853) (lf 927848737299611694) (lf 8117477227315245695044) (lf 10805747853)) (node (lf 12027736550504854511682) (lf 1008908577555300396) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621357445551800420) (lf 1004400584578973734) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3326211) (lf 8707601874500905631764) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074183301) (lf 3260743) (lf 1062939679261065252) (lf 11074183301)) (node (lf 15637733513) (lf 1008922877850550356) (lf 15637733513) (lf 15637733513)) (node (lf 64327135158341) (lf 9150449851752004452406) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011731837160) (lf 14966882372) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5301723143) (lf 3449251) (lf 882806693443436586) (lf 5301723143)) (node (lf 11215908654132681342992) (lf 9297942718657935556624) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 104576584825608357357961242) (lf 860268901815189512) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1693423836756623464) (lf 6567779555349635563528) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 10268893319) (lf 963877532842246168) (lf 7453376416366379712562) (lf 10268893319)) (node (lf 12550824091) (lf 8264961083723387158552) (lf 12550824091) (lf 12550824091)) (node (lf 1990887) (lf 860285395295158292) (lf 1990887) (lf 1990887)) (node (lf 1007727) (lf 882782497342357516) (lf 1007727) (lf 1007727))) (node (node (lf 221199) (lf 1135014320159031342) (lf 9003056050843736145988) (lf 221199)) (node (lf 1908873) (lf 1135020364117164076) (lf 1908873) (lf 1908873)) (node (lf 1925227) (lf 860285396771553322) (lf 1925227) (lf 1925227)) (node (lf 3375385) (lf 891794094777827348) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355901063) (lf 3195219) (lf 7748515306650433257508) (lf 13355901063)) (node (lf 90068884478223274941366282) (lf 1117012567442522202) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117112149942421) (lf 8855365002464456196160) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315699) (lf 1099000917913403462) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035172900632860393480) (lf 3506559) (lf 9002956957358282653738) (lf 10035172900632860393480)) (node (lf 8929061901273685835922) (lf 7822284257551779889168) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6241869909) (lf 12818907144) (lf 6241869909) (lf 6241869909)) (node (lf 16712016057) (lf 12349145096) (lf 16712016057) (lf 16712016057))) (node (node (lf 1261025489527668744) (lf 105557411594275) (lf 9003056040948131495986) (lf 1261025489527668744)) (node (lf 1564859) (lf 9298113859841822457880) (lf 1564859) (lf 1564859)) (node (lf 7315693605) (lf 1044940126843371540) (lf 7315693605) (lf 7315693605)) (node (lf 1958079) (lf 7453367388276404027404) (lf 1958079) (lf 1958079))) (node (node (lf 1564815) (lf 864793393975787578) (lf 9003002010946742485066) (lf 1564815)) (node (lf 5033730061) (lf 1117015860944044076) (lf 5033730061) (lf 5033730061)) (node (lf 7584194667) (lf 107764957872176) (lf 7584194667) (lf 7584194667)) (node (lf 3211559) (lf 12349243412) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 8117513229723985657876) (lf 1138823)) (node (lf 303139) (lf 954870336271843392) (lf 303139) (lf 303139)) (node (lf 1071978770998050958) (lf 8855301942174068244526) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584211023) (lf 11946156082) (lf 7584211023) (lf 7584211023))) (node (node (lf 1138699) (lf 3490145) (lf 93469628776486) (lf 1138699)) (node (lf 11068532859376786292748) (lf 7895891089861657165840) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 9076798001593970114710) (lf 9298276011418640646208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461525) (lf 16376389748) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12013707411) (lf 954870333050617872) (lf 945863679390810160) (lf 12013707411)) (node (lf 135802102669491) (lf 8855446040869469945872) (lf 135802102669491) (lf 135802102669491)) (node (lf 778327) (lf 122604942131212) (lf 778327) (lf 778327)) (node (lf 68727732019293) (lf 828743704692031500) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1269907) (lf 136347495268387) (lf 1098993770148298834) (lf 1269907)) (node (lf 1728707) (lf 837769590141796396) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 14966620196) (lf 6912794663) (lf 6912794663)) (node (lf 17249018049) (lf 8707908114877520871436) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 7748398213060121411620) (lf 2483134469)) (node (lf 12282355879) (lf 963883583041880142) (lf 12282355879) (lf 12282355879)) (node (lf 133605361377491) (lf 9150566940944269787182) (lf 133605361377491) (lf 133605361377491)) (node (lf 70926084186217) (lf 1564856) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13624500363) (lf 3285391) (lf 9003074048749571244070) (lf 13624500363)) (node (lf 1071961176664227982) (lf 1116971880478507024) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2040033) (lf 8855446081551400173658) (lf 2040033) (lf 2040033)) (node (lf 16577880279) (lf 5460866824533992112136) (lf 16577880279) (lf 16577880279))) (node (node (lf 14295408787) (lf 107212584615960) (lf 990907372917112880) (lf 14295408787)) (node (lf 16711688377) (lf 1116976278525018136) (lf 16711688377) (lf 16711688377)) (node (lf 942181) (lf 1062954524816015372) (lf 942181) (lf 942181)) (node (lf 17249050861) (lf 9002749775282748817420) (lf 17249050861) (lf 17249050861))) (node (node (lf 14832377997) (lf 981880382318559267) (lf 115461874925636) (lf 14832377997)) (node (lf 14430101703) (lf 927847081589604396) (lf 14430101703) (lf 14430101703)) (node (lf 16175145191) (lf 1004411579695415334) (lf 16175145191) (lf 16175145191)) (node (lf 3383707) (lf 7748380189865518874644) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 3244363) (lf 7305712384087305895972) (lf 1105927)) (node (lf 15637880969) (lf 1117009268907638868) (lf 15637880969) (lf 15637880969)) (node (lf 51132995510293) (lf 9150593966940080570422) (lf 51132995510293) (lf 51132995510293)) (node (lf 140753663525096) (lf 1044942878508122180) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11745239183) (lf 3219847) (lf 1044936280029069354) (lf 11745239183)) (node (lf 1466419) (lf 7896026197850478526480) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 860278797419986952) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775554745) (lf 8707610875103090622472) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429642899) (lf 1080953530968047640) (lf 111062620389426) (lf 14429642899)) (node (lf 138001260109995) (lf 8855274908481676066840) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 1004410478975811604) (lf 1925315) (lf 1925315)) (node (lf 2105595) (lf 1044912086343614476) (lf 2105595) (lf 2105595))) (node (node (lf 86441664369572614215221262) (lf 878307492667850806) (lf 127556637229126) (lf 86441664369572614215221262)) (node (lf 7181295691) (lf 1080980466318344236) (lf 7181295691) (lf 7181295691)) (node (lf 7181262891) (lf 1004410480452206634) (lf 7181262891) (lf 7181262891)) (node (lf 3490073) (lf 1044916484390125588) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271623) (lf 3359063) (lf 9002893903664964468772) (lf 13745036271623)) (node (lf 129204361715851) (lf 1117015863829921888) (lf 129204361715851) (lf 129204361715851)) (node (lf 16443416773) (lf 8265096213702441074752) (lf 16443416773) (lf 16443416773)) (node (lf 66528306159701) (lf 1004423676739420234) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10035244966473436856328) (lf 878285499884830736) (lf 101167015542832) (lf 10035244966473436856328)) (node (lf 7852040213) (lf 8855301925681393827856) (lf 7852040213) (lf 7852040213)) (node (lf 68725987057749) (lf 990896930509520904) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615723) (lf 107761266884616) (lf 8389615723) (lf 8389615723))) (node (node (lf 101715094462601) (lf 113260637044780) (lf 945863686236028996) (lf 101715094462601)) (node (lf 1441187619047604256) (lf 9150593950447406153752) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15906709733) (lf 1099000914557960212) (lf 15906709733) (lf 15906709733)) (node (lf 8658067577) (lf 8560172032700990390284) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214797329) (lf 954865386523361338) (lf 134154512400466) (lf 2214797329)) (node (lf 7315628101) (lf 1135043453861691436) (lf 7315628101) (lf 7315628101)) (node (lf 8389533805) (lf 122609103093808) (lf 8389533805) (lf 8389533805)) (node (lf 3162411) (lf 1098979474081218580) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 8707854076080038838292) (lf 1204363)) (node (lf 1351843) (lf 981891934036115520) (lf 1351843) (lf 1351843)) (node (lf 50033618231379) (lf 8265069182209072152622) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194343) (lf 1044940128856637490) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885804043) (lf 3195235) (lf 97867675353126) (lf 2885804043)) (node (lf 26941189349415) (lf 9150269686876188377104) (lf 26941189349415) (lf 26941189349415)) (node (lf 14430150809) (lf 8855446074954330406990) (lf 14430150809) (lf 14430150809)) (node (lf 1117027414004498644) (lf 1098993770618060882) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12013756563) (lf 981891930814890000) (lf 1098986069003108400) (lf 12013756563)) (node (lf 135801968418983) (lf 9298239956233342550032) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827031) (lf 122607895674892) (lf 1827031) (lf 1827031)) (node (lf 14020102025499227619420) (lf 7748299120674179547148) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12550627475) (lf 138549404860460) (lf 1062977067757174888) (lf 12550627475)) (node (lf 11953940565910645915652) (lf 963870381587218476) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911047) (lf 1062954526426628132) (lf 16040911047) (lf 16040911047)) (node (lf 9482761497348356702400) (lf 738671705970737172) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 801730896981262372) (lf 4630814725)) (node (lf 15503646887) (lf 1080977171206242382) (lf 15503646887) (lf 15503646887)) (node (lf 8043744303020015894674) (lf 9298167915131978907694) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577380161132323242088) (lf 129755191378028) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731940491) (lf 3482023) (lf 990885382684278826) (lf 9731940491)) (node (lf 62125695688749) (lf 7084333429808762830864) (lf 62125695688749) (lf 62125695688749)) (node (lf 1794139) (lf 9150666047623862812768) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 8707493781512778776584) (lf 16577650871) (lf 16577650871))) (node (node (lf 954846693886673028) (lf 837759151089598488) (lf 1062977062656868400) (lf 954846693886673028)) (node (lf 1531963) (lf 7084333434206809341976) (lf 1531963) (lf 1531963)) (node (lf 843811) (lf 860277698713649172) (lf 843811) (lf 843811)) (node (lf 16980549853) (lf 765688905688498188) (lf 16980549853) (lf 16980549853))) (node (node (lf 1810581) (lf 1008901984982138926) (lf 134153572876356) (lf 1810581)) (node (lf 1630405) (lf 1008911876090232876) (lf 1630405) (lf 1630405)) (node (lf 16175145189) (lf 1004423674323501094) (lf 16175145189) (lf 16175145189)) (node (lf 3326217) (lf 7231889370199221420052) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3457357) (lf 8560090981101837107236) (lf 4765048839)) (node (lf 1044936279761125512) (lf 1008923977362178134) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12544308438262509764628) (lf 8855301948771138011194) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7718199347) (lf 1099000917779185732) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222791) (lf 3441021) (lf 107763548586026) (lf 11745222791)) (node (lf 102816619585683) (lf 9297978747454954586128) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191345281055680184474) (lf 860285394489851912) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283625) (lf 93467615510536) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7896026202252887867526) (lf 1134996726496591896) (lf 127555295051826) (lf 7896026202252887867526)) (node (lf 2072763) (lf 8855301930079440338968) (lf 2072763) (lf 2072763)) (node (lf 8929278100447367282850) (lf 12819005460) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105535) (lf 97865930522636) (lf 2105535) (lf 2105535))) (node (node (lf 1564833) (lf 963870386754863158) (lf 9003074066341757288518) (lf 1564833)) (node (lf 120410416439435) (lf 1080981565829988396) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726059) (lf 1062942977796333610) (lf 15906726059) (lf 15906726059)) (node (lf 3490079) (lf 7231925398996240449556) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1188963496839159812) (lf 3539287) (lf 8117477209723059650596) (lf 1188963496839159812)) (node (lf 1053944578863022218) (lf 1117024659922944112) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121510330671253) (lf 8265105220901695832128) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389599349) (lf 14094426194) (lf 8389599349) (lf 8389599349))) (node (node (lf 79724123619464) (lf 107212047745040) (lf 990889780730806320) (lf 79724123619464)) (node (lf 169332575600660) (lf 9150512881256066826256) (lf 169332575600660) (lf 169332575600660)) (node (lf 15101305051) (lf 1062972116733624328) (lf 15101305051) (lf 15101305051)) (node (lf 8255135803) (lf 111059801817096) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805780629) (lf 117658683621420) (lf 13289062470) (lf 10805780629)) (node (lf 11806492703664705503264) (lf 9298275989428408090648) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16443613413) (lf 105014366699556) (lf 16443613413) (lf 16443613413)) (node (lf 8658034801) (lf 111060070252556) (lf 8658034801) (lf 8658034801))) (node (node (lf 6509830161) (lf 981886984287633466) (lf 129757942218856) (lf 6509830161)) (node (lf 1495254456089526340) (lf 8264961095818015064110) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 110016824881924623630630956) (lf 122610311200816) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3359023) (lf 8117450179329202356244) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90119) (lf 3244337) (lf 8707773011286746021908) (lf 90119)) (node (lf 1843361) (lf 1080971125435793466) (lf 9003056058540317540434) (lf 1843361)) (node (lf 12322920488879339945998) (lf 8855274920576303972398) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 131957302051044) (lf 134155384815664) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 9731907717) (lf 3490139) (lf 134151425392676) (lf 9731907717)) (node (lf 24741897609229) (lf 684626311150501904) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104422856248573974) (lf 8855419045659984740416) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 112434676557187077582389332) (lf 15570821224) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1812111379) (lf 837759150552727568) (lf 1507376) (lf 1812111379)) (node (lf 11437260579116744491030) (lf 9298113855443775946768) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101305045) (lf 860277698176778252) (lf 15101305045) (lf 15101305045)) (node (lf 16846315739) (lf 9002956938666584981512) (lf 16846315739) (lf 16846315739))) (node (node (lf 12416393353) (lf 123156241842220) (lf 990902981044699210) (lf 12416393353)) (node (lf 565315) (lf 954858784151683116) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 122607895871524) (lf 15369543845) (lf 15369543845)) (node (lf 8657838145) (lf 115458116829196) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 747687701318516772) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 1116998268757737507) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 102158438002440724053245970) (lf 9150539919346505515054) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040911055) (lf 1099000916571226162) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403029131) (lf 3211625) (lf 111061815083046) (lf 10403029131)) (node (lf 96218744414351) (lf 864770297587662864) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761433) (lf 9150666041026793046100) (lf 1761433) (lf 1761433)) (node (lf 8121147495) (lf 1099000919389798492) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677893651) (lf 1116971880478433296) (lf 1062960569982206000) (lf 1677893651)) (node (lf 9076653868811560468630) (lf 864774695634173976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450695200) (lf 12818939916) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16980599029) (lf 738667307924226060) (lf 16980599029) (lf 16980599029))) (node (node (lf 14832328853) (lf 878304193596047406) (lf 9002902928456405270596) (lf 14832328853)) (node (lf 1630279) (lf 1135007169977434156) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 105014500917286) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227907) (lf 7748371182666264117268) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 11006246948) (lf 10000375941)) (node (lf 15637733541) (lf 1135020368882270286) (lf 15637733541) (lf 15637733541)) (node (lf 51132995625029) (lf 7896071254737473241142) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192107241) (lf 909834889686761540) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3154255887) (lf 3375481) (lf 7748434245155675324458) (lf 3154255887)) (node (lf 62126769446957) (lf 8264925050528321617936) (lf 62126769446957) (lf 62126769446957)) (node (lf 50033349713947) (lf 122608834625599) (lf 50033349713947) (lf 50033349713947)) (node (lf 13872528070710259515496) (lf 7748299118475156291592) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5838675991) (lf 927848735823216664) (lf 1062950679075455026) (lf 5838675991)) (node (lf 11585104751532957909018) (lf 9150368770466037219352) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876163) (lf 105013292957716) (lf 1876163) (lf 1876163)) (node (lf 1056879) (lf 9002776796880513089548) (lf 1056879) (lf 1056879))) (node (node (lf 270351) (lf 1116988376039227438) (lf 8707854102468317904964) (lf 270351)) (node (lf 15637995657) (lf 1008919572671741996) (lf 15637995657) (lf 15637995657)) (node (lf 16712081641) (lf 1099000915765919782) (lf 16712081641) (lf 16712081641)) (node (lf 3522833) (lf 801722100888240148) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 1098979475154960420) (lf 11208351879)) (node (lf 58827831894059) (lf 1008926176385433690) (lf 58827831894059) (lf 58827831894059)) (node (lf 134705007206611) (lf 9298239979323086733370) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880275) (lf 1004423676470984774) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175854089) (lf 3408255) (lf 127554758180906) (lf 26939175854089)) (node (lf 1089973376620322978) (lf 9150422809263519252496) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53332555817045) (lf 1004410478170505224) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712114361) (lf 97865662087176) (lf 16712114361) (lf 16712114361))) (node (node (lf 1261025489527685140) (lf 107214597963820) (lf 8707854092572713254962) (lf 1261025489527685140)) (node (lf 516151) (lf 8855364980474223640600) (lf 516151) (lf 516151)) (node (lf 7047258149) (lf 990896931314827284) (lf 7047258149) (lf 7047258149)) (node (lf 2023663) (lf 990893082487259148) (lf 2023663) (lf 2023663))) (node (node (lf 1826971) (lf 1080971125167358006) (lf 134153975529546) (lf 1826971)) (node (lf 8634058124478159274122) (lf 1117012562409111596) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 122607492284464) (lf 15772246187) (lf 15772246187)) (node (lf 3309861) (lf 8707664924895688933396) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 127553281785876) (lf 1204357)) (node (lf 15100813457) (lf 1135014320964337722) (lf 15100813457) (lf 15100813457)) (node (lf 131405532684431) (lf 7896071250339426730030) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 891817741525762098) (lf 1957999) (lf 1957999))) (node (node (lf 10268844169) (lf 3408225) (lf 8707908128071660404772) (lf 10268844169)) (node (lf 59926672416805) (lf 7084234350616960499728) (lf 59926672416805) (lf 59926672416805)) (node (lf 16577650887) (lf 9298167925027583557696) (lf 16577650887) (lf 16577650887)) (node (lf 139104933028069) (lf 15839518828) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570453523) (lf 864770297789153296) (lf 891820483057057840) (lf 5570453523)) (node (lf 93696104730988573316399126) (lf 8855419019271705673744) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826911) (lf 1004393985764278284) (lf 1826911) (lf 1826911)) (node (lf 16846119099) (lf 6051198665889813790732) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107127819) (lf 131952334995500) (lf 15570763880) (lf 6107127819)) (node (lf 1614019) (lf 1080959575597105196) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 909832139095752740) (lf 7986815079) (lf 7986815079)) (node (lf 17249050817) (lf 134149814779916) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 828755800930730020) (lf 2483101701)) (node (lf 56628540203047) (lf 1135012670153392192) (lf 56628540203047) (lf 56628540203047)) (node (lf 133605361361107) (lf 9150548926545760272430) (lf 133605361361107) (lf 133605361361107)) (node (lf 1974385) (lf 122608835559494) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 3178861) (lf 9003001991155533185062) (lf 13624270987)) (node (lf 855780147877691534) (lf 981863889644126224) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2040021) (lf 9150593984532266614870) (lf 2040021) (lf 2040021)) (node (lf 16712130803) (lf 1099008064269221996) (lf 16712130803) (lf 16712130803))) (node (node (lf 5704458261) (lf 1134996725959720976) (lf 15570108464) (lf 5704458261)) (node (lf 12416639129) (lf 981868287690637336) (lf 12416639129) (lf 12416639129)) (node (lf 1153045214564941984) (lf 1004423672578670604) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224719069) (lf 90169349013516) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319061) (lf 954858784151683107) (lf 8560199085085080240196) (lf 1319061)) (node (lf 12027664488512300269574) (lf 1080966172666970156) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621361843598311524) (lf 105015709843494) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3350935) (lf 9002749779680795328532) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3293511) (lf 1098968476816900132) (lf 13221666949)) (node (lf 12416491657) (lf 1080980466318344227) (lf 12416491657) (lf 12416491657)) (node (lf 46734814781461) (lf 8855392018564662329398) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507124990184) (lf 945863686705791044) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5301985295) (lf 3506553) (lf 891813892698193962) (lf 5301985295)) (node (lf 11216124835161333678124) (lf 6863008529720864587792) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 104576584825608357357895706) (lf 1004384089891045384) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1693423836756607080) (lf 7231862342004387381256) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 12282175639) (lf 981891931351760920) (lf 108863597101106) (lf 12282175639)) (node (lf 16845856947) (lf 8855256894083166552088) (lf 16845856947) (lf 16845856947)) (node (lf 1892547) (lf 1004400583371014164) (lf 1892547) (lf 1892547)) (node (lf 974959) (lf 909804095509233676) (lf 974959) (lf 974959))) (node (node (lf 516123) (lf 837769597188259894) (lf 9003074065242245660740) (lf 516123)) (node (lf 127556637982856) (lf 963886874261880876) (lf 127556637982856) (lf 127556637982856)) (node (lf 8255283307) (lf 105015709876266) (lf 8255283307) (lf 8255283307)) (node (lf 3408153) (lf 9932505108) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13356032135) (lf 3277139) (lf 8117450188125295378468) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 1135026965952036954) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14832804037) (lf 9150512907644345892928) (lf 14832804037) (lf 14832804037)) (node (lf 16309182643) (lf 13557555274) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035244958226898321416) (lf 3539327) (lf 9003001993354556440618) (lf 10035244958226898321416)) (node (lf 3422855189) (lf 7896071233846752313360) (lf 3422855189) (lf 3422855189)) (node (lf 68725718605909) (lf 9127583752) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445854497302812360888) (lf 990893082218823688) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 84122774184073) (lf 105564055535660) (lf 9003074055346641010738) (lf 84122774184073)) (node (lf 1564855) (lf 8855401009271242670104) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 1062954525352886292) (lf 7852564549) (lf 7852564549)) (node (lf 1827007) (lf 107761535320076) (lf 1827007) (lf 1827007))) (node (node (lf 1826959) (lf 878307492936286266) (lf 9003074068540780544074) (lf 1826959)) (node (lf 7315628107) (lf 1135030259721961516) (lf 7315628107) (lf 7315628107)) (node (lf 8389501035) (lf 122608700391472) (lf 8389501035) (lf 8389501035)) (node (lf 3227943) (lf 945857086750343188) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 8560235087493820203028) (lf 1204359)) (node (lf 319523) (lf 963875884313002048) (lf 319523) (lf 319523)) (node (lf 1071978770998018190) (lf 9150449847353957941294) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584210991) (lf 945860937054306354) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812045835) (lf 3514795) (lf 882796790993518630) (lf 1812045835)) (node (lf 11068532857727317475340) (lf 8043465042451602014224) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15101255893) (lf 8265096221399022469198) (lf 15101255893) (lf 15101255893)) (node (lf 9298276040563618513108) (lf 990907379560972370) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14161191059) (lf 963859940119330832) (lf 990899676335603760) (lf 14161191059)) (node (lf 101717107859607) (lf 9150593946049359642640) (lf 101717107859607) (lf 101717107859607)) (node (lf 778319) (lf 860285394758287372) (lf 778319) (lf 778319)) (node (lf 68727329366109) (lf 7231790286609372577804) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269899) (lf 136350381572140) (lf 1044956072177893468) (lf 1269899)) (node (lf 1613893) (lf 864791188308672556) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 945860936114782244) (lf 16040927463) (lf 16040927463)) (node (lf 17248952545) (lf 9003056020057410568204) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 8117333094534983532580) (lf 4630618117)) (node (lf 11745419399) (lf 981897981551394894) (lf 11745419399) (lf 11745419399)) (node (lf 120410953375891) (lf 9298140893534214635566) (lf 120410953375891) (lf 120410953375891)) (node (lf 62129722695729) (lf 120959098355804) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1155085) (lf 3375473) (lf 101166478655530) (lf 1155085)) (node (lf 8781505959233624260750) (lf 1134986279256424464) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843353) (lf 9298167939321234718810) (lf 1843353) (lf 1843353)) (node (lf 16577880247) (lf 6051162634893771505672) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268876933) (lf 878297595049787416) (lf 1098993765584617520) (lf 10268876933)) (node (lf 136902151184537) (lf 1134990677302935576) (lf 136902151184537) (lf 136902151184537)) (node (lf 876647) (lf 1062972117002059788) (lf 876647) (lf 876647)) (node (lf 17249050845) (lf 91268860657676) (lf 17249050845) (lf 17249050845))) (node (node (lf 1810593) (lf 981880387217866798) (lf 120959433146436) (lf 1810593)) (node (lf 13893165191) (lf 954868679756480556) (lf 13893165191) (lf 13893165191)) (node (lf 16712016103) (lf 1004413778718703654) (lf 16712016103) (lf 16712016103)) (node (lf 3178761) (lf 9002758786880050085908) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3375437) (lf 7453286336677250744356) (lf 1006706695)) (node (lf 101166211170440) (lf 1135023667417153620) (lf 101166211170440) (lf 101166211170440)) (node (lf 64327672045589) (lf 9150666024534118629430) (lf 64327672045589) (lf 64327672045589)) (node (lf 1990771) (lf 1062957277017636932) (lf 1990771) (lf 1990771))) (node (node (lf 13892722831) (lf 3375485) (lf 1062950678538584106) (lf 13892722831)) (node (lf 3959873587) (lf 8264961079325340647440) (lf 3959873587) (lf 3959873587)) (node (lf 120410684874907) (lf 1004393985495842824) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130793) (lf 9002758780282980319240) (lf 16712130793) (lf 16712130793))) (node (node (lf 12282159239) (lf 1080971123154092056) (lf 8560199075189475590194) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 7600923333064909127704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 1004411578487455764) (lf 1925283) (lf 1925283)) (node (lf 2105591) (lf 1062926485121531916) (lf 2105591) (lf 2105591))) (node (node (lf 1319067) (lf 927841589735833654) (lf 129755660517446) (lf 1319067)) (node (lf 5302214667) (lf 1117009263874179116) (lf 5302214667) (lf 5302214667)) (node (lf 16040960235) (lf 1004411579963850794) (lf 16040960235) (lf 16040960235)) (node (lf 3244315) (lf 1062930883168043028) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13745036271621) (lf 3408215) (lf 108862657576996) (lf 13745036271621)) (node (lf 837765199679471754) (lf 1117015865977405536) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14295802005) (lf 8855392024062220468288) (lf 14295802005) (lf 14295802005)) (node (lf 8121131123) (lf 1062972121162809418) (lf 8121131123) (lf 8121131123))) (node (node (lf 79724190736521) (lf 79167790276624) (lf 882803388063301680) (lf 79724190736521)) (node (lf 169332575715364) (lf 9150449830861283524624) (lf 169332575715364) (lf 169332575715364)) (node (lf 8389402717) (lf 1004423672310235144) (lf 8389402717) (lf 8389402717)) (node (lf 8389615707) (lf 7748515291257270468616) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416393367) (lf 116553870049315) (lf 990899682509815876) (lf 12416393367)) (node (lf 1441222253865320496) (lf 9298167903037351002136) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 16443580645) (lf 860278799299035172) (lf 16443580645) (lf 16443580645)) (node (lf 8658067569) (lf 8707745985290935238668) (lf 8658067569) (lf 8658067569))) (node (node (lf 4362346521) (lf 954870335869190202) (lf 127558113624156) (lf 4362346521)) (node (lf 6241689613) (lf 6863008546213539004462) (lf 6241689613) (lf 6241689613)) (node (lf 68727060930605) (lf 778288) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195179) (lf 7453367392674450538516) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335435) (lf 3506487) (lf 9003001981259928535060) (lf 1335435)) (node (lf 1368227) (lf 1008911880586788928) (lf 1368227) (lf 1368227)) (node (lf 47834460741651) (lf 7896161322331974303790) (lf 47834460741651) (lf 47834460741651)) (node (lf 16175194319) (lf 1062954527366152242) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885902347) (lf 3260771) (lf 107763280150566) (lf 2885902347)) (node (lf 26941189316623) (lf 9297843639466133225488) (lf 26941189316623) (lf 26941189316623)) (node (lf 1843415) (lf 8265105231896812109908) (lf 1843415) (lf 1843415)) (node (lf 1135041812513980628) (lf 1099000918718709842) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14161240211) (lf 1008895936393117712) (lf 13288128560) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 9298275985030361579536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827023) (lf 882810539720867852) (lf 1827023) (lf 1827023)) (node (lf 14020102025499227553884) (lf 8559955859918876213260) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14698111123) (lf 138551552344108) (lf 1099005864776204392) (lf 14698111123)) (node (lf 15369674949) (lf 981884780365135916) (lf 15369674949) (lf 15369674949)) (node (lf 16040911015) (lf 1062972118612672548) (lf 16040911015) (lf 16040911015)) (node (lf 3162371) (lf 828752501322055700) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 101166076002340) (lf 9463472261)) (node (lf 100617059360903) (lf 1080977173353726030) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929188018558074372242) (lf 9150666020136072118318) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13577312605488510992432) (lf 129757338861676) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9731940485) (lf 3506545) (lf 1062942977795948586) (lf 9731940485)) (node (lf 35737416622097) (lf 7600842263873569800208) (lf 35737416622097) (lf 35737416622097)) (node (lf 51133398278219) (lf 9298240000213807661152) (lf 51133398278219) (lf 51133398278219)) (node (lf 9150697582724241866934) (lf 9002641686692668473352) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237015) (lf 878304192119652376) (lf 1099005860212703280) (lf 1237015)) (node (lf 32439015923739) (lf 7600842268271616311320) (lf 32439015923739) (lf 32439015923739)) (node (lf 106994141370981130044981282) (lf 1004392886789505044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980484317) (lf 828755799320117260) (lf 16980484317) (lf 16980484317))) (node (node (lf 1810573) (lf 1008901980485607470) (lf 8117513256112264724548) (lf 1810573)) (node (lf 15637995717) (lf 1080969471201902636) (lf 15637995717) (lf 15637995717)) (node (lf 16175145189) (lf 1044940128051331110) (lf 16175145189) (lf 16175145189)) (node (lf 3375377) (lf 7453250299084138692628) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 8707664933691781955620) (lf 9597689991)) (node (lf 127555698213000) (lf 1080981571400237142) (lf 127555698213000) (lf 127555698213000)) (node (lf 14832804051) (lf 8043735281518988918842) (lf 14832804051) (lf 14832804051)) (node (lf 16577896691) (lf 1004413780866187334) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706439) (lf 3506557) (lf 8560172049193664806954) (lf 13892706439)) (node (lf 133603213631667) (lf 7084387473004291375120) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675162) (lf 1004400582565707784) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018101) (lf 8560054936911655288840) (lf 17249018101) (lf 17249018101))) (node (node (lf 1253401) (lf 1135014318682636312) (lf 129754318340146) (lf 1253401)) (node (lf 2072769) (lf 9150449835259330035736) (lf 2072769) (lf 2072769)) (node (lf 1876069) (lf 9932890132) (lf 1876069) (lf 1876069)) (node (lf 2056439) (lf 8560090967907697573900) (lf 2056439) (lf 2056439))) (node (node (lf 1826977) (lf 981891933365026870) (lf 115462277578826) (lf 1826977)) (node (lf 1053962173398212802) (lf 1117010363385823276) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943819) (lf 1062972119015325738) (lf 16040943819) (lf 16040943819)) (node (lf 3522847) (lf 7305712375291212873748) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9731907719) (lf 3359067) (lf 8707773020082839044132) (lf 9731907719)) (node (lf 8633913991695749628042) (lf 1117024662070427760) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134704470204565) (lf 8855401031261475225664) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131109) (lf 14093639762) (lf 8121131109) (lf 8121131109))) (node (node (lf 87970662170764) (lf 783715955024183312) (lf 1062947375842476080) (lf 87970662170764)) (node (lf 1499191) (lf 8043735258429244735504) (lf 1499191) (lf 1499191)) (node (lf 139103053766869) (lf 1098983321566609416) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599027) (lf 120955406614536) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268876937) (lf 117660831105068) (lf 990900782021443654) (lf 10268876937)) (node (lf 12953526433) (lf 819750793317302316) (lf 12953526433) (lf 12953526433)) (node (lf 15906676933) (lf 90166329212964) (lf 15906676933) (lf 15906676933)) (node (lf 8658034785) (lf 8117477196528920117260) (lf 8658034785) (lf 8658034785))) (node (node (lf 6510092321) (lf 981891933633462330) (lf 134155988795496) (lf 6510092321)) (node (lf 1495254456089526284) (lf 8855256906177794457646) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 139104396091627) (lf 127556167467056) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408175) (lf 8560172037099036901396) (lf 3408175) (lf 3408175)))))))
set_option maxRecDepth 524288 in
private def p38333 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x884967526f844649ba0bcc36f02f11fde02787f6a63b15dc34c531b8c42194a98cc167262f22443e8c8cd0fa14c560d281f0a62700ec1ce52bda57a0e72988c4790d354c3e2a6869890f7225c43d481d919a2072986c06703e14c2e310864ca15b08240804fb39f6642b2984c57f07494c1e2ff86010ab94c163b882ad03e14c0e03785a50775428606e80d9004d0e761c3839c9f6b14443c38526887f0e5421f4fb39f663ed422c90a09f6711442268fb2a6030dc406a923ea37f11448df51c188b211448e052ff8efe1454836841d10fe220447288db111a21dc29381c509094bb60ff92eca0db064437e841d09993e9e7d3906d1f42112c837452b8a2214aa97ec61d0c36157297dc36f029e0c7a97cc195004d4bde288877f0a4e1b1497ac891119723344654f8587d60fe47c252f3a03e47242279204a5e31d5c3af8740887f19bc21f50ad9f6e42b422790a29d3f35d474f844f1cb94bbe88e8fd9089e44da21fc121087d4bb628887870a4e4bae93b837aa5d30e4c2f3855ca5cf075c0f081888ff320b43fc52e580a20e92971c11708814b8628e851909754b7e28d851d08754b762d1859f0ee14b6e1008188a5b30b0c60b5089872a045c21f4fa7a1123e9c2238fa8a11311542279088a4e71e2c93952d7872a10fa96ac59100b616bc03d92d391561eee44587baa5a3031c15152cf8bce02d413e4f938eea19f438e42b586e20ad2115c21d0b0a08aa7c1c5650b5d3dde31486250ab909be10c809904dd0e0e3cd83829edb3db47bb8f7307d63e4a7bbcf6d1f060fa47bb52cd8aca0e72965c21d04860c8c1204f8387de3db67c18f7f07ea3db2964c3f107da471a963c219014609ba961c21d2585210e4458842a58b161434c47c991161f22961c04904554b062be873b0d314afe39e84710d354af642287cb905a1f2a388c54b0a9a1c4295dc5750b364a5295cc61706d20b0c06382a0a56f035407f52b58c2e17dc32052b38ef60de2294c5110f0614a2958c7f50fc14abe94a87890ee14ab61c8851f0a3a0eea955c20f25214aa6051826c901b234c40641038bf217d45f740fd8206076c07e52a781ae03ea952d2a50ae215b48e752a5a0e615a483a47b58f6a46ec2b792008f6b15a42b591bc8f63144443a88790f6a1ec444688630a52071c20452a38242110a185c36706154a863dc883e86fb0d8c1be4069872201a407083baa53f02ac1f0529d8336065c1f0529b8a3a0554013819503e14a6641787fd91ca1ff294bc1dd03da03ea429c85310bd4a5638086ff0ab94a4e106929181aa0402947c5df0c594a3605583e2a51744c41f59122a5130dac3ca832d07054a1e94391bb250246a2943d28707da0fac7c65287a3ca0fe47be4efd9dea3c0c1f58efca50b0dac1c1528387220834080806901ae0eea940c3f307d63dba20ac51f01c2105293fc0ab07c949f6383842f09bd49ee93d91bb07ee3e3293dc3f507f63dba93ccf8923f20fe48db5277906e225644b889486fb07fc1be52758dfa06441a352738c361dc2938c211070549be337812105d149b606a820d01f149ae32f855d0d621a72934c59500ba0eca933c22724cb01e4931c7e30f7323543dc52618c42194292fc83d114a0e7434085aea4bb1e2c3a0525b90ea23943e65259800a20f292bc73f0c1149561408226a4a70d440f848b1918a22c2928c1a903e105e635e815b064505be0bc816f03e1493e2ac85450749192632486470ee14936336870f05d5492e36886dd0ee149263ea8897119d491e0ed81d9056a1d9c192523f8c420ad2374c367028a1aac18686cd1032239446346d78dae1ba43b84655872648fa327c64f0eb2195291fc5e7016a0f8a089c113022207c2000c593000216bc3f5d23f0fd51056315841485670dc415952458a3e18ac20c524382aa07c2920c51f08291fce2bd858523991ebe3d787f2909f222c427485391ca22da423c8d310a51e862c39236800b1e844234001800a00042c98230a47f234c452485d917a21723fbc38f0fed1fd646987f4a47b0fbc88b486f82a207c23d4c7a910dd229e2c883b08f4b1e94453480f8f52203a424c7a5109148ee2bd85870b02472a3fbc58308fe0e92157c371055d1fb63f688d50fed48e646987eaa46f087411552358b2616ba919c8930f8722f43e1460d840602fc0e0415582aa056401346098c1a150c304523182ae054c013522f8a36035c06980270862137c26e85e307c548b60a6814b004d48ae381819b09bd48a606382bf01e5489e2fd80bb07fd489632885750ca542fe41188e511ad0dee1b1837a8f67185c3c18513018e07f4294888d11261ed43d9887f0f8622ec26780f107e61902350c11505d101fe03f8087004d1a6e35085450d353cf69118f3d052642fa911c28f051a0a047a2502b9e4e4134145902aa443087c1538276a43f424c82782911e693bbe7b380e91ddd48760cb819b07c9485690a918907f245c290ac3f307da45e20d8c199032e48520d3c75d0eb6069c0d881f0a437114c2239194a4330c4419d4227842a089a90bc21f0a9a0b7c1205213a426289448882c31355484e90989c5057e249290ac115004e1564175521385820b2c480521180ce01ac0f8520f85820b2c5654eb780960e9275aceb71d6a00ac0178f0e9d6b3adc76080351d693ade016803300723ada906c1ff06f1) (ReplayFast.packedGroup 6 0x4ae49e380f0a7ab1dec9d853d39ea63d341f48f4ea7a30fb488d46b58d6a1dc29e7c3d3279b186420353cb8cd21dc29e4c61905414f1e1458640a78b013491b53c38f4a1f8a9e0d3c107ee0fc488853c1a22e0fb489253bf818e185c3e35335a66a03c29dec7970a5d4eee2ee8278a7730a347a0486f8a3a21ba9dac77b27694ede3cc8652a76b0dec38f93b3918620c29d8c1fb058a02ec9bd53af826e04cc01353ad846a0c940f4923ea75709941a453218f36081c29781bf26414d6e3c6935aa753002442883b2a74f14ac98b816aa74b1e0c9949322a7470abc15a862504f94e863f48844a73f1ff43df539d811a08249c1939b83d206229ccc6fd272f0f4c267539586f24cf40b55393819e10229c8c70f09c54e3e310938d8b92194a9c5c20b06664a129c4c09126d14e1e0489292a70b05242435383811a082407c5381829e0c8a9a2c61526894dfe7978f4105023d429bec2bf018e4dee1bd934f01e10b8e38482e2a6f3034c08042e3833a0b8c1ab537787c64a1a9bac09125554dce9a18640a6e3068c27052678b92499a9b7c58104b54db604880fca6d71724327536981ae04029b3c2931e814d960c886fd06914d8e0c884cea6c3023c85643c781ae105c32983c702014d7e3bc84f70bf64d769949324a6b7081c284852ea6b3066c27053578c2a101a9aac1e301f54cfe37b84cea67707f430a88eda67e190245bc6f911da185c13288b70ffa208c99d82a08c8b068c38784e08c7f19143a3863ea6974d2c9a9c837112a14aa9a8c78506f54d3e3e28836a69b0354159534b8f0e0dea9a4c0d526654d1e93b9324a68b03242035343907223029a0c20f0a5d4cfe99b852aa67b1f5441b533b839a0d2299cc1bf01f94cde44a88bea66b217c3df53338c420aca998c62b05650a8e30c82a2a65f1ea442044cd8dee1332996c3ed20d54cae46188a2a6531c7c982c8c3111d4bfe91980f2a5a30dac1c152cd90861f6a3fcc7f90fb94b26885910307f23d2a95dc89d11194ad61dd83ce80c30814942405f80be01840f852b38f561f6a954c20b250949e60ea88a08f8f03c432087c7118149ce30f8416a4e3032407952678c3e194a92fc44d1f95495631082b0a48f048433782eaa45f15bc92f522981a248ba906c37126091ece27487b2a0db1aa497f48ef805e499a293c77f0a4d23b63bb92b491d749ec93c41b1844606c2474c51320d9239e1f992c891cb00c496648db8e0249ca46cc36925a1235610f92ba91a70d8c95948cd8baa4aa2462c7990ca122f60ee9246914f1e5c93848978712229a445c56724a90a861b482a084d70864135426d843209b21edc38b07b5221e0fd9228875b0e241d643b387120eca186c367061908ce10b82328463085c11842a386d20a8a187c367061d0c261b38308860f0d9c183434586ca0d12152c369054909a610c826885b7086c16d483b86c648321bcc36306f10dde1b1837686eb0d8c1ba4427871a109a1d7c389075d0ec61c483b088470e342114425871a1092267c513099d101e28b84068fb320ec3ec4839907620e2415c83b1055208641d88208f8f20ec3e341d5912e0752433c89710cd20b644b88868f8b225c3e247d5912e1f52004c82d0011202e416880a8fd320b43f447bd905a1ef23d5c88b0f5522ee45e88ba90cb22f44324873919a21ca40ac8cd102921e646688789187236c46c488191b6220242cc8db10b1209646d88249027236c40947fb91b61fea44ec8e511391eb647287ac90ff239443f487591ca21d242fc8e510bd208e47288229033239440c48b5916a230a0c9c8c5032521564628854900f2314403480591aa20123efc8d30fbd1e7e469879e90d7234c435475391d61d4a471c8ef0ea5228e4738752914323b43a9489f91d21d4a44ec8e30ea514fe44f853e9137227429f47df913614fa3eec8a30a7d1f6e450853e83ab1f740ea47d98fbe07523ebc7db03a91eb63ec81d483271f5c0c940098f5a00223d5c7ab00111e9e3d380088f471e8c004479f8f3e0022993c04f08fa0e921a3c365068d0d261b2834889a3144c26844cd8a261332242c5150909121e28a84868813145c2044429871a10a2992c5110a4d148e28885228a4b14442925309871e4c227dac1ff1f690e0e10883829d6f0e3c75b52e5871e4b92974c22125d14b8e1ca92e2a64707f4294437d8f0e0df2963c5d5258d4c8610692b6a53b0e4c94e529f87264a7a951c66f254549fe1c9927ea49b088c926527586ca49d2946c393251949a61c49268a49f012c927527d8a3649f291fc371247d48ae281922a8fe7161c3f942b186e20ac215bc371056d106628f841884ef088413b427b844209ea13cc22104f14c7e1c98eb689b7146c26d43a5871e0e921f3c39307cd0f861c983e087bf0e4c1ef46a184461a82209c51f0825104628f8410882f147c20b432186de0c82192c36f06490c9e1b7832688770e5421d435786da0d5a120c21f048109f6110827ca44302b491042e584460b92174c22305d1110e1ca8442887b0e5421e44958a3a125218fc36f063d0c8e1b7832285db088c17642e784460b9a175c22305d509fe110827e87770e441dd43e387260f8a1f2c39307c911061ca844089c7146c27144df8a36137a26ec51b09b9138628d84e0a43b0e4c90e452f8a3214ba981c39126054b7e1ca92dea59f)) (q (ReplayFast.packedGroup 6 0x3984676805b071207b43b684171a4e11141b883c908c211dc237847529ba3a1c73e8d5d1d023a4494f85910216196401685631cde12fc1f7842910e221b43de88490f4a01ec03c88970b5a16bc0b180c907ae10143be80090f8e0b0c4da54d799aa535c0225263a4c6089aa6fc2431c75535ea6d876d03da11bca6e84171d02535c1f88e6e9c2709dc6e64d5984f23732022d4db0eda07b41b7837125ca0e94005800d001e00a40278045009609042a5854d0b1616e46ac841707c535661b6836f05da537c6ac838b013635746768e611b22016c1b6836f05da085470980050f3e0ecc08581091c2f120c96b8e169c271edc3f080790176089c17785671c3935666ac8d8f05de384aa6fcd031a2e0bbc68354dd8eca0794230846f09bd536e1b7837129b316940378240a9af0dbc1b883df07c253562a594d3802a0902a68c5db24fd533e2bc9326875b16441d654cd89a649faa65c6370bf9530e2c194c2a9931f540b354c78cc61a5aa61c47b1d6d37161b6836f1b83048433782ec9b7f176c3014daf8af23ada6d3c8b10bf935de1b68371297135061b68371277533566e294c31a8235dca628cd50eca1d7496185851a1b06fc3a04cd59b4e530c6e08d411aee1db40f6875d03ba34341488daf049e094466a80f91b7e19340748637156553161b6836b06c1530e1b6836b06c23504a5f8d76a983199417354bfa95a07740f294bd8e7e0702a56c581258537166e2836d1a8235dc02687650eba0dac91b8581037a1d041b04dc59a8235dc6d5c04d04553506a568dab05de35046d782f11b8a0dbc1b581810dce0ceaa5dc5770d3952ae2bf94aaa97302a413b54b78d820ceaa5ac59100b60ecaa59c5911f0552c608b813ca95f160c23a94aaa95b0db41b782e7284619946a082f51b8952ae02283a4a9531cec1b054358c2e50d2a53c3650df22272a52c819105d4dee3c281fb05964deaa51c221043e0ac2a50c7992715527e3c885c70c994f2e33693caa93b1aac16b83088e3f1be438f549b9fda464c17a90608f670b0c3d954998f2e4d02a4bc68d0d2a3dda9e6c0cf279952563548147090d524e44a882d264a070c267542f83fa0324a17852aa923068c38784dea8431de4a10548f81a2034c013548da69e0deaa06c2112819522e3bc84eb2649522627483d323c14fa60fe93e8a90f1ab40a4830ca90b0834a3dc33528f5520e1ac93a2a903051c3548484a8ff2094451547d8ae60e72a3dc795250951d62958f5510422262081d47502062faaa3ccba31eab0514355830c9e633cc4149829120953cc67aa828f1e6151dea3b8f4b051e3caaa3bc293052240fa89ecf69051a4192847d08f227a0a347ca5475820617ec65f54738cf64bdaa38c81d060d51be2fb8722a8db056c24a546b8dee4d72a34c1f902d5519e35486c8a8cb05140a38b9ca35b0514a2f411f9eda239c8d683f923d5046e08f811b03e1518e37c935ea8c317e42fa8bf4a8bf1dfc9d3c1f9274d51760fb88d2a8b70dbc19488a6a8b30db40cc81f0a7b7485c9ed54578f0617dc37b84eb0e3d515631580e1082d0efe1e083bf04b550460a49410a8a709949b25451835e044aa27c34906f62094418544d81525122a25c203271151262ee827aa88f4a64150544184f602b405480fea873199434e5403a46603c2390c1490d5a075440f830a87071c841c194392882500aa22c57d0d31510e02c8232a80717d43898bc10c1202eca01544189ee323427c84a918f1504e3159412a8731c841c19438a87b0abc0f4832687070d641c1943ca87f0b9c2a292c2a87b17d4389860922614e962f2827c870717d4164838309ee13e45f684a917ad0e0e164836b0eee4e941c18bb10df20ca4199871f174a2cd446e82d7028a207418586ad093e2f7a9d2c2c917622fb437c93a48e4332441ac872109ee13e465e84a9194d500e7ab81bf22711c86632943d06d60e0c389860917e217ec1948c5705ae1e6c37c938b16f20514a1f871f0e421d14342830b194e206c283882522ce49d4a018cb8a87f237440e830b0d5a127c659543d98ca1be465e81fd26be2fc2a1dc1cb069150e61648bc0a86f1bdc38f543585861902926c75f249a0c8aa19c2af04e248c2a18c2dd214150be203942d90ca224aa15c195026a0702a14c2d721e9509e16b9274a84b13d40fc9420a83f0524a0f5423822a0b92a10d325260b4c1438e541f8a2a0d9435682d7283b0c2ca0dc82111c54d763bc935ca83308dc15a5417a1420ad2a0ac39507261372a09c0e105695046356830aa81f1054967933090d31f64434540d8f3614baa05c329250a1d5c3ac9406a8131e9444d5405846a0ac415787672809501e11a82b5280b07a4192540385ce0b9408e927ca6630384998540180e608b42d4825ea7ff024408053bd840e4ef29fec0b504f54fee0259308a7f34c1499253f783c60402945d28b22254fd62a193f38aa61a729b8c27b04ee179c9b853f180864fbe2c09236a7db21e44485335a66a101a927d0112402116422891bb23e6493c24f843aa7d7220444753e9819203c29d0d3a107394efe2fa93bea7cf1e5c9c653e580e60f3a9f1c5c90c3e4eda9f0c875111a14aa9efc09101f14a6e05f929aa7bb06540cb8026a7b70c6c17453d9910221829ebc52b262e05b29e3c5830d394ae630b80c7111a224c3fe87c31176) (q (ReplayFast.packedGroup 6 0x113c3b2836d0ede1d741b881bf24563664240874129a2363c25f8c5f184209945e8446786da0dbc74382e70a8a119c9618d3888cf0db41b782e70a8a39e423392c31a05119e1b6836f05ca0b9c2a2855306e2007413f86570f92119c66492c31a3d332622c92c3070e002410b8d1b1a22093c12885d3199234c4472859325991f263e48d3506da0dbca1f47c99cf21f22670d23904611f261b6836b297e0d82233c04508ce15bc2b48d891a3e52b472b4467808a3a042b58e871b4234e4a568eae808b0b5402285730ae233c2022ce6f1cf2395402284671d0e34e2233ce551cf239bc02282f51a050116233804505ea3a1c7554045808a0bd43768ce0808b37143e48445089e115422c8e9d1d2e15dc33280448f931f2417a8ce186da0dbc72047c985ea38a4743803d1c0a33843e48227050235dc6f047c98fce1f240984ce186de0dac0af833a88cf0db41b782e71b8a358c7438d73089a351c2a984671a8a00f41408ce09c5304147144ea58e7e182a720d4c11c813a4602c82669d0f0db41b794c09d030b546784e7986da0dbca11446786da0dc42334e6f86da0dbca118e551b8a0db41b78e6f1ac639e422694c11ae539e601e836d06de0dc417282e7003a154c13f8d45073a21143f4888b1a8d39be72a803d0012164c6e2836d06de0dc417a82e505ce041400e86570aa6199413f8d391bc23a742278e6f11163812737c3870012085c3f0886b0fbe10a42e985d5097a3abca688e789cab0b541b6836f284633c471ec2f51aa538de14982269c5b22942d64cd585760b1460a421b8b2216b2004ccd504360022714c10b06da0dbc6e282ed0cca3a726e7c03d19c34e84113426780620e7495080788437092c71a400980123354133821a99a317543fc92c684cf537c72a82431c52090ca6d836f06e2099c67080311b9e38b4668805b00f2039406080150482150491b4e318a824b0a6e7c03129b6090c0248cd19c5a37a468d805b19a133861228ce084cf0914133803104863382133c7bd115a39bc12294db1d02090c1338e2d1c7a16442d6862f0c12181c39c85db1c6e0fa47184675801648da133c7bd108a0e7496188ad070e0db40f681dd06e203e47208ce11c5a373c6f48d1b0b2252cc10c828301d219d45528aa104ce1f72740d4db0b02090c71ece3d1c5a164499a4e7d8a96182a737c36d06de0dc413c94d504ed39567378e550ad63aa42b78d591d5539be2b282431c51086e004821b1cde159c2b28d889cdf39542b98d9a8437002410d8cd49cd720743eb4e618eda1d743294e138afa1a5c707c5530c0537e60a394671b9b49240b34dc985960b0c6064d8b8bb64a326c2c57d0e721a5a343c4d30875086e343821a99d31cec34d4cd980b601ea668c0e900f122d630188418aa61a62343c36d06d635743438cd92952396a343cd5d29b60dbc1b58ce91b1636046c2824919a200c402d8d591b42196ca6287130e7e3664229839d108a21043de88b500f61a1c6c8c15f296d33a61b6836b19d2364417794a91ae606f40dc8ea507ee34e26c8cd5d1c4635661b6836b295133a601e8d5d29b60bc47078e1d1bca33a43f387e310861e941ce8681296533a64458d411b99086e10d8d5d19b233a46cd82f11c3933a66c88d5d29b60bc401e8e0f1c3e3724113828f1bc933666c4889785e2382a10dc21b19b2536c1b6837119d233c46ae8d811c3e00f444b854b1b92089c1448d589b9316443f187a50b5a18dc6f24897807a0db41b78371048200540318cdd112e089c1448e129abb0db41b7837119f70b9c172854d19eb005c1204cf186da0dbc72d94c11c1533a61b6836f1c1e53047354cd986da0dbc75594c11c39086e10d8e8688cf02a413f421b9cfa119c10d8ce5049238a210dc21b19f6092471e421b87d633a4730821b0ba63a4210dc3eb19d2086c32b865d19b133a601e8ce91d02357266cce61007a0dbc1b88dc919b233c414482270fce210c1ce83f507f2111467a8e6f1991372601e8ce906de0dc403182410a96372411387e30f4a16b431b8df907ea0fe46fd94cd1a254cd62bc8de8843700f41c38ce904360db43ee87e9044e0a2474092cf1d23373c1248cd899d3536c1b783710b161644120806319d13a063b2836d0eda0dbc1b88dc90a9617a4120801504ed37261b68371051e0a2413c8dc888cf39f4a6d836f06e236246688d8b1b42367403185911afa090431b854d0b5a229423383eb1b1d119e1c3821b1cc235ec2e984670fbd39f603994db079d119e32e8d9706de0dc41fa83f91b32341c2338e6f89a602ac22083e5002e152c120489780620fe41f5859100b61f843f387e3000a1eec3d2889700f601e42d681f5019218dc31893349cc30db41b88e178bce02d413f4d5d844e1f8c6f987a50af318dc2d6400999aa536c1b6836f06e200242a0855f0a8615142c385790b0615fc1208055002a005c031827f05da35741cf8e171cd63aac7118da11d5e37841c48591043600bc2e98289044e1f8400287df0766197424192d71d39385e1b6836f05da0dc413f8e611c1e360470e8dcd1c3e0e242c88215005e174c14482270fc200143ef83b30cb2385a730c2f11b21357667f8cd105e23372693d4090b5d33b62e987de936b003c1d240458e7a1a5a004ccd5008a535c1e5800890e31ea442647b383221bf43d94009a9b6) (ReplayFast.packedGroup 6 0x34163b1826f037a3412676c8a5000a49a261bc2190ac233b23b1c7630eb6355c6ad946d1ab6355c1378c371b5634640dc8d3a9a33346438b81b91a6d34660dc8d2e99ef0ba41ab4c379ab6355c61b4cbb82ce4cf41bc4c378ed61d6c3268e8b186e37ac65d86371c7d32ee71c85190a3632ec2748cbe986f0134115876b03de090c9e282b50abe150c2a28587049e346461b8ea31bfa3a9c6de8e5319ee3a6431b8059089a2fcc62082bb04cd30de0f7876b056a146428d851f07be35ac61b8d7109d2040a6b8ce77097e3a6a61bcbe919760af461b4d6b9bea0fbc7014d5b9aae09bc28d851f1a0a35c46b5929f07de356a6abc26f283a52b4682442188c63452137cd572782355c137842125aa532c2378e58a997538472c52d584de10841fd8d6a9cb30fe46aa442184de355c21083f91c99377e6eb93031b49372e3408ca89b3f00ac96a426f9aae35c41378d9f0a36147c1ef85432789108623b94e084df355c7458e591b9610846b88d4b04de53b474d4d4b8a3a147c2c985912a2109be6a594e91bbe159c10a851b0a3e09bc2e683de9a9753a46ef80350ace1f84113426f871a1fd43ef826f0cba196419e8e212a023aca210c4211a96355c210851b0a3e0f7c2a183fb07f237f49938dee9b97355ca7484211b95377e14982871bbd39669e08d568843355c9e08e8b25ca1f8c3d285671aae10846a185791ae110863b5875b0c9a3a2ca65842129c2545475183f71cb154561fc83fb1ca5108697287e1051a00d410a851d0a36147ca7683e107be025400a85cd0a964ab4a8a863717ba2f945e4899107f63a642108e66aa2b1fa42b382151d463a6c73483f7071a164472c87dd08fe196475954cb9d1611cc97287e511620a342b385190a36147c28683df0e261734a658e8ea5cb00d42b3828d044d39d62c392e49aaf39d40de8d56aa27159c11355119cd24c0c6e1550f8bba09f26c6c5930b2235e66bc93031b19540e1c6844d11c94d5628c851b08f653e273acd571ab639d4237935507e635c273ac3ed1aa9355e73a95029a87147428f85930b22350c9818d569ceb39d41f88e72aa17147428f85930b2236dc9818e5e90d321a4203442188420eac3cf54c9a992205aa83c51d0a3e164c2c88db39b664c0c7224e6d8a3a147c6e393031cd9346628e851b1a3139d6a858e7508ee541aa85ce752a16541ca86c04f2611542e1f98ea2aa13147428f85930b2236f49818e66aa0f0fb472955058bba181299bd3370c81540e6ad83f11ad5540633294ff822a0baaa7ec58529f7010c91b54f98e7a14321d8c05d0b2a0ec296fc43d25be005c2a692aca9ef07e43bf932525ea1b32a7ac4730a1953ce0a381f90ef253c698c932480cb019495649b58a8a26d273ec5411cf953be2bf9326a9db147428d851f07c20f7c00e8553088553ae00a92caa9d3146c28f94e7816a179c1f354e58cca0baaa71c10b257b4af409854e18a36147c1f083df001a150c1d254df8e8e4c92065c0cb019a1e7aa6ec8cb0d99535e9d9871aa97f5074a5f54d58b0a4b0aa5fd4ad038152ce28e851b1a1d52a6193833aa8db36ac3a05447809e11dc09e544396ee19f45ba53c9819e4f22a1fc0cf0c32511a9e9d3370c854cd637e947f284d48d63c283769a674ecc38e4d2d805603a4146926300f934962a9860a9a370a741184d19822e110a685cd0b1a65345633192de9a1f0e549514d0ba87e15949e993c1107a211441f9335247221ac3de87a51a5e48d4a2186c11a3a341468c8d3b1a1e0bd46854d0f849e090c68a8ccb1a1e164c02c8d078b5a341c03c4d198a36147c39d92c1257e1a6c2a986630cca34bc2228d2d1a32346c25f83df1a49348e69193031a1d510e2399354a87f00f401d8d0b1a0a50762c093c4a7a74f0499a8d2f26aa1114239839d007634129e0c51b0a3e4e862ed83dea6ab146428d873f0a1948d62b2851d0a3e52cc6919303246a343a99ac3e907ee3492971c7790e454a869e093d2a49313dc36492f526490cde105833725093b3610f821d04b13b0e28884f50cf6149c757d2f50d913aa619783249d3b075c9aa4e9780ba08c2740c6ab283939e641283469cdf39bc17882f31d8139be76182f51d9939562ee8e4090e321c42114e41869609f2714c70309b5388e2ee860a9c3f17743034e1b8bb60f8a6f0c5e707c904369e18226812f0e3408680970f3d37160c28da182ee07c26cec19b0a1936662868d978336138a6c7c59300b208c26c0c5ed0b5935ee2c8805b076135ce2c994429acf16442d74d4d86220ba269cc6bd28d934d611882d10fdf201c3f74d0389a64b8a3e4c7c9008a340c3e48d73008a34d46ac8d389a8b1e041bc8d3d98be1b2269ccd3d1a8934d60df8d391a6a35346b34d738f92011470582ef1aa5345e00e80c09a07345c1778d029adf1eb44174d638dce4afa6a6c3f51add35166a682f51c4534f617882ef1ae534e66b782ef1c3d346e0878d1a9a6b0bbc1fa8e1a9a3719742144d118bb6182a683c2c3046133c6373869c99931b9c34d4c5f90722342610c83906f51f260228d811b12341c1b6836b06c206e40df8d3d1842367439d87c898430fd46cc47c985e636823d7c73d0d351dbe2a185530d2d119e3d78844808b01142338d071b8a0db41b7837106d60b94a1182e7003a154c332827f1af60d846cb8d891a7a)))) (q (q (ReplayFast.packedGroup 6 0x3e0e0c893988a4f14442934e65851639926ddc7992509055e0ab8dba9d5300bca894ea7829e3aa2472c38711c9233610c88cc914f0dac453483b8f0e20ea68cc1251a313a8e06b92729d37146c9154e998b5a16442c990a7214a0f041f6909e9cf703240fd88d3269e03b273bc223044239b61b08e6983320d5a733c5872585399604c8e5f8ba609b272cc4d307c9394e9d182769c8301040bf813c9c73165c2cc8770885714042154e2f8d560c2a708c2570af6097a707c4fd277937c605480a50565378e992942d081110ae2158ddf8336137a6ebc7670ec219c497e41e183c207640e043e78bbe0f9a6e1c5d70aea15726ddc23b064936de15f8375253223626dac20301a607c26d9c593046136a66d48dad85de0bd48b04da9a0260bc47f04da59b4a0bc417790049b4b3f7c17a91529b47368c8b682f51fc9368e17882ef204536369e582ea9b07147c06b81f08c1b0784306494d83ee059a4a5c94b129a15726bcc1f503f22c5a6b5c2d705f1352e329825b0c3a09026a1d4ad0c9d34be806908105ea47ea696c6230ab9348e16180c728064c8a306c2030382183405e922c9a2b17dc3bb86409a17032430a840889ab13541f24cf1815209f266bc7590ec21d0219bc795066d331e100939d011a02fc05e8cc5a45a06223e5c1fd29151d8e16382cb15611b0e3bf94668c6b26d421e458d9cf653a46f1458b8efe07e49f094808a7b0bd41798d828a77232c36445398cca1a62264c34b0645131e2be92c10e76383a260c58519e110866d182ef1c4d04c642787e6818b031426081310aca14e4028855f074a04c42b18e6d0aca14ea098c131018a130426483bd1b6904c606284c10a7a147c28e93030a72131c0988420898f52b49e08d2307da36da098c51f0a3a14f49818539070e131c222813119ae239441f87a500ca15e46d4453d9b6a031426484c0898f031426084c71b6a13261218e2e898f16a406284c10ec604c466b853d1b760e342638e6d0b0a13242c6800b00a24ab429c854d11ca20fc3d2858b0d39163606284c10b521d8c2638e6d0b0a132429e8dbb071a04c466b802d074a14e44728845107e1ef43d2858b25c2057c34e854d1c71162e03286c11f05132629e8dbb089e1322263c53d1b7616a406284c10ec6114429e84c71b7514f628e851b25bd131e2d480c509821d8c263813119ae00b41c6853d0d824b840af83bd0a723844472453d8262335c03285af1156210c47284c9877a14e2260c51d0a3e35e2062c0c51cda13240988cd700ca16a429e842105e20bd42608d0b1c5d14f601785670af20a3c287c8ad0fd2544a210c51d0a3e5442062c0c508423582264c51d0a3e37c49818da8884335ac71740c5884236ec062844f089614e41de850e818b031417784c0818b04c466b8e2f0dce10846dd838d0ace019428e851f0cca03140af8e650a72239441f87a5258213249818df10af239a2062ce2f0cca1b9c28e851f09924c0c062453b88ea14e2264c6652582159c0328da91b8615e49e184c8818b04c466b802f0ace36d46f880c5062234b42a582e71a4634bc19e834b1cbe375c445828125624b1a210c53b084239b229dc51d0a360e5495182f1098114e628e851f1b65143e72293551ccd131e0858109098e36ec33784c0899336d40988cd7005e159ca898e370512348c6d280a9069609f4175854b002e4ab2098c3c50261131e28e851b020a042c2218dba813b0c4435040658b16164c2c8809d19ae38bc0328e40826336d41248e2e818b1dac0f78db506220ba4173801706960acc120409d8b22164c2d48e530b22164c04e8e6d198e541c018853108b20bcc1ce88450f961304a598dbb018a042c09840c58b26164404e8e6d05e61304a598dbb198e541c018853108b20e7441e886b0a72049c21481630b22164c6639507013a39b422c8127018a33140b0850f0b1e14e40188531073a20f443582f3098252cc6dd8427090e21f43ec8879107e1e942c684c70992542c44f93c10d86352c31a85b08983147428f8dac818b00c4298839d107a14ec29e80570f3e0314133409d9b1a16442c98cc72a0e00c4662858f0a6214e429d853d0a3a143c28f8d6b1a863454222847108c60e74a848dbb107a042c4358427085212fc260950b29d239640b18161090e21f43ec80570f3e02746ef4e598b26164468a84631b7611146c68d6b1a86042c6639507006214c495e4d158b22164c6c68d6b1a861b9c6639507006214c428c851d1a2a12ec6dd815f089e538a708c8450f9604c26c6c5910b2638ba663c5910b2638bc72c83bd0b22164c6c68e6d08ea1b9c2c1869d0cca38441778cc69b1b16442c982f5198f331c6c64e658a32147423a86e7097539662c885930b52394e1378d610372348a663c2431b69331628e851f198e4c0c6624e41849236d26d6ce11260636b26ddc51d0a3e36ec9818e649c734ab402a807a99af147428f8ceb2606335a717c51d0a3e38bc9818db09a47147428f8d229a1735840c08d0a9a4348e43db4d0b9ac204540dc8d6104de342ca238d209c07154c2a2860a9bfb01642d787eb046137d60548e409b1b147428f8d8c9b7b02a413d4d6b8dce35aa6b8c7bd10a135ae0c0847925c1356e6858d209aaf0c441734d3788ea4fea697c51b0a3e02ac1f34d05a81216b23b1cd05037e1d8a68cc7630376) (q (ReplayFast.packedGroup 6 0x2ccc0fa858521c348ec87087752a71438636488cf112a1f54295816717d604bc33bc4a917a90ece1688229049e090c31b85430a822efc8518bf107662ccc1978ba30d5619dc458c2091d3a54aca9448a983fe4d4a33bc78106c618dc4c689910abe183c55982bf03f62e3c1bc862b106e20bc5e488670a2e19dc44e46f387e6101a33bc5cf019218dc20485910af2229445487df11621bcc2fe43b385a218dc2c2824f177e428c11482430766183607e85470a8615043b0876b0eb254ac31680d71a1a18321d9c6370b0e161412790a317e21e040fb8379106e219c41988cb0abe1d843ac860f15660afc5c7862b17920ecca9f86769bfb37f45f9467781923bec1f584068767032431b898d132201d420384090ba216442bc88a5000a1f7c1d9867728cd428e198833917462ccc0a284b517d620ec41987d1129a04bc96f4d35a146164c02c8d3505360a746de90e0a16312d45f5502181fa2aca168c57b05a24674127916b204242c407e50218af6093c784858524162acc0748f95247640845f8523b8ec21d64a9f5021867212bc59981b917aa04bc810516ba2d6093c91d94e184063a7291dd16b216315ec1278f09048642c402c8585241648ec072855f04ce11640dc9020a2d715ec1278f09048642c402c8585241648ec2a2855f22d63e5407494e1066a550455a54e1a4162a9ca7093552a831a0413354e18f0a0cc419c8aa3150e05140fb837910661f44a70894ca2d7482caa0832903724084aa182f322d5550e1ac82e6aa83482c3b087592a82550c9aa55458ec21d64aa1c6810cfa18ec6fe951caa83482c0dc902108b212bc31dcaab05962eda168c63b05a216142bd87670eb21bbc5f88761234254fe33e868117e62f546fec50b0e810b4631d824f1bfa0b4407e4e9d9d3a54f60f480f885a318ec6fe8541049e150c168837f2a434a4ca9442d18c7637f42a0824f0486150c3b382d12a4a18b406b9520aa4b0354a37810119e20d2c0ec820929510b465df8585049e1d843ac86c106620b4431580d72a4a04043a0820f09ca2faca9dcfb524ee20ea9a9c78726a620ea168c0e50a86157c2a0862d05360b4440588ad0b614b4e96980789bfb37f4559824f2a6154e61af8bf2aa6f19f4340852b17e62f545f595278a0a1d026fecdfd17e216140df8cd72a4e19f45f94dfd9bfa0cd45df4dfd9566093ca98855f15660afc121824f0b0a1b046fe81bf19ae2fcc34292deaa0f4a348f2463b8c7646429edc20d25094d565e0927b85962ad25f0c2a90ec21dac3ac876706c206640d99355241918ee12793db17c203f41948333066a093c121863b0b0a183c93d84e52a0e54d4a988aa115462a1c1b486ab24021a0433e8aab156e141427f835b15622abc552851103f24c9437e92baaa6b2ad4a99c2c31721541e2c285870a8a0a6ca83952d0cfa54c45518ab706b62a9417382d722bd54b61b9835f2a5954c67c680e91e0549ee2c3927b23f154b65fa838315692f869ed8333066a0dcc5f0837f049e090ca8cc5430a825464a94d3690c5954662a1946f06b233c2a85cbd90cfa2f5a5f0c585037206fc66b952717c254b455b4be18b0a161c66b95272a522cdc5fa868117b21204254849908362fbc2c58be0a7b7093c12185850b0e150c9ed950b01fa5462a97c0d525a954663b087592a460a6c31595072a3e0b2c55a867d0d025474a8c8aaaaa3f548c31587610eb22f0433e86812a3a2edca8cc74109fe5462a85c24f048603f42c287590b0e150c3b09523053618aca83950b2a3a1d04281951987be4a1a9edc24f048616142c3855f2a32547c072920127b60b045e08681237642ac7488f02a7b703949ed460d86c202f4306552b8a8e150c3b5946f01aa33c4054860d837206fc0d994592462183419d551f8b0a547ca93952b2a5b19f455a552b859654a633e8382aa4f161490055198b0a150c2a087610eb20cc4a8c862d2a463434a92c5450a861db43b08361033206cc6c180bd04f64d569aa8356aa47548c16182c1154d548e5c182cb154154662c2824f2a32547c06a952183660402a8fc7610eb23434a8ecbc32a370b2c55b55198abe1614121824f0d820a6c6fe81b32522542aa8bc11b08855456278951187a647aaa85c4af2a120b2c3428aaaaa131a145db4dfda16a3c342c98dfcaa0f473c85a8f991e1a03a4991550182b608d4192507d846a3a9a74ec5430a821db474e80f91b060354316506f8d561b32834d07d20de0fbc834507d87d60fd483e54ed8d56506aa74d2f50a55538622c8266a99717d45e1546f81aa0abaa36c893117618f2a35cc930cfa3242a12c2bf171d5066a048c91057230faa04c2c7057a305aa01c0d527c3080c08053dba3763c0c99190aaa7af02a406053cf90324af29ccc6850d022fd29bed1cf23de0fb47cc535582320ba29a7c3cb0b114c8e0188d2180b2363c6908078a5c300fc06052df895e2f5296ac20301f14b1e44e92bd918e1b22683c059107a211441f92390f7a1e94683522f855209e2914c387245d33460f1922887170e2c66847218a2a1c8295cc1f927ad4a8e06e9418a5330b2495c4db783f636da761c7751d8515e62b08578a45713aca35508f80d64f6a798cf31211d45b63bb946ea2a71de4a1250a583f64df26e1c5971b85348e0fe8d229c6f00d471b50058aca4c4a7efc0cf279d) (ReplayFast.packedGroup 6 0x1db4307825b045a53845f89521065e07cc3168b8f048236dc0358067156608249c181a91b0507ce1978ba304b608b45df876d0ec21dac15682a92a5607cc0fd8ab3270606a46d0552b8d562efc3c0837910662074184949d05aa39a45d75521845a2efc2a185410c1e0cec11a862d171e36dc559951981ae4f82a70cbbf06722ccc0fb86930b120e7c25a8bd517d613cc3c3934710751a4e339868f0d262fcc5ea945d025e20cc40a82fca9bb16a436654a5828a4e9aa3cc5430a825482036c06d2746494c15742318fda08c29a9c7f1109e49a23f7c2310fde0b32955c6e70b1147162e180e71e1543c625b84b50675438654382c316413d7e5bf82c315453c2e84286372105128e2518bb89df3548c0468ee9964e0b045904ecf80b6099a69acd3517813b267aa8e9da94a0de269ac2c1172122c63ea88670812071c0b347f3841e150c2a092ab2a5118360168ece8767231c468881910720c340e2837885a30d4405893a282c30d4413e40e78eb2039c0b080610b0a150c2a0837f066a2fc41278333065254845998ab303ea2e8c0a286ab21c1058607383b30af616143b087590ece2efc0b086ef17e21e048cf867d0c1a2fcc5f5874103fe20ec272934682c3039c1d98bbf0b0a05845f88243049e08a41688b33065e2e8c3558bbf17e2150c2a087f311622aca3f9c78103f618e61bc94dd10650b465f88bbf0f0207dc1bc883311960b42306c7610eb254e2250c1f726a50b4691d86ce82c315ec2c383311746058419c8b3282c307dc0b0935317d505860a281f7095612845ea8bdd025e1ab44a687cd0f9e1f4443a88131066121417e88d3089210742268bf317ca13ec8e240e781ce0ecc2bd918e81cf0b441d9860d02c2039a2e7c76d0ed60ba4173834d023207c20b0c37f049e090c075d5191d39039e194824f0af616142c380e71e163be42a28f5f0372550c76482f31dd1039e19a8333065254b431c8161150e2c8c16180e701d61aac590862b165216143b087590c1e1b34467889510ce14ac2038b310b9e1a0433e8b2b2a4e2cda2e7c3eb0fe5058619a83292a5a18e42bd85850a8a173c0b04095812a0f8a0b0d479119e231c46488950faa2064409816105fa1a0433e8d3501d63f961af8ab69a6b14ac0b38147028a2e745d08497173505860b08d3501d22a8ca958e2e9a6b04947cb8d350cfa0bcc1738e2f06b62e9a2e7c57b0a8a183c0dc95431fca53842a18dbd0c7215ec2c29479119e231c44a87d5103214ac2e782c3154605143748e2f02ce0a7417990f08b9f173c55054e18af63f94307829b0c5653827f2c0eb02c62a8c7f2952b85ae0d6455254e186e618e4a3c88cf112a1f54433852b0b9e23ec47b8aa3059a2aa40a286e91006059c02c9239005a049c11880cb0b2a10222e7d479119e1f54463807500ee173c5d084a9093e2e6c5ce8ead8d0204bc6fc45cf903215ec2c285430abe0d9c35581450dd2059c7178217025e049c17982d70fe63ab41c3839d113a20f42e787f50f3e09ac04a90f106b209f2a3cc6cd0d9e1aa43558681173a12645cd460d8766093c2bd860d1e013d7e1fc8eba9d23035c856460d9ebe161416883b30486093c1148e910d8218327afc58505a20ecc74886390af6161c2a18f5f29c20b2c54382cb28f207fc25b8ab0a9c32a9c59380eb065e2e5c35594e0aa3f02a415754e18d9a233c44a852b096e2ef27afcf5f03ee51e61bc883311960b2c9a986cf0d9a2ac434086a90c76125c5564f5f8d822a9c0748f5f2a3e3e5a7afc1b91ebe55148114f5f825e18ec24c84a9037e2ee45de84810836162a748c229049e090c31c85431ebe51e419c8e91164e0b04590946f2a5633c4a70552b86ba17d459b547997820b045c890b3aa5654ba748c24f04861614198947903ee0de49a988330fa220748598e9102cd42ce0a38145173a12845d04e91825e3a4417990b3095612845cd9411179d42ce5d08bd32822126c5ed4e9181ca15ec2c2855f0fe63a448595479a8f25382a65d3190a5551e60df8cd729953d7e9aa833106723d7c8b5cb2705962a1a7afcf5f154e2a8c0fb935306f20514558883309561f4455590db825e059a7afc2cb01d62e5c0a284b5095e2ef45db8f1f8a5604bc98c4d359f2e3c7c1798f5e87670b442bd85850eb21d9c31b83b30dde2fc469a916b166618dc86d80931de545ae2c286370af61d9c3ac86ef17e234d476b87590c6e1d843b3878103ee0de44198815119654fc77982f7048a0b541908ba30d561b2276dc22d046a51e269ac0731c2208b431b87591a6a2ccc9c58edb177d436e34084b117a93b6e59984b711522faa69ac7591a6a3b5e0308bbe9a6b1d843ac878103ee0de44198837102a207446588951eaa2e8ca9b82f705aa519c0bc8bdc916712645ee43b385a218dc2c285870a86157c3b087590486093c1d9837306fe0cd4199832917e22ccc8b580e51d3a0b4c40588ad116634d476b86810cfa2f545f985fd0e820d6c2e885d309fe33c493f8eda9daf3b5c7dbc5930b5934d631b837305a6202c45988ad1012210c2a1855f0ec21d6469a86810cfa2f544728bf30bfa1d041ad85d10ba613fc678927f21b534d631b85430abe34d447285ad07ea04bc2c990af03763eda8b5c63716662e8c0a286ab22d554e6340867d17aa549c5f952df86b22eba8b5c6371566))) (q (ReplayFast.packedGroup 6 0x39c2e1840e8f631ec416382c9057a2af2207c2610b0e38441e785850a8a150c2a08f2517c218b43d8840f27c12f863b08759046a34345f04f25a32218dc8c74da19e4a3cca036c06d079a01b40488da0a0ab07dc9ca4db380ba36ca7d1d0791f460bcc82a552998820aec58e438387062c6a6d0c06d049e039c2a195291b41549e05580c09b43039c036824f1b425382a18cb1b058a32426d0c06d01ce093c78587b1011609240d98da105a2024c2a38543067650c4a934da1849e3682a95c0d9018154a61ac9526a9c342141488f2ea0ff10742c5507383460d5a81cd06920fe41cc1f4908c80db01b4a7080e69e6740e41418f32a9c3170ca705527a10a34841488cf11e5d53862a194e104b55486060951f81b2547a3f5c5931b1e1fac2d64f2585220a147924ed39cde3b4aa70d0851a420a441548dbd1e5d53262c483cf0dce4c0c253833a9d931e040fb8ec89a4342141429032819b07dc31c406d819a3484066806d0a861504a95406d894a01b2a3ccc7711523282036c57b0b0e150c2a083cf0486080c03695289daf1d843ac9526961f1a4c09794c890fb051c0a28c50902f19f4757852a87cf32446458c7703fa1dfc340852b1122205446586930d862d742538c7e831b19f4a3340cd819a15ec2c380e70a820f3c1d38b0f06fe063425a84b7093e12a412183291dae538440b82bb16362c2458181470d520f9a40bcc3f17fe30b461281450d560f9e349848710f6205a0c6cb0f06fe161c2bd83cf074e16143ac824304524e2c194833507ce18ac1da94e1031a2c6c5848ad9028e1aa4243887d10420d6471782d715c90f9e1b985430a821db43b5862d05a201b424c8491091207c415580d906be0f9c58a8b1b15362c0c56c8b1d1dc707e4a3c43e787060f9c6e58ee301d206fc7c74ee39e1a0a147714dcb8cfa372a1f3c76109be0f9c06080bb1ed951e63558ec2961f161c2bd83cf0b0a15043d88243161e081c76b4b0f8f6218ac1d3860f161e4e1458a8af5163620ec3c3953b106613944658cd7163a19f427a9467160612645845385858a322c6368c9103fa03243bf8409285a14aa587c7b105a218ac2a285410ec21294257806d0776005c0db81af25ae335c26f8b0f28f20b1463b938519250b460f182d1055d0e0e1c18cc28f4f19f43ba80c90a2e07d436488cf118e1f5443381d5294e22740b3816b080e041c05086f7025601d40c9c1930f4d538654d82bb168950ce1a682eaa86350c40f49432a8631db43b5876703e250c4193547996062c749c2c68525e52c3e9c282c516062c3c2778b1ca70b31dc64384ef192534861bf947899ab322c15c8c3881d707e4075418d857630fc5ff8b45031a30e23d8ccd515ea0ae4564418d83fa03ae35581450efe3482066c57b0b0a161c073875905920af412194e10f620dfc9c5832901d603340c685411daf0f3c24f806c819b0af4164857b0b0a161c066818d959606341af8acc9a4314ac44881278fa22074465812695fb1be4a0f492b805a3482066c62b0af616142c385410c1e0f3c1d3806d09320b240668a9d15261a04493d1ff0c6e4802066c2bd059203340c6892680db18ac3b6876b077601a400a806c924f1df4493835f1631249e0fc852b11221f4440a881d11961a4c56981450d56049e717816705e61b22066cadb162e249c4958afd1af205143c1852b274e224444687d110be059c20481270256033406587b700f11fce31b91ba8f63039ca7082430af616142c387b10fe60af416482c70ec21d6457b818d15f214243a047b181ce538412182bd05920b1c2bd85850b0e150c2a09521065e1ec476b82092a511ec63b087590c1e2af457b8ad115e618ac3be818d0d562bac57c874109ca0f3c1d384a70f624e14577552181ce538412182bd05920b1c2bd85850b0e150c2a095212a573b5ca8c55218ec21d6457b8a8f15e61df40c681f915f21d042958891102a1a4c2858aeca9c30b2416385430a820cd41988339096a12bc8e294e12a33546431654e1858e0b24a0191c5951e2b445798aed028a1e0c78fc1f91e3d42ce16b8e2e831b17dc33e818d1e1a42d499191ce9daf08a412190b29d3b404431b900e9bfb04bc34090230c6e4092349c12f0d020bf20c6c5f70cfa482a073c75901ce47140c68dfd0b860244049825915662ccc76b81f5057e2e3c3498bf10f023a7476d46938eb21d9c34986ee9bfb170c130418da38a039c3ac818d00e637f49a7d38b06520cd4599923b97462fc40a2860f247605a4a34812f17d62f541af835917e62ebc24b87750df2507c5ee523b8d561f343ea8819119e0c2c16b8baf06b62fcc72fc7750cfa1b226fecbbf1cbe2fc412480731bfa061c5994dfd8f021d843ac876703ee0de441987d1102a05ac0b6813f028a2e8c19382d5025e0bdc5ea86730cfa37f272fc25506722ccc349934e9b430f2c9554d0986960c9a0c6d1c501ce36840c686ed17e215dc91d9086831b0dfc1b9875927160ca419a825b16662e8c5f8822d1eaa207ca3c818c99a71dfc0fc852a831b2e8c0a283670a8a15043b6876b156607d40c68b8f0482031c035806703e2062c0d481d51a1203a4669418d97460d9c3b0829b0c560ab415482cf1792173c401851701921fd40ea818b06ae2ebc16b818d20be397c8164db7893e2faa6d0c5c301ce47145df85430a82) (q (ReplayFast.packedGroup 6 0x47f497287e30f4a16b42c99191049242aa03ec06d03e6001c55985c3044a15043ac825b04c201f43158b8f057e2efc9c58329066a2ccc5d1824117e2005403383b700d602540758bea812b150c3b6876b0422503420984d503e101f63ac855f00da07cc00382250b86098412d822d0a861504316829b046a05945598bc905522e8c03e8095013e3d020b2c37327160cd40b2407d81920a6c307807d044e1f843f287e30fea201c3d282cf04d603a4784888b0b5a0c2604c853704d909ae1b385171e8a3e5446685ad0b62101c29b858f0f02218c432826b103a1d4c1a08308873f056c19240959c6e03a43f08edd0fea3992003c5ed000e170c04a8f250eb24e2c315839f0806170c2af824910d218dc8548f8b1c6e1f8400283b107e6475420591e290d3157c7c68035044e1f84002840321560ec41e291d6873f100c2e182250a8a157c2a0826104b60ca4120800b002e0edc17483cf073e21a409e88511d6a1fa411348698b060e7c09e8e6f1b4635ec6d240958b86150c2af85410c5a0a6c04a88690c6e369c1548f8b1c6e1f843fa8e6521cd369e2af8f8b1c6e1f843fa92391cca42a48738e970caa47548f183c1250121a604a85430a8218b42e18f250b8609247c680350abe089c3f09239053647f48558db323ae0f046d380d9055e17f632a9286812b150c2a0862d0536170c0038373044a157c12d82a91d7a18dc43487e10fca1fd440385fd1e86174c04a4ebd8a861504316829b06e6157c03e82270fca201ca9882cc9d773d545cc4da78a864dda2fec29b05520b3473280e91dbd001e00385ed851e0a347c64007800e0f2c2e195230c560a6c2af85ed006a089c3f087f50bfa18dc73283f307f246bc32a90de8bfb0f14a9185c30bda157c01a829b0bfa089c3f0923923ae47f46d990aa8bdb170ca91862b0536150c2af8f8d0c6e369c7ba87e10fea17b41f580951f0219547a14da7844e38dc01e8f7499c333843f04007844a001c91187b10552170c12d4007844a150c2af9523053618ac2e1825b0552001c31b85ed10d21f843fa809521cd21a61138e37005e3aea04ace65119a09b404a8f80800f548c31582690536170c112825b046a552411685170abe183ca98807d044e1f843f387f50f763c0c003886880fb00bc01a8ebc800f001c03e48af9c6e4ac47324269976a0b2c55441f380da15142a181f304d222bc01f8ed5051e0a046d38dbd01820d640dc801d05d6432a76ac8af00e61d6410292850eb24d3a73dc329066a48ea457c5c30eb24e2c1b982250a8a157c2a0826104b60ca419a822d115e090414d82a9055a0594147828106fe06e42e790ca82cb2ccc5598ba317e20b3c0fa8f55028a201440f87e30faa089c017803902c909a603681f30a8e09a404292f904d2021401f85430a82369c316875927161db43b580c1040a007405280ab250a07c42098329076a05726d3c759007e0304102951f04924a12134c5c3044a1504130825b065222bc1208269051e0a0443448af8eda1dac033806b040a4942445cee105523b522e8c6ab028a1e9a0f9c06d03e60a3c14085d103e61ec40368281051e170c112886984b60aa487445d1807e551406041f380da07cc2e88bbf15660afc5598b8f0c562f2406481fb01262ccc01f8073016e0304a8f80ed045a08d43e08ba30fa220740a2816505de0c1a2e8d523007e170c06085d12a3d17f62e185d184923c920f9c5c3016e01b4112825b28e22efc55982bf171e18ac15482351116027c11285c30a86157c0f98583073e2f5494690e71dba438c8758ea90ba21a146d387e483e7170c12d94c904c1027e2e98b8f0c562f2406482250b86096c11a8ba3177e07ec1b182610abe183c0f98b33028a027c3fa87e1115e089c2fe802f1cf5027e28b88cd04da027c434488ba1d22acc5df82bf171e18ac4455471844a170c12d952304d30a6c31582a92a0d001e466814506ce2a9c554807903ee001c02b826910d2101c19f947110c5541ea83888b21d1541e2a1855f0c6e3c04873802f044e1f843fa88cd251a478a445c5431e0647f4017888b0fc21fd44669506a5f300fc05392f8a46748cc0764e978b2a3a5a0f9c33903e62fc2aa5c1bf19ad55265cb82cb154550ce08e9432aa8f046c22050cb9f860bbc86552ab8dda4aaaaa2c0a921d13bae0df940c9cdf08947378ecb05de3baaaa1c87f1f0555063b6876b246251640f893a3032a08fc013416d894e2f720b4c16d038a05a2a9fc2d505f154ae37384a90d3548be46b871a9beb48bc17a82ef21e637d48b7522fa04a3f0c1788cf106963f9a83cc3cf094e039e9818069055d01b6036840f01cd13262a185410ece018c154922f09920902207c75900c1039e073840f00da3d941489190881f103c04880e700da103c83c85c32a5554e616382c915d954dea18952f858e0b2457b552b8f620964154906529d70a148175079812209143d8803f2a5600fc9eb82ae9a1b2064a434be18f024152207c06d01ce150c2a087590ece103c5f0928503b23844686857b1b420aa4917827b0696005419182409a1b384413090791a194e5661f82bb163541e62a185410eda1d9c154922f069653ac13d4d0d9a1a3da414190d69e673dac14891a09a1b0a441428f3e97c303f43d88e1105522f82207c06d0eb201842074be1a3220a14868440f80da) (ReplayFast.packedGroup 6 0x46f401e8226a7531d042728524a6ef056c1935353a7f24b8a04dc6ab01354d3e0a48484a66b0d7c59b532baa3e4e8a97cd32b0e3524ae49594caa5cb03ac5d152b18d560d9c307835906be318465f82d70df21dd492dd41b1c5d49461af8382a47703ac56c521580e6096a8e2c60f06b20d7c5718b190df2529c33e922e81371be4a53922e800f001c3e9809aa1cf07e43c180eb0a560d641af888f159e2b7446190e6a35f1e0ca9690eb83f203ac295888f11860d641af8b95174e439e33e86f90e35438e1b39334a1bf1d64865c32900c142ce9ca8bf0a0bb432c5f54f35865a1bba76fd03b05063cd26d1cda31dbe41748484fa59b52421c7d282f320b13b4e02d94b51ae335c403c4e6f9cde3b4a817d0b305762ffc8178c06a1672b64572902f828a42ca79fc71b0e961b22795d02f1e560a0479f502f851a0a0c81750cb962a0aec61c505d85e60bd482e50a98cfa2fba851c7590ece0cd43775095aa6a41e615e82c915953d7e7af8faf857a0b2455c4fab9f560b241618b8c9f572b1c15e8ab09eeb4d4c74b47d386be18220b6c67d0e3503b63bc84f52649026e04d816d1eea024404980ed07cf2a6c1628b5c81db3dd40b680910f6218ac04d8073000e15d42be87590ece0f9c3778331094a12d443e80ed058a059458a40ed98da2bd464580c903ea51a43e987c3017603b21f3cf7502da024404d8073000e1d9ca1883e7058a3eac24f8be1028e2c227d5c2c5012201cc7d781471f562c227d7c2c5162a1e049d34fab878a024458a808b010a01cc2c0857d09322c0c7d591ad15b13eae3d885490a8e08d40ad83271a720484923812f0d02009c72082711db90f9e04d8f7502da024403980071c6e2bd40fa87b10c5631b4064943119161dfc9d3852b028e224c63f87c301da126414683e69f4710742424f958406360a7c0d47f06893dd604d816d000e2efc0498b33094238dc5f54f39896a2fc2732d25b02d5026e04d80071c6f4d6c30445ab893e2ee2095c7b12a45026e0b68073000e15d42be87590ece026c16382c91c6e2bcc3c1812b2a5e1bbc198833915a25294547412b85920b1c57980730256024c547412b8f060b24163945f2572051c0978aef093254e204dc16d000e15d42be85eb1c6e026c0958762893704bc95c412b812612848b5409b812645aca91862b04d201cc3ac860f0ece2ef43c1809b26aa1bbc198849a81372a9c06481fd0f0625c44b687e51e1250bc2d5888d1126217c3e18d0b01da026ca2f92b9028e05040a1812b275138de048816c8f73051471747a380f21ee43d1488b8f06051c78f416d911618ac003857f0b0215d412d8e371116001c2c0857504b608d40b68f391cca3d8c11694311eea0b147c08ec9096e2a6a7c0c88b0c563ce4732816d1eea0b14a1880070b0215d412d82351ec60aa4116857f0a823e0483c8a9a9f030b1458a87811e613dd679c816d1cca222c00385810aea096c154862b0afe3dd47bdc3cf093e4c0a7bac5810aea096c11a8f63045a15fc2a090791e893d8e56c82c518953d166488b5d19163d0e3bf8f309e834cf44a64f3982da222c00385810aea096c11a8261058e0b247328f39067212d425791c49e73001c445862b0b0215d412d816d1cca0b1c164823515a20aa42bf85412a5e1df411683cf20f24c0c547849f15e63cc60fc94749e131e0c2954ee18f06148a76fcda31f5536966d28fa29dbb3f141408fae9d33096c76a826082db222c00385810aea09847328e99177e428c5598bbf03f616042ba825b046a2e8c116826117e21e0476a837910662074a43816c9dab08d419d4e999116001c2c0857504b618ac2bf8e371116001c2c0857504b608d473295490afe15049aa8e9905961df4154822d0c5641e41e78a8726063d5440f889503ee127c2958ab09d33222c00385810aea096c11a857f0a823a6275ec4b722d53aee27d84e09d330aa4116862b20f20f3c981849f1b65399644580070c5616042ba825b0afe38dc7324e7ba6060f3a732c5810aea096c156823504c242b419d4db3977a2c9c0fc8db29c6f0f3c25293029b672c9c5de8b9717821e0ca3a488b9116369e3d8952315663316a128bbe988f2c9c59082c11665311662282bd058e2cf2622cb5d05722d12457c2d103e1001e2a480070122500c2a480070122222e2a185412a3121a6969821a900f044c0ae449ba5724e9c0a28147188e04bc24d8c448fcb1e0ca36852a8bdb1a049e745b189f21c8a26ac4f717b113262958891111a207442f84091d762f2a205cb3106662ef21dbc3b50c5909ae08e81f083e748547b48f6107d63d8a0b2c78720a9027e2a48547198902565de807d85822e32036c02f1d52016c932400780da08943ac81f30b8601f49118095000e096426482a903b24a143d84007851e0a3400382250b863cc491180950a86157c1248f390b2616b44529239013e0a6c3d8835904f1027e146828f1d2e0f147bd40958a86150412d826105521ec413d832929a501f603681f3000e2acc03e8093166601cc3ac80950c562e3c15f8bbf1cf6018204ac0950a861504316829b1792024c59981f50b86157c04f824905523d9445790d0813f01cc2af860f1b4e027c71b87e10fc61fd43d28e651d3216b42c986552129027e06480ed1e6e1efc2c9885f0b5a102445292391d2d02562e1855f1f1a))))) (q (q (q (ReplayFast.packedGroup 6 0x230c2d845ef8cfa17ba98cc5430c3e4a342c0857d279e421c8f383e923f606ec6d452498b7a193a911c77509ee07e47bdd4210e9649222f7c77509ee07e49a9458f89322f6a29dc12f02d105b67bd858f000e188429d85ef02da0ae425a8aca82db3dec29d85ef02da12d457b4f7b8b1e14ec00385bf0c423dec91182b926322b32911cf7b0a76001c2df816d26322be27bdc58f000e18840b6853b275217bc3ba80070b7e188432785eb1ef607dc15c83791062230c2d884a9158116c63ba867b0b613dee003864f0afa187c2a2854315d619f470784a9093e2bc41ef8aed1ef62bba2c7c53b000e16fc2c79319156d163e29d80070c4205b49d48aa70bde16fc2c74f7b88760f4c20e91e89b433dec12d458f8ef6517441888c30b1e12d455a458f8cfa193c2f5872309ca4ef229dc0070b7e17bc0b6853b058a0aec2c74b85a44636822c7c6210b1e4c6460c458f8c42163c25a8c168b1f19f42a2849f0c9e383c2548c0f087615f46088c0d083a47d229dc0070b7e17bc0b6858f057e001c310853b096a2e4229dc0070c42187c15f853b1709163e003816d0b7e163c2f753cf8afa15fc8de458f8b1e12d45e0458f800e187c5da853b8c9e032400386210c5e157c307857d0b0215fc30087dd0cfa1dd48ff91bd210e00f411387e30f4a086c2d684090b1e14ec43153a99af22a1a682c1f91d8619ec3a591528bdf17bc0b680071a0a18849a38d79094207e430f86210ec21d645758abd28c64f3c57c947f27f22bdc34793a8a8ff223442f93cd1fbe0f444b88af0a79f1de42fd93cea8c707e42f5860115f21de49e7c4f7264a223c461942525c62bdc34284af15d94d1e5798dcd85722b1a6bcca8905722a3a682caa711522ac255fc78703ee13dc9a3945c8bdf05b400385bf0c3e18843b087590ece17bc55f82c505762cf460b8c13181607d46bc8c190c021a3c3778741066213942578bf91a0a30326bcc0c903ea1d8430787790bf613dc915932518222234447819b10be230c203872307a21a14270850118192afe2f7816d000e16fc30f86210ec21d643b382cf05b207f44b687dd0c022afc15f8bc10d1e1bbc3a0833109ca12bc5cb8bb71a0b05140978804957f1d843ac8b8317221a3c3a084e52a7525b60fe877909ee4c94448888d113221cc42f883928ba2e0c5da8fdf279a2eec1e8819b09c2138c280841b176e5424097845a8bdf05b4003861f0c421d8430785ef058a0aec59e8c13181607d49fc877f285e223c1e883d311863044a128971183117be0b680070c3e1884317855f0ec2183c16781fd0efe4fe4448888d111e2264465885f118620e42f787dd12da0afc0638bb5080e3f7c1e88bbb12e3140c9ac496d83fa18841bc8b828bdf1dfc33e88d311f61b24367896d12e217bc35286a71a0923ee3bf867d09ee23de364874b0e31202e5da82bf17091f765c982bf17850b6659082bf164d0b3e5de82bf171908be24f8ad482db08bc00393cf02da16fc2a282cf05b22a746bc8b1706b20d7c5739463163d0b66a2d94a4859f001c167945b0b7e5322169cdcd0d910b3e11782cf06d205b4003861f0eb2183c1698a911532145c3bf835906be08145468a9f250a509437c832911ae2afc44e42d3845e05b4003861f0eb20d641af8205250a0ca41698afb15ae2c6428b86ab0eea17ec8e242d383f203ac567946315b908be00393cf059e05b41b9862f05a6202c55a861f155223dc47d8a870abe51fca2d8aa30d5608bc463835f1cbe2ada117c1451032217c7aa8e2f279a08bc16c83d50fb951fe3ac8ab101d6432c55152f98d56529a5fbc3290d922afe3558a8a859f05b400386210c3e2afc28b8a891542183c167945b114e2ae419a836715961aac1ac835f15764be456642cf8c422b1c16793cf15950b3e0fc8bf682db0b3c15d80070c4205b4a3f93cf168d51fe16782bb000e187c310816d167e145c30788e11686516c59c83670d560d641af8b3b16924be637c87750cfa17ec97c54718a762372470c62103fa0d641af8b3b28c62d220b6c2cf0576001ca8c816d0b7e18842a2875906b20814942947b065251fc61d416daa320b3c15d80070b7e18842a2875906b20d7c102928506520b9ca388bfd180a548c0a28e2f104230f42fd86f911c21dd40b6552397fa0b5c602551983ea0b3c15d80072a3218841ac835f040a548ca3d94631811548e31093cf188554660fa82cf0576001c5fbc6210eb20d641af8205250a0ca40758bf728c6300aa12c77f0bf619f427b8722a7f31dfc29552bda94e4af22e7c81928490b3e00385bf0c3e18842a282cf279e4fe4598945b0422193ca0692bf0b0206f47d282e90b9e506e00e801701c54fe69e78b3503fa1dfc1ac835f164a2cdc37c84f727f23e4a167c2cf06d2001c2df875903ea0d641af8205250a51ec194941b0a8a0d64173951928e22fb2a8cc35f06b2187c30794c92a0f3a045f754c98a8a52961ac947f85ce51c6327940d0afa16040de8fa49d031dd45e38bad1742145c37c82d7028a3a02a0dd41b17622fd45d286f905ae1de427b8145264a2244446881d284b208c183829d0689506e0758ba7172a19f427b86f928414f3e2df90a30afa193a98cc6010c9d201698c8524859f0dcc003862f059e20143f185bf0c9e16fc310855f0afa16042bf860121462e4c5c8867d210e) (ReplayFast.packedGroup 6 0x50141cf88bd05563abc0488257258603e22f6c23500ae18943b385ed1d5e0244a9280fc9d5f001c9aa88a903f23c2444888cb0f062ee40a3858b0d52519cab4945f2996106c36686730cfa18ec03981250b52547412d850b246e014424045ed846a1894314862b000e1d9c0ad83270bda02443678d390786202612d87efa58603f2367c223072a19bc2ae45ed83f209a4784888d10be17b44548aa68bdb088c1658d0b12e60e9c2ae866f1a71015e02b84c9840a51ea02bc5ed0c5622c43ac938b00ae2cc45e38ba117da5194367875927162cc430786ab06ce26144c487a706be2fba02bc5ed0c5622c43ac938b06e60a6c30785110f06015c5ef8b3517962e940a381f906ce1ab42958891111a21e440e889d090a121c20d83ab075213243f79486899314443b0860f019250bc3d683d10996062c2718be680af1e0c2f6862b11621d649c583730536183c75780e5059a200c40492390f76015c5948b2302da19f499a405783f251949d394cb005a01e402b805b00b21322757c7830bda18ac458875927163abc28887610c1e2ca45918a87165a0d9c0a486ab03fa0324295942f112222341e88879113a1eb424284cb0316106c2718b2e9d5f17b445880eb0f0607e4295889111962e7435486cd0c6e43aa458c329281608d445e45ed894a17b43b395010eb24e2c59a8bed174a1e0c24c81451e3e2f5a2f6c6c10bd91b3e9c38ab08bdb1df43b395010eb24e2c315860f0bda1b3c5988bc71742051435588b109322f4a458c681025e1b2445888ce97333cc48d6940120dd1b3e2f687672a021d649c583730c560a6c307849917322ca45918b2b0d9e223442f8d0b059a200c91c957297334e1c3be81f90a56223442f85ed0ece540431580eb1546342c5cc45ed8efa1d9ca8084830eb24e2c14d8f751d5e2cc45d084990d563d542f68bd29d5f120c14d8f7509321df43b3950109061d649c583730c560a6c3078eaf01ca0b344018005247246bc5948b23165655ce340816ca35f3cc40fc93f917362244340812f11961b2ca5a92b89d5f1d9ca8087590c421df49c591af16462cac35586cf0d023aba8d7c77d1e6207e45cd93f90d02224446586cb0c6e46baab8c933126a15724cdc99713361572ab7c98713161572a80c3292a0155b627284f719ae2f0a3a2c6ad02921d843b38879103a1d12ab5c4af17e155a60a3858b28ce1144a6555678442087ca37541183f24fe444888790fa21aa40a3848728be059c1d5802d00f11d16242941108360b5433846cf9e123b840fc84f526691b2e36787450d95559647e88f90ab9558e35486ccaac31884312955f800e181a690cab5057e2e42167c2cf15612afe55f8d20aabb4d1c15d8c12a8c71de4a31555b83360702aacc6f90cf61c72a98c14f037a06229e7c0e303e11d0e3bf868109e64f3a0b6c77f0d561b2446788c7112a219c40c852b038e07142048e970619001e003816d012616fc3a182611a9716043274743812616fc197864f0b7e18843ac85810afe096c6a5806f079d1b1e16b86ab05ee1b1c40881cb2a611b1e17b88111026208c46483470e861b1aaaac2d71f0148be37c94a70bf648baa98c8191c5d4af635592bca8c713dc2915249811e03f25b0c6812a1516f627b85bb8efe19f42918891111e232c46186c90e963e4a0b6c0072492518c2de85bb02da001c31087590aea16043008b49057251fc5b054638b7a16ec0038b370c0249226d0c0ad04f52f365de8bb5177607e49fc942d1fbd16f6a3185bb02da001c30f86210c1e16f492485810afe1804aa98091079e0e9c73d8da1179a555415c8c71192a31eca988c8eaaab30642508c3c979b2e4c5fa8bef179a2f64a98c77f03f2033c2798de2aa3307e42798459100951fe9ed83292aa94f667c193d91fbd2afe1478abe980730f462180eb18054be60a3905496bf19f43428c268b77001c2de85ba96af4be446b4abfa1d20a048424861aa62487a2ddc16d000e16ec30f947e8b7705b4003861f0b7e193c2c0857f1cf6001c3108abf0b76518c2df864f0afe54640b6861f0c42183c04883cf074e22a459e8b5716be4e4ca1288c310c1555604895568b7705b4003861f2aaa16ec32785810afe39eaaabc2032a9939ee04884a51cf6096aaaad463157e05b4003861f0c42150caaa85bf0c9e17ac2be85810afe555c15c8c8d0122554c07e8c751b7a19ec09781b91db9555e6098c3b03ee234c41888c30b62308caa9c09104b6554c1e75555a8c62afc0b680070c3e07e42df864f0bd616042bf9555057213dc3bc809104b60f3c98193250932223c4618779284a542463c55558c4213dc0fc8779264a223c44c88c310725094a2e8c16aaa7126498155518df20d12aa7d283079d553608080d31a95551646588c31e7d54d62fd81f90bde4d7c37c8359181154c66de903aaa332d0c15c8b5aaa1313e43428722a9930f4c37b9493a86e524c46f4f3f8cfa3cfaa52c67d24452afe0b680070c3e2afc2df947f8c9e16042bf8da18122368298cc4f109ee2f8a55fd31902da001c30f85bd249216042bf946301220f3c12d9303094a2f0459a8abf17d9518e003816d249215fc2c085bd0c4215043ac93db01220ca41e78d4b07724a0a9e7ceaf0a454c660b680070c421d642de92490b0215fc04880fd079e098412d806f1a960c4433e9318a753)) (q (ReplayFast.packedGroup 6 0x2e9c5ca8b9f0cfa1be42759420a57b175c302525b8286015c003860f06be0d6434b82e724b6454e5f68bd717ea2ec434286f922a5496e3be8edb1c4b2e345d68ba117de42a41b482d70df205143558e2524b53b6e0fc8edb17b2041c5d34edb8a2219f46828b9b257a2eaa0a1c1430952015c76d9501012954b635490e0aa0307e402b8edb1a6a1df4317852b1122232c0a180070ec21d64a80850b0932438436186731a5a1d02a80c0571a6a1df47af867d28ce5402a92c21f04460c82a8ec5e11b79540624c90e0a9f74bd436552658cfa3dea0a1c0570ec2050c76d8d351d764994870546f8df2235c38e540b9102228aa00c15f0a4212ea932c77d025e1a04a338df9119e07dc0fc887b177a520420d841d177613f46ef50e197120b045dc50cba91e07c27afcbc305822e4a0a1c05702863b6c24f80949db7132c17dc75912f1050e0ad84cb01ca015c3ac89791a6a3aec7af817905aa07e43c1852b1122232c40a812f0d024ae4a6586cb05f6050c76d4f5f80ae1d6426589791d7634d4003869d025e1a0426581f90f06039431780070ece14ac95c94cb1122050c40a88cb0d9618dc76d82fb05aa0c9c1218d2d21253b6e01792651d513aee5c382c1176d34b62eb860692f30ca49ed44cb899612bc4bc84a9099525e602b90950eb218bc095938b21c23eac07590cb1ebd200e3138d2c8997015c317812b0992132a3ebd23704c1132e02b84cb0eb218bc095938b21c242543be87d725a20ca47af81450d5625e23ebc0570eb218bc095938b21c2015c84a84cb1f561df40fc87d7020e3d7a3ebc0570eb218bc865812a89972e1c1618aaa80af4f8402b44b389562faa256c4a71665041e0a286ab1d5d015e3108057000e263c4c98f770eb21d9c08384cb16664e2c83e8bbf174612745ee84b317e21f5c2568bea8faf2acc0fd87870a561d1444844cb8c42132c2548bea899712bc3108ab303ea263c4c98f7717e21dfc9fc889109322f7426587451745132e45884a1177d041e310805715662f54083880283271dd433d86c88317233c4638867103210247ba830c820f188402b84b7166612d4310805717e218ac5e480c9000e263c4c98f7703ea127c5ee81470d52041c5f9819317460d7c5df878106ce1aa428b87610c1e1d1443187d7113e101c0c584cb07a23aec5f2419391622efc3c08eae820f001c3108057131e264c7bb867b0eea1aa40a381f50c5618845e480c90a2e26444c6860f1db62e8c1b387451bf2218c3eb889f020e04b4204840701421bdc37c83ab03253b6e3158621179226444c6860f11622efc1b187a69007001c02b88030c423b6c25c8b329db7001c02b88030c422acc5f581fd17aa263c4c98f771db62f740a385cb025e50045f9868921462efc3c394caa80304bc310805717ba13d4a794edb800e015c25288038c5618845e48beb156603243078bf103fa1dfc295888d10be102444c8839112220744c789931eee1d643b3880316664e2c41d8bbe90070e9c5f8829b02be3b6c25d84831eea3d545d1863b82b6200c69c405780ae12d431d5355842251ea798c42f1bbd3b5e21a8dde9d7b0d6424b8bb115fa2f7a31dc05726ea18ea720d4971dad343606a876d0ed6044c0dc8e4124d925de307835909fa2c948718b2e8c77015c31d8ebd0c561d649c588b116522cd45438b230efa032424f8b2d12ee12a4595497782921aac3158b290ec2183c34086c9119e231c43d8867103212142039487083610741e8822d165e0b44271463b80ae25dc1b982cb26aa3434556863b0d52051c0fb87851d5d25de686897726aa2ee43548147154e07d43be80571d5e18ee254863a92ef015c310862b116254b4254877d28ca183c79883670d5625dc4bcc97903ea3aba4bcc6ab025e1a0436488c906b2204c6b58aa48e8b232c3a2867328cd25de5558bc512ee25e43d3835f17b13cc6a328aa3173a2e6c0fa86a91d5f04bc34082d29a1b127c02b48038cde0c9a3b1c23700e117b61ca839112fe34e44b3416d9a1a231a02bc16d00ae2ef49f08762859b024411a815b28de0c9c16f8cf101f905b602b80070bda05b479888031d5e12e431286292ae22cb42e58091235e2c8c0ff8f091122226441c82cd0e8946be11a833104bd3abe25c8b26900712e48b542cd8d12234c59b416d8bda015c798816c84d325c45f3416d91521d9c003862b0c52189431082691d5e03943c1829b164e2ed45e082cd177241f44018b972472181c307816d0ce61d14ab688910a453abeab38eaf0ab909a631286290c56001c3b3935504d245ac8d7907d2a921aac3c19401059607fc5568f091122232c3a286730d9150061b387830a221d843078aa7177207f4064942f02923c241e88891111a21e444e87ad090a062c265841b09c62eea798c0570bda129c45ec8a9164d17b602b85ed1e6222f49f0c0d5266b02449f04eaf915225ca45ec8bd28ca552400386290c4a46bc0fc8f0911221e0ca6588a90ab618943148bb91d5e1d128d7d565059643ae4b789730ab93cc625285ec9d5f25cc2ae812f0d162eda45ec007046a0cc42e5825f29f609622f6c0571b6607e47848891119617b402b829b117a03acaa44db391522f0245ec0e5094222f2495c145235a3cc4495906e917b057c3c182cd172e36cc40191ad20de48e46c745ed846a015c00387670bda) (q (ReplayFast.packedGroup 6 0x3e0c37e940a92c7187430d8057000e55944b182bf12c1258e30e861b00ae001cab292fd117b0afc4b1480d976a0f4c5dd47dd978a0f4c5e8442f976e2e1c15f8aaa88171f7455b42d3828a1aac1694269881609a445e8b3084d3102c03f8057000e10bc5f8861f17962fb45e0878703f22e443b087cb0a56223442f93cd1fbe0f44134442f881601fc003880d172a2fac5de89871316187c3c081f725fa2f1c69a868d06ba0de45d68837105e20b441184d117c610bc74d44d187a6064437e92751d02134269acbd3130e262c97e8bbd03ee1e04340812f1bf22f6c21a8ebd0cc634d40838ba09a6b34e41e18d349d7b187c5e38be307a62f4c276861b07be40240de91ec9d03106c16a8dd69c4b13fc93e4d3d80ae001c3ac85c901221fbcaab4d358e76193a5cac80d081612845ca497f872a0e4469c897e979b2f545cec4f32a752e5603f8057000e2e0c5df896f12e6187c97e8bb5173a2edc5ca8e9b17992e763bf81f90d0204bc6fc8bb9086a2eec2739325112222343e888cb10fe059c36481cb0e964e5a21ac4351d352e5630f842f17992036205807f000e2e545f58bbd0f022fbc4068b9d174120365f78bbd28ba20c44618833119642a43c08761101a2e7ca33874b17b63e4c2159318901b0bfc5f78bbd28ba20cc46588150fa242a44c3898b25fa195c0fb8bd30d9604bc34982f902ce05a4754836102821f8419e880d05b534862728f30973b1aac5cf4b9580fe001c5ca87cb8c362f7a205c35f08162cdc59885bd1669102e20587cb06be2fd23e5c40b17da1f2c5d2814502862f5c3bc81f900ae2e443b0860f06b22e745d841438ef2050a205c07f00ae102c5f587cb06be2e341b4861f17de183c1ac8e80976707a4080440b881601fc02b800717661d6404885c901fa4b0ca3f4bdf8c164daa5d9c35f172b52945f947cb8eb225e4205c05708160b3c16c87cb17292e7ea2e867d1a791eb60fc93f925ea1eb23e5c05708162e6402b87cb05b30b645434b999a422f025cac4a1154d202e3a28f748f97015c167877f0c1e01fc662861f101650bc1e887610f9612845c18b950fba25c45e64b9583f24fe444888cb0efe19f4a33897789322ee23e5c05700fe331430f860f03f24fe4446885f1122232c40a877f09422e0c5db8bb5018e04bc34095690d26102495c86cb0f473aa409894b488171d6420587a3156a01845f68b3500ae2e443b0860f06522e940a2835f06b22fd45d887790df20b5ca0f85cf17be223421587cb17cd1e8e3d1840f00ae2e341b4807f17d6187c598860f06520d7c1ac95068f471e8c20747ad8efe2e623d1c40b06b20d7c3bf85110ec2183c3d18b37164a0ca437c8b23283e1aac59690e308562cba3d1c35f294a0ca40758ba688170d7c1ac840b22a62cd2205c759040a4a141ac835f00fe015c307840b17d62e345988bef0c3e0da41948e808817102c5438b2b166e2c940fe84f50df21a04a10440b8efe0ca476d409583f2041a03fc09500ae01fc20584b71dd1132e96193c52739025602b840b012a01fc2588ee8812b015c205807f1dd212e402b840b012a015c2058ebb1a6a1e0c3408977119e1e8c02b840b00fe3ba469a87ad0996082477c8007029e06249e282610b521b14253952c92ef22542798ee08f5b0cbc3d1c6c90d562e7a205c7a309521e8c265807f0eb24f6ca4283730ec2183c1af835912f24e2c2058b23166a2cdc59285110f061aac37c90e3283e2cbc2158b2c8f47132c03f8759290a18bc00387a306be4af434d897927162c8c5958b37166a1aac340877709f217d49048eb112ed1e8e265807f0eb24f6ca4283730c1e0d7c1ac89792716102c5918b2b166e2cd459285110f060d9c35586810df24b1a03fc07f096a38945ca40a186d2217c0679393279a1eb402d80a10f452e5602b8b951d7604bc04a81f90f0614ac44887d100fe2ecc0b34e25895e01fa5d9c147094a43825cac07f290a132a47dc76d0ed603e405f81a9017a490a0a1c1f9025e13d4a78407f899618bc02b81430a9a154c31680d700fe083c9ff407f80ae2e5469a809503f218bc9fc888f118622444658007028634b403f8bab11f63d7a5d5c7610eb2142c346874091f717d447d407f80ae2e5469a809501d62e7c0fc862f27f2224446584cb04061df40a1854d0aa618b406b855b0ab21db475d956921c2056c6c18197032a01fc0804b958996015c10681430a9a18bc2a993890c592e2e0df80fe8287015c0a18b951a6a2e7c075809526b6015c5ca8d3502862e7c07580950952015c5ca8d3502862e7c07580951ebe17d4003862f1a5a1aac1b3877d0c1e1a5c75d867b09f2064c7589209118e227427e86f717160b045dd4b9f96fe0b045cb4b9586be2e7c0a18ba5172a183c5fa87771d7a2e7c003869917ea18bc95e8143174a2f5c342812f20261a841ac8bb128c20b5c8b74b9f972a050c003835f06b21a64254877d16c22e7c0a286ab0d921df446388c91032230c71782d717662eac2fa9508973f001c31792bd17362e9c09784f90bea404c0de9208972b050c02b80070ec2183c92d835f06b21a641738b9517222fb45d28bf517621e0c0fc8145173b1be416b941f0b9e2f7c446842b29162f9a5cac35906be015c307877d1c4a1df41ac835f0ec207e429580eb11222e9c5ca88cb0cfa10ac3618b9c972b) (ReplayFast.packedGroup 6 0x18ac003860f06be0d6495e87dd09520b2411786ab05921a6c4058b0715d21a046fe85f905ae508c8b7480b8efa17dc33e8eb10d92231c46494a711865424570422f8efa2b7456785f70cfa1be438d88dd1196519c11747dd86be1df457d8ad71632145c35585f723891ede961825a8cff51dc89e458b851e0a047e140cba7c2032a207c1f927f22244465878312550f662808f308213223c461889111960422096c1f927f22234411889111962054340812f0d261b24a6582810e9650ea084c5f71e7d032e31080570eb2032c084812d00c250c2096c1090196188402b8759025a2a6c162806116b904b62c581090196188402b812d0f5a3d8a096c0cb081d042609680570ec20b241ec952f116204221ecc05705920b1c065875907b2018454743d987b2015c16482c7019619fc3d68ad08cff0f64499805687b3015c096862b0c1e1d9c458823507b1032e3108057019619fca18837324a119fe06587dd025a188402b87b71ec619fc3bf85210c4218ac14d860f058a07f47a293f91122202c9c247b781961f7431087b724762a6a093c1450d56049a3dbc0cb0fba04b431087b7169e1aac3bf880d1122232c3a286c916de1a0424c8b688f6f015c31080eb03fa4fe444888cb06be316403f867d189e1b0c24c8c5081971f7409680570ec20b24065952f02132a7456d814503f21e0c29594cb111e04bc1af835911862c1458f8ae70bee515c38f8d211621032e3c1805705920b1c3ee812d0c560a6c3078963151e2b444858aeb121e07e40a291ad27f251d4a65805911222234016881d0e8a217c03c8e2f1eea10243db81090195258e3c1805705921f74096893315161aac1b3862b152214443b0860f12c62a543a288631122227c2958523038e139420383d109864d6454b496395161aac3158a910536183c241818b17ee1a0424c8a928317233c44a852b038e07140c54933926607e43c182c927f203ac4488ad511961aa4366863721cd24ce24c82c901d62b4c03f835f15b91f763108057116254dc2c5c767025a22c411a86210c56015c30783d907ce18842c5867f91522bd22c5c1f90efe1484310862b00ae001c3078767058a4e141d393f91122232c31d8c7f2ad2519c63b946b081734b45d543d98efe195c16382c9151e242c575890f03f24fe4448888d10f22054465885f08162bbc35481470b165044ab483d8881712640ad8aed064e1a04097953e87b3121ca33945f2996042c3db83a9075619fc016886b01961f7c3cf842907b2101a096d3e10259055e51682c714fd04b63108057000e04b40ab8f770fba015c310840a8fbb29fc164892c8817102c4f380eb12ad102e164890501d623d20abc157081516ae2d58923058a288a2d5c2c705922432205ca7d059224a20abc15713ca03ac4aa41578592240c07588f2825b18843b388b101423ddc094c129144a0b144924129858e0b2448840a18442087c111943c80ff07e43bc84f5264a223c4618891102a04bc34292e3051e0bf202bc0570972055a02bc0a1000e055c03f812d0252015c0ab84c9096a0b3a094c00702ae01fc094812d8c3e171c048864f01fa4fec9618e7a8253015c0ab807f0992171c30f87610eb21d9c16c842f03f204a409686ef0d12102c3bc84f5264a226441c945d12da2a9a096c15700ae0cc4096814516c22e5a096c12f03f213cc402412980fe187430d800712c643aa03fc157097201fc050c4af02ad01fe03f8b3317aa16ac048820326d201fc02b87dd02ae12945ee8147177e12d45f5878703ee2e3c3078bc901ca26444c685110a56532c9d3888d025204b405047dda90a055a2d5c07f02ae015c55984c919890b86961954c84d3053c1978189278a09820abc2690962055a16fc7390c15055e0ab84b704d1055e49981571b662fb20d8c21f043a095a0abc2690b5624cc30e861b00ae001c16f8987131655bc1678d3d011a08043b6876b0ece053c197832325b6055c17081370362432a16fc2690b5624cc3ee800711520b7a5b0cb7f057e2a8a597c61b000e2f7a265c08d0996172413042df8d020b7c5cb86ab0e8520360fe852a85bf25bc30e861b12e6157430f8767029e0cbc19186cf0cca0b7c1b08e9b07be20348c547dd80ae001c5e9861b0c3e1d843078bb703fe2e1c5e280cf0efe2f7c295888d10be101c1e889710fb924ce2d594a104d116ae134807f0eb22fac9c58bcd177d09a613484a90b5601fc599861b04d2015c00389331d7a0b62499c5ab165601fc599861f1652001c49a893325fa2cd4134876106be0d6459b8b61164a13e43ba86f90e3a237446f88cb105a519c7c18b2d165e173e27e8ed68b5709a425480570b5601fc5f880070c3609a42e78ebd1731173e2d58bd700fe2fc402b8b9104d20d7c1ac8bf517621a1437c812f0b9e516c5d245cf828a35ac16b85cf102116ae13484a904d216ac5da80070c363af6a4c85090c163b6a2d5c0571d7a09a49ad842f16c2102c77481f50b553ba65e88aa68b571dd40978bd11bf216aa76dc1bf0c9e0f3407e4ebd84d22ed4003861b06be2f7a5dac07f0eb22ed45df8bd517a23a069ad8bf29a6b15342a9862c97a307dc3c088d309f22e7c418874b11863e4a5dacbd525a20d7c1ac8bf316c22ebc3ba86f9025e2ed427c8f9311ba20546b5897917452ed6559832903ea0b4c5d14b958a2e)))) (q (q (ReplayFast.packedGroup 6 0x42420582f70eb2083400382fb05c302442e482e101f90bde02b82bb0c3e2bec28b8b190eea015c307867d21be2b5c35591c506b20a3c57182d7294e204417b41038816015c08481070196001c3ac905d257a25e46298359101604ac630826502063772205c109020e032c00387cb0815103e33e877f1ef5102e3bf85110eb2102c4bc94a501d63162205c05705760da43ac860f163a08141ac928515ca0ca437c902f29da2b62084c35f02110c2e7cd82851f5904260658107165e30e4a528c40820f041c9ad80cb0212015c15e82c71826305c164840f181a102c185440f8196042402b82bd058e305c60981f90c5e041c003850b1a5a335c3398f091122232c3618499181d102e065810900ae0af41638c17182607e43be82c90c1e17e478487e5112221cc46595690707303c27981f90d0204bc40292b908ba116c0e8839b08363b4c69c8de3076a302a185c40f17f104261af81078196042402b82bd0c5e001c3b087590c1e4af40839409188625e42fb877718020c2c61d82cd0c1e0d6424b8c0915fa30ba166c0cb1886015c0038b5f0d360b32185c979180205146218143184e1ddc1ac8c090df2507c617842b186a515c85f9426820f032c3ac8109020e083e1078091267214ba166c359025608be87982810506424c9618f988257178413c41078196015c15e82c7020e304c2de8c18820f1d64084877d00ae0af40838c3d12f22ff435581450cfa1b24463881906160d64a9141078eb2042402b82bd12f2041c60141098c5e04ac84a835f00ae0af4164862f025604247d592d106522ae40a286ab0efa2b3433e86c9159a17dc3b088c711922064461830b22da1c6c16a82d709ca1bdc55d8ac503460d5c9ac85e127f90426317812b06be015c15e82c9159a041e0fc877d02123c22065c0570c42032c1178107059a2d745b982c526ea2a6a166c107045e032c02b82c705922d6c9ba8a8e820f17449ba85d1121e0e0c11780cb0c42001c65e8c8b2ace18845398f7708161e040fb95670c4229cc7bb86250ece32840838c53059a3ab465641078f0207dc08345d1921e0e0c11780cb0c42015ca18892b00ae18842d58129000e242c02b86210ba20b140fb87811606127c7568b088ba3015c31080070b5604a47bb86250c562bd463b81f51a5a127c63f81470ba20a3c58745d198da142466b86631d36321c1ef85d09257322c1628b14921f243c9ba890f0c420e0c1178057286224ac1628b1d03ee234c41988cb126612a458149338f0219eca33849f161124ae48784a90c420e0c1178c9300ae50c44878c771256127c63f492b95ea07d43ba8eac921f0e0c11780cb0c4232f465f8c8b0eea07dc1bc88331062230c08188cb11f71dd479f438391f64dd447d95670706015c163822f0196001c5108f772ac22eacab088fb00ae0b1c11780cb0c5631ac06a83830c4a1d8463a85f90122080c07c928d12e2321427683d3037e47aa47dc38300ae0b24163822f0196188400381290b562bcc47d890b9a5a390247dc22f00ae0b1c1648621000e16ac0948f7701962bcc3158aeb0706189457685092ac2335c3318e9b15e20f7c2fc85d189da54421c1c383000e015c065822f058e4dd42e847cf87a647922e8c2032ace03543158761191a28846358c8f0efa3ddc2fb85d107b2321437b84f107a64f7c3158c6b0a2e2884101956701aa183c05b80bf017a550462483670d56227442b83fe8ba3323451082032ace035463a809101f202fc05e954118921aac2e7c193275223221c1c05705920b1c11780cb15e612a411780070c424af402b82c705922be42fb952f15da16c446e88150cf61a6c09787cf05f908be0658621045e173c1c184a916e50e0e2e7822f01960e0c2548b748b9f001c3ac8205250a173c47d862106be4af4117862500ae1a6c4878b7916f6372c48585fb0ba1243e1af87590d36001c10292850b9e23ec31092bd045e189402b838316fa2dac48585f70d0a17421c1c05706be173c1ac822f019618ac3079321070517468498281051a37d47cc43838efa2d94a218b7716a6145c45885f70df20e0c5a645cf845e032c00385d106b20d7c310862b0ec2183c4ab895516f22d9c5b98b7b16aa3ddc28b87750df222c45a786ab21c6507c5b885cf16dd17461ac835f045e18ac02b860f05922a745488a9f151a22c43be85170bee19f437c8a8b07072d5c38d422f86e6032c310822f0ba232f41af9321070523ee961824f24d9174611780cb0ba24c8447d490b840a343247dd56701aa08141ac835f0c1e29dc6608c6311621ddc37c8c55283e32bc04888fa8ba3001c310835f257a0d6402b82c90c1e2c5c58f8ae7116217dc3bb86f915b6507c16b8b0b092e2c1434d812f0d0a45bca119024845f032c117890b2642032c117890b0c4218ac30785d08f9f015c147828d204a06e47cc45d186b20d7c25488b11b961f3c0978b03189e294464c8a4f19520d9c2e847cf893e21f448787cf03ea2b9458e8b090df21dd4a0f47cf82ce0b4c3e78775102635ac633490f95b2316462881f50eea37e2485c6210c56327428b880b1162314a405c14525611f76147828d1e4108be9c388b100ae0b2406586210c56001c307890b0b520d7c1ac87dd257a12a434d877d045e1aac0a2906f118e206418586ab10160b5c574490b8c42015c45882c90196) (q (ReplayFast.packedGroup 6 0x2bac5688af30d560d9c28b877f05921d84307812d0e8a218c448889f1e123b840e384e5080e0f44261935915e104b6355877f0592183c577818b093a1b2434095388213001c02b80870eb201fc9c5809b0b561ec40948f770ece41f46488c8b1ec62bd4355877f101a224446587450d921a040ab409b80fe12dc04d40cba5ba090204dc07f025a015c04d82c700fe021c3ac938b1152335204dc07f011a08243ac938b0ece026c084907d065e053ca9283231356032a0abcc77093a31fa084c09b00fe021c3ac938b00ae04246488157191a313460b80d5270602dc2538c810d5a052402b85f90c5631bc0038a291eee195c5158a2700fe12c463c84f31dc22244447887910b2121424383ff0802107c1d583a907aa0f5c1cd83992565042603f8109025b03549b04109813601fc3ac938b18261d6403f938b17f21aac03f875927160422065c189022a040407e8047291d026e03f808d1d2201fc0438057057a0a6c003809b0c5a12c42eb85e10aa61d6403f938b010e324402b800718ee1a74340822f05220a141478f47258640ea04dc08d0b2e167c404408780fe12dc310875900fe4e2c02b800701360bec04380930b92080413440878c421d649c580570196021c45486210eb24e2c5fc86ab02131d0c2588c0c819718843ac938b00ae0aec15c934715a21aac3a184b115d9026e03f8007099601fc31082090eb2001c19782e0810f2b1c162955c80ff015c065807f010e04243ac82f7188a25e404d835f00ae311400392bd03ae2d2459c86ab0259075e02b8c45057a2d3c5bd86ab0cfa1dd42fd94710e361be41ac8b54825b1dd433e8759041a4f6c02b800707b214bc2728d631cbe23244618723050a0a3c81d85e110c1026e02b807f0196021c622810906be026a084cb79057a2d1a04dc75905ee015c03f80cb010e31144bc860f06b204245a28b4916862cec59c877d0cfa17dc288809a82130da415e8b4f16e62dec5aa86ab05ae14443bf82650df23e02083c1d727ed040e2ef928c80ff01fc043805702120ae408382f7000e0d7c6488103025a142c1af8c8b03f2080c3b08759271231b4696874127f219cc448888d1196217c3618fdf18fe10ac643412d820e021c03f835f00ae042415c8c9118ee040c645877f06ba04b462e4103a6b601fe043805702120ae408382f70eb201fc6498c9128d6040c25492231915040e6498c9118ee34141078c8a80ff021c0848369020e0bdc02b87610eb2183c4bc835900fe13440818cbd1986315c632851103f21de437c814505ae0994a0f83451966209c414842b103a32e41838191053e075203fc087020e015c2688103197a330c03f8ca689a31d6410782f688b7186c3054087965e0bdc22d835f0406187c00380910b92021c07e810104b60984aa980bf03c607a410f9219071e523c97e81350866048a22dcb2f05ee116c1af80070122172404380fd0c9e096c13093fb043e48641e784bb0722122439d8dd6810f48dc961808701f910d639f936a881f07e420742cd8442088c50d907313d9042608380cb00ae0b34084835f086a4d6c66a443586be128460a410981960b3408380071a5a30fc02b8c410eea17ec21a810906b204ac60386f90cfa08bc38d869b11ba125c4659467185910d62fd8c1503ee234c41b8831112a230c2d88c25070612a466a43838eea13dc99242cd87060d7c21a82f70706186c0658057000e310c30585fb059a54d461d845d8a0e526221ac38306be0bdc1c181090eb24f6ca4c80cb0c36015c003860b041a51041ec81bf17090f6612787ee87070bdc0658b2f0706305c250845b18750e0e597861f05ee032c003876107061e040fb845d06f216f441b882f086a20b441189bd183a270497e83d90d1a30cc26885048b7b07dc3c08379106620bc411845b1846232c40a87d100ae04bc340869302ce1b2414081cb0e960d24282c35d18091176250838381ca0e0c609845b8a1252621c1c007135626a497e861f1816186c3b08383181a142c1ec83df291230421c1c1f927f2224446588730efe183c0938ead0d022fe41c186ca886b1414a4c42f78196015c17b840b06be10d417b805705760af454d8a9d0196102c54f87750c3e2a4428b83690c1e0d6454690df0df2099454586ab2aa910d606582f700ae102c5a38a8905922d1421a8b4306be516c59c86ab0c3e2cfc28b860f16921dd433e8359245e2cea21aca8900ae102c16488e11689102e6bc82bb058a2cf217bc0cb020e102c21a82f7165e42ca21ac057165e1ec2205c0cb00ae0d7c3d882fb081610d4162935b2aba1dfc307861f058a302ca1783d10ec225c41e98c10886b102c02b80cb06be2af49ad84a1268d102e02b80cb06be0bec15d82b908164d6c579440b800e015c15c82bb121a1ec448892fd0c3e2bac067861f15d61d9c3b6876b11b61d84307840b15da0f6428583df29122bc2205c1f90efe1a040978ead15de10d457884e70a4e224444687d110e6232c42f816908ba1b2c0188ed308110bee17d8acb058a305a17dc2bb05722bda17bc0070f960bda117c057000e08ba17bc10925a20ca402b82f70576041c0658b1d15b21aac72f88c706b2206481742f78c1e032c08482f7020e2cbc6208ac917fe1dd40fa86ab028a3abc6128359092e301c57e8c2c85ef042419492d082130d7c081c1030196) (ReplayFast.packedGroup 6 0x388a682c0b51bc133160039224997f3b7c14682811e8d32f60078d169973004400f80c0996748441204caf8aaa151c3054c9999320bd41788fdc995b0e5421690a0993b0d4c9d24c999f420bcc8294c6598ca0ac2648d3cb05cd32362a286be9917322c52b86811509322e342867d14a9321e80e900107d2401a335c65518da0f8a333c66b0cce1dc2640c45308b23ea2637ce1b0caa31b606c82b298cf1e649c74c6581b209f2631d00305de452a3d7c5eb24c1198619486be8cbf198432f877089571a64255869e8dcb1b943d74c6183f625b63c0896d06f5317e382835698bb1bdc277871898b304d409d90a098af07ec162837a85471de427a86850df24c1429140cf819e0a8a357c6b10d5e157262ac5c9276d314e30a864098a307eca4680f2989f0b2c9a84c4d8f2e194a620c1470d521e041bd88330fa221e4465894d290211443644c3fa67a4d4261cc783101930d63c48740921f0ed4a2a43c78c3e1e2c10183c69217243c48545a18b421dc2619c13702660dc485081f1032e4eba617c21f056d30b60fd8b548ec7020c3b14c2183f60dea60ec14f03112c0e5818c1d05960b145ea4b0396062bb258dcb1b058a2fc2581cb03058e2aaa60ecbb72a7231da597cb2f2399305e5e0952f19212dd65ba9117227611647e94c1588aa4452608d117226a113c7e94c0f8ef634cca2e481b8bb218120e2c1c50386206a605c7610eaa16d432641cd857209943c2861718160a840e381cd289d302e3ff87fd104a20bc1a481c326a116fe9e493cd10ce20022dac5b50b7e4a52604c78526e60dda602c5c718071e44329486980b618dc2b088689803046484748b7857a22da5fec4e720d92c462f58b108c5b1dfc31643ab8efa0eaa31dc6bd0c752fde30c939292e31c0c4b8439f8d7a0e7a5efc445249d2f368c88f6507f245ca5d9c62b07262ecc1174b7387ee3d925b2cb6516e63e341439084978b297c535841d14a52ed62ef83de9767007c7bb4bab8aea181a1bac16b267a0dd25bec3e91ef92dee0fc88ec96f311447b84b2fa40e113c8114ae1965e2b849774b7787ee444a5bacb751fb2114c7e54b7588ae115488e4b7396ca43a2466c2f706491fe62ea87f911992b5e3c18ad696e31e0ca36932496df34e425d4b6788c20e925b2cb6505124d9a5b2cf2f051640ca5b0d02b05123cf25abc48902452d569a8934315c52d4e14e9322969f15bc8484b4d8dda0f3a5a2cfeb1fea11347f74b3f8ace482a59ecb3d08b2113c8ca4b3da2f611448ba4b3b80ba085c05192b296732ce47628ec7089a3b2a59ccb3908b2113c7834b399df6114477b4b2fa5de114422c9114962f44c414490ba82130aa408448638446218a404c66f10112c5601c8ec4962315ac9524b0fa9c20a3c7c6828d29c12c2e82382931ea12c265c2805695fb42e4144904091831e142fc88c091db1e0c4764afb823610f2476c5f911d92bd60ff81f712a12ba63b6876b2a8d2b9e80a844d1ff92b8e3c2864095c3497c7e84add843e087412e4adb8f0623b256bd3370a492b560ff8787269523063208c2111812b4e9a19350959f0edc25d4acb8cfa1a0463d82bf18512b261f69184876f16741db4ac588de39d255ccef301d23daa548ca9111a52a7e35588178efe205a54ec67d11c71dfca7486c29057024c12f481b903638ba410c3650d560b5c471882110560d1e71781cb068d239e33d84f52841047e7b6811f11ce0fec1fb91b095373f7c54bd42d0a492a56246815c9523317c72f4a8d9eca03a477647a78d52051c3d34a8b80ba08ca544d2bb1019206e73c881a94a317d438f4a4f876a1252515c4fd26b118b63c0862c944f13b45ca499184c20c5c12d498d9a6a09a434e498b8cfa1dd40fd88d312db317ca33429f84b60a7c183490f9b92243c63b4963918e397a499cf752169243e15f8c2492172bb458182c1158123860fe93f891b7024c12d443983fe14aa219c433087212ea457c26104b2018c065487391861c62431c26b004d2186130825901060902183c76d0ed60c1c9868240902348cc992480b879a095a404c12108810d163558344900b19f43408b068fdf225440647ed92460b0448647458fda1fbc56147238e8a1c8a3f6c80505860afc63f47458fda0b2c3a24805981e0b2c61647238e462c523f7caef05822c223f6cc8b057e30e2349c6930fda324415f8c3e8fdb483c96c46938d262c6a3e5d26300f51d161618c128e472b1c1608af28d27483c57b463984da1fb474b462d8eea323a135c76d0ed6046413545d1a036422c17791648b7b1e141bc45b18646092419345ab8f020de22cbc4a90749141693e927e89a316741dd44cb87da4002261c5f5245510067d682f320bd0f6678086371e050f5e33282e887ab035c20943ab8efe1e04645434d85e23f9a1a2c7810c7103363c080cc860f01ac06542f783b254f2134c54104d10b860ec8bb2853f165c2cf825a84d3150c31640cb8eda1d843b58759019508be2ef83e2841f199496241d7814e02940f8418b8eda1dac15482ab115d055e3b6876b02563684929412d801600340714129823a0d3417241098bc209ea04dc3cf094e0eea043c0b103e101fe03f84b700ae021c3ac807f2716026c08482c7115224aa084c00700ae021c3ac807f2716026c2d587b102523ddc3b3907d0c560a6c08482c92a5e))) (q (ReplayFast.packedGroup 6 0x27bc37b870b143943ce1c8839301c21062875c61f0821439e0cd9414a1c713e42768a6e91fb24444b982bb135522f645e88fd0572240245ec2c5117943869f4939f2791437e1c88395028a051c4ed50cb81c2491285fc021002603024edc9db1a72292285cc32d0d660c8c0ec9288a16717d456b50a98402516284ac2012ab542461069288a11f199c220508b8e5239f283dc32b25f52eb65d68347174141b68de8d6fa026113c8fa4b5785ce2d5a64cc7290c1116f66b785bc8f5732643d5505d8bae17643b8505b828a51a282bc1d7279d373e2b98dce9ccb188473250538eae4a12817cf770aba1774159502b8bae17749a65009a82608bc80448418a862102811cc9d07021dc280dc3e1250d40561f59184a013195415850018cc611027fec6890d1e15727f7c1db05651fce3f991b8982f418414791909637305c58d952f24f53fa6a0986549fcf0dc406c80b303e137b66f68f8a9fc71e4477c4fe1856a48fc00392bc9b0317746c04fdd83d20ad27e1cdf101813ea606b80d107c53cfe327807f0c1639963c5865296b32d2c5ac4e598eae1d9c3294d81aa1e09e405682b49a7b051c73294949a07187c2684c6381aa0ad244dd42d187121c62ee8cf08fbf1af49bb47dba2020bbc7ec47ab98c641d23d0c4d31011174e1058c1c883f468479f8f6a8133016c2c8838d0056158410c80990ba6226c3ed88490f56107ca5a453790e252d205cc0b907f2452223ec02b0a6d100e682933107c102e6201838901720fcc1fd915b1fc24554993847d0fee533c2af85450b0e45848ae8d0320b216448ac8215052619641e58ee71d521e843f187df0f4a3602201c3bd229d02e605c83fb08de456a05cc3f307f6100c007801d074a150c05c841b1cb1100e2018fc307e60fec69e80b99f8639d40198fdd077a41648ac914f042a0a4c754838d0216016c03687e101721e7a69ece7525ae122469e915b1f520f248ab4d3d8ac24b5c2418d3d1f523f8c82d4d3d8ac2415c69e914c9fc7454469ecd3d2969100e7e18e750aa615141d2800d080539668ad91551cb24562201c3f31fba41648aa82931d520f8c1de87e10806453c0028d7a9fbb0f248ae4fc387963b9a7d4c4d3088139ae11a82b48f73051473587b89f27164c69346b58a3a1ad27c0c4f726b93dee9e582ec899f0b2c5aa41c787a61bf40c88f83099e22140e38865080d3dc60ad86bd046a0c9a23dc47b1edb160c1d24f63822604f40b9931481eb17e457140ef81de071c07a47d986ce05143ec4f5f89d20f4c267d32527d6133a7a3c3eb24793d1615d80c701e1396e179904e96db18248a04a518eee29425b5c3b507a92d462b28266969708145a5947b16d52d2e1af8b6d1cb62d2c1a3835916a13cfe14590d89cb70ca4595835f16da19f4360869b040a4a143cc8b6911622d0415e910c810f09dc05680869caf0b0c30b878327a630e25a2c783253230e259ecb3d1689382e7058f8e9c9f1074a404e47871e33949434e3da65a41ea705d1bd07f248026f6d1b907f247f26e9c5db07c931060fb8c409b83171c3274807900e07c26c4c5570a92182a564cf65159245ca631c2251932318a2b5c56b0aca15bc9054b4f8aca2d3a6acc3f92109354ea308bf10bf6330a68fc5570a92180a672c5550a8e180a617c221185d2a661b887970c421dc2469c6b30645225e1b7837105ae2dfa118c2311cae0db444b92cf1aee391c1f98d1e912f08c472b8ded06da0dbc1b88dd311a60a145c08b7f112e508c54c489786de0dc45bf836d1702354c44b8a9985ae382a44bc76506da1d741b7837106d637047438e4f1cb60d8422887410a162e1a118cded1a82374c11882811ace3622118cded00122a6467280591a82234c6e98d591cb6359c6c4802f112e08c43e44d6786da07740f2836b283a0d84a5694bc95334fc46c48d591cb638f444bc36d06de508c44b48d380120a746e9486983ee07ec54c453781d221a2299c77b11a620ccaa288308a631de49a944298216114432c842884db09b47f4844d1fc509b622c844f22c508c604c85370a6614c4118826c8a6f089c4b187e10a6e1fd41364ce18ace3aa49e18d6692c73384113434785ae1aac37c834712c5071616b81c4868f206441183469e7b30e493b8c4e9e6313bc4744f0783b24a12780c88110ed059e09781f902cd3bee1b886290ee13be697e8652834308349ff419f8342067a6f0c03f1bc13bde39d860a9dd31e443c586969d973b2c25d47938f261e3434d4ecb876a3b2c20b4edf91ba232c0c94edb809e0e920cfc19f004d3b5e10192a69da7104420987671d9707a424a470b83464e42383c7070e161572763c61f24813b160dc84809d7b035c20b4df58ade37d2758c0b307c93a463c586509cf7122422f84d31cb2154c21d43db8a2e144c05185d507b539e624f83ba9c83152c3034e2f822a04f2098c131075911a62348d029bfb0bd46a44df5889a0e749978de38a26145432c84229bc302ac01343ad8a2e14541d64ddda65e144c28a810b0849372600294b4875f016c1d74db38fd23aa26bcc4772a1935ae120854d05cd01e601580788f431f843d04d3d90a200143f487a1914a3aa42fc821a80a301443d044879e124fb424347f984321fe245ac57d116934ce10693889a431a2434788029a2f18846024d0d8f2e4d24930922526b6) (q (ReplayFast.packedGroup 6 0x18542674b719a4624625b0c0d708312b6e1fe89c0953715642a380210aaa153cab7827b16c9190e3c282c10c852a5e30a8617147643cc4e04a8b8a0e28ca301cb8b0c0528c630a8b70945b141c52a4a25a0ce43641438f6a83cf079c3b84a218d660c823fcc29d0ff128762ca8a8a93df07f43c3852b11261f0c4f740ef817603ba50cc07f01e5284e4f58d3914c527be0fe8391071e17241e78073110e2e2c4f78e65117a49c44d649ef948e267c06482c501e526ae27284eb15b525ce14880b70bd62d82488c2bd11d923f627493d8880b23f420287cf87220e4c1ea44058f9e28c41ca8a97080a284c51087cf14620ff44d584e927b225ca47ec8fd080a288247ec7cf14620e5454b83fd135623f451289110f9e28c43d9897386ba27ba47ec9731222101451081fd11fa13941fe89ab14322a6c50e4a198f9e28c450ac3951d3510163e7840491fb42fc1fe838f072623f495049739716284a38ec8c30e39250e1c884108f9f1f3c2fd89728f9f250c3e794631441250e3e78a2109ee1de47be93288f9f250c6298a1d0e2628545128ce50bea1f3c512877707fa26ac1c7839107264a1c1ea80b71222484c9df47cf99ca0e4c3e78a12942b44042838a1518a6287438985590a8e0e4c1ca8b8b14260f4c24f84b5143228b434b841d0cf647a24a1cc53143a070c27891010a0e28548a48b8b14260f4c99f8883096e127c25a8879128628647278a2ca29344042838a1518a62874389839107260e545128ce50bea1f3c5098ed3143210748f9510198a628742788713277a289467285f523f13df61c983950df24402686c38f07220e4c8e891a507d6475a5c5c391072643aa4eac6211a1921761c99488880f02441e743fda1e60ff42038a13004215541c9839512e62e2c518885d0c424d24686827d14421c2c2fd84f70ef2532450e485d87fa101c5c58a3110ba25cc8798a13040603542a380210aaa0e4c1ca8a250c0a17dc11a93a30e16275450e4b8b87fa217406a802106ba08d49d1485d87fa101c4b990f3142600842aa8393072a217413e870b06ba287451886f7171618846868a210bf613c41e9877929252e2e1fe8407146225cc8798a13040603542a38555144a18142fb89d597160e4ca8a485d87fa101c4b980d50ab200949a4934d055e1d844ea885d19ef066467b49d58406151c2aa81bf01f209145b2873f0c0921761fe840713de0e4c1ca934d0ec2365c50e80d5055e08b43ac934913aa43cc5098361284e209c414881d105a5274516885d0d2228542768f8290bb151c2aa86070e81101e10185590a8e00842aa838f072a0d7c7be90e706b251ec13e869926924d34203807f0902322c42e4f7d81aa00842aa948306b209f49a6875927b609240df926c87fb0ff46338547002600842aa860701823df289bc0c11c8f0e4c72347bf83b61efa829c2eb04160cac0a7905306454456195814f249924fe4a7870b127d3dfe1c88395028a051c4f1c9e31a7229727bec38f07264a1a482c9051a722462714c77f0a452dd62738adba1ce2472442c88514ee1e0c53f48858efa1dfc53944078a8e15541c78393080d219624c86be880f06e4203485d871e0e4c1ca8b75225244ec89b84bf1495215e1f591e090a743f489d82f120911efe13e82b28f5f0e4c1ca8e288e8f185456d44078c0a047a1fed0f3142624441c9839507fa27bc3858a1d07a642fc42983931ef910169ad8a3087fb0ff42028a21277a1efa1fec405144224443df935b14621be4272879721e6284c0648c530a0e287450a83d31f06221443f885d10ca235c20387470f5e0ff2202c91121e6284c2ac8547071e0e441c9839503fa3dfc2729115143a1c2c4f78857229228c43bc86f9264a223c461914b080a45345168501142a1a5c33d871907d6469a8a6c7bf0b8a1efc7bf84e5122207f48a48a310ef24c9444788c3072a0e4c88a8a1d0e1645344f7514b9efe139448890f3142607f48a48a310ef24c9444788c3111a0e541c99115143a1c2c4f787bf0a2e529c8a58a2d0b8a45363c8871f0bd64c2a8a5c391072a1aac35489d51a7228628a4c395222a2a5e74d8a1c90af3dfc272891103fa43cc50980c910ae1d1c54b840690af24448798a131efe139406481fd10ae45241ff85eb222a28743df9325111a217c203874f229628c43c59260a2970e541c984e50a02365c50a8755261616a42e29473145945268798a13122203240fe8f7f09ca215c88a8a1d071e0e4c1ca80b712e214046cb8a31142a1bc43bc9325111e230c1fe85eb250d0ff61c9839507fa1c6489ec44d23bd44567bf84e5122207f48798a1301920f4c88a85eb10ae214c1ff485790ae217442f889329be101a88ad0f314260f4c7bf84e5122207f43df9115264a2234447887f10b23e0c4b9922713de0d7451851158ee61dfc98585c514593dfe4888021002603048798a130726439c50e84e907a63dfc429c0bb12e51efe51289110f7e0b244b947bfa22a43cc5098a250c2a24441c78393227a1efc42988bf0c8217d451891110a123d1a429c0c910ce4d5c1e991488f7f03243df885301e207d425b8942a2932874629c4fd21cd214e06483ed07f24d5c4298c528f7f18543df87c510be22fc9ab83eb0c8144f63be84b51459445648890f3142628941c7839314421e0c99d85eb251543ce31590f2a203) (ReplayFast.packedGroup 6 0x1d4c45184ed018e0b0c3e188bb110219049b188e907e6297407884a703ea254a079c1910dfa144c879888506ca0b6c0a08391072613a42918899112a03cc450860f0c2e10644d8890101862ff40fe89a313661f64253893681e71aa435589a30f66241204cc36505b605041c7839107260e545258a671372217448e84f30a22148c06382c31cae185c0fe8d23111a224c56b87fd113a1f0c1f983f905421bec07991a3013246aa25ec88502820e3c25e83fd0f9e18540e38a4b14ce26e448e84f3058607f4a178d2315ae02dc94044bd910a050425e81c71496299c535891d09e6148c0ff82cb285e224c56b87c30be51f3e5398a6b11fa2712292c7cf06f2149447686150c322712476c8850282071c5258a6714d626e4279835f080a0b04976485d87220e5435486ab1c9d14961fe87cf06f2221425e81c714ce29ac0ff852511da260a292ca6b07fa0b1c4c141c78a4a13a40e3452586ca0b6c0a089e3144e293225ec74d0c2a29cc53581ff03223d7a1bcc88506ca0b6c0a08a33147628fc51b851117fa139c37e89d90a461aac44888951142232c30b89ad07fa41bc31992ec85b705041c98a5506f229dc2798525097a29fc770888d111e21fc46182db1416294442e42db897a0de40a08393072a1c2c1ae850d05b52176542897114da3e0c3e78a42897b0de453b814114aa13cc1c98395097a29b43858e9b14162a143bc9463111e230c38f8395097a29b474d8a850ab2151c2aa854f0bf6266a25ec37914ee0e442928ea31486080c0a08a5509e612f442e850d06be10147da888d10be3f7c4e480d51cca0f34080485d872214947518a4306f2217453b4525925a15542a385590a9e266c1bc8a770282295427981fd0a4a224c3e180bb1e8a272487983fd14860b149f448c580fe231240ac393072a138c6ce84da8be70fcc9f444ffa02611347fc437986f22e2c5218393072a13fc8ef83d318a629b227fc3790282295424f8a61083a383c536437986f24d6c5424439889a3e3a1bcc5590a8e0504389869714aa339453f85f51c8e0de462981bb17bd0de69ad82db828215642a3869714fe050452a838f072a2a1467284f90bea480c8e3844d241105060a084a914ee0b6c4e488a907f90b6e0a085590a8e15542a7899b028212c44ad81f905b610143c3843905724baa0a0c4b1028107460fc94ca8283126425488150efe0de40a084ff088a15642a38555071e153c1c8894b14b207e44cf8a5f03a20f3c2d484e919a6223c42c8919146a18541e9942f0be617ac51845f3871e0e4c1c883cf0b52246451a83d323524a1c6868efd016e016c50985f304cd24661c8839321e60f544d98e571231284e27483ff07a628d487987cf16e226ca0e8c07306f2267c52f84a9102a15542a785470ab2252c0fc814109fe29641c8839319a646b444987c303a227641ea8413082224640618a1883a3334c446885f07a64d5c0e8945e933f12a440a8379028213fc52c8393171628d42859488927715948028591259923461c78391104717241e7481586f24402407c07f08210de625883788d4f0e441c98b6089ff13fc3d745f18f1e4f6a1bcc14106f212a44a985f10f5e253c352c4e906be54ec20245f18a1605021bcc1470d52050416d840503ee1e041c7839506f232ec419812511961b2433984bf8a16120216dc35f0283050416d899e88bb0e441ca86a91ef90b6e0a08a850962257c50985590a8e1a641c7839505b610143c081f706f232ec41b8125112a120427285071f6a29ea16dc54702822a14258895f0ab21a64012838f072a0b6c19489eb05d212fc24084e508ba141c53d877f0a4e049c44845ed9f363ee41788fc4897f00842aa837307fa09ec4e68547002648dc8a48a6f08e612fc132853f86b2283a25fc393072a14fc2f886a5097e17b2352d0ed05e2431a2f8d0e505e2430a2f6d0c905e243ba29fc393072a40d48188473097e40da22ec1f90a0e29ea16dc547002648dc0a082db069308146dd42f99e563b1216dc0210aaa0dcc1fe827b139a151c5418605057a42dc81f8289221508560fe8b44828312c454d84050bda151c00992370ab21a640a0895b28ba20cc41b87d1112a08548a48a7714da13ac7da4215888a0e3c1ca8a2d0902125c0928a61028e25320a0c77b0282085472f88d110720ddc41d8c57058e254c22e8956842b15642a385550a9e0e441ca86a90d56252c69c893a828319f43bd8385071e0e54a2e81f7173e20cc41785330e961a9435386ab0fa2205441185f11622303c2728481024a253417e82f90396050410a82890a7e0d2440782da8bdb1dec2ac85470aaa153c49a899b0bda2e7a762d0b7207e0a1c7a54a9ba296151c10291490962156434c8ec5004215541b983fd04f6151c00992370ab2153c96892850ee61e643028b65153624d44cd898303f213ac932514b8a8e004c91b80210aaa0dcc1fe827b0ab21a642a783591d8a32bc5b2899b12d60d1c19489669d8b0e3c1ca81bf1d890e0e0fc8382a2931404873471d8eea1b2438e88c8a203126452e49e387220e5435486ab13c542fe28a851314b1117622e88f4927f0e4c1ca893e93b30e441ca89d91a7228d2482c391072a24122f6c6a90d5617b2509c391072a051c0a28a129efb1aac50949a387220e544d18d391365393e52c8d3913bd21ce439888e899f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11740a085590a8e1a7421c445d8cf60d745414439872a47d21ccc3950726008413f8a070e16026416d81410ab2151c1cc8bc526b61a5c541867b23e90e6613f8399087228fa1ccc27f072a0e4c0108a070e1629ac0a083d307320e541c991de88730e441c983951da50e6624f8bc4870b0fb48de4379871e0e5421c427f8132008413f845d06f212f43d789ff09da0e1439d839886f3117413f809900420b6c0a085590a8e1a5c6728379141d12f6272845d04fe00841af8509080a4bb4501445d84fe0d7422e8395013205042ac8547071e1a5c57081bb1c8d11761ca83930e1602640a085590a8e0d7434b90e307330e3c1ca913b226a113488b4385871e0e4c89c8f4722490de633d85f5228109fe04c802105b605042ac8547071e0e4c1ca827f0d521aac1bc870b10ba0e1434b8ce508ba19ec2fa91ef0c06473a1c2c2db04fe008435486ab070a259c010838512fd0de61c8839513f634e44e8427f84fe0de416d874301310e1616382bd07fa10141ad89a686f315642a385550a9e55bc16382bd15b50d9627984ed14cd09fe13f8ce506ca101416582c10ab2151c0a0869701320b6c1bc867b0bea48021bcc9cd26ea24c21b2c09900420b6c29f85f50b9d09fe010835d04fe0ff44d382bd12d509fe01082cb058224249ba89a68133050404c8a5700420d744fb410f86b6101204cc141004227dc04c83590809026616d8141004227dc13f83790eea02640878365171628cc1c2891501924f544bd438586c62e2c519839507261c2c52584f10dee144c4ea89b10c32227446b943686cb1c4c37d427f828200844fb8713072a0e4c385850d021f15642a381410e261a5c1ca8393004227dc3858a4b09e2322c13f40998bf625ea010c2db02820d9425e8775021e0de41c28c53149613c401085eb0bea294c3cb8b8b14662e5430c92611361008625e810f02820e146298a4b09e2144c1bc82db0eea1be42ac854701321a5c1b280210026322c13f871911be235c416889d1f06183c5458b8b0d4e44da1c2c099028215642a38697097a0b6c3ba810f1916293427b838f04fe0e141cc8caf239d0e661c783930bd606fc1cd43858df20e4c1768385037e3e121c2c393195e47ba176c4f707d621cca31427f8a8e15541c783930ea5043e25e85590a8e050404c8697067a0b6c012801b004215541c2838f0a9e0e441c983950cf613e42f982ed073214941fe827f0482197408745258a4a278c3e7465d8282026425e82db0cf615642a38697071e0e4c0df8caf07374df47c291b307e63de21ccc2db013212f462985590a8e050434b87b30fb1043e8f692052392476c8b490ef215e19740878399073616542ea8b3a8f6719ec1c786a90d561eca3ecc4f90f9f1dd476f95588be717cc62985f307220e5469c84bd09f20b6c33d87750282026401288150976445420285252ab2297446e88cb28cd17ce17f84bd05b619ec2ac85470282026434b838f0be61aa43d9c85d237a0e4c8f386038a8e15541e983eb13b2180c90045f3897a13e416d867b0ab2151c0a080990d2e15541c783930be61d4e8f691c907d6182c90445f387220e5469c84bd05b615642a3814101321a5c28685f30df706fc72345f3a17e13e43ba86f906ca2e2c2f98a3714b21bec44e861913720ff44ea898b12391bee33d877528dd17ce27c867b0eea17cc51a8f8310fe235caac45f389f21be41c78393072a107479891c323d221fc1f588d70e310b4e0fa82d28a4b1be40ff88e6897b02641c883950a4a34e453182db0282295c35285f314de2ff4474841d14f6220c43c9481097917ce04c814114ae1a941c883950a4a34e453185150be60b6c22e83650726314c6cb875314f61d7c523877f0a46224444688cb113a18644e683fd0df641f44af46fb83fe1dfcab446a589ca439c87145258132050452b86a514f6314c87180990d4a29ec6298a6f05b60d940a08a570be627ac37d8a4708ba3e0c44188790a491bee289845d07220e4c1ca90f31716273454186fb0efa228443d84071da6298a352c0990be60b6c22e814114ae0d941c883930a221dfc3d98a6f09ce2ff453186a5111a227430787cf0822291a3e7c4e717fa298c352954311191ece16d877f0a2202644f585f308ba0d941c983951b2e439c3a987550ec21394523852311222234465889d0c2a2a0c83785a90ca51d4e1c983951b2e1d844a146fb8c32185c5238b8b1505149620385248d4b149c0fc84a712bd17ce1c983950de21bf46cb8a6e8a4b127c53144bd896e257a04cca150131124e24986be86f30b6c0a08391072a0de221ccf6f08723e1a04cd35b0131071e16283fc81330b6c0a08099038e292c53389830efe13cc25e891d03fa106429589b911320ff441c8c56897b0cf4010855504fa0d7c9a4840513720ae497641c78d4a071a20cc1fd11c202ec44987c31e89071e04c841905b61e040a08a4d09da0cf42ac8547004215542a78b8b14763e0c0e388890c3220e44e0956f04fa315c9a4892088330d7c2024407883a4d3a1bcc6a90d56276a150c38f0722101a079c6150c2e276487989a28133149416d814107220e5425e837921e602645298a7314d627144928bfd0a22064406381fd14be238469c889913ce1f642538956813312f41bc90f3110a0d9416d81410132144c37e80f313c629344e08a971242) (ReplayFast.packedGroup 6 0x426419f834106020c0c93c4507843e088492a44ff81923142278c223044239a2255c55b0a9212aa267c1fb099d12f6070862b185d117678088e888330b2402b44078442087c19082af2946076c92a855b0a922ecc3ac854900224d6c2978d1f0a0e0e940df928686430c844b084190aae1524303840686430c844b08419138617e44d482c70aae15243038223043a06e47eb904d05de43fa21cc5570a92181c10e822119722d9220cc961083223fc05d845d08723d4220cc43912c208741108419137a52645b2873f1b11106622e83211352007c2ab841925d911764b0832113520b1447f821d044210e45c28d890e7e52644de801f0aae0f1c1f189712a7613a44db4439864226a465c81bf293226f4a9d81bf197252644de801f0aae106627b84e9139626dc1e383e312e1101e10e822116c9101619c85cb04b90c864b08321134210144e38359134a0d1c1af89ca880b521447f821d043e043c4e182c9066a0c844d08359134a088ca1443218652088c10f831f86420c7c3ab8f0687fb1ddc2fb871a87a736245b240f3834603ca1ccc013041204dc9d7948f017a03ea1cac2070a0e07021c8c2dd06ad0e3e315822e870b1b4c36f877086cb164c2b385ae85db15cc2b2904a85b744cc150cfcf04ff0bd482342158076538a0e5d123225a0fa488941658b8a187c60140f3844608843878356804b3d3c88883f9224d00860fb8c3f1299006e2b7839c8027008425c827f004a254c00988a9080a008400d83fd126e0854a4288f4804b09fc009801b004a0ff4202816503f21e0c0e58145028e03cc48889a28397006c0fc8f090042532c0979485095e004c00d8915253226c20b2c27f004a0ff4009801b13820af40e58384804b004c00d82c7115207dc54b88c080270084012801306ca12bc25c813d05b605941508a4882cb0b6c009802109720094257813d096a051c0b28a4d054304bc010838f072a402c7f686e709fd059616d816509ca006c15093171dc10b6e01084b90ab2151c2aa854f2ae10a861c7839128d20e649f2416586ca439c0108559004a151c2aa854f0026072c25a84b9027a059452e8a4912962964273812f201905960098025004212e409e84b5071e0e441508a4d1292292c2748165231a01cc5a642a180360a8420e8a671116253a150c38f072a46d48f884552015072e257802082cb006c3c193a7257204bc86f410f866a171c12c401b8542008425c84b5095e0d940b28559004a004c174813d0036279c52f8a5314e6255c0a4812f05da050c2028a83066a043c7ed82d7140d006e15081650036153c1e98241004212e425a84af0b96151c00983850396101419a923704b1072e0e580210b960e3c1c892ed09ca0f3c03982db16ea24521c2c013004a04f4010838f072a0e121e9cd1700410e164a98a4d15c204bc3738fc8854300841508d17070a0a840e588bc870b008415085cb02ca006c2a7801307fa1014120833504b2301411590a28543008425c84b5095e294c5398957054224941c283fd138a0aec4c9438582ca279c1b28a5f02921e1c78f437989e64bb20b2c02106620592176c021095e12d45298a73025e3d041be416585da0e140b283790397072c010437980421acc9d68379117a0f4c20384b51241101e01092ed09ca26ac5ba89310d2224521e9c0210d664eb446881fb117a008403984b5095e0b6c4a98f7f06e90b6e5c581fb0f0e27bc16d92ed09ea28ca0b2c16505da0e140108391072a34e44ab8a5f03ee051c2038073012205ac49287d1058a12d4419837d14e505961c283d312ae0e441ca8d3914be051c1768021080e01cc25a816514e5101e1c88021071e172c1e743d385da0e1401086b3275a171c2a3801312fe1f5c49a814703ee01cc0b587d11066024401085590a8e15542a788bd06fa12d4ab742ed85da0e662e5802085db101401082ed0f2a1acc00986ef04560982176c021080a1e543598559004a0f3425786ef05da15642a3810f0d3d0e4e3568406854300842e582a0870b12e401043798f22171c3774365894a0082176c2eb21710b6e06492ff101909fe25a80208397171c15041c78d0231820a0c6ab0325026620e848503961332010c021013205042ac854704fe1a740e3427f871e0e4c1ca913d2351071e1c991e680430084629802104fe2e2c04c82db028215642a381c70d2e0bb433d8365277a0e3c1ca81bb20d90d961c7838506f10bb653783d3148d071e0108509277a09fa010c099004213941b287af0d4900860e38a1505b600841ca8393038e1c2c501877f013205042ac8547071e1a5c40a8a0f0de219ec17691bc838f09fc5c58021028210e40e389f3146e12f416d877f013205042ac8547071e0e6434b8a470cf61bdc17691c8873300841ae89f2838f0f4c1c882db10ba1dfc291889111960e641c781c7123a023ca6e83ce838f0f4c16d877f0a46224c3e18983083202ec4dc81c727d10e6613f802117160e644a383d3127d0e6616d827f171610e404c839908ba0f4c83f89d888bb05041c8839516de277a21cca6707a628ea1ccc0eb05b509fe04c802105b605041c9839504fe281c3858a6b073222145398439178a13b41c7839107260e547698a3f07a646a429192f508b912f61ae850c88bb0e441ca8d3913ce1aac2538957028a5464364443985b6026413f8021140e)) (q (ReplayFast.packedGroup 6 0x282419089ce865b000430c87790a220da4544430583fa1be4182935f12e90c1637c87790a2200041b48223043a087c30c8305100222849e48265068625f43ef810f06590d0e2ad85490aae154435486ad13360c844b243058ef21fba0e1c0011226247c47c89070ef21be413293c910021ffc44a88252756070c295428b880e07441e9828b123e2b54486428b80020a2c1668ad514f228e41ae8a01130e09942df93c907a21ffc4b8882528a62992166c001142228bc1ae89ed12de09942df93c907a21ffc4b8882528a6286a145c00105160c1428887790686284416689d30c3223d21a1c4f725d90c160008a1f14721dec8528c21106e20bc3e288670ffa221c5fb80cf0056087c11189e10fbe296c000861911e20da41098a1d06861fc453a87bb0f4e3362145c00106d2142450f8a390ef6145c30c90a5184220dc41788310f8a219c3fe88c3110e4f349e480730f86280427880f3130e1bc4532828b113a50dc26283048f87087410f94a70d5629d42e3825a8a132b540fe8001142214244f680f312de286ca45922b111a224c3fe87c327920a2c9f44509868e28a43bc81fd0e26171c4748509264923a610e821f11261f0c90a9270880f0004474840711da0afc4b748f580020da4111821f0fbe0d0c50b8a290d524aec47048ed880e23e2474c1d107a6000410e821f040a0d641af879927164a140878329065a0aec48f88f3125203ac481432d933a0cb44b241d187a6000449188d5000228f453888e915021de40e88a2306b2263c502826527921fbc40041d183a229c2474c00106be0d745118a05131e0df4132943e83a3074497648d58576263a468cd89250d165e2a480110b2d0f4e10e8221197223449ad83d291a3155c00f83e311a223e44ba896f0cba4d6c4ce465d80020afc3bd90a5184220dc418886711863f7c9e6898107e60fc4079865d12d1234665c854900220d7c6c48597250d22de45b8906918322dc50048bd8aee1a7a44cc7770cfa1c6c9d992348a5313dc294488b904207022f3c0b50bce09ea06fc0df004d149605e80bf0df50f1e055804b018215fc2ed860b078e181a1d9c7810a4a1aac1d945a18ece1d64377439982660e622cec4f7216511b6027811708da04f222ec59d0b410e4e22e83928027004c7f14889802640ba442c0131ff9220e009941690ff004c6f0470780261c1a0cfc013033d21a60098ef890c7004c605485d8026316241cc0132535208600993dc8b6b004c2da46af80261aba40ac013186520460098d20901b004c43148038026200a3f6c013198d1f660098dd68faf004c6e147cf8026525a3e3c013291d1ee600993ae8f67004c7bb47af80264c1a3c3c01325f91d8e00988d48ea7004c9574721802649aa38fc01325291c2e00992308df7004c91646df802633420aac01302a9009e00980268abb004c2ae46d3a0f24e52361c6c305024ee2361d03305063cba352c6a5243d100e32a8403176a31b2353c2a916111a96146828f1f311a5e72d903c86eb07dc1ba41e78ec2194a0f2c1e503cd15563bb85548cbb1dec38f46438c2e190a31cc1ff1e79062e06e876282af062c0ab4391833a0e42301c6211cd5174e2b98b4e86570cac2e945f383fe21a22eac1fb189d173e28c8a988b8b02a464e459f80260a6c00090a08ab307f4408455585864efa2a7c03d2451055e2f081568a8f1dec5cf438b84320e2a29fc3670e410c1e2cf83068a4b1e0483740e7a662039a284c4f7145d13a658b9046897b000425e82bf0586288a25ec7ed0001106605d85f90f8d028604980a0880f000415c82bb12190b3637886f70df20b32202c6f10dee1be421589fc860b20bc3fe883706d2031c0fd88d9060a07521a1c223043e0cc451043418b92096a19fcaf5143e07e44a043218446087c190432d932e0d1c4b44321865a2882181c223043e41ea180c7790a55074600f855707c613a427b8a6912e22a02086c2af0eb2076c94240a1843a087c202400186020c84000821f0442559ca5182af0ece1d640ed80a1120604349c5947b11e603ac494410d91522432000c32106020c0c19f94a30ece0284110821f055e076c3ac860f24aa00044f289d30f064e2ca3d893913d2334c446942f10be342c08681d113ba156c1118023043a152410f80111eea1264814869d027a36a20e8ccd31122232c361814705e60742086c223043e088486290fb213a028c2ea82c90c71000619083010606088ca5187610442087c15781e306ae1d9c0509255043a0d0451189ed080e0b5c87d909d20b20b241a18941067603ac2e5915d0ace164c2d7800102190d0e19094a3043e088492a830306020d0451182230ec20abc0f1835713da1e0c20382d7218a0d9c061860f03fa144419c8a2910420d0c39084a7142d101e10f821d04ae3b340498073128246b42e58a288683088ca5187610442087c15781e306ae076c3ac9255271651ec111840714fa0d045044407844603ac4aa893d06830b5c20c90fa867f528c3b380a10442087c15781db0eb212f450889d7271651ec4a280eb14810c0e4548301880e0c8425e8a390a0e29c430a85170446087c110956729460abc48f87670eb21d8406181e303b602841ab89e114020d9c1808a1f271651ec4a88a7503ea1df441082d7218a0d0c3dc430186ce088c10f822105961e140fd90fb2176) (q (ReplayFast.packedGroup 6 0x147c80d4389870e0e24722451989860c145628e848a13130c2228e7504de130c20384ab0686147428d85091c4e343c74f450984de130c2038d610686114422c832c89f74b9459944f18a3a146c66f8d0f19e5130e1828e85037a130a0c7c18f0a7d130e6b084ab1d2a0bd46ca402d80ca09bc20383431a9e00b42b2844f11ca341c6f343459a0e2392137c4ab1c860c14742834504de0d0c704876b03de15ec261834b246e091c00682b504ed130e137857b2586374468e825319c61dac0f781df048e36c415a8deb01f20a7414184bd81d22a82137c51b0a3e12f41378d87258634742618e3f274238cc02883ed1c55130e1828e8507f22b14715426f84de12ac721851b060a3a1428c82f529ea3542137c4ab1c860c1474284c31b0e0bd46a8826f03763472261c4f11c560c14742873f1c7e12f496184c289e312f42558e4309e20bd40288d8689e30c1474293271aa1131600e827c89870fe468e44bd8a860c1474284bd0b02161c0df851b0a3e0f7c0f944bd8956390c1828e85068b361c17a81bd1aa10d0e25e834305e612ac7214343897a049416a83051d0a0d0c12784bd060a3a146b184c31d160bcc16a8d010486371c7038345258634ec26280511cb913160748b5307da16321a2c55f0b02161c1a28e5d0c6e1fac14e83eb0b19130e128812505aa0c141a18e84897b12f46b043439ac60d0a25ec305037a3a12255c3051d0a146428d847129f110e621c803b0062333a21ccd55005a339a213c0e91bdd10866738cfd07f2332a203c2511a31101658c835f15e5100615d8c0c87a707fc3548a9086ef13d42738be8869b2bfc27a8b12868b38841798eb286870d0c6ba8d3f05e2353a1a1c53d08410c862a985450c0d0c161828e7307d2393419083051ce60fc41a18d371a550d0e19083431af235821a1c321060a39cc1f88d2b1d2a0bd4a568d94860b4f04182433f8afe181a062c05900b60312196ce5129663832190c3051d1e0fbc73943058a36147c94f8e8f07f634aa181c1f71d920d140a2822d0b5248545f042cd89f64d0204cc8df105a237443c8098839b100417a834c82cb161c9e240198216113c2134011802200640b28011043a087c0e685c911b509961fd911a839b099400c8011039a4f8c19d41cd839a0042132c0190022187c111821d043e1f7c13282cd0b92499c327825b0ee61d5c3c587970bd601cc2d8833f027e07a420b83a7060628a482a895886070c0c50b8d3d12810c0e82a853312b90b36111821f0609099600893e3003106c617a8fda81e71e946b982ff038500460d880f312460044494877d043a087c166890d04ca096c039830301260cea181c223043e1f7c197891725f223ca132c0f3124609940d8801112520b344869235106a22ec1818000859b0ca448182cd06be24ba166c34706b2241a132c0f304c906c60d883cd1d990a2e3ef833a81e703cc14582cc860b0cbc97d43038b52190a145c28b00010b36111821d042743ec89982f1208d02867938f4905e23d62008c0a101e6084c25e8223004608741108011059a413c81e82f31f3a06e40de8f2720920fec82685490aae181a166c2cd21821f6c09e81b9088a3d641438dcf08ee4472166c2f121f503ce00080f3059a0994145c2c311a909960008923057a23e2109c3350b963b32079c01901e6187c1098165003103ce2ad854904ca1a64255855b043a15242ab821f0aa2172c0508259066a0cfc1b0833d087203cc4ce956f0986263a132c28b096a0992145c55b0a921a74254826584ca10e44c7426586be0a2c13287830002185c21c896f25da30b41fd90a4859b006430f8c050427156c2a492c11d221a620e6c5c91d99007e3ef83ba8033000400c801f059a0b0c44d8ad5059a00641098303268a007c0008783039a22fca1a83ef07e6348a181ca4506be2842166c213125e0b341af890c859b244c00f80010032185c16092ed06fa07fc5aa883710ce0fbc9e642138032007c0008213059a0b0456a42cd86062432109c019003e0004161861703fa16720e6c8951871007e00f8019042607341668975133a19744b742cd8c5e10e200fc2130032007c0008a7906b223044c3401f8426007c2ab83e31972165c468421386be00040e680c700320b0c30b821d0442084c5088c2d26f625cc4ba42658002031c1618617043a088450f8c2d26f617ac05b8b65130d084e0e687130002031c00c82c30c2e0b343c28c2d26f6308441b886707e64d120e6c0190c5e0004489891f042624bc1af835d097a0b3448388f904ca07342df86f10dfa0f44515891a842718bc18184bd04250c0e0008359116e23e2145c43911f1084e48687770002185c1bb8835117617d457141d18d52397a0e1c5af1b2201ea087cfd91f8e0bc47ce40f392d203cc4c0401987a60004203828b06b20d7c00c892f133a28345228a7904ca02ec870401985160d6420381d107a6007c000829b0032038c1b482230426087c0e1810f147223c44c38a010c3209949e487ff104a554416b89e10fbe0c0c1908a5b12a21e9c53a410f86be0d64102836b0446087410f830513e20d0c4fc87df139e101419686ab021e2822202c51d0dee10144fe89f5033621bc0f8893d027e050a1a1c35906be0c144f8855b0046007c2ab848306860cb437886f713fa0f8c9ac8d970a024b5a1a1c6a90d5a) (ReplayFast.packedGroup 6 0x5a40b58e5f024a07d41ca840492972b441648c4a92930bc47ae494580fe123c12482b1128a36024a3c2c915e525161ae86088d13115c7b945ed891e0244045829b000225142f688f91f8517b604580912a4e06a40df8093010a0a6c000824906620cd4a8f83e70372009c4a382b1000e1ecc95e8689095e2c0c0978edd0cba49bc3d585ed050232024a3c5c510e213841ae834b2a0a3f842a281e9095e048c252843a928b123c0458091128701fc7e14941a0c20a0486848cda0ce0a0486c448f891e2334143857f1c3d23b616282c711d924f6709864b197d123e130893d066a233412d82350472123a325c93f0c962c141648ca6927f1a143408b1f0592330a0cbc37f032e0702247c07f091e0a9c143464b900a0b246e5448f879e0dc4159848f26061054a0780b506b614f46469504891f0f3c1bf8491091e192a49ec25b046e08d411c826102f624ee1b886db0dd6156c64c955f03dd24be1c481af034a23c20bdc92f067505c614d800102e205ec255493986e20acc28d893786a202c4a87492f86e2026c498818502ee0384a0788ff86a2077a181c2c5058e0c0c56c48cd925e15fc47f88cc925f1f4c12d8237046a08e4130892f126124d6394873503dd24be154892e92634cc4488809b067524be6f8823506e21714a8782a706a2146c496c33b12531b6c37581ee924b001c15a49239c3e0ac2490cc4b057a2fe20eec1dd03da040248fc0ad01c5247630586ff0ab9246e35786ee82fb05cc0be81de9233352c91b49178b4e1c7a248c491079d24561e78489097523ce2a982e88fd723cc15e87ea91f318a447c49138b025412488c3cf094a039a1f3c911058e0f9a488ca8f05922d72486cfbd1f820fa47df431d845a00241c6831d0ab61572484c22d0012077c3858420920f001c9614905a342466422b8ff29203012c3108df11201240e7cd903b05e640b2480d403018123fe815833e91fb12bc1d248f98ece1d64003807f0bae4af444286ee91eb37c497048f38fd60b2499148f182ba077a476cec915b10b7e2be82de91d315fc30548df8d5e0c1246dc6fb0a7d23562408b02917f026c45f48d1a056181a466c8c11a5a37c2460c04b018122fe252833a916f109c2ae48a18b92369a44dc0910f6115362a0854b0a9a004c79f4183830605d40ef47eb80b2164c01885650fd616b415d92d2910f0c44a6c482f8aea387a416c03f27ad20961968240902b075c06048078afa182a3edc115004d1a5e3ed869690032c3c58591308fff067c26f47f9802e110a328c7570ece19423edc2f50fb51fc61478285206d0a2682490bd051244e23f7c67f28ee442a361d4911c2d13a600e888289b32afc2744287a6fe02dc3619047050e42ea1c5c6590715079626c81e48c8b491c3228d0e8fc715d46df47c382a6048a36fc5010dbd03ee3e380fa8387080c06a81c301f11eee0ed939a8ee30dbc0a781de8ed725e419482571c221d5c96188cc86fb334c93b837c8eb7080c1a247538696491a15bc59f056d1bf6035806703bd1b5e0f1929d243a188c20b46b3824219bc6a646ad8cb200622b7c56f2625199e2c98d068cbf007409e465d8cba197c80c84531ff5197e223844920051976573901e8c9714f405881de8c931acc79a464387c60f842f184de8b9b20840ef445d8aea1d8c40d402d805a11721c2c02d0709165e0168c908b1b00b47f34587805a415a2adc02d20b91546016908e8a7f00b4854453d805a408a295c02d100d147e0168f628a3b00b436b451b805a3712043c02d010d14660168f7a8a1300b477d44f1805a2bea261c02d1b1912ae016881483af00b40eb4439805a199a213c02d0cbd10860168cb282df00b40b74407805a36d21e3c02d1c710e3601693ca871300b4a284345805a516208dc02d0235017e016805e868700b4906432d805a4b72182c02d0ea509be016924a83e300b43244113805a044a0f7c02d0ee1077e01681f0838700b405f80bd0df608041b880d503e242a44108237265503fe01686672a2d031605583c71c3501e63f180658f4a086a02ac54d0d3900b602a826f098600b41288e8b01fe159403c80650b0248dc007840700a2093c21c82431b7214241a180c511ca0d14422883f1bce1ef43d282e506b2070a07fc02d098609bc12181ef0ed60ad42c09237001a51241288e8b00ca0c1474281bf00a2356c6dc851f0a364e8425583431cba37bc1968e491baa158c32c838d05061fe203cc3051d0a06fc13784c3005a09440288d5b1d16090c6dc850905fe01540628d730fe21eec421807911ca109a02ac4c3005a01442c0923700160c14742873f1cfa4ab41c4860b0b9a09bc12882431b72085c745824f0a12101c6b084ab0686340467584f119ce196449d402d8a120c1474281bf04de130c203876b03de1d6c28e81df0a36147c28c852b26060f0c1e28db91d1610e403280550c9a03e415a92370016003c1dd854d088600b4174853d018a1082016c4c3068600b202ac52b07863a2c032826f0986101c28c83c50872147428f93031b7214241828e85037e0d0c3b581ef0eb6077c28d85410a8a4ab402a80170886192c07f82b50a7a0ba4016ce191c1a00b466f453d895609bc17f83290466369c3f88e071bde210c00d452b84de130c12784c30a5615ec28c83ce8a57130c28c83051d0a06fc91b800d0a36)))) (q (q (ReplayFast.packedGroup 6 0x3fc114835905524b3c0b4827100a207ca138c22901fe0d64154926d00a2132403f835f116205a41b88243052e003429e827d0a96154c42086bf04e2126432542718e0e13a41488271241513a67bc8f970fd63afa155d18122f23bc4032919c80d30dc4016806884e342d48e787eb1e1908a60b480ff00a208a41ae92cf05524a1a114c2ab04520d84415827106960aac11480ff02d20a6c0008237054e236c3dc853f0092078425c92bf0d750aae2fd80ff00a205a412182ab06c209c41c7841b80924f5a1cac46309810e3e8049286845303fc028816904520d7496782ab04860e3c96181f2871f0d74967854319e24a1a155c35d259e014414b8049250d0a5e14d8001246e150c00384e904f908a607f805102d20d841a58273072a0a5c005800f00860124114825f12260cec373836104e60a6c000833b0d5e0d4c1a8827106960dc449482ab0f6619c4488838f023d0a5e1ca941306c20d4c1a8834b0bf61adc07f805102d20a6c0009237000e220c15a81db03d20a5c70893d70d16070447c812309a6539a14bd237000e0ad40f4829b0002220c00b85850a82504c1f38263044a207c19d8b1b1ee20c9c3ba867d07761a8c36488cf119221ec40982fd024a048c20d829729020a440cb42978cfa1dd43648547119e232443d87fb29020a5c2fb8c7e903f48dc003881e8d1706f408b811f1bbe539a1cac36106a60d44139834b0bf61adc1f3816901fe0a6c000822d048608e411a8237054e2354026804904521f342ae812f16060e5443286af0d1619c4799845f05e6451438b914691ab09c41a58051053600041b89237004e16141c488d50d771aec79948d5871206cc0df811b167a2352489c29b000246bc0b8807f1fba0c9a488c1b7152a077a35dc7cd05e6451c1488f5a8bf703fc06a86bb0bf60d7496a82a985524b0a2fdc0ff01aa17ec35dc043048a249491b45fb81aa080c1b0835304e20d2c0cc80ff053600041b892d50092241c0df8c63046e009c08d84df1a0a03fc06a92d529aa06fc02881b90902241c631824302d22cf435d85fb190e451c17991a091f30f2c94348f5889e11647c8487d82364b5a432c3e7163623b4488894a905b3c5c791844d1e39206e39b81ee8997132c80347dd9e2e3c841f58f188f9b3c541488ff28e0f42d41488f3a8d7732a41638c7a8d6f24ac16282c716391a9e21c86be8b17162c22a845722f5162e8bb845923350e8e2298ff082d305a407f85810536000491b800d0746182439a852b11f23fbc942452b84860cd403f82b08747244c1ad950e85073d8414190cc8387434c1418f6682d303fc9f880ff02d250742c0829b0002070c47c825f046a48dc00783a30566078c0ed81c10e7e18141b0881b0aa633da1d1c5811c3d070e07f8169283a160412182d10c121cfc70f82af03b607020cfc07f124505c635d86b70ab905a6a5680ff81fe05a433f80ff04c2022c0b881c30992250a07fc169038605c419a807f01fe0924158819f07960d649679286833f01fc41682b0832f24cc8ee40ff84b605c4199833500fe4a8c1bf83811162070c0b4829b00020dc41d18b85054e0d641af8597032e12640cf80ff074211bc44540ff8fba096c5c282a704720cd403f92a300a603fc6b186a505e60bd482f82911e51067e0d2852a832f1a6c32586a481ff0dfc19a838111620dc407f84270d7e065c29e40ff853600041b884810b1210e407f92e90e0e067c27043a384b608e40b8833500fe22c40b48df103520d641d18abe892723041e742679cde368c6d287ab00cb016c4728267107e0b2403243a386fe0dc4153853d19e2077c2a984928617162c185417b884e2194353417182e21f340b4867e82e3070c0bd833902e20cc43e68169010a0e8a284c7890536000436a850911090e8e5c28371074603641558c9d12511f360e18171012605ec3e681b304b208dc11a803f06e212940aeccbd018205740eb48198bc607ba3e6c1c302e200fc124952082f705a4587807f02e2070c47a4171838605a412d8261046a08dc0bd8b85054e05c419c837107470f9c25784a5160624bc09787dc82e3070c12d816902f62e141538237046a098419d81710f9a2c6c5c2829b00020dc425881770a362c0c29f80b110421a0413e83a327e61a923e6c29b00020dc402988210a3505ee0b481c304b6098411a817b067206e41f3822d096a12bc252880d160607e40978e9d10fa436c3e687d1103220cc41d894b290e31fa0bdc25b046e08d411c8261038601fc6f888c102f524ae57c82c9192524467a1880d92560b1c4a341c381224a4c0e146a78d361a741ad82a98a8633c20e1c25b046e08e406a8169053600040e18761000e01fc15486250d4e2444025892d06c239a4101880c925b221466b846f1d6d244612d81c300fe0aa411c8910901b02f440641c3838603f2382c70512511f763ee8f0f05223eb2370c6d50dc207ba0e1c25b046a098414d800103864d342e283711259251622c8457238d24ee24084ba91b70a6c00082a704e2236a40fc3711251123e35f81ee82d305a41e5848e8fab360415845ed8bba15720b4c48f0bda05a449d829b000223e41e29455080b31bc564416b803a05720b4c5ed091e024c0488073128a096411a87d3045a2c6c1f388ed05f224dc4a581451eaa1aac40f88190faa231c82d853b1606) (q (ReplayFast.packedGroup 6 0x2b3235cc2ab01f91ade2a084208d4b0cd448d468995b20aec5ff452b884e4b12155c01f06d614ac34483290b8a4b4402494d50352192465e81bf018208140dc80ab1cce4b0c94281d7065615143aa815b09c20aaa324c7950c911a26295801f06d600048488689043a0124a6a8e67295a0ca44bc876b047a4b443ab878f04760d6405e81bf03721fb438592cb248e120479286a5167a2d2a352c481167a329c6548ca11b96488a344c01f0a56171619482608a57007c1b580010b8a012c29581a91cce1a9412d826106fe1084344854102ba12641d246a586660982295c1b9017a007c1ac85c51cce000402581a9003e08341b582e1080e096c10f84211ad614aa2e2c5c500921a940d48001003e0dac0608205002a075c96185410842097c199849102b91a9600f85c5009206a4106821d05c20f3c08087c706b206e496185410a8a2d5c941468b803a038a344c1a90df918a6213869d0a821afa2e2c0010abf096ca6c83ce803f00043d8801f01f90e3639487350b890ae63af834f064d0a16196842080d71cfc021401f80d600043d8855f043a0124a6a801f071a097c116800903524b0ca568e670a82150c10180bd06ba06fc0dc87ed271210841f1870b25e20a146228323025e491c792848105710e362af8049043a01ac00087b1258652b473385410a860e341b7832f188a06a410180bd037e06e49c483e30e160a14203812f079e0eec24c845588aa0ae663b82b918490e362af92c30a82399c00087b10352080c9c481dd0c51007e2af8049043a01ac00087b1298a0d849618199040602f42a0801f04be1bf421080270e160e341c8401f80021ec410193890abe4b0c2a080bd06c2066473394c50092087412186890e16101c01383cf05ba007a344c0010f62157c733820327124b0c2a0836103325314314c2e1079e101c45f83ba8bf7118473a4285921a0a14643455f80d600043d8825b04c2157c26c822d0012087c00087290e6a0cb42e28241001600540698203035224222e2c22d00120c64198807f03dd157e035860909b1151e25784b1067514ae013854116ce048a035c0010f6201ac07e44e98e56206a035c00100d6139e054835d04ed01ae00087b100d603f46de8543258602a413b834b1b7a154c2a581a92a3a17141b7822104b6098418c833103de080c05f81bf03721e7448487c726e212a424f843b0f8501ae00087b101fa00046de85430f6e00046de854b035235dc3d8824100d6101a22ac2c7057a303220fc5ff0f161804394840582e207ba1c6c75f069e0c8a1a8c67d0d490d36833905105e63e7a171c3cf094a1342155c4431275001e6478c7129123222000c0070c424edc000428d851e0a14481426d84da115c22a91cf051e41d2136c7f1128a4822000c001000e39941b0426788aa1972122c65d08b24bca021c1db03c652fa000c0070086495411c933303c6188414d800106e209143c58c5f26160e343d74245800e193c003804324aa099c1248245266603649a4808b01820be2133c28d000e010c999925500ce036414d80010f721eec19c8243046a08e43108c4d0962129c0738267126215fc984800f11e63cfa133c69b1cd217643878709055223a421d855f0a1a099c3d58fa70cba0bbc136428d851a001c0219255046a08e499981e3053600042c082a906ae48dc0078d2505d10a36003804324aa08e499981e30c420a6c000837104c20a34154835712524862154c5d90e121572146c261000e010c92a823504724ccc033857f1261010e0218e65000d0a0e35a86b90ab9010e0038621276e0a0c003828d0086246214bc1fd153d0a462a9827c851b001c3278283011602441468259054e07cc9eb80070c420f149398404851b0a0c003862106c20d2c0498249247e07a414640dd95f22bc457986f701b90a3632987570f2216c419d4283800e3994003864f050616047114283800e18849db825b054e098411a800705060cec310828d0f1624e4985428d84b60a9c1308235000e0a0c19d837106c20d4428d4283847218841b8949f0bba0a0c1b0835312510a0e310829b00020dc430088de83e715fc71141c3a81e4c0a0b4d53b069a139c2758b0681bb037407fc1f9151d0376579935f15f101967d3865d051a23d43448f78800f03fc0b481f3048a01441718007116214ac264820506b20d7c12f807f04720acc0f1806501ba070495f8f330c96126407383ce81bb01fc159829b000236ac42e864b083d019603f82b303d2078c028829b00020124a6a92c30372167c2af854505ce048c04f864b127e32b407382ab050a433c76c90cd00ca435204fd0d9050a4682003c0ff03e6091417181690536000406e940504be08b411c8297013e0acc3b080070b421ecc14886651cd9027e14b809f03861eec1f387cd025e0aa20e1c051053600040268dab10ba06f42cf8b03022e0a0c90d81c2813f03640ed82970092535496181bf0372027c1f382a9025e24141428fba852f01fc15981e303b6036427482971b564afc0e044e980920302171c24501aa4d3448392d481bb03fc02881f3048a090c158807f235e0abc06e82b10c5224c2122c043048a0ac40039236855312bc581429796363ccc3408b03096212a443242918536000403f8625110a1682138c2e306ae08a6386855c83e703fc114835903e6010c122829683e7) (ReplayFast.packedGroup 6 0x92c158817b065e0a3c0dc825106e216e42e184b1032e3e92147c34b05ce154c6784197858a1a6a0bdc30306be021c04f800103e6092c03f82b506060e041b888b1063e0364158853d0b7233c42a986bf0932120c967817b07920f0c128829b0556192c0df8197051e41a218fc359060700042e18087013e01fc0f9824b056a06e40f482b104a20aac0088b1b101a0f9c1d5830304e633c496781bf0aa60f2465e903905d60a3c64382ef22bd09ce139834b061705c41934303810e00042d48303129641bc467889519a50bf69eb82b083e707cc60b42fb810e08b411a886483e7000404f807f048e0ad406c81f300a20e3a162c731081507ce0008253048e0a3204fc09f079a000204fc2ab010e369c26480870556369c00081f3013e09441c0835f010e1b4c03f8da706d6000435d840106a1083e9738c1d05f5027e0f9867f0556021c3698da70002091c1af83590d761c1c386867d068e027c344820f063d07ce04382ab0da6369c0f9828186521a241af83590ed61aea0f9c2ab00020a341238281010e07cc6d3428d84ae3844961426d8bd215720b4c2fb04ad0336058827c810302049bc4087810e0bf41628000810f0004066948500fe0bf4146826d041a0dac6dd85f106b205a404882f70c12021c5c242fd837209b2162c25501f909b6136936c851b49b41268c6284db0aac06687d3019a521403f8001058a092c631832907020954128836b01ca0d7c0df8359080252e42cb830b079209b41e1828d0f560bf40e685732125102e213869d0e4e1264247422986ae1c2411444018aee109c34c42c580020b14066948500fe318c1269292858b024416280cd0be208346dd8401297218241404401819a17c41068dbb0c120334162825727b61d5c106836b0002041c17082fb06460d2c14041698af64f12066c0cd24920004200824b019a0ce403f8c630556506400085a9096e12c40b484550d0213cc36588cf112a38a2200c1b9019a02341c6c7bb21590bf66d287ab1d9e39ba17dc59b0841033604880fd05f600042ba82ab11a2024417e800105f615d415580cd0dda095c116845d001234b428e40cd85fa0aac62282fb289a00042ba85a92832077430486070e6a1cec39f93410ab605a435180cd037203ac7d28941062a248217ec2fb000215d496142fb812203f404894030002172c17d82ab188a12a422a9419000216a409786810d96232440982fd051e06e49ad869b20490bee15582c500020b8460b824b28320eac0b48c45000216a426c8cd3297222441a588cb0d9a1a8ca5442c79b7a1362162c001057b15ec96142bb99ae0c12155c5c9000105ae47f808682d3335416382bd1825019605e8838803f179403240078e1e41ca000c01f0c9e05a400380010992226a0b4c07f003e05a40b582a98f1619320b5c169000e00041af889a82d3007c3278007003e05ac000889b0d761b4c0b4867d05521fbca7e8f32855307cc04f94d505030aa486b828120c90aa614794ea83e702a41ac827682d3001c000889b02d61b4c35d83290d120d1c1ac870c803f007c39d8735000e0004042816903e60cd432493f10dde0964358824083e705a400380850116024c00f873b0e6a05ac00880010f6218042ff84a50d5e1bbc12783310ca61db40ae828706ba04aa0b4c01f06be01fc00f873502d6000432987b082bb06cc0ae401f8c12007c0b580010c1201fc9db82fb189a1e54003809302d2102a0b5c091000d007e3c882aa800f007c003864e82d31284669888f118605a415d9425183105a6a128af8825b00540b540dd8352075c2c3800b0181001e00f80070f32153400880dd0bfe180439d86a51e7d037600f845b000d01961a98278800f007c00385ff00ca160491b800b00a2037479f400780ca16040288493000e182c021c5db1591001e1b0800100ca160491b800d2892003c02885eb0a9a004400f8e7d0c160aa42a985d70bb639a41748c4d06260cc4197879505f6102c31681f9079e0e9c00383b52482010c272953b264a224443c94950bde320a003c3cf000215343ca840b06c2002c09683bb068a126424481b709b605a42f7800681bb301430f82e280cb096c116800904c2007c00080650f161ca4300838d065a5364120800b079e151c1d2406584c2096c2a6801100020d8473e80650afe07cc30582a90aa639a46a6831119e901961b0826104b6124c2a6801f0002079c15583cf0eb21e5c44394d90f2a39a44c8832f0bce17747118da1068a15f492081af036e4c0c9ac8499091205a4032840101b906160c28181038105a616281688927007c00094ad04b60984116800909261e2c394838d065a06cc3dbc1a90841124e000854d003e0d840d994ad04b609841168009289a079c7348c01110e075c2494795aaba0b146e6454d803e193c2a680fc8d7319f4466454d835202fc000944d295a02f4101801f04b6098410f822d00121bf4013822d0012087c00081e70a9a1084194838d07220d82155c2ab0ca5116e3cc93b70557331422d41e78eaa079a00fc001003e0aac102835906be18243ca92890d721aec36983290b8a19f494287070eae027c1078dab06464afc0f04795803e0d7c1ac80010d721a2435d84c90da61dae1a3870d8e1a2b9415d8c068e1b0b2415e8aba8e0f09dc13c800d0a8648da344cfaf0d111aeea9482c9057a))) (q (ReplayFast.packedGroup 6 0x240e1f491268dbb1a9417443b98dba450a038c3b900e107960f281de917b2a3488347af8002441a243c3a7090d1b768c982f120c11b4636e86d1060a109c45e43fd8f5e1d341fe42fd85fa45ca47fc803082122fe4718bb88d8f4574177908284e31b1c13888be91f3335c48b48f3976e4bb45e944d18c561342138c3f716f906760ce8270903f351c40f8e0491e306cc0d481de91db150498747dd85d634d4261415582aa0f1424a46a582321a9232ec3c51a711546089813c84cf087c18b85cc848b091432e845704cd132e3ee84cb07e60fe47fb43d78bbe0f7a140cfcb088e3f420f2c1e50aa104761eb8665023a046414082e691d3177c1f248df9f92443417990f484cb237c7a68265222d237e46f83f507ee3d5a46fd13907f23d4a417c34b16c90096417802491b741ac6ac8f2e8f9b40fc3e68fc8903334d421345df8bbe206246ac5df0bc624a2468c4d3087923362228dce9193479c1f68f8e917f3dbc1f891a88a1f3f3c17790fa86cb143c1b24863a372218c8f1435b86b6412a45ac2f51f9d226e82290f905e244a2292cfcf05ea44ca1adc35b1fa9043e292810e911320342f348859ea2448c1f9913091073d4489183f122591fc601e87f090e71d349da440586de1012432d4550bf9218e1f68f8a905f20bc9e88f56905f0fac417469789e61a5a41cd09f1e6e0fb4853482f87e63d3240fc2f31bc91fae01e87ea903712ec0bc87a11a71204e8a08fd705e643fa406d4550ca90d4601b83508fe300d401c8f168fdf1d9c3b0867110051fb657692ed16011ece3d982b48fd700dc79347d38a8239023e6c2ef21e90a260008288813313bc04c4215889e08523e1c773111112ae10084aa8f63528c44145078a0e218a3d7c0011a290a5600082948533000414c44d58cda1352166c78d05991e5601e947c831705340c54773aace00423b5c08b010a02440088026883318042ff808700221572196c22d06590b2616484188eb73f2481f82f52219015e00080568e1f3fe417a91bc8e1b444c89183ed1ea11c1e07181de8ddf40548c846e9a23a410417a8fca8da745cc7f684592325136e33284da8d9b0fd489646c7a3c23e241f691b684cf112c13391c28d773d4488986b987f244c235ad0611b9e45ca185c24306151ac68c8917307ea4632357c3eb230d1a9608e81de8d2f46dc806845923f51a26700867f87f2344a325d4d904b509169798245237e19722a8c11b0aa119263bc88732649171e300878b0f5e1c7c35a45a18b8e1e2c32786530e761682302ce0310d117be12c93f104bd0a0e14181ee8a9b25c45f1453d83fe14ca292c1250d2d09ae13582e489c30d1c59244db8cc6048a26ac34f05cd128605e80bf004d124e06a82e1091f1d6c1b0445d884e52ea22dc3a72929115627b8b3685ef535c1bd41898312149417b4433a92210fc003432d80120cb2205c4610fb10dd6a328374880313cc26a43e789de2f8a1c7c70f063d0d6e17a913e80271e4472c80130afa1bba02fc05f11e10d5e9fd87c886a300ec787431f89c2138c22f92d6860738f479742fd96e6463217dd103220a0fa488442f9a2663f3c17990fa858b410488e82f121ed0aae00081ca85030db40ef41f388ea1a6a0cfc001162d05ee000819f223502362cc86be810f0234043809101fa52b46e0408d810e1e442e3809104c2096c198822d0012041c170931b03ce101c4124087a6da083c0f98209011a4db404393490b92098412d832f020e0b8432781e702f61e2c116800903520a120f9d36d03e6083e2e48d4283e702449b6808726921724130825b043e08b4004810705c2193c0f3840702f61e2c39d873f0c02052c329809f29320c443ec80bd017e10cc013417b845a00242038e7d048205ec1888e6c833f000457e417b841a0ca4210414b8f161804434409f845a0024120908b1049021e9b58d41126e4db4a2680d5260208d404880870a364a4c19d4087a6da4dac04885c9295a0982000c001079a021c14082ab0002027c2ba814b04960ce40cf414b8002172c04381f30502000403f817b05661eec0dc8f2a810f0a041558001013e15d40438da705f60dac9c5820b066e0ccc3c7814b04ae083c25881b91279052e04f80010aea0aac0438da705024e2c3c786050aa60cdc36987550eae0ccc10582fb0b520894123941d1d4e062497384b10d12052c32582e90d8e0d5c38642818556000404f85750b9601fc17c8281058a092c15887d506b65412162c2f9050200042e5807f03e60acc0ed92850f1e0aac304809e85030be400085cb0556021c36982810002172c17c82c5010e027c000857505560bec369835f116a1ae435d42fb85fa541217cc0010b9601fc16282ab010e16a43d883e7163607cc15982b103b608b412582fb046a23b44a582f9037e1ba43b9852e85fb4eec1ad8da6858b0aac04f80870002091c0f985cb00fe0ac43e988a083e7027c00082ab105d065e0b8938082c315d430540b18162058204fc0010b96027a0bdc57b04a6091c9e287bb0569027e0bd84b7032e01fc04f8001058a092c0f942c5832e19fc0cb807f013e000412381f3856a03641e4838e832f05ec775817b00fe027c04380110002065c12582b5056207a42e1833b04e64d6c1b04197810e000404f807f182e091c02482fc82f700040f98251161e027c03f800103e6) (q (ReplayFast.packedGroup 6 0x12044a585810c9648da034c49900ae369c4a980688fb30d7c24841c38486092c1e781c30abd16b62d68ab48e17015c6d3837103dd19d631d84bb06760c5c24a45e78b02359c2f346618cc224d2325c00f0642181c22185db12e1179e3e983211a5a1afc49a45ad800254cc5f844d7975a2fb2267cf111eb20bcc7a44491821218221c9c3930be603fc63a4393a8f21d1c45489a5099e2c02181cbb9172e2eec1c98ba885c73cbc7c782f51e3503fe0fe80fe821304243c892670b920c0c30083cf1cca0b8c6014415997a26e2171c2e30cea255a181c109094a1e4493385c90022380c411930326de21a20d6c011131e009a084c1090c0217240d6807f0606105412d92c3128510562e481ad079e042430080110e761884443806f0fb10c0e39f8108835b04240d3c78b271904263258e031cfa172408487550eba1e5c1e781ad288a0c0c12d81a7082a129c244833b24322514248810f0cb251247364491800210bc200893a882b096c03784bb077603844a88415281e24cc26b9490834f1d541e7875d0606096c70194451cfa367407084a709220ed424492191b321c2c0d38fa481c3096c03784bb077603844a843039c061604961860b246e176c00782710a1a36746cc8489063d06b62e48109079e1e5c3ae87550c96380c2588499288a151c181825b128a264490c85ad1f4a06b413885e71cd916b62398fa486070bfc7019445088a39f4317858104865074961860b246e176c005800f00520eec76381e3063e110c24084e50e1a000443188390b2626ac4de85630b5a2294455923910860e7418149ab93562ac2084c64b1c0617240089267079e21a432981e7198a16042be862104b6254444393030932043c32c81091cd9100620084f917dd271e63785db29a60f8a217c001085d06b602381ac8c97004470187990b920f3c43485810c95137632184dc805b156c01649c580ae250a4e1c3210d3927060dc894280d301a415a43538faa0d4c15846998afa380c34c49a1955e2ac42758ab69137268489d47d98fb2122468143f1976e22a45e940e78b4a039c1e7407980f2089a050c89b07e2028202fc70b07c6007402f49bd9e0a3e3c07491329373011c09e49b788ea39d24d9c4b109721a6a4d8c5b904720962333c5650ccd26b623a83ce935754ec5478af7081e2be2073c0e70abd192e9db86210c95247e32c94b102a90a9e153891e9353474c77f908119c247da4d3c4f309da13e465b498f9042048a3d9c00116f5199e0188666833b1dcc3d9402380460672463c501118d1f6e11187da8bdb08842f646298022021c4c7438f8eae18a2009c0130c9d09ce1108272863b088c18e41a383460e3a0a5c14b0c9d266e4cd8b36934b2d8c64b837d19351d1e6348c770e8e31d24d1cbc32a362fca4cec5b9078a26722d2c5b9079e169412d49a19fa60bcc87e499f80022e4c55b82c317e5267612485a6856f08d415b499b97ea2e9c0758bee827704ec09a8026932f015c3ea8da69327015c1588da693072ac45f582cb177925fe55882cb17d50386070851a92cf259c84d497d8d7e0d0a4bdcfe90bcd2436499890d1ba50e7e11a839e92f3197425d431b863609624b9c80b04b10a0e3ab828292df0f244b5c3cb04c11a9635282e492d31d34604444b86de0c542ad42858896115c224900a825313540948284882b090c1258249065e10544a884110826019c06549679f620bd481347a38796096a228c44b23e21144806444ba02647d422591fa8ba73b94823911f0f4644ba2b8c5710ba641d42b1907083cb123424581e48e1f373c387434f862a0d3c0f7496581b6105a3c6c78d268125861c0879c858b1ba435082c48c7712ec31d833a8e871aa43a1426b99f6165c156826a92bf0dac194842104b50abe2cf82ae8c970ca432546418efa1902364c77f0d9125765b48a9305962d62333c66711c9256e608844b18292566018803b1d81255e12d833129b125561888cfa92a708d42a3481990321a724a8c25b065e53624a7c3270a8d253618c833a9297096c90c810e8e0f1bf418b8706928f0604717428b851612ea4a2c23504b5250e8968b771ea1119e2338d729283096c19884208e1702bc70d438b8cb204f43858115064d0c0e8dc909f1ae63bd206fc863060620e42c98dcf237a46a486e838b2369036e06d80de927f019c20b465fa0d60fdc7974659801a197a29bc6590a6d24f638583268ae3174c2b88567239924ee8f891fb089a46da49cc2e71a6a165a141c75f0ece1da414149338bb63ac2016c02d0ab924c69268d968bc7178c946492f8f724b6a0d6c1ad102924b659791c1202e11347ff45198bca0d5426285188d5f549c35748f59316327a416c82d11ea2de47bc492ba74209c2492c49d0119248e056817c92431bec96d416b9b4205aa48dc115098524668818f4b07ee442248bd1f3089e40422dac5b524b9038e00b80e30d49244e393838482bb030400a815c85ef1dec17b48ad8b92097a2c5c8ad04350e8e2c58feb07463fd2324c4f70c91244605783e4921b02bc0ef4907920e24341fb83f9233124367b483f51ecd24262a292368d5f243448483f50d5d24368bc919907d24622463c4311bbd1b1646386c48d2b1a3434a855c915b36cc4564909a2ee0fbc8b84907a2f245dc1fd8f60920b10e421d47b18c421ec2377c6ef22e5) (ReplayFast.packedGroup 6 0x4ad2155c2e1020e4ce417680fd258615147338049043a023c155820d28f60ca4a0681010f8e0d64173891502450aae17092c30a86399c024821d091e0d84a0187c71b423ea404782ab26821d54375839106750aae15581ca829b021c0a642ed81fa399c121933925e20bb41af82e109020d74923894e85db4ce407e92c30a86399c121835f05c2041c3c68cd718c60aac0d980bd1b060f8c0e542ab810e00041048189025e3a745f58b9d177d08ce246887c841300040478087188d07ae3a092f111f1070e3fc83ba836b164c119418980020bb20a6c00100ae2edc5ea8c6305822e1a04dd2d30b5d023e047817f011e026c0dc9296811f023c04d84b1029a02dc05f81c3013607ac0f6836b096206240da41c384563db43e44189816e52b41ab414da52e026e924808f013606e41c6409b8302026c10485c304a20cbc19993890136023c1049291097212dc25892491b5e021c0a681c3136505360df808f020e02f42588fa524de190c12282ab07e1026e047809a81f70d2c352409b8412026c56e8189026e04cc1cc80fb029a06a420341898412062204dc32f0962082407e9291020e02049c480bf013639d419e83a48137026c718855e867b1adc12d414b829618dc2e8416982d20982176cebb17a90ba617282e7058b003c48441cd839a45bc84982ef20490abe1c781ee816702cc1f140558a82015210dcbd315aa2eda0e1c731103106d60df88f1091e1d743b2874082bb15ac0ae91cd0ad2472a0aec5610ac6473a0a9cf051da20bc4773414ba11a4074177916681ff17cc07f40858be602140fa8af2826b07a409180da80bf2a8c55a86ab00be2a1a042c5f301fe2d6a034c15716c9017e55894f7156900b6034805f094a12641c9805f093200b4042824f0116054a084c1bd1381037e5f58bf1166646b45d1408580d2017c2528499072600b4049824900d2017c252849f0932042406f805700220212084c0571b4e265c145834b0561021624c849f049e022c042809306520e04084891f296206f43af835f0ffe269c49d410986d63e941ac859681bf0004581895d17ae2f4c19480eb173501a602f802d0116095404980111cb201a40a5891f04aa093c09a862f090609241e284a501be33a4084803d12ce06d445288ab000a210c934839d224211647e6413585da41042b39118821304d482540dfa21e425c934884f1156086c88c4069805a095402b86530f16052c084814b005a095402b86530f161d74124805f189a4edc60280011cb2093c045809300220cec48f865d02b61f7c92382dd0f6210bc06f84010d0234bc8de80690f4223220a5c49900bd04d6821902719da086a06fc0011731017e02f80df066a0cc4016824f04921b9c09a814a82a7411c10989470a49052e190904704261a8429241358dd61b6c09a405f81be00b412a80851806015c30d876d0f22499c198808b01260044410815d00bd037e01683c501bd04262be8e031dd1037e06f802d012612ec9ad86090212037c016809326b612ea084c0df005a024c12a84bb189a186c40380df005a024c12a84bb189a187c03f876d03ce39642e7862f049e022c04282490022380c0a982ff0716052c570810882a70ceca068211037a043c174868b0db9017e4a1870d036e017a0a5c43f25ae054c2d840df895e00b41e280df0e76052c01680df0116021404982af0e6a1cfc127824900221f4c19082c506762704240810f02420bac3228d0f004e0f740e142c58e7e0dac194815d12850abe01680df0296015c12487d306420abc1ae8996855f0dac330414b805a095406f8445049e092404980110c5e052c2ff86010d1a3cfc39f82af06760bfc4e08108855f0d7c06fc4af01be18220e1c36f021e120416e8753069e1914157928e826b015c6d383530e15037e34c802d04aa18bc1e28445049e092404981c306760bfc06f810908e62702084c5710dd2259c0da88a5115648e44218a1d0f2a410a06fc02d01160214008882104aa079c1e2805701be11cc23281b9026a137c08440df805a021400881c31c0609540f38445049e092404980df09020b1465e887f26b2110a162c0010e1e197c69740df80020d8419e833b06de15c422281bf08be06dc2808fa506260d2c48680de8387380c016824f04aa15c4317844501160924049836b06524edc0ae807f058a1fac1ce883f0f4a06d42398942836b259c7db835a821325944954069836a2052016c069092200b42e584a5079e0cc412d895729b6070c03784d10e0900b624880690b960f3c37586db021200442c087291ace0c8401643938afa270a034c109098e01a49ad849081cf015c7358da681c308d4a094069892204243ec87350e521cfc034832f0962129c0c080e10b72094416d80571606369c385824506e21a9a070c069094e12c419783cf0726169412d80e729b624dc07043938922042419785e680d31f64248801106760dbc03484bb0d7a24d41c983c3049618ec3eb43938212124439a87290fb20cec03484bb0d7a1c2c1b7855b126a17ac1e78489076a0edc1c98945283a2b82034c7d9067612443948735021201a42dc85c304960944325844b03721b3e39f89428897042424887350e520cec325873f0902043c22586ce8c97004402b8da7080a1774158406989321f64248873f0e521cd408483cf00d22704248873f0212))))) (q (q (q (ReplayFast.packedGroup 6 0x7c2089c009022507be00481ee83bf00240ef4233801208ca071c0090fba0074071419d98ca06721cac5810afe00b4130438d83f60b2c30a80c9071a17521b8c0090a390dbe004892886db0e84029436b801208042e6433d828a3aba18ec00910290ae63318394846306041ad41ed867a47941f491f883bb1e4c29740b7801203dca6a801f1cce06fc358409ba25e164488f4045879e26b49e34009816e0114004822d01361e8a05bc0510089026e1e4804583da37a4022809103da08c4022824f057202dc18e404583da336c04d81dd001208c42d4822d04b6011415cc02d0d1101160f680b703725354022881e81370774004823106de0dac072808f296e026a0f6c76d0eba07742d481ed016e06e43e48e35295a19341278045001208c43b2836f0ed20dac38594d501ca023c19d86c10136337466682f319fd07b63b2875d0ed20dac0f684d10e1507b60ee85a91cc107762b8836d03da0dc41b581dd0f9202dc26888a083bb07b42b887650eba1da41b5825305720774385457186da351c0f6858b1d0e381417a85711af9162e6f2857105de35f22b8c2511bd10db60f681b906da344c2b88e010b9208c41fb83ed1bf637cc2c4c73f0fc515c611881ed06da06e433f436d8b9206e426887650eba1da41b5870a83db08c41b681ed037a0fdc75041ed83da366c6b685711d563a1c1778e1c8ae307b46cd82f51ad907b61b680b71bfe38ec3b2876d03da1d743b4836b049e359c96a864d0e150db66ff800100120db41b880451a6238746bb8ddb053a225c5c0409b80b200c42b2859301350276337809c8827036c209447f88fe1a6a0f9c6e703e515be23883dc8ad703a47c6445f8912117a28cc4451cea2ce222fc45f11a2007473d43518eaa1462153c62127cd03fe1cb8350810b021429080fe80cf019c153455fa7ae112e043844a8a9b2504130426786de099a2a5c36f0e0d14fe2bb86d084070fe448b406584060192135cd5d04d514663b085188a1f15d42ed85c90c0d13c65d58260838712240e144d181224a5a225c60908960d749dd444b8c12112c1ae88708897080c95b416b8bba35040b5440b8afe34421dbc50f208d01e601e8567000201e2110c05b005e088411388ef19c2112c0fa87e10efa37e46e4432d807e549a18dc259065a218206ec5ff0c020c6c25780dd0b923cfc367431b874218042e492370796096c1d08601246e11d423084af09620c6c3c585c9010e00444b7886903ce39647328671062248641bf812881bb037418dc76d034d037604386010bfe172400881a70c3a188430f80570d2a06e40d9835d01ba52b40f483b708161a94189831a8817021c008840a876f0edc08744cd87ea240a079c83d108a20fc91c87bd01e513163ab875f0ece10b2250d3fb00590f9e1bb83e717dd12469ad854c85bf176c16f448fa1ee3f2c179911c843f52b410f848d812212160ee801f04c10c760dc87c8851b52b43ad421f8e6a024407e821f0122077210fc21f0122007c146421f810e0c843b1822d0012087c3eb81ef090a15d410f859b0fae0c74123809101fa06e47d24485893212bc046433f8bb60cfa232c73908e20b7c7018e7d0bae36142be83850bb22472228c4590add075600088ee812f21ec0ea80970909112e2b3858a8887093c00f442d83de0e149fa8720883b13c410084ba880f53ec66942b984a20ae200bc011001e005c65e888a85d732f417544019b4e043a02ac0550b0a22da1f1ccf101620702119c23303bd09de13e82770a9617841b8830487bb1b9ca1c43bb993a30d21dbc4bf06ba491a1ccc057293e369a0c8c00106c60b2c5438aa915462abc552814503ee145c0c885bc872707e454e4391828a059a1c7c1f712d90abe34d8727055d073e35486f7083a520443b88791102227c0e784cc871b2d5441b87c510ce1bcc078438b8efe1de45fa435b88ca52c21abc36b290a1a6c00f435396ca20bc26282e485230b94173801d05210d463f88350858f0b1c400434fa37646a41f791b6867b0fd442b426984d2206218ac411082e07a448642dd8cf653ec07642c183de0c542cb42b9848e094c456427b806a089a110c02f0f95055e11086fb02ad08f609b81330442009c410892282af09f413d859f0a7d0536028802c8203536449f824081af2fac040c8a9177d01f63bf807c803f03f40dc801e80fb1e0c5f8402380022ef403e8bea803f03f40118d3307020ca400f8251010e4a4c7d283591271008e00f824b04a2008c0838203017a0d740df93891f4a491c32183c9090209140a681ca8047007c2e5808f0676092c128836104060b8404082b91cee3e941b082dd0941007e07e801f01ae096ca01835d12aa3e9200fc2032806035c12d80bf003e0cc416088fd0abd007ea0180d702ae007c194855e803f035c043860902ae162405f825b043e080c08087c7020e0b846c186fd2806023c19d836124320c6411e8023003e1e7473c83ce82af02fc06b825b043e080c08081070dfa500c19e83290702055c1ac882505821c4436f83a4867b023c90c8fa482af041c106929312bd007e00f815703dd0a16142845085db421c90082931f1d0b062a087b685572e4c5e182c117e5035e07e94ad01fa012410e8e672586150417693390556120406b820d02021f1c216954e81af12041708107091e101c06b87c7085a) (q (ReplayFast.packedGroup 6 0x31473f41c98a2a378c43683cb109233bc1de94b51cc504c674984450892114c22b8e7f1c96357c062cedb0a8a4224253846c806f006c74683f91c960fec74183c907962b147448cef1b260ef401b81311cc500de1498ea880373a4c06281e51c9634a401b8df51cfe0fb473885db043e3a240e48d5f0036114c74184d308d2117c1ef891124e60c8210fcbab02c216cc3c584190c8e10e20e4c0371bea39fc1f68e7108a2116441e800500363a241e683c30391006e01b801b1cc6117c1fb8e8283cb3a4c28983c9077a3a2473183ad109a1ea46bc8d5f05ea10a46c985fb1cfd074e6948e8307ee392a00dc01b24b20eb20e4ce6301f3055c67740c5852a0314304821f1bee0a6414a85db018a3ea4a688d8b1d26074c30482a70a2200049988e4b059a2f4c011820d0642182407c8459089a07246a48d650e66015c0f285b085330a5430480c5054e39c414c8e4a854f087c9fd429983a637641ed8847107a3a4c1f48e83037611446af40c5852a074c06286090532362c998835f1b4d0a6600085130a2212420e4c45308b235a2062c2950c124d6c0e48971018a549c016804700921d6a14acdf7052a1e5c02b938c852b37dc0e98001010e145c2888057178e4cc462a82ce83a73a4c0e9844b0abe106c6bf80471bf9074ea2681d3054e38dc0e9d44d0002145c28a8511178e243c5ed41c98ea2144c0e481d30e9214445f18b0d059232d20abc5170a2a0eba07ac3c9179903c617289b505cd033631a843a808b0f24022409789e613b45f1404581de024c04b84451cea12dc10080cd009e070425381e3033212e41de841d050a53940228731084e015c1db40cd819a03be100808f0266005a066c4451eda0e942a280931cea1104142818104c1025e22284b70a1a080404b86092a1a07040cc94a106c1025e2228097019a04cc09b8edb0a86055c00a823c819b025c22284b70a1a08040e084a703c6066406684b9083a1dbc1424097888a12dc2868201012e07042228e7503022d94222850d07ce463204bc1a503c6111425b850d094e12e420e869b050901de04780110112020c1b540758bee01dc60684c900e901de03a84b515aa308a03ac075181a03bc03b94a1168101de03a8c0d01de0d5c03b8c23281a1e64453938d26d6186c016857f1d4901dea008075181a309c24f8c2308b617dc883407586ae2b040fd8c270f0203bc4548c230f2e03d41bd883710ce1f1441988cb096e2d041b1862f135e0a54307861f1836145c06484ff01e2102403b8075093e307c3548147071e558c04b83a90ac638b214ac0ef11524f9c61140f580fe4e32077cb8707fa0d5c4858c0d184e30943be8ac10baa20dc41888350f8a1fec45d8639184610dc2d480f5017617e41c693b101de183c14c82951836030c039822504c6490413084d9067e00b221bcc2507fa30341ab8ac10baa20cc4658c270efa10da1fecc2507fa2d0424385f718462d04613845b220d121e1ab8ac103ea309c3be84871836032430a82c9170d121e9688357158207d42fb8c270efa5034272832917f6049c3e0885b11722e1c05d85f901e219041ff80c30c1e0f4492043fd896e308c6128357158230e444988bb111e230c9c5878f18522d7c1fe8b8688b70ca40758bfa81df0d5c560842f01de2e1a21bd563093e307a11fc027086e1ffa038c23f00e10d5e9f0835706e6021c0c4845b090e12d4611448795aa0d5a22dc4871846023c5a08357184e021c612878503ee0dcc5c381890bf20dec5aa88330c1e185443c8c1b0bce116c75e448791520d5e24385f30aa2309c246809104d21a6c61483570cfa17dc88642698122021c2f8878f003e11746998268891b175c2a8848706be1a6c24645f780022e1a2ebc5f3011e2d642a88c27090e024469985d725a217c461194a51851175e043835708861e3c2c285d68aa3521424340f9811e1544020804701f117ce9c38487981a17cc5db808f010e31dc5ac80010bee31d40fc85f9090e243c3a345f7800231e40438c7726b61a6c63d867d0bee2db22f9c5f3096a31d22f9cbb7094a121e0438c770bf2023c5ac81f90a42000463981470f661d1c3a7848728a9179e24f9375183d17866bd805b1ae110162f48404869b015c1598da6833b08e40ce41eb8022096c1e081ea83630d340d8901305de45820d8c2f10361177e18884d483070a1c72a8800801300240c144c5801213122ecc0091f291546004855080ab002402a42af80120aba216c00908591076004841c8887002422144658012119200fc009003d0c5600483148253002409442c180120b02134c00904d108f6004823c8baf002440c40fb801203ea15dc009057505a60048168883f002420f41e5801207922a6c0090a991746004891a8b9f002448945cd8012241222ec00908b90d4600483508a7f002429f45c7801223a2032c00900c916f600488d48b63002443e45af801223c22cbc0090bbd0f5e00483d68b2300242e3458b801224d2274c00909d114ae004852a82fb00240be458780121b822b8c0090df90e1600483848ab700242cb451f8012161a28ec0090ab5146e004851e89a3002428d44c38012130a0ebc00903ad10e60048438884f00242134421801210821e3c00910dd05be004816e874300241e3438980120e2208dc00902350c16004830484df002413741f18012) (ReplayFast.packedGroup 6 0x30c034835d0662008c36d8051017e035c082850b01e2034a082c789002204140f540d786620d742a282e700d2025c0288fa4817f01a40288331017e335c0db81ab07960a7a05fc35f00d2014404b949f00461e241ae83310ab61002034c6db06ba008c008835f017e4aac034839900ae0dbc18286ff0e020672034c0bf0662025c03480d7021d041611c82ba81af1e241ae835f26b6156c9238cd70c4a06fc25f8ae106a6086a034c0bf0db61e241ae83310672025c011801106be035c172855b09aa2554923800f003a046466b81b704b612fc570806900e605545958375176d035e05f80d3812e043a05fc35d0662025c011835f048602fc17480d30732226c40983f5091d034e66b82b1056a03641dd40bf8db602fc061c05709d102fe19882e90a16140c05f84a5018502fe28584e5012e008c1af935b037e02fa061c43d058a10ea05fcae10fda133c05d80be812f041404b81b9079602860de88ea812f008c00881050142048c198833903720d7c0d781bd034a335c61a949f012e369c069854104ca11dc76d40978e021c0c0de835d00460d7c9ad940f11d619ac0b2944708ee20041c480d707e2030c25288830322025c18140d39b4e034c2a641238b8216dc36c81bd0575048615894130bf902860828023002206f405085b5079202841258105037a335c1ae81b900460d7c09092cf023d04861588120814304140de8cd725e20d740dc802306be0aa40508051278a090c2a294ff03020cec19381e901ce0992050c105037a335c15492f106ba06e4011835f024602843aa818104b63a6490c846d1b4e19c407c40a186be008c08281b906ba06f466b82a90246013c0d281af04b615c43a085d10e061c040c0833b1d32099c6d389110142214a091c1bd03023a64090cda704c9041601181050059045e09b836a820b04140b2857f00460d7ca8680dd0642387c1ae834d29fe084a082c02300220d7c08294ef0372543406e885d067e369c4414105804600b2056c0ad2a1d01a63a081ef037e01a207bc10f06221d6a069c05104c902fe57088f2817b053c1b540a392b60a046084023a6da021c05f80bd289606ec99a87c703c607a40f2835d0046028c02b80d308f61fdc2c18f6d08d6136c09186430e761cc4393840505cd034e011933501ee007c0dc80512935028e01180a30372014416d40a3804602fc0cd4023a89602f401191130146448c1f08e1b0a061b3489840a3a8964cd405f808703761f1c0f181e506ba008c07b80d3037242ec10c8ee5222603540f480a3020a048487d81170456411a08bc2ef1f9d04167e78031070e04148958123089e08ac8238795107a441c3cf895500b24262069c01f220d008e99a80f701a603540f180bf010e512c0dd87c706be008c4b882070a8215142e183cf0386045c2428581016d045e2e18545266a021c1ae80f703d2078c05f944b03761f1c2be81b90b0a074c0918d5704c1008e02b935b010e008c05e80bf011e0f842f1850309ba231c11f8117031212ec2e78696840f015c99a808703ca03dc0f481e3017e512c0dd87c7040e06e426d94d50e761c9c2d2826c840f06e499a80f7003e02fc91b949a83cb4cd406a84e683a703dc05b825a83774d6c2ab8549043a1dcc9468607037e25c41638981130e52244ba41618e761cd41ae832101f250742c093ef05f234b400784c281f3084c82394ff0a4902ce3ac80b301f1055e0dd808702ae0cb4205802d05f9055e0dd83c50bb6021c205802d0c1616040b08e7d01f206dc0ab8e0f09a6140472c8c03078a024c4b98ecb1036271a0ddc5db0c160584043839481f3176c0dd840b01f2182c2c08087005a015c0de875a8377176c30f928d08162712059c5db010e0044300873f0376015c30f878707be08bc059928d1c4a00341d289428377143c3294157862a4e8207cc57d1ded03163aa878b1cd900de54380371fca0d641a38aa4806f1dfc0fc8127154e07e441985aa803715dc213855c8007006c1e180031cc5006e0018e6300360ef4725401b82ae00dc00d8d931d1203146af80f91cfe118c244843f05de38520abccef00060f1473140f9889e377447240c58372031201bc01b29aa0312001c0f90006031400d8e4b1cfe00dc2a1857d1d1a0fac73883f5299a3a0a01bc0f91c9600dc0dd81571d05072600884648377024406283e9065a39c20abc1bf018900de00d80031cfe118c33180f91c960e9c0628cef079e055c371884b298e21540dd8e8d07d639c41fa80ab1d06134c01b86868377006c39687250742143c2f68e7107b637620cdc4751ed9000e00180f9803611d407c40038006392a07cc01b018a530c741858327f64c7c74683ef1ce1000e0018447089e357c06281bb1d05000e001883d000a03e2001c5130a2a066c2128423000614d41ce419b90da212407cc3ad01f20f3474440c59a52031400d83f91d1a066c1f682df1ce1066e062839703a504c627e819b040e0702062c1311c9634a46af80330036145c23a94af19de39d41de8d930792398c74480c510a217843f480bb1d5104c600d87f71c9503161d6815719f100de245872f0b8d006e01b8d29037e006c7468e83018a0fd472540c59d0604c474980c51abe072473a82f51b2507261e483cb1d12144c28a8cef08c20ef473f85371cc5031674181311d260f2423b8e890392))) (q (ReplayFast.packedGroup 6 0x1a44011800b00ae00fc1968f6d2515011602b8767002224f4055913122460fbc896401b84b626440eb854a801301dc035876706ba002c00d832f298201140d481b90e4e1cc4a6a82010046004404b80090106061c12d817706850026197862b060e096c04481350011025e03b806b00360cbc02281a9001653541008023012e18ac18380ad04b5025e005866300ee01ac00d80450352535410080230022020c3e78233030e0ab412d4083865e0c1c12d808302ea147a03bc06b00ae03341e4809e80d7006c19c832f00161c9c398842703de01ac49280ca80d7011400594d50036129c100800b0e62109c39381ef00d6075c197833900461afc2d1807704b501ae19c832f02ea054404686bf0b46096a00dc045035206e400587270e6253541008023002201ac0f780970b5e1dc41e380d3015202ac6f885e90636166400d40d38e4e1cc40f784270df600fc2e7808d04c1025e05287bb00ef022406040558302025a022c0cd0016008c0228dab00a201dc3988339096200449fa805500a7015c1324045819a080400580d300ee0ce41ae84b127ea01141f18b64808b03340698077030e002c3938731212a008c008835f26b6035c0298583085a015c022821a81af034c066800b00ee0ce4398832f01ae129c15740d7819a034c100800b212a07040ca900106be4d6c02b821b1eda028a069c18102fe03d413040cd8e7a002a065c26f08b902b604481750639027e89880178d9a444a005c09f037a027c39f8023002e0d7c0568da7013e142c00581bf0eb639d435d40b1a516549c35d40ad886a027e00b800b0046004405680b1019a032c3c585a10b9209641308063013e107c03f875a819702c4056800b0046005c1af80ca819b4bc400580b1015a008c00b835f0022335c06980cb9b4e1d6a058c0ad002e002c011801106be02c406592f119ae0d7406982e91b4e237a065c051015a0d74058800b01960ba446f40cb815a005c005802306be369c06e83a3085d02c600b802300220d7c05880510196369c02b841e819702c4a56800b123102c600b800b004600441af92f119ae01440698da72592012488191092a4e0fa488240ad816206e4011801706be02b46d380c3a26244b41fd8f5081670f2c13240b186ba02b4011801706be369c190941d01f102b60d3800b0b4201fc66b80b30372220a04bc17f04c101a6a0e8260802f025c1ae801700d2002c0118011015a335c05882b1056608dc0f480d9012624ba058c06906ba005c10092cf12e202c41f18553018612c407784408187008c005801700d20d7496780b100ee08041f1827501960d7c25f82450185032e008804b01262482058c1a5026604dc2cf817c815b02b4058801700161894065941d034a04cc09b859f02de13c2065c069002e002c0658077840207040f081e300ee4b9a065c057051902c600b820100d2002c01180110faa0acc11b81e303d20364255892f0382022418e40ad802e0804034800b0bba21c405680b1038205bca0e84f081872c0c17d4017802e002c035c057220d005e034806b002e030c283925c8187002c035801706ba1684011801126b603743ea82390b2212ea035c0690016501c11a92f106ba1f5200bc06b06ba002c03480170372508c483801d80a20ee200bc35d001601a401180172326450c1798fec802f0b94173801d002e154c3df406b86ba1cd43ea855b04720c84061806b0b021f0a061c00b0771025e3c5938e80d31cfc0df835d0a16140ca07840300d239d49434069837a526c005c09701860d7400587370e5603c402b80d68017002c06580cd018601a404b835f19ae03cc0e081e305a20acc11a80fb1f4903ce0ed82011daa0ad2005c02300160d7c6d380f081970d74061809701961ca439a876701af0b047d240cb80161ca4011835f0e6a1c2c0b0400b86ba03340618069012e008c1af878b01ae037439f87290c0217fc2e480f30b16015c310802d074a002c045825b01ee032a079c0110ece05c414182c10676080484a81c107c617340f19333021e10bc022824481af19443c580cd00460044069805719ae187c28183d71109034e27485b50551033604b802306be03341ae81bf01a6029406b924701e203cc1428b0281e7230424040f18186025c16d40d78186025c7d240d3819a030c034809700460d7c2d7817706760c4c073810e819b033406e8023094103360118011019a06fc2da40cd8f16034a061c251019a1e2c06194ad01a7552c32640c3819a1e2c02882510186193402b8cd70c3e140c5da8024819b0144061802306be0334069850b0a8e335c47580490836369c65e82b681a70334011835f1606090c061824f04a20f3c066815d00d2025c1af80d3094e122419d892d0a323ecc17f859300b206d491c88a51f6e15e43f98e9d08b24802069d35b06be008c0348243049e09441e780cd0186035c25d820102ee034c07892870242163411740f180920c72069c69301a61c8a06bd413076a1a4c391890b01a71d0c3a240cd818609440ae8243049e025c1af9133225e444c84c8ee5006203342288fce819b01642c980f28187008c0a640bf8186387a034c78900d21b6c28e8023017e181c061c57f005902fe03486db0662008c008860101ba0d74394858b01661e1c4b8802d094a03c4066867080d31bb401186db00d2014405f80d7020a) (q (ReplayFast.packedGroup 6 0x19a433681f10b11046e89983c92226113408d8121808e251c883411b8792444c823870d1b9e25ec1434113800a046c00c912f022617ac15e86ba8227044c7e7941d2261046e08981651f9d044e04d8113000a44bc73a80188137046c04d8fce8237046c2bb83c90242441ca6a86e51285046e0928005225e048c00c811b220d048e2c18e750243411c177910707ba43ea002c005220e093c82383cb0a4a046e3738d630217444c8238fcf225a0bbc87d866525820fd489841059ac644ca002c091000a44cc04dd107010711e403dc009199100161e5911300f6411c8838005005a020c466407b849e441a002c041078a447c1e6809b225e0f2c8898387208e441c2a78249128e00b40029239213243ec89883b11d2e196c1f58104806344bc12891068033444c772812111ca441c41e886b02123f3c00c867305f2239442287bd107a21ac91c8031070e0b541218123213244ac10b811b00b2363c08584290d5a2d443cf807b018e07d40c74123a4de090c17f8d73213100668899133003211c4a6a8118803344cc15c912b0aca130432b80190906358c15c912b0246057c10a41238dce4fd42c283dd043a12eca0681dd067607641854121a22604847e7804d1b5644cc226912b0462441a090d11308b2113c899912b0572441a08dc46711c904660288942822744cc883825104fd043e0c080c081f31b4c07c4105986e16fa07dc0090a7103e63d786b481ef002423f403b807a256201cc03b00721832060c115288d029e3aa852e80970f2c00a83c91cce098200ac04b0336007c733804b01820f2400a80a7014a134407b81d90b5d00561e488c1014a00544c885ae802b02a400a84830792096c1de84991d6e4fec2a0824109b2174c02b8df081ef075c4c8812c81eb0894176920123fe193c31b8e0b079626f481040f380020b62078c35504f903be004860881c7000468d829d0611037e1a581b081af12645ea40d3886206b2066d0eb02ae193a065c797010e0044302864e8187313425d40b3828e3e8a058c01f04ad02b65f58ad5177d028e01b8aa2812f2ad455180371561022e0178b14811315ac898408583fe2a9a041c1b9100101de0f6834e80d7011c11d815b02f2075c3ed4053a432096a012c5cb2975005e5dc8bbd11c62f02005c08700221e1a004c00b0e76009400480cd001644c423a80168007000c0e740458006529a01fc003113d008e00188a28037000c44e400980360094004804526b6008c01f835f00161a4458d8001010a19cc47180530c7222ca029c02309322ab2022c35f0016009434880090002006c0118b1b26b602143398bbd11c625da01fc00112fd006e00d8e90804b006c74880cd00360024005867300460d7c9ad805300d6011403b835d0e6211740f780250d4601cc041803f058209241454083810a2c0c58d83ab1a8a2ef424d8b2680ef1c9c0054045808a002a035c01b0016008c008806a80a7006c00580230022014c035c5850e621c9c21640538002014c066801b0016008c008835f06ba01ac006801500ee02a444587310e4e109c1c293f50d3a09e42c180f3259101de006800100162d9414480ab1eda13340bd406b80360024005802306be01ac5b287310e4e032c0f792e1004901ae1ae801b001609f4380838527e9014e029800b1b560334004802306be01ac12582490dce3a646d380770b06027a03bc02306be00240058dab00a601ac125824926b61b9c74c8da706760c640668077077a027a03bc69d0cc619d2035c053001219640058dab019a006c011801106be4d6c035825b011638bc1ae828b0d1e1b5418282770b4e0ac41e08da7013d01ae00d800b004600442dc853f0e621172029c00b1b5625cc0058dab0046002400d835f00d6014c6d389b100224d6c11a807704c2020c34784c50609020e0398f2501bd01de011841501e901ae0048659001636ac00d835f06ba1cc439381b9035e07bc0658b65004a096491081130ed5014e066800b1b5600fa022c01b0b9d00fe4b7809e804b098412d85871299006e066801b0792015c04f401b8012002c01180110036189c3118695008a00fc01287f700a5009632c80570eb21d9c00585030b8e1fdc012403f808a002c00d803f0e7a002c01180110cc6200c2c18052807f002c02280230022006c31386230d2a2044315861f00ae00241af935b06ba04ac035880300ee015c01f92c880ef014401f896a80d7160c2c28b650e7a028c10d404580360024022854500ee020c0dc806a810700240d981a90046004400594d50c4e188c34a88110c560d7c04185af15d2046c2d8897102b6056443f833b02d1020e00580230022189c3118695081a25c465e900080ef0d7401182ea80d7008c008800b29aa189c31186951022015c3b3835f26b61f3419d84bb02b6293a022c0230022002ca6a862b0c4e188c34a88110c3e0d7c9ad88030372199402b87cd007f198c3b38acf0ce9006e005804529aa006c13083cb00360984022803f0046015c05840458036015c0228261019a02ca022c01b00ae0144964401b819a006c02b80c28037002c39e87610ece0024005802300220d7c9ad835d29aa006c31287cf0a120cec74c8235007e547c49e924712f1006e0d981a900165354011804504b6006c18340458c9e0d740d987590046038c005800906be092401f80450676) (ReplayFast.packedGroup 6 0x3ac33e808f096e002406c822d01a601bc0b980bf094e18b429e80f709ea041457786a900462b440b681408047023c55e8369026604dc008823b017a20843dc823d01b602bc575861901e61c64461802281e71bc437b86f915e203cc56f410581a603ac29e80f709ea19f40fe853081ef04e407b40f3863e485c00340eb82fe030c034817f00de034c09c80090d3606e4061815f240247f47c68f0323ae158c6cf40d381a601bc0bf813900121a6c06181b901e603ac07fc139096e023c6518c751602129c47a40f38372034c037817f0272002434d80c301e603dc07f87172a7503fe8c18ef3233e3dac23e8ad481ef023c5768c7903fa19f425388e318e503ce0dc80c301d71a148c18ef3233e3dac23e910c81a704e400484b7011e034c0758c7b15f2323c25380f18d0207f44718c8281d7034c0bf813900121a6c25b808f1152329458c84a70d0232c40e381b91571034e0378009027212dc0478b1f192a32ac6608173017e310c15f837880df129c06c8173026604dc047801100de034c98140d982fe030c12f40d381b6045a046c553011a165a061c0090792170c2e481bd0372017a05fc08f0022062c255408b865203b2031c0270211010601380f2807b00f40454027a7c20822001c4ef0005004e00082ce801f05fc1e680130cb2003a009c0d3017e11cc0dc82fc801f05fc02080d30bde018c1e280d90022009c088835b001204ec00886091c063964009800f092a030a06cc0110712009a069c02d017f11dca5540b58bea13e44398b54814700241b04085810e03ba02fc8eb1b7e09c201bc2b5062e077a01ac0010555005e00b8da680671e6c10881bd0a5d00a6015800101da00a47d5402b800216b2014c00101460b0c59080eb16fd006600c802f00563cba00cc019005200d476840299d72006601980290122004425783cb078a00dc11886e70db6251c01692ab066a00643f780090b7a0dbc4ce855d0e120d8201bc3c5095e0f3401b841100be00240ab860880bf0f2c0508032806f00cc01484b9027a044408a88d328aa22ba019ceb501fe0f2c3f88f2d00663e82010c1470041003e310861f2835003600b833306520cd40008009010a017c4cd80ed01b200dc5f6833500024f8455a81fd06522e9402b92a30ee60814078835917620b5c05a800d017e2304016800f004e0e042ad91610a5621040a583e309d60acc5f381e901a5003e007804905ca13dc0a540bf8ee60704a15888b0ed60db412182d0801b1dcc0068df1111502d602b92a327c21dcc42e813b28460acc0549161017e02d407b811e81e300042808be71aa61bdc3244037800203b44cd803716462e840fc8407102e18dc3a58648806f00044cd93e1006e00041ac84d6806f1aac000803711c24bd436440ed97d613ec5f840d98002266c9f0867d156a2fb45d28b3503fa03b406c86091aa647f206cc6790d06051400093e1156a07f44cc89950eee18dc31980d90e963e02076c0010a522fb206cc3671122223440e801b061a1bd47c9405f802e002419a833306524f8400080d90062266c02f80ed17d62ac45f68ba116621ddc35581f5067903b6000838b09ea148c448888f0fa2232c46184f5000203b41c88141166903b60008ba3174a18dc47b40d997ae2f4c5cd80eb1655005e9f0801716360ce4084833100f6051404e8009009a050c2a38b02802f4f8400b8009009901ee000807b1545005e36087130f3a4f8404e801701b2041441d81ff106e2254076849d160503669f080570676039c11a8f710d7a036415881ef0bca03c2082d3e1013a000455381fd065e2a7c5cb40178d820274000867d002e0f4c55682cb17b9005e55381fd002d021600493e10b52172c02f8085020a013458d867d080e12c4084c00122d62cca082c5cb0012000404293e10b52092ca0983290666266c0828b3517e22f2c0fc86151aa61f92082c5a901822a1c14b8b22818319f42034085a7c200242d485cb0002092ca09805f17de2fac4c2898915622f1c04e8bed0c2a0ca41998ba116620d9c3d3858e80bf0004018805f17de2fac5588bd3013a2fb43bb832906662e84598812f05a5017e000803100be2f5c581840706662d2a02fc001071602141948333133613d4291805f112207f43e882dd166a0e445d240858002013458d82dd03fa021204ec0011305026e1e4928680f72e5c1658ba2809b00044d14047a9aa110a018d3992a1500662088413022a1fba00ac001000b00c48838fcf000a011c13f8104800b0014128912f003217ec00a4047802a011c2fd8109008f441c00a80472266118c03d4047854200540028047009a098412d8083013a084a026c015220e0134118404787922702018d107000a026c023804f1ea203f40189112813708c400ac09b002a44cc23a80c108e204264a194ad013d030604d8015226611e423a8471220e1b9c08540158136005482380c108ee22d2060c015208e19cc0848524806300b435c4015802a001400c8030802b001404d846f220e005408c409b8136044c8238525000a3b940899047005e026c899811b225e441c0c080c105e2544c87d81150cb226e40c140c1823644bc04d91332256001477287e710860304a8191128183441c0c0809b02260304109411b8226026c109912b0136044c08d859b0242088c1e486bb12861c342ba85db0aba)))) (q (q (ReplayFast.packedGroup 6 0x23403e880b000a02342e4807d011e369c8358011066a0ca419991bd00520bd40198ff8811f024400880b0811b02048dd800b0bdd01f62e482530af6023403e8e1f2375023677a857b213e001402b90dd05620a74961800500023dbc9b684bc80fb020412385eb057a01f2040c5eb000a46e4327806e80fb25ec9434079a212418c8bf8079232d019e08682b08037203400d405f917e2f0201cc1e303b6029c26f402580723e82008c081079200442bb85c900be182437183c300fa0094420808e804b203c03f841703c64c7434d88410a0900461af8067011a019c00885770b721c7c1e480ad11d60f0ca2a8077251a4a7c32a81030aa60acc0f184df08c60092047d28d00ed0236450807c811708d40464067879a03f41e186e300ce025403e40678dc60f2404280670d621bbc23893f52519019e033808f00f9019e1e69293010a1b8c2bb81a126da01f4170810700ce022c134869a80cf083494280fb016e1d5c1918168805b001c96d400b8012002c0578e228017033c07785c90012380c016857f00164edc0638087002221a40628c051cfa182c033832f0796014a033c0ef0b924edc602833b00ce030c0778087002204041df80aa819f012c01640c780a200b2061c02d0012030c2bf8e232661030e061805101de024c48083410472019e049800701de01441a08201066612dc004840b0afe021c00885c903ce12c40bb80a303320d140e080671b321acc11440c3818615fc0778621018e0cec301823503d21f541399254818f319c07740c39a2e03ba05fc00708d902f67c789491e5d02be2bf802c815b17242e584c68157150c2a985db11fd025603f8ebc811f0f0c12a85cb0b92041c07e801f012a0f5404784a926ea1e4c4c6845c811f172c12583c304aa041c07e801f012a023c1e4802d0b8601dc238856f05150256055807f1d7a4a349fa847108c6190a045c3c9005a095404581071a66007c0d0847108c603443218076811712a42e4800d0b960ca425884a90b9200a2040c6e3257d01f61e4807d010206fc35d40818b92495a03ec09f0a1e072a016c085005901c684380f5000901be31b80278002009a035c56d167d019608a8007288d015602a806f00d22ccc0358bf100e22f54097806517ba53cc858407180d655aa037c06b17e213e427b84b317a901ae0328bdd00d22ccc013806b17d601bc5df8c410ced01be0358beb26b62fcc03784f90ced01be0358beb26b62fcc0328bdd0d520d645d7867d0df21c72035c0550efe01a4599806517ba0e0c44888cb031901a625b8027015a12c45ea84b717d60d641af8baf05462fca032c4ad093e2fac2528bf1004e0df45df815f0116127c5f584a517e2334c44687fd004e0df45df8065156607e40af835f17e601a45ea8ee31d862e8c351874f02b60c941cf822d00d50196252849f00ca057c0764065812201bc5df84a517e2127c5f580270c52056c669888d0ffa217c04a807d179202045c780d500e2019204ac091004e49b45c780811dae2f22040cbf7019e0e9c1168d390fbe0d64923407d96d60ed436b85d880df127c5f5953b09e6035a035c8d9171d009e013809517b9009e03e802706522efc1978b3303ee01bc0578bf0804f01bc5f8806b17d64b445df80811b4e009c0fb809517ba02be3548a9100a902560358db6810301f402b806b17d64b445df93e1156607eca0386a300de2fc45488e8080fb01ac5f5935b010201f403590f117d502065f98ba300d62fac9aa8bf1068e4b7a03ec06b17d62e8c79c806b17d64b445df800917e612dc599945d106607dc3bd812680df42c4035c06b00de12c4599406f810200245f984c9294a2fc2035c06b09920202035cbd509e62fc403e806b2a762efc1998329166602545d1406b97e202bc5c7806f177e02f45f8806f177e2f542798b3300d62acc2f8840f17e501ae5f88b3300d61eb45d1406b97aa2fc42798b3303f2149c44888cb0fa201bc5df807d0d02059c0978ead0a761b2409f8fed17ba01cc10281bd0d460c940358eee817b2f54279808f0126082c9c58ab3094e1e3c0fe80c717ba2fcc29386a90cf6239c448888d25ee1d3437b86f911961ff42d48be5175e20ac11682a50282098c5d19531086502be5f88bd500de13cc9f08ab303fa149c44888cb177e22c45d180af0f5a2cca057d38b0f1e05045f9406faa76002427b8bf280d32ccc1c988b280ab00245f940458cf21a0c693403f80960f3a011c8cb007d006e3618d04800f06040998139026e0804003859f0a35001e00d8133000e0d640618055278a1514829401b840206940bf80c300464f142a0801a8047030c02a401b8842097a003c4b9096e002407581b902fe04e404784a7000e006c0118c7b01e22be2011c08f096e04e4004817f037203ac069806f02e602fc253800700361a6c0618023100a2b2c56a402380d2468200dc69b191e329458c8cb10d022ae463040078402023c25b81390012034c0dc806f02e602fc07584a70d3619f401180070a6646840fd941d02d62894558400781fe12dc00480eb0c5a01bc0b980bf01a603641168133027204dc0478011182631f435480f3047602f441087b9047a036c0578c6b0c32001c46b8c5d190a24c4926831f087e154c2a28196800f304c1b4801b008a1bdc62d8c85000e485c0d140f38d5231240b681928047) (q (ReplayFast.packedGroup 6 0x342c2ac83a7006d01ee00a808680f3017412f407780ba3bb2039c82d040600ba027c1e9009d019600a805480bb01441e58073078a0f3402e88db049e2f3202ec0051bda00bc03283f923ae1594943888921d2005413d87e100ba42ac1248bcc80bb48e43fa805d01c501ce1e58051016206fc03b4021825e0082034c005096e0024000806925a22cdc02a808f03ea0cd41948bf5174e1df40a286ab09523abc5ec40698012013200bc079002d009e03c802680ab01e402a406780f20272007c079001d003603c800c809b01e4026403580f200d2031c0790155017e03c80a680b301e4052403f844a0982018c005005301e40038017001a132419480288033002402181b900320282016cbc30cfa017a015c2f51fd9000e3ba86a90166000c04c8c5d10ea18c4362401b8b0611d434f400f800e018a001c7750005001e003800b26d6001c1998017065e43c2003c4b9000e003c0048051000e000425889b300620162003c07300ae02140038067056609340f4802c800f1724039803f015a00040348337005600442d4801b0126001c03d4093a5a202fc02880010d96468446788950b760d6461c83010e2a01c40e2806e810b01cc1ac8007259e01440428093048e1eec72980a901350216039807b00220a440d8407ba7161d5c195824d1d4d01ce00085c900d216a402b80ab00e602dc05782b504c601ec116824d048e004400392e7013e4b3c0d882d524de0d442718371014e1aac1d9808517522eec9b288271052207444a830f187205242518bbc813f01cc2e480b70156015c15a80070022091c06f407383d2024c01640518012010a01fc78f255100f6258807480471dd43548023031900ee03a849700a100de03985f50c7a02242d4803e804b00ec01e8024803f01e40628009018e258425b87590eae027c00f81a90366032c19d8037046a028c0f48d090179032e04f80ab003d031e37580c5813e007c0df81b30a5e005a04fc01f037e002c19a833306522314a06800d0051007e02581bf0016027a00dc01b003d025e00d80968187006c4d040178036005a05fc01b1f55027600d809c8057006c015407b803601ea014c01b0051013600d804c817b006c4c940b780360d32058c01b0659004e00d8012815f006c07340ad8036267a055c01b1b4d029e00d8b1a814b006c58140958036483a048c01b1555023e00d8ab6811b006c558408780362a1a042c01b154d020600d8ab480e3006c551406f80362a92036c01b154101ae00d8ac680b7006c557405180362b0a024c01b1559011e02894ad008e01240df86ae80b34684037919e803f267c33e802a80370164035800b011a024400f801b008f01ac048804701f9016602c856d26da0214112806b00160234048808701ca06e4036800527c20f6403781d500b64754443808080db0894048807080b301ac005806d00b242aa036c06b00164db40dc901105de457c004808523fa024478180e5011e0c448eb828f033e01b202cc06b001602148fe856701223c0c072805903aa0012047c06b0122221c9498492810b01ac048801e80330e5c00c406b812203f40358085232215a42b091930022463a035c0911dda0234002808f037200441e183c900d5023e0428f24811b021c00a8054810735bc2268459201501e62e4800f801e193a032c079037a019203cc0791e3501967b28065072e002c475407980f201940468f6501060ae42278f86811b01e40328f8f08b23d94041c065049e09441218eb91f1600143338f3680f33d9403c82e3001601941cb8d6311d501e60058065072e0282032cf6f00ca01e43fb8f6e80f33dbc78d80790b0611d40418f2f1eca0f741778f5c81073dbc4db80799ede019603280511e5d01961128f6f00f201941714079844a02f2021c609001f172400780430c3e194c3c580cc801f020c9f88083010e003c03c80830796021c00581c901f101e604185c90796010c043800b069202346c592e1015202949998005277a00bc043862f0002004c0f380090d6a4d641bb8078811b020c1e5800b05f9020e0418005001617241308e7508de0004043857f001617241308e7501ba032c10788bd15622adc27b918c810717241e78043878a002c1de83c30012021c1ca82610c16083c02140818d8e403a03eccd3111e230c44888cb0cfa23ec31b840680e3023c12d406b805e03948be86d31d9d013e189811c807325a444c401f8022007a00ecad30c7d00660178019003a020c0dc83bd021e0924121800b079204940278f0523b2421c8ff806b0071013e1de82430016054c05e807120ee420c027908480e30bc48ae915f229e013e23e8004803b00bc3fb80650039006e7858004803300bc00c801b079205941e5825c80730054110401b82ca0f240dc800b010601c200cc02f00fa059400583c9009e043c23b81bd030204f40d281b907120064797908507f6420200cc1810372002c00c82f122bd006623b8659017e020400c82f12139006623b804f07960e941de86430a86006c20683e516ca00e46ef875f1d961b0400c89a906ca0fec7c540818ce602041f980bc81030bc48aa407d805e0f241e5825e8067202494384d311d500be01780812376002c8b9402f805e092c8b9402f800a000484f808d00fa41ac019829b22e6002c00882550f6a3bd402c802f12c616541e191a48067) (ReplayFast.packedGroup 5 0x4a00dc29b00c5006645880128017002c8304011846a004a005c22500ba002c1308011003a36b4021400b8032006c005800500524d6ca95400b8016007c010401b8032002c02580250dce07cc00d8731084e01fc0024025844a00746d681cd20260bc405c8f12804300746d68225039a404c3d582f107f23c4a00ec021003a0f24112805d04c2171412d838106fe0d641354021803a0f24112805d04c2096c01080048037002400d401d8032009400f801d004a1b9c0048cc9002200ac24c837f009e0e0400488ed0cca50cc02e822504b60ca42ef897d025100ae6b186e700221994a19805d044a06140294025803a004402e803e803b007400f82252935007600a802f003a002c6e78445006601ca010c31121e200a200ec01d00a215cc112805d004a00541138dcf0fce1114421802101061e844754021899611441cd401d805645ea009c01300da0d6403e401380420dcc00e80370112004c9ad803500ca0254a2e8833119607441658bd10075008601c935b003a00dc0fb80650042310c05a8056804300e4010805717a200da010c03926b600dc03284a9093e01d40108c3080730074044805a806f007401c84b7006e00240438c3c806f12dc00e837300d201ac00984a7006e00f201cc01d00ca0dcc0208b4701122d0c9ad80391691007625a8045010a1b0400e404580ca18e402a401d80ca0dcc61e801300d626fc4dd85f503f600745aa874d0c22184c02282f6810b4d6c02d407d8012021400a807d171a0814a3d806880fb019425a807d0bea015c04586f9002a19ec3bb871b11ba232c24f81d1171100e62fa8038811700545c040898012021e0348085802a2e4a034c06900fb00545c8406d802a2e0a034c005004e001c000807d1641016e00a8b8c80af12a403a4055802a01b2021c0191fd900de6098c3b038e30aa006d2d1000a018c001d35b002a015401b84b5093e12dc254805d008600340028057010a0f6403485f5011202440248081000619ec02d8927262204c2042d35b008600dc25a849f07920f0c475928728aa2194296866b01160ac201bceeb006e012c25a84a926b606fc0dc869b003e0e8a01bc4b5093e12a49ad801517ae2f3c5db8bd913160242001c67b000500360328015001a2cc4002935b166e01ec161800f09922c844588359166a1384591400d80f6148401b8085000a03a40068076810b01ec01b80bb03fa2c8430b82c30b3a002459b4037802a01ec0fe8009166e11542fa83010aaa22444478b21103a21641ff83d1006e432c1da8b2d282603841169487164500de03d81fd00122cdc18088931176223442f845500a21e0c59480c90c2a))) (q (ReplayFast.packedGroup 2 0x1bc20786f90186008c2158048801f1324000400b8062002c02e8047117900060008007800e0012000c0010b52001400d800f0b960024001805f009a03040334001800a006c0008003002d000600280270036003c00080790022010c0978059001201dc0018499095e058c033809700be18e401640038006) (q (ReplayFast.packedGroup 1 0x1ba001c065000e0014161800280170034003c00700ca000400a800b00f602340078081012e0ca400c83690c2e010c097800900c20d64048808f0eaa) (ReplayFast.packedGroup 0 0x2c004800f002a0004001808f01020ca4038834706b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38333 : (runProg 6 (evenMask 217) (s38333,get4 s38333 0) p38333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h38 h40 h78 h84 h86 h88 h90 h94 h100 h102 h104 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38333 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3542,Z7135,(R u1 Z3 1)⟩,⟨(R u79 (R u78 Z785 78) 79),Z4498,(R (R Z7832 u40 40) u104 104),(R u79 (R u78 Z785 78) 79)⟩,⟨(R (R u38 Z1950 38) u40 40),Z5441,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z2790,(R Z6394 u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u100 Z174 100),Z3735,(R (R Z7274 u40 40) u104 104),(R u100 Z174 100)⟩,⟨Z1077,Z4726,Z1077,Z1077⟩,⟨Z2187,Z5741,Z2187,Z2187⟩,⟨(R u26 Z2981 26),(R (R Z6638 u40 40) u104 104),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3992,(R Z7500 u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨Z1355,Z4885,Z1355,Z1355⟩,⟨(R u78 Z2381 78),Z6028,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R u127 Z3152 127),(R (R Z6866 u40 40) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4294 u86 86),(R Z7658 u28 28),(R u108 Z607 108)⟩,⟨(R u94 Z1645 94),(R Z5315 u86 86),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2574 113),Z6182,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3271 63),Z7013,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3579,Z7170,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4540,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2096,Z5489,Z2096,Z2096⟩,⟨(R u127 Z2841 127),Z6444,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3773,Z7356,(R u1 Z212 1)⟩,⟨Z1153,(R Z4784 u86 86),Z1153,Z1153⟩,⟨(R u108 Z2274 108),Z5847,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3017 u90 90),Z6690,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z452 65),Z4036,(R Z7538 u88 88),(R u65 Z452 65)⟩,⟨Z1389,(R Z4937 u86 86),Z1389,Z1389⟩,⟨Z2454,Z6064,Z2454,Z2454⟩,⟨(R Z3202 u30 30),Z6899,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z659 79),Z4318,(R Z7687 u28 28),(R u79 Z659 79)⟩,⟨(R u100 Z1753 100),(R Z5348 u86 86),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2634 113),Z6230,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3318,Z7043,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,(R Z7205 u88 88),(R u65 Z63 65)⟩,⟨Z969,Z4642,Z969,Z969⟩,⟨Z2134,Z5507,Z2134,Z2134⟩,⟨(R Z2883 u40 40),(R Z6490 u28 28),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3832,(R Z7410 u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨Z1191,Z4806,Z1191,Z1191⟩,⟨Z2302,Z5871,Z2302,Z2302⟩,⟨Z3071,Z6731,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z513 15),Z4078,(R Z7566 u88 88),(R u15 Z513 15)⟩,⟨Z1465,Z4959,Z1465,Z1465⟩,⟨(R u113 Z2525 113),Z6106,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3224,(R (R Z6939 u40 40) u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u78 Z719 78),Z4356,Z7756,(R u78 Z719 78)⟩,⟨(R u100 Z1848 100),(R Z5371 u86 86),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u84 Z2688 84),Z6286,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3394,Z7078,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,(R (R (R Z7231 u28 28) u40 40) u104 104),(R u65 Z116 65)⟩,⟨(R (R u84 Z1022 84) u88 88),Z4688,(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨(R u108 Z2164 108),Z5702,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2943 113),(R (R Z6574 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3879,Z7452,(R u79 Z346 79)⟩,⟨Z1277,Z4842,Z1277,Z1277⟩,⟨Z2345,(R Z5982 u28 28),Z2345,Z2345⟩,⟨Z3110,Z6791,Z3110,Z3110⟩⟩,⟨⟨Z567,(R Z4254 u86 86),(R (R Z7617 u40 40) u104 104),Z567⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z5011,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u49 Z2542 49),(R (R Z6144 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3254 127),(R Z6972 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4454,(R (R Z7799 u40 40) u104 104),(R u79 Z747 79)⟩,⟨(R Z1919 u102 102),(R Z5407 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2739 113),Z6346,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3488,(R (R Z7100 u40 40) u104 104),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,Z7151,(R u1 Z18 1)⟩,⟨(R u79 Z789 79),Z4506,Z7851,(R u79 Z789 79)⟩,⟨(R Z2002 u40 40),Z5452,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6404 u28 28),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u84 Z181 84),Z3741,Z7279,(R u84 Z181 84)⟩,⟨Z1083,Z4736,Z1083,Z1083⟩,⟨(R u108 Z2217 108),Z5746,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2992,(R (R Z6643 u40 40) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z414 1),Z4004,(R (R Z7508 u28 28) u88 88),(R u1 Z414 1)⟩,⟨(R Z1363 u28 28),Z4891,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u78 Z2390 78),Z6035,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u127 Z3163 127),Z6881,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z612,(R Z4299 u86 86),(R Z7665 u28 28),Z612⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5321 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2593,Z6194,Z2593,Z2593⟩,⟨(R u127 Z3291 127),(R (R Z7018 u40 40) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R (R Z7181 u40 40) u104 104),Z35⟩,⟨(R u84 Z906 84),Z4546,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2108,Z5493,Z2108,Z2108⟩,⟨(R u127 Z2850 127),(R Z6454 u28 28),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3795,(R (R Z7380 u40 40) u104 104),(R u65 Z226 65)⟩,⟨Z1168,(R Z4791 u86 86),Z1168,Z1168⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5851,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u63 Z3024 63),Z6702,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z463,Z4042,(R Z7545 u88 88),Z463⟩,⟨(R u84 Z1425 84),(R Z4944 u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2478 u40 40),(R (R Z6075 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u94 Z3212 94),Z6904,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),Z4326,(R (R Z7741 u40 40) u104 104),(R u94 (R u78 Z705 78) 94)⟩,⟨Z1782,(R Z5352 u86 86),Z1782,Z1782⟩,⟨Z2647,(R Z6240 u88 88),Z2647,Z2647⟩,⟨Z3324,Z7049,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,(R Z7211 u88 88),(R u65 Z67 65)⟩,⟨(R u84 Z1004 84),Z4652,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2142,Z5604,Z2142,Z2142⟩,⟨Z2896,Z6540,Z2896,Z2896⟩⟩,⟨⟨(R u15 Z309 15),Z3859,Z7419,(R u15 Z309 15)⟩,⟨Z1198,Z4810,Z1198,Z1198⟩,⟨Z2314,Z5954,Z2314,Z2314⟩,⟨(R (R Z3094 u28 28) u44 44),Z6745,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4096,(R (R Z7590 u40 40) u104 104),(R u15 Z531 15)⟩,⟨(R Z1471 u30 30),Z4965,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2529 113),(R Z6115 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3235 63),(R Z6946 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4364,Z7765,(R u15 Z730 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5394 u86 86),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u100 (R u84 Z2692 84) 100),(R Z6294 u88 88),(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩,⟨Z3418,(R (R Z7083 u28 28) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3688,Z7249,(R u65 Z127 65)⟩,⟨Z1044,Z4698,Z1044,Z1044⟩,⟨Z2169,Z5725,Z2169,Z2169⟩,⟨(R u113 Z2953 113),Z6596,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z365,Z3883,(R (R Z7472 u40 40) u104 104),Z365⟩,⟨(R Z1285 u90 90),Z4848,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u38 Z2350 38),Z5994,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u108 Z3114 108),Z6815,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4266 u86 86),Z7629,(R (R Z589 u28 28) u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5039,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),Z6155,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3259 127),(R Z6980 u28 28),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4462,Z7807,(R u79 Z751 79)⟩,⟨(R u38 Z1929 38),(R Z5411 u86 86),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2750,(R (R Z6354 u28 28) u88 88),Z2750,Z2750⟩,⟨Z3496,Z7106,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R (R Z7156 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z794 79),Z4522,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2024 u104 104),Z5459,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2808 63),Z6416,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3760,Z7291,(R u100 (R u84 Z186 84) 100)⟩,⟨Z1092,Z4743,Z1092,Z1092⟩,⟨(R u108 Z2224 108),Z5750,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3003,(R (R Z6650 u40 40) u104 104),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z434 65),Z4008,(R Z7523 u88 88),(R u65 Z434 65)⟩,⟨Z1369,Z4896,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6042,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3175,(R Z6887 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z634 15),(R Z4303 u86 86),(R (R (R Z7671 u28 28) u40 40) u104 104),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5325 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),(R (R Z6206 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3295 127),Z7026,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,Z7194,(R u1 Z39 1)⟩,⟨(R Z940 u20 20),Z4552,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2116,Z5498,Z2116,Z2116⟩,⟨Z2860,(R Z6462 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z237 65),Z3813,Z7395,(R u65 Z237 65)⟩,⟨(R Z1177 u88 88),(R Z4795 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5859,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u127 Z3049 127),Z6711,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z481 u14 14),Z4048,(R (R (R Z7550 u40 40) u88 88) u104 104),(R Z481 u14 14)⟩,⟨(R u84 Z1429 84),(R Z4948 u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2509 49),Z6090,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u94 Z3216 94),Z6914,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u78 Z710 78),Z4344,Z7746,(R u78 Z710 78)⟩,⟨(R Z1788 u36 36),(R Z5361 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6248 u28 28),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3333,(R Z7054 u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R Z7215 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z1011 84),Z4663,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2146,Z5640,Z2146,Z2146⟩,⟨(R (R Z2909 u88 88) u104 104),Z6548,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z328 79),Z3864,(R (R (R Z7427 u28 28) u40 40) u104 104),(R u79 Z328 79)⟩,⟨(R Z1205 u20 20),Z4827,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2321,Z5962,Z2321,Z2321⟩,⟨Z3099,(R (R Z6757 u40 40) u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z545 79),Z4106,Z7601,(R u79 Z545 79)⟩,⟨(R u94 Z1481 94),Z4995,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2533 113),(R Z6124 u28 28),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3244 63),(R (R (R Z6952 u40 40) u88 88) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4424,(R (R Z7769 u40 40) u104 104),(R u15 Z735 15)⟩,⟨Z1871,(R Z5398 u86 86),Z1871,Z1871⟩,⟨(R u49 Z2706 49),(R Z6304 u28 28),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3434,(R Z7089 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z139,Z3706,Z7254,Z139⟩,⟨Z1063,Z4710,Z1063,Z1063⟩,⟨(R u108 Z2174 108),Z5731,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2961,(R (R Z6603 u40 40) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R Z377 u40 40),Z3959,Z7487,(R Z377 u40 40)⟩,⟨(R u26 Z1297 26),Z4854,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u38 Z2356 38),Z6006,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3124,(R Z6827 u28 28),Z3124,Z3124⟩⟩,⟨⟨Z594,(R Z4271 u86 86),(R Z7644 u28 28),Z594⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5048,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2550 49),Z6164,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3263 127),Z6995,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4482,(R (R Z7819 u40 40) u104 104),(R u79 Z757 79)⟩,⟨(R u38 Z1933 38),(R Z5415 u86 86),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2762,(R Z6368 u88 88),Z2762,Z2762⟩,⟨Z3505,(R Z7114 u28 28),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,Z7162,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4532,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2029,Z5463,Z2029,Z2029⟩,⟨(R u63 Z2826 63),Z6428,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3764,(R (R (R Z7313 u40 40) u88 88) u104 104),(R u1 Z200 1)⟩,⟨(R Z1102 u30 30),Z4747,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5820,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R Z3013 u90 90),Z6660,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z446 65),Z4028,(R Z7528 u88 88),(R u65 Z446 65)⟩,⟨Z1376,Z4900,Z1376,Z1376⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6052,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3198,Z6893,Z3198,Z3198⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z4307 u86 86),(R Z7683 u28 28),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u38 Z1729 38),(R Z5344 u86 86),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2622 113),Z6218,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3299 127),Z7036,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,Z7200,(R u1 Z43 1)⟩,⟨(R u84 Z950 84),Z4634,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2125,Z5503,Z2125,Z2125⟩,⟨Z2874,(R Z6480 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u38 Z251 38),Z3828,(R Z7401 u88 88),(R u38 Z251 38)⟩,⟨Z1184,Z4800,Z1184,Z1184⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5866,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3061 127),(R (R Z6724 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u78 Z498 78),Z4070,(R Z7562 u88 88),(R u78 Z498 78)⟩,⟨(R u84 Z1440 84),Z4953,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2515 49),Z6098,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3220,Z6930,Z3220,Z3220⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),Z4352,(R (R Z7751 u40 40) u104 104),(R u94 (R u78 Z714 78) 94)⟩,⟨(R u100 Z1800 100),(R Z5367 u86 86),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 (R u84 Z2683 84) 100),(R (R Z6268 u40 40) u104 104),(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,⟨Z3352,Z7069,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,(R (R Z7220 u40 40) u104 104),(R u1 Z91 1)⟩,⟨(R (R u84 Z1018 84) u88 88),Z4676,(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z2156,Z5651,Z2156,Z2156⟩,⟨(R u49 Z2920 49),Z6564,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3874,(R Z7433 u28 28),(R u79 Z340 79)⟩,⟨(R u26 Z1239 26),Z4835,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2340,Z5970,Z2340,Z2340⟩,⟨Z3106,(R Z6781 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z556 79),Z4114,(R (R Z7612 u40 40) u104 104),(R u79 Z556 79)⟩,⟨(R u94 (R u78 Z1529 78) 94),Z5005,(R u94 (R u78 Z1529 78) 94),(R u94 (R u78 Z1529 78) 94)⟩,⟨(R u113 Z2537 113),Z6138,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3250 127),(R Z6958 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4440,(R (R Z7781 u40 40) u104 104),(R u79 Z743 79)⟩,⟨Z1891,(R Z5402 u86 86),Z1891,Z1891⟩,⟨(R u113 Z2731 113),(R (R Z6323 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3460,(R Z7094 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3719,Z7264,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1071 u86 86),Z4718,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 Z2178 108),Z5736,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u26 Z2972 26),Z6626,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R Z400 u88 88),(R Z3986 u86 86),(R Z7493 u88 88),(R Z400 u88 88)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),Z4858,(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨(R u38 Z2365 38),Z6019,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3128 63),Z6845,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z602,(R Z4287 u86 86),(R Z7650 u28 28),Z602⟩,⟨(R (R Z1629 u28 28) u30 30),Z5054,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u113 Z2570 113),Z6172,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3267 63),Z7000,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4490,(R (R Z7828 u40 40) u104 104),(R u15 Z765 15)⟩,⟨(R u38 Z1943 38),Z5432,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u38 Z2769 38),(R Z6378 u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3525,(R (R Z7130 u40 40) u104 104),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,Z7136,(R u1 Z5 1)⟩,⟨(R u79 (R u78 Z786 78) 79),Z4500,Z7838,(R u79 (R u78 Z786 78) 79)⟩,⟨Z1977,Z5442,Z1977,Z1977⟩,⟨(R Z2800 u102 102),(R Z6396 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u84 Z175 84),Z3737,(R (R Z7275 u40 40) u104 104),(R u84 Z175 84)⟩,⟨Z1079,Z4728,Z1079,Z1079⟩,⟨Z2189,Z5742,Z2189,Z2189⟩,⟨(R u26 Z2983 26),(R (R Z6639 u40 40) u104 104),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3998,(R (R Z7502 u28 28) u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨Z1356,Z4886,Z1356,Z1356⟩,⟨(R u78 Z2384 78),Z6030,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u127 Z3153 127),(R (R Z6867 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z608,(R Z4296 u86 86),(R Z7659 u28 28),Z608⟩,⟨(R Z1657 u88 88),(R Z5316 u86 86),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2575 113),Z6184,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3272 63),Z7014,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,Z7171,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4542,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2104,Z5490,Z2104,Z2104⟩,⟨(R u127 Z2846 127),Z6446,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3774,Z7361,(R u1 Z213 1)⟩,⟨Z1154,(R Z4786 u86 86),Z1154,Z1154⟩,⟨(R u108 Z2275 108),Z5848,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3018,Z6696,Z3018,Z3018⟩⟩,⟨⟨Z455,Z4038,(R (R (R Z7539 u40 40) u88 88) u104 104),Z455⟩,⟨Z1390,(R Z4939 u86 86),Z1390,Z1390⟩,⟨(R (R Z2475 u40 40) u44 44),Z6068,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R Z3203 u30 30),Z6900,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z660 79),Z4320,Z7733,(R u79 Z660 79)⟩,⟨(R u100 Z1754 100),(R Z5349 u86 86),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2635 113),Z6232,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3319,Z7044,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,(R Z7206 u88 88),(R u65 Z64 65)⟩,⟨(R u84 Z998 84),Z4644,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2135,Z5508,Z2135,Z2135⟩,⟨(R Z2884 u40 40),(R Z6492 u28 28),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z300,Z3847,Z7415,Z300⟩,⟨Z1192,Z4807,Z1192,Z1192⟩,⟨Z2303,Z5872,Z2303,Z2303⟩,⟨Z3082,Z6735,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z517 15),Z4080,(R (R (R Z7571 u28 28) u40 40) u104 104),(R u15 Z517 15)⟩,⟨Z1467,Z4962,Z1467,Z1467⟩,⟨(R u113 Z2526 113),Z6108,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3232 63),Z6943,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4358,Z7758,(R u15 Z726 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5372 u86 86),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u100 (R u84 Z2689 84) 100),Z6288,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,⟨Z3395,Z7080,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,(R Z7234 u28 28),(R u65 Z117 65)⟩,⟨Z1023,Z4692,Z1023,Z1023⟩,⟨(R u108 Z2165 108),Z5703,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2946 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z349,Z3880,(R (R Z7461 u40 40) u104 104),Z349⟩,⟨Z1280,Z4845,Z1280,Z1280⟩,⟨Z2347,(R Z5984 u28 28),Z2347,Z2347⟩,⟨(R u108 Z3111 108),Z6792,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z576,(R Z4256 u86 86),Z7622,Z576⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5029,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),Z6146,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3255 127),(R Z6974 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4456,(R (R Z7800 u40 40) u104 104),(R u79 Z748 79)⟩,⟨(R Z1920 u102 102),(R Z5408 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2743 113),Z6348,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3489,Z7101,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3551,(R (R Z7152 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z790 79),Z4508,Z7852,(R u79 Z790 79)⟩,⟨Z2015,Z5456,Z2015,Z2015⟩,⟨(R (R Z2804 u86 86) u102 102),Z6410,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3756,Z7287,(R u100 (R u84 Z183 84) 100)⟩,⟨Z1086,Z4738,Z1086,Z1086⟩,⟨(R u108 Z2218 108),Z5747,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2994,(R (R Z6644 u40 40) u104 104),Z2994,Z2994⟩⟩,⟨⟨(R u1 Z415 1),Z4005,(R (R Z7510 u28 28) u88 88),(R u1 Z415 1)⟩,⟨(R Z1364 u28 28),Z4892,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u78 Z2393 78),Z6036,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨(R u127 Z3164 127),Z6882,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z618,(R Z4300 u86 86),(R Z7666 u28 28),Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5322 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,Z6198,Z2594,Z2594⟩,⟨(R u127 Z3292 127),(R (R Z7019 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,(R Z7188 u88 88),(R u1 Z36 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4547,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2110,Z5495,Z2110,Z2110⟩,⟨(R u127 Z2852 127),(R Z6456 u28 28),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3799,(R (R Z7381 u40 40) u104 104),(R u65 Z227 65)⟩,⟨Z1171,(R Z4792 u86 86),Z1171,Z1171⟩,⟨(R u108 Z2280 108),Z5852,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3025 63),Z6706,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u26 Z473 26),Z4043,(R (R (R Z7546 u40 40) u88 88) u104 104),(R u26 Z473 26)⟩,⟨Z1426,(R Z4945 u86 86),Z1426,Z1426⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6076 u40 40) u104 104),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u94 Z3213 94),(R Z6905 u28 28),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u94 (R u78 Z707 78) 94),Z4328,Z7742,(R u94 (R u78 Z707 78) 94)⟩,⟨Z1783,(R Z5356 u86 86),Z1783,Z1783⟩,⟨Z2652,Z6242,Z2652,Z2652⟩,⟨Z3325,Z7050,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,(R Z7212 u88 88),(R u65 Z68 65)⟩,⟨(R u84 Z1005 84),Z4656,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2143,Z5605,Z2143,Z2143⟩,⟨(R Z2906 u104 104),(R (R Z6543 u40 40) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u15 Z315 15),Z3860,Z7421,(R u15 Z315 15)⟩,⟨Z1202,Z4811,Z1202,Z1202⟩,⟨Z2315,Z5956,Z2315,Z2315⟩,⟨(R (R Z3095 u28 28) u44 44),Z6747,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z539 79),Z4098,Z7596,(R u79 Z539 79)⟩,⟨(R u94 Z1478 94),Z4984,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2530 113),(R Z6116 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3237 63),(R (R Z6947 u28 28) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4366,Z7766,(R u15 Z731 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5395 u86 86),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u100 (R u84 Z2693 84) 100),(R Z6296 u88 88),(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,⟨Z3420,(R Z7085 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3697,(R (R Z7250 u40 40) u104 104),(R u65 Z128 65)⟩,⟨Z1045,Z4700,Z1045,Z1045⟩,⟨Z2170,Z5728,Z2170,Z2170⟩,⟨(R u113 Z2955 113),Z6598,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z370,Z3884,(R (R Z7473 u40 40) u104 104),Z370⟩,⟨(R Z1286 u90 90),Z4851,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2351,Z5996,Z2351,Z2351⟩,⟨(R u108 Z3116 108),Z6817,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4268 u86 86),Z7630,(R (R Z590 u28 28) u44 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5040,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2547 49),Z6156,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3260 127),(R Z6981 u28 28),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4468,Z7813,(R u79 Z752 79)⟩,⟨(R u38 Z1930 38),(R Z5412 u86 86),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2753,(R (R Z6356 u28 28) u88 88),Z2753,Z2753⟩,⟨Z3498,(R Z7108 u28 28),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R (R Z7157 u40 40) u104 104),(R u65 Z23 65)⟩,⟨Z811,Z4524,Z811,Z811⟩,⟨(R Z2025 u104 104),Z5460,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2811 63),Z6418,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3761,Z7292,(R u100 (R u84 Z187 84) 100)⟩,⟨Z1095,Z4744,Z1095,Z1095⟩,⟨(R u108 Z2225 108),Z5751,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3005,(R (R Z6651 u40 40) u104 104),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z437 65),Z4018,(R (R (R Z7524 u40 40) u88 88) u104 104),(R u65 Z437 65)⟩,⟨Z1370,Z4897,Z1370,Z1370⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6046 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3177,Z6888,Z3177,Z3177⟩⟩,⟨⟨(R Z643 u14 14),(R Z4304 u86 86),(R (R (R Z7672 u28 28) u40 40) u104 104),(R Z643 u14 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5326 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),(R (R Z6207 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3296 127),Z7032,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R (R Z7195 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R Z941 u20 20),Z4624,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2119,Z5499,Z2119,Z2119⟩,⟨Z2866,(R Z6464 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z238 65),Z3817,Z7396,(R u65 Z238 65)⟩,⟨(R Z1179 u88 88),(R Z4796 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2284 108),Z5860,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3051 127),Z6712,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4058 u86 86),(R (R (R Z7551 u40 40) u88 88) u104 104),(R u78 Z486 78)⟩,⟨(R u84 Z1437 84),(R Z4949 u86 86),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u49 Z2510 49),Z6092,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3217,Z6915,Z3217,Z3217⟩⟩,⟨⟨(R u94 (R u78 Z711 78) 94),Z4348,Z7747,(R u94 (R u78 Z711 78) 94)⟩,⟨(R Z1789 u36 36),(R Z5362 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2679 100),Z6256,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3335,Z7058,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z87,Z3661,Z7217,Z87⟩,⟨(R u84 Z1012 84),Z4664,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2153,Z5647,Z2153,Z2153⟩,⟨(R (R Z2910 u88 88) u104 104),Z6556,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z331 79),Z3866,(R Z7430 u28 28),(R u79 Z331 79)⟩,⟨(R Z1208 u20 20),Z4831,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2326,Z5963,Z2326,Z2326⟩,⟨(R u108 Z3100 108),Z6763,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z550 79),Z4108,Z7604,(R u79 Z550 79)⟩,⟨(R u94 Z1482 94),Z4998,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2534 113),Z6130,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3247 63),(R Z6955 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4426,(R (R Z7778 u40 40) u104 104),(R u15 Z739 15)⟩,⟨(R u38 Z1873 38),(R Z5399 u86 86),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2707 49),Z6310,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3436,(R Z7091 u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z141,Z3710,Z7255,Z141⟩,⟨Z1064,Z4712,Z1064,Z1064⟩,⟨(R u108 Z2175 108),Z5732,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2965,(R (R Z6604 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z378 u40 40),Z3974,Z7488,(R Z378 u40 40)⟩,⟨(R u26 Z1298 26),Z4855,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u38 Z2359 38),Z6008,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3125 63),(R Z6828 u28 28),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4272 u86 86),(R (R (R Z7645 u28 28) u40 40) u104 104),(R u108 Z595 108)⟩,⟨Z1606,Z5051,Z1606,Z1606⟩,⟨(R u49 Z2551 49),Z6166,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3264,Z6997,Z3264,Z3264⟩⟩,⟨⟨Z758,Z4484,(R (R Z7821 u40 40) u104 104),Z758⟩,⟨(R u38 Z1934 38),(R Z5416 u86 86),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u38 Z2765 38),(R Z6370 u88 88),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3506,(R Z7116 u28 28),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,Z7167,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4534,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2083,Z5481,Z2083,Z2083⟩,⟨(R u127 Z2834 127),Z6434,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3765,(R Z7319 u88 88),(R u1 Z201 1)⟩,⟨Z1129,Z4748,Z1129,Z1129⟩,⟨(R u108 Z2271 108),Z5821,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3014 u90 90),Z6668,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z447 65),Z4030,(R Z7529 u88 88),(R u65 Z447 65)⟩,⟨Z1381,Z4901,Z1381,Z1381⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6054 u28 28),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3199 u30 30),(R (R Z6894 u40 40) u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z4308 u86 86),(R Z7684 u28 28),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u38 Z1730 38),(R Z5345 u86 86),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2624 113),Z6222,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3300 127),Z7038,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,Z7201,(R u1 Z44 1)⟩,⟨(R u84 Z951 84),Z4636,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2130,Z5504,Z2130,Z2130⟩,⟨Z2877,(R Z6482 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u38 Z263 38),Z3829,(R (R (R Z7404 u40 40) u88 88) u104 104),(R u38 Z263 38)⟩,⟨Z1185,Z4801,Z1185,Z1185⟩,⟨(R u108 Z2291 108),Z5867,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u127 Z3062 127),Z6728,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u78 Z503 78),Z4072,(R Z7563 u88 88),(R u78 Z503 78)⟩,⟨(R Z1443 u90 90),Z4954,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2516 49),Z6100,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u94 Z3221 94),Z6931,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u78 Z715 78),Z4353,(R (R Z7752 u40 40) u104 104),(R u78 Z715 78)⟩,⟨Z1817,(R Z5368 u86 86),Z1817,Z1817⟩,⟨Z2684,Z6272,Z2684,Z2684⟩,⟨Z3357,(R Z7070 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3674,Z7223,(R u1 Z92 1)⟩,⟨(R (R u84 Z1019 84) u88 88),Z4678,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R Z2159 u44 44),Z5659,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u49 Z2921 49),Z6566,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3875,Z7445,(R u79 Z341 79)⟩,⟨Z1261,Z4836,Z1261,Z1261⟩,⟨Z2342,(R Z5974 u88 88),Z2342,Z2342⟩,⟨(R u108 Z3107 108),Z6785,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4116,(R (R Z7614 u40 40) u104 104),(R u79 Z557 79)⟩,⟨(R u94 Z1530 94),Z5008,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2538 113),Z6140,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3251 127),(R Z6959 u28 28),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4444,Z7793,(R u79 Z744 79)⟩,⟨Z1897,(R Z5404 u86 86),Z1897,Z1897⟩,⟨(R u113 Z2732 113),Z6338,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3463,(R Z7095 u28 28),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3722,(R (R Z7265 u40 40) u104 104),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1072 u86 86),Z4720,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2179,Z5737,Z2179,Z2179⟩,⟨Z2977,Z6628,Z2977,Z2977⟩⟩,⟨⟨(R Z401 u104 104),(R Z3987 u86 86),(R (R (R Z7494 u40 40) u88 88) u104 104),(R Z401 u104 104)⟩,⟨(R (R u26 Z1312 26) u28 28),Z4879,(R (R u26 Z1312 26) u28 28),(R (R u26 Z1312 26) u28 28)⟩,⟨Z2377,Z6022,Z2377,Z2377⟩,⟨(R u63 Z3137 63),Z6847,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z603,(R Z4288 u86 86),(R Z7651 u28 28),Z603⟩,⟨(R Z1630 u30 30),Z5055,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2571 113),Z6174,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3268 63),Z7007,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4492,(R (R Z7829 u40 40) u104 104),(R u15 Z766 15)⟩,⟨(R u38 Z1944 38),Z5436,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u38 Z2773 38),(R Z6386 u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3528,Z7131,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,Z7144,(R u1 Z6 1)⟩,⟨(R u79 (R u78 Z787 78) 79),Z4502,Z7839,(R u79 (R u78 Z787 78) 79)⟩,⟨Z1989,Z5450,Z1989,Z1989⟩,⟨(R Z2801 u86 86),(R Z6398 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3738,(R (R Z7276 u40 40) u104 104),(R u100 (R u84 Z177 84) 100)⟩,⟨Z1080,Z4732,Z1080,Z1080⟩,⟨(R Z2212 u44 44),Z5743,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u26 Z2984 26),(R (R Z6640 u40 40) u104 104),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z406,Z4000,(R (R Z7504 u28 28) u88 88),Z406⟩,⟨Z1361,Z4887,Z1361,Z1361⟩,⟨Z2386,Z6032,Z2386,Z2386⟩,⟨(R u127 Z3154 127),(R (R Z6868 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4297 u86 86),(R (R (R Z7660 u28 28) u40 40) u104 104),(R u108 Z610 108)⟩,⟨Z1659,(R Z5319 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2576 113),(R Z6186 u28 28),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3273 63),Z7015,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,Z7172,(R u65 Z32 65)⟩,⟨Z864,Z4544,Z864,Z864⟩,⟨Z2105,Z5491,Z2105,Z2105⟩,⟨(R u127 Z2847 127),Z6447,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R (R Z7363 u40 40) u104 104),(R u65 Z221 65)⟩,⟨Z1155,(R Z4787 u86 86),Z1155,Z1155⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5849,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3019 63),Z6698,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z459,Z4040,(R Z7542 u88 88),Z459⟩,⟨Z1392,(R Z4940 u86 86),Z1392,Z1392⟩,⟨(R (R Z2476 u40 40) u44 44),Z6072,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3208,Z6902,Z3208,Z3208⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),Z4322,(R (R Z7734 u40 40) u104 104),(R u94 (R u78 Z703 78) 94)⟩,⟨(R Z1763 u102 102),(R Z5350 u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2636 113),Z6236,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3320,(R (R Z7046 u40 40) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R Z7207 u88 88),(R u65 Z65 65)⟩,⟨(R u84 Z999 84),Z4646,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2136,Z5601,Z2136,Z2136⟩,⟨(R Z2885 u40 40),Z6536,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u15 Z302 15),Z3854,(R (R Z7416 u40 40) u104 104),(R u15 Z302 15)⟩,⟨Z1196,Z4808,Z1196,Z1196⟩,⟨Z2304,Z5890,Z2304,Z2304⟩,⟨(R Z3092 u44 44),Z6738,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),Z4090,(R Z7574 u28 28),(R u15 Z518 15)⟩,⟨(R Z1469 u30 30),Z4963,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2527 113),Z6110,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3233 63),Z6944,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4360,Z7763,(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5390 u86 86),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u100 Z2690 100),Z6290,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3397,Z7081,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R Z7236 u28 28),(R u65 Z118 65)⟩,⟨Z1025,Z4694,Z1025,Z1025⟩,⟨(R u108 Z2166 108),Z5705,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2947 113),Z6580,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z353,Z3881,Z7467,Z353⟩,⟨(R Z1282 u90 90),Z4846,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2348,Z5990,Z2348,Z2348⟩,⟨Z3112,(R (R (R Z6799 u40 40) u88 88) u104 104),Z3112,Z3112⟩⟩,⟨⟨(R Z586 u28 28),(R Z4262 u86 86),Z7627,(R Z586 u28 28)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5032,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),Z6147,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3256 127),(R (R (R Z6975 u28 28) u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4458,(R (R Z7801 u40 40) u104 104),(R u79 Z749 79)⟩,⟨(R Z1922 u102 102),(R Z5409 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2744 113),(R Z6350 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3491,Z7104,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,(R (R Z7154 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z792 79),Z4510,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2019,Z5457,Z2019,Z2019⟩,⟨(R (R Z2805 u86 86) u102 102),Z6412,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u84 Z184 84),Z3758,Z7288,(R u84 Z184 84)⟩,⟨Z1088,Z4739,Z1088,Z1088⟩,⟨(R u108 Z2219 108),Z5748,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2997,(R (R Z6647 u40 40) u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z424 1),Z4006,(R (R Z7511 u28 28) u88 88),(R u1 Z424 1)⟩,⟨(R Z1366 u28 28),Z4894,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2395 u102 102),Z6038,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3165 127),Z6883,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4301 u86 86),(R (R (R Z7669 u28 28) u40 40) u104 104),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5323 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2595 49),Z6200,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3293 127),(R (R Z7020 u40 40) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,Z7189,(R u1 Z37 1)⟩,⟨Z917,Z4548,Z917,Z917⟩,⟨Z2113,Z5496,Z2113,Z2113⟩,⟨Z2855,(R Z6458 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z232 65),Z3800,Z7387,(R u65 Z232 65)⟩,⟨Z1174,(R Z4793 u86 86),Z1174,Z1174⟩,⟨(R u108 Z2281 108),Z5857,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u63 Z3037 63),Z6707,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z474,Z4044,(R (R (R Z7548 u40 40) u88 88) u104 104),Z474⟩,⟨Z1427,(R Z4946 u86 86),Z1427,Z1427⟩,⟨(R u108 Z2492 108),Z6080,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3214,Z6907,Z3214,Z3214⟩⟩,⟨⟨(R u78 Z708 78),Z4340,Z7744,(R u78 Z708 78)⟩,⟨(R Z1786 u36 36),(R Z5359 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6244,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3327,Z7051,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3647,(R Z7213 u88 88),(R u65 Z69 65)⟩,⟨(R u84 Z1006 84),Z4660,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2144,Z5606,Z2144,Z2144⟩,⟨(R Z2907 u88 88),(R (R Z6544 u40 40) u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z318 15),Z3861,(R Z7424 u28 28),(R u15 Z318 15)⟩,⟨(R Z1203 u20 20),Z4812,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2318,Z5958,Z2318,Z2318⟩,⟨(R (R Z3096 u28 28) u44 44),Z6751,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z543 79),Z4100,Z7597,(R u79 Z543 79)⟩,⟨(R u94 Z1479 94),Z4987,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2531 113),Z6118,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3238 63),(R Z6949 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4368,Z7767,(R u15 Z732 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5396 u86 86),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2700,Z6298,Z2700,Z2700⟩,⟨Z3432,(R Z7086 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3699,Z7251,(R u65 Z129 65)⟩,⟨Z1046,Z4704,Z1046,Z1046⟩,⟨Z2171,Z5729,Z2171,Z2171⟩,⟨(R u113 Z2956 113),Z6600,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3885,Z7478,(R Z375 u40 40)⟩,⟨Z1287,Z4852,Z1287,Z1287⟩,⟨(R u38 Z2353 38),(R (R Z6002 u40 40) u104 104),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u108 Z3117 108),(R (R (R Z6822 u28 28) u40 40) u104 104),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4269 u86 86),Z7631,(R (R Z591 u28 28) u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5041,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2548 49),Z6158,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3261 127),Z6993,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4470,Z7814,(R u79 Z754 79)⟩,⟨(R u38 Z1931 38),(R Z5413 u86 86),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u38 Z2756 38),(R Z6362 u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3500,(R (R (R Z7111 u28 28) u40 40) u104 104),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,Z7159,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4528,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2027 u104 104),Z5461,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2814 63),(R (R Z6423 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z194,Z3762,(R (R Z7300 u40 40) u104 104),Z194⟩,⟨(R Z1100 u30 30),Z4745,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2241,Z5752,Z2241,Z2241⟩,⟨Z3008,(R (R Z6652 u40 40) u104 104),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z440 65),Z4024,(R Z7525 u88 88),(R u65 Z440 65)⟩,⟨Z1371,Z4898,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6048 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3185,(R Z6889 u28 28),Z3185,Z3185⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z4305 u86 86),(R Z7677 u28 28),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5340 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),(R (R Z6208 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3297 127),Z7034,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,Z7196,(R u1 Z41 1)⟩,⟨(R u84 Z948 84),Z4628,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2121,Z5501,Z2121,Z2121⟩,⟨Z2870,(R (R (R Z6466 u28 28) u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z239 65),Z3823,Z7397,(R u65 Z239 65)⟩,⟨(R Z1180 u88 88),(R Z4797 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5863,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3056 127),Z6713,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4060 u86 86),(R Z7553 u88 88),(R u78 Z492 78)⟩,⟨(R u84 Z1438 84),(R Z4950 u86 86),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2511 49),Z6094,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u94 Z3218 94),Z6916,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u78 Z712 78),Z4349,(R (R Z7748 u40 40) u104 104),(R u78 Z712 78)⟩,⟨(R u100 Z1796 100),(R Z5365 u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u84 Z2680 84),Z6260,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3341,Z7062,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z88,Z3665,Z7218,Z88⟩,⟨(R u84 Z1016 84),Z4668,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2154,Z5648,Z2154,Z2154⟩,⟨(R (R Z2911 u88 88) u104 104),Z6558,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z334 79),Z3868,(R Z7431 u28 28),(R u79 Z334 79)⟩,⟨Z1235,Z4832,Z1235,Z1235⟩,⟨Z2330,Z5966,Z2330,Z2330⟩,⟨Z3101,Z6777,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z551 79),Z4110,(R (R Z7605 u40 40) u104 104),(R u79 Z551 79)⟩,⟨Z1491,Z4999,Z1491,Z1491⟩,⟨(R u113 Z2535 113),Z6132,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3248 127),(R Z6956 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4428,(R (R Z7779 u40 40) u104 104),(R u15 Z741 15)⟩,⟨(R u38 Z1874 38),(R Z5400 u86 86),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2719 49),Z6312,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3437,(R Z7092 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z146,Z3716,Z7256,Z146⟩,⟨Z1065,Z4714,Z1065,Z1065⟩,⟨(R u108 Z2176 108),Z5734,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2968,Z6616,Z2968,Z2968⟩⟩,⟨⟨(R Z379 u40 40),Z3976,(R (R Z7489 u28 28) u88 88),(R Z379 u40 40)⟩,⟨(R u26 Z1308 26),Z4856,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2360,Z6014,Z2360,Z2360⟩,⟨(R u63 Z3126 63),(R (R Z6841 u40 40) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z599,(R Z4282 u86 86),(R Z7646 u28 28),Z599⟩,⟨(R (R Z1627 u28 28) u30 30),Z5052,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u113 Z2568 113),Z6168,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3265 63),Z6998,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4486,(R (R Z7822 u40 40) u104 104),(R u15 Z763 15)⟩,⟨(R u38 Z1941 38),(R Z5417 u86 86),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u38 Z2767 38),(R Z6372 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3517,(R Z7117 u28 28),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,Z7168,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4536,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2084,Z5484,Z2084,Z2084⟩,⟨(R u127 Z2837 127),Z6438,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3767,(R (R Z7325 u40 40) u104 104),(R u1 Z206 1)⟩,⟨Z1130,Z4749,Z1130,Z1130⟩,⟨(R u108 Z2272 108),Z5832,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3015 u90 90),Z6670,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z449 65),Z4032,(R Z7530 u88 88),(R u65 Z449 65)⟩,⟨Z1382,Z4902,Z1382,Z1382⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6056 u28 28),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3200 u30 30),Z6895,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4310 u86 86),(R Z7685 u28 28),(R u79 Z656 79)⟩,⟨(R Z1736 u36 36),(R Z5346 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2632 113),Z6226,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3316,(R Z7039 u88 88),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R Z7202 u88 88),(R u1 Z45 1)⟩,⟨(R u84 Z952 84),Z4638,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2131,Z5505,Z2131,Z2131⟩,⟨(R Z2880 u40 40),(R Z6486 u28 28),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u78 Z275 78),Z3830,(R Z7407 u88 88),(R u78 Z275 78)⟩,⟨Z1186,Z4802,Z1186,Z1186⟩,⟨Z2295,Z5869,Z2295,Z2295⟩,⟨(R u127 Z3063 127),Z6729,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z509 u90 90),Z4074,(R Z7564 u88 88),(R Z509 u90 90)⟩,⟨Z1447,Z4955,Z1447,Z1447⟩,⟨(R u49 Z2517 49),Z6102,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u94 Z3222 94),(R Z6932 u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u94 (R u78 Z716 78) 94),Z4354,(R (R Z7753 u40 40) u104 104),(R u94 (R u78 Z716 78) 94)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5369 u86 86),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u100 Z2685 100),Z6280,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3359,Z7072,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3675,Z7224,(R u1 Z104 1)⟩,⟨(R u84 Z1020 84),Z4680,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z2162 u44 44),Z5660,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u49 Z2932 49),Z6568,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3876,(R (R Z7446 u40 40) u104 104),(R u79 Z343 79)⟩,⟨Z1273,Z4837,Z1273,Z1273⟩,⟨Z2343,Z5978,Z2343,Z2343⟩,⟨Z3108,(R (R Z6786 u40 40) u104 104),Z3108,Z3108⟩⟩,⟨⟨Z562,Z4118,(R (R Z7615 u40 40) u104 104),Z562⟩,⟨(R u94 (R u78 Z1536 78) 94),Z5009,(R u94 (R u78 Z1536 78) 94),(R u94 (R u78 Z1536 78) 94)⟩,⟨(R u113 Z2540 113),(R (R Z6142 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3252 127),(R (R Z6964 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4446,Z7796,(R u79 Z745 79)⟩,⟨Z1912,(R Z5405 u86 86),Z1912,Z1912⟩,⟨(R u113 Z2733 113),Z6343,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3465,Z7097,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3724,Z7268,(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1074 u86 86),Z4722,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2180,Z5739,Z2180,Z2180⟩,⟨(R u26 Z2978 26),(R (R Z6630 u40 40) u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z3988 u86 86),(R Z7497 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u30 30),Z4881,(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,⟨(R u78 Z2378 78),Z6024,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u63 Z3140 63),(R (R Z6856 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4290 u86 86),(R (R (R Z7653 u28 28) u40 40) u104 104),(R u108 Z604 108)⟩,⟨(R Z1631 u28 28),Z5056,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u113 Z2572 113),(R Z6178 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3269 63),(R (R Z7009 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4494,(R (R Z7830 u40 40) u104 104),(R u15 Z767 15)⟩,⟨(R (R u38 Z1945 38) u40 40),Z5439,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨Z2775,(R Z6388 u88 88),Z2775,Z2775⟩,⟨Z3536,Z7133,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3547,Z7150,(R u1 Z8 1)⟩,⟨(R u79 (R u78 Z788 78) 79),Z4504,Z7841,(R u79 (R u78 Z788 78) 79)⟩,⟨(R Z2001 u40 40),Z5451,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6400 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u84 Z179 84),Z3739,(R (R Z7277 u40 40) u104 104),(R u84 Z179 84)⟩,⟨Z1082,(R Z4735 u86 86),Z1082,Z1082⟩,⟨(R Z2214 u44 44),Z5744,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2986,(R (R Z6642 u40 40) u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z411 1),Z4002,(R (R (R (R Z7505 u28 28) u40 40) u88 88) u104 104),(R u1 Z411 1)⟩,⟨(R Z1362 u28 28),Z4888,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u78 Z2387 78),Z6034,(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨(R u127 Z3162 127),Z6873,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4298 u86 86),(R Z7663 u28 28),(R u108 Z611 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5320 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2577 113),(R Z6188 u28 28),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 Z3274 63),(R (R Z7016 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R Z7174 u88 88),(R u65 Z34 65)⟩,⟨(R Z887 u20 20),Z4545,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2107,Z5492,Z2107,Z2107⟩,⟨(R u127 Z2849 127),Z6448,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3794,(R (R Z7370 u40 40) u104 104),(R u65 Z225 65)⟩,⟨Z1167,(R Z4788 u86 86),Z1167,Z1167⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5850,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u63 Z3023 63),Z6700,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u26 Z462 26),Z4041,(R Z7544 u88 88),(R u26 Z462 26)⟩,⟨Z1393,(R Z4941 u86 86),Z1393,Z1393⟩,⟨(R Z2477 u44 44),(R (R Z6074 u40 40) u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u94 Z3210 94),(R Z6903 u88 88),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u78 Z704 78),Z4324,Z7740,(R u78 Z704 78)⟩,⟨Z1765,(R Z5351 u86 86),Z1765,Z1765⟩,⟨Z2645,(R Z6238 u88 88),Z2645,Z2645⟩,⟨Z3321,Z7047,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,(R (R (R Z7208 u40 40) u88 88) u104 104),(R u65 Z66 65)⟩,⟨(R u84 Z1000 84),Z4648,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2141,Z5602,Z2141,Z2141⟩,⟨Z2886,Z6538,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z308 15),Z3858,Z7417,(R u15 Z308 15)⟩,⟨Z1197,Z4809,Z1197,Z1197⟩,⟨Z2313,Z5918,Z2313,Z2313⟩,⟨(R Z3093 u28 28),Z6742,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u15 Z519 15),Z4092,(R Z7576 u28 28),(R u15 Z519 15)⟩,⟨(R Z1470 u30 30),Z4964,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2528 113),(R Z6114 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3234 63),Z6945,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4362,Z7764,(R u15 Z728 15)⟩,⟨(R u100 Z1854 100),(R Z5393 u86 86),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u84 Z2691 84),Z6292,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3399,(R Z7082 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R Z7237 u28 28),(R u65 Z126 65)⟩,⟨Z1038,Z4696,Z1038,Z1038⟩,⟨Z2168,Z5706,Z2168,Z2168⟩,⟨(R u113 Z2952 113),Z6588,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z359,Z3882,(R (R Z7471 u40 40) u104 104),Z359⟩,⟨(R Z1283 u90 90),Z4847,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2349,Z5992,Z2349,Z2349⟩,⟨(R u108 Z3113 108),(R (R Z6811 u40 40) u104 104),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4264 u86 86),Z7628,(R (R Z588 u28 28) u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5033,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2545 49),Z6154,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3257 127),(R Z6978 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4460,(R (R Z7802 u40 40) u104 104),(R u79 Z750 79)⟩,⟨Z1923,(R Z5410 u86 86),Z1923,Z1923⟩,⟨(R u113 Z2745 113),(R Z6352 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3495,Z7105,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,(R (R Z7155 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u79 Z793 79),Z4512,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2022,Z5458,Z2022,Z2022⟩,⟨Z2806,Z6414,Z2806,Z2806⟩⟩,⟨⟨(R u100 Z185 100),Z3759,Z7290,(R u100 Z185 100)⟩,⟨Z1089,Z4740,Z1089,Z1089⟩,⟨(R u108 Z2223 108),Z5749,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3002,(R (R Z6648 u40 40) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z426 1),Z4007,(R Z7522 u88 88),(R u1 Z426 1)⟩,⟨Z1367,Z4895,Z1367,Z1367⟩,⟨Z2401,Z6040,Z2401,Z2401⟩,⟨(R u127 Z3166 127),Z6884,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4302 u86 86),(R (R (R Z7670 u28 28) u40 40) u104 104),(R u15 Z633 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5324 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2596 49),Z6202,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3294 127),(R (R Z7021 u40 40) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R Z7190 u28 28),(R u1 Z38 1)⟩,⟨Z935,Z4550,Z935,Z935⟩,⟨Z2115,Z5497,Z2115,Z2115⟩,⟨Z2859,(R Z6460 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z233 65),Z3810,Z7394,(R u65 Z233 65)⟩,⟨(R Z1176 u88 88),(R Z4794 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5858,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u127 Z3045 127),Z6710,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4046,(R (R (R Z7549 u40 40) u88 88) u104 104),(R u26 Z475 26)⟩,⟨(R u84 Z1428 84),(R Z4947 u86 86),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2504 u104 104),Z6088,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3215,(R (R Z6910 u40 40) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),Z4341,Z7745,(R u94 (R u78 Z709 78) 94)⟩,⟨(R Z1787 u36 36),(R Z5360 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6246 u28 28),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3328,Z7052,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,(R Z7214 u88 88),(R u65 Z70 65)⟩,⟨(R u84 Z1010 84),Z4661,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2145,Z5635,Z2145,Z2145⟩,⟨(R (R Z2908 u88 88) u104 104),Z6546,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3863,(R Z7425 u28 28),(R u15 Z320 15)⟩,⟨(R Z1204 u20 20),Z4826,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2319,Z5960,Z2319,Z2319⟩,⟨(R (R Z3097 u28 28) u44 44),Z6754,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z544 79),Z4104,(R (R Z7598 u40 40) u104 104),(R u79 Z544 79)⟩,⟨(R u94 Z1480 94),Z4988,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2532 113),Z6120,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3241 63),(R Z6951 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z733 15),Z4422,Z7768,(R u15 Z733 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5397 u86 86),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u49 Z2705 49),(R Z6302 u28 28),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3433,(R (R (R Z7088 u40 40) u88 88) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3703,Z7253,(R u65 Z130 65)⟩,⟨Z1048,Z4708,Z1048,Z1048⟩,⟨(R u108 Z2173 108),Z5730,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u113 Z2958 113),(R (R Z6602 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z376 u40 40),Z3886,Z7485,(R Z376 u40 40)⟩,⟨(R u26 Z1296 26),Z4853,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2354,(R (R Z6003 u40 40) u104 104),Z2354,Z2354⟩,⟨Z3119,(R Z6825 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z593,(R Z4270 u86 86),Z7632,Z593⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5044,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),Z6162,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3262 127),(R (R Z6994 u40 40) u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4472,Z7817,(R u79 Z755 79)⟩,⟨(R u38 Z1932 38),(R Z5414 u86 86),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u38 Z2761 38),(R Z6364 u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3501,(R Z7112 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,Z7160,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4530,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2028 u104 104),Z5462,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2815 63),Z6426,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3763,(R Z7310 u88 88),(R u1 Z199 1)⟩,⟨(R Z1101 u30 30),Z4746,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u108 Z2269 108),Z5819,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3012,Z6658,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z441 65),Z4026,(R Z7527 u88 88),(R u65 Z441 65)⟩,⟨Z1375,Z4899,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6050,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3194,Z6891,Z3194,Z3194⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z4306 u86 86),(R Z7682 u28 28),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1712,(R Z5341 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2621 113),Z6210,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3298 127),Z7035,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,Z7198,(R u1 Z42 1)⟩,⟨(R u84 Z949 84),Z4632,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2122,Z5502,Z2122,Z2122⟩,⟨Z2872,(R Z6478 u28 28),Z2872,Z2872⟩⟩,⟨⟨Z247,Z3826,(R (R Z7399 u28 28) u88 88),Z247⟩,⟨Z1181,(R Z4798 u86 86),Z1181,Z1181⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5865,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3057 127),Z6714,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u78 Z496 78),Z4064,(R Z7556 u88 88),(R u78 Z496 78)⟩,⟨Z1439,(R Z4951 u86 86),Z1439,Z1439⟩,⟨(R u49 Z2514 49),Z6096,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u94 Z3219 94),(R (R Z6925 u40 40) u104 104),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u94 (R u78 Z713 78) 94),Z4350,(R (R Z7750 u40 40) u104 104),(R u94 (R u78 Z713 78) 94)⟩,⟨(R u100 Z1798 100),(R Z5366 u86 86),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u84 Z2682 84),Z6264,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3351,Z7067,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3671,Z7219,(R u1 Z89 1)⟩,⟨(R (R u84 Z1017 84) u88 88),Z4672,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z2155,Z5650,Z2155,Z2155⟩,⟨Z2912,Z6562,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z335 79),Z3873,(R Z7432 u28 28),(R u79 Z335 79)⟩,⟨(R u26 Z1236 26),Z4834,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2339,Z5968,Z2339,Z2339⟩,⟨(R u108 Z3105 108),Z6778,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4112,Z7609,(R u79 Z555 79)⟩,⟨Z1499,Z5004,Z1499,Z1499⟩,⟨(R u113 Z2536 113),Z6136,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3249 127),(R Z6957 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4438,(R (R Z7780 u40 40) u104 104),(R u79 Z742 79)⟩,⟨(R u38 Z1875 38),(R Z5401 u86 86),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u113 Z2727 113),Z6316,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3445,(R Z7093 u88 88),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z152,Z3718,(R (R Z7258 u40 40) u104 104),Z152⟩,⟨(R Z1070 u86 86),Z4716,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 Z2177 108),Z5735,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u26 Z2969 26),Z6624,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨Z380,(R Z3985 u86 86),(R Z7491 u88 88),Z380⟩,⟨(R (R (R u26 Z1310 26) u28 28) u30 30),Z4857,(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R (R u26 Z1310 26) u28 28) u30 30)⟩,⟨(R u38 Z2362 38),Z6016,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3127 63),Z6842,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4285 u86 86),(R Z7648 u28 28),(R u108 Z601 108)⟩,⟨(R (R Z1628 u28 28) u30 30),Z5053,(R (R Z1628 u28 28) u30 30),(R (R Z1628 u28 28) u30 30)⟩,⟨(R u113 Z2569 113),Z6170,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3266 63),Z6999,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4488,(R (R Z7827 u40 40) u104 104),(R u15 Z764 15)⟩,⟨(R u38 Z1942 38),Z5431,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2768,(R (R (R Z6375 u40 40) u88 88) u104 104),Z2768,Z2768⟩,⟨Z3519,Z7129,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3578,Z7169,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4538,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2087,Z5488,Z2087,Z2087⟩,⟨(R u127 Z2840 127),Z6442,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3771,(R (R Z7355 u40 40) u104 104),(R u1 Z211 1)⟩,⟨Z1135,Z4750,Z1135,Z1135⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5839,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R Z3016 u90 90),Z6672,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z450 65),Z4034,(R (R (R Z7532 u40 40) u88 88) u104 104),(R u65 Z450 65)⟩,⟨Z1388,Z4903,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6062,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3201 u30 30),Z6898,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4312 u86 86),(R Z7686 u28 28),(R u79 Z657 79)⟩,⟨(R u100 Z1752 100),(R Z5347 u86 86),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2633 113),Z6228,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3317,(R Z7041 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R (R Z7203 u28 28) u88 88),(R u65 Z62 65)⟩,⟨Z960,Z4640,Z960,Z960⟩,⟨Z2133,Z5506,Z2133,Z2133⟩,⟨(R Z2882 u40 40),(R Z6488 u28 28),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u78 Z284 78),Z3831,(R Z7409 u88 88),(R u78 Z284 78)⟩,⟨Z1190,Z4805,Z1190,Z1190⟩,⟨Z2300,Z5870,Z2300,Z2300⟩,⟨Z3068,Z6730,Z3068,Z3068⟩⟩,⟨⟨Z512,Z4076,(R Z7565 u88 88),Z512⟩,⟨Z1464,Z4958,Z1464,Z1464⟩,⟨(R u49 Z2524 49),Z6104,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u94 Z3223 94),(R Z6934 u28 28),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u94 (R u78 Z717 78) 94),Z4355,Z7755,(R u94 (R u78 Z717 78) 94)⟩,⟨(R u100 Z1847 100),(R Z5370 u86 86),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u84 Z2686 84),Z6282,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3392,Z7074,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,Z7225,(R u65 Z115 65)⟩,⟨(R (R u84 Z1021 84) u88 88),Z4684,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R u108 Z2163 108),Z5688,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u113 Z2940 113),Z6572,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3878,Z7450,(R u79 Z344 79)⟩,⟨Z1274,Z4838,Z1274,Z1274⟩,⟨Z2344,Z5980,Z2344,Z2344⟩,⟨(R u108 Z3109 108),Z6790,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z565,Z4120,(R (R Z7616 u40 40) u104 104),Z565⟩,⟨(R u94 (R u78 Z1542 78) 94),Z5010,(R u94 (R u78 Z1542 78) 94),(R u94 (R u78 Z1542 78) 94)⟩,⟨Z2541,(R (R Z6143 u40 40) u104 104),Z2541,Z2541⟩,⟨(R u127 Z3253 127),Z6968,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4452,(R (R Z7797 u40 40) u104 104),(R u79 Z746 79)⟩,⟨(R Z1918 u102 102),(R Z5406 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2738 113),Z6344,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3467,Z7098,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3733,Z7270,(R u84 Z173 84)⟩,⟨Z1075,Z4724,Z1075,Z1075⟩,⟨Z2182,Z5740,Z2182,Z2182⟩,⟨(R u26 Z2980 26),(R (R Z6631 u40 40) u104 104),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3990,(R Z7499 u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨Z1341,Z4884,Z1341,Z1341⟩,⟨Z2380,Z6026,Z2380,Z2380⟩,⟨(R u127 Z3151 127),(R (R Z6865 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4292 u86 86),(R Z7656 u28 28),(R u108 Z606 108)⟩,⟨(R u94 Z1644 94),(R Z5314 u86 86),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2573 113),(R Z6179 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3270 63),Z7012,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4496,(R (R Z7831 u40 40) u104 104),(R u15 Z768 15)⟩,⟨(R (R u38 Z1948 38) u40 40),Z5440,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z2781,(R Z6390 u88 88),Z2781,Z2781⟩,⟨Z3538,Z7134,Z3538,Z3538⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38333 ok38333)
