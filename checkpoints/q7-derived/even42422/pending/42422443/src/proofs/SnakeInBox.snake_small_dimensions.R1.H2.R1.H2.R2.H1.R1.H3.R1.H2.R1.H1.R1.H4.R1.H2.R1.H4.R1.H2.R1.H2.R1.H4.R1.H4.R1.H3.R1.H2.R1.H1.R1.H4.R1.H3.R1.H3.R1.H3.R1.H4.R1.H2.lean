import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s15630 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1044957720103157796) (lf 57349) (lf 57349)) (lf 62125695688721) (lf 1621361844068098148) (lf 10939105304)) (node (node (lf 1155085) (lf 9002641686692668473352) (lf 1155085) (lf 1155085)) (lf 1581247) (lf 7852679219) (lf 702640714760290320)) (node (node (lf 5838921751) (lf 6567779561946705330196) (lf 5838921751) (lf 5838921751)) (lf 7315628045) (lf 2023663) (lf 927847081589604376)) (node (node (lf 1351843) (lf 8560172049193664806954) (lf 1351843) (lf 1351843)) (lf 8389369885) (lf 3195205) (lf 864791190456238134))) (node (node (node (lf 4630585349) (lf 1004413778987139114) (lf 4630585349) (lf 4630585349)) (lf 417813) (lf 16040943787) (lf 107212853674012)) (node (node (lf 5301739535) (lf 1062924286098538504) (lf 5301739535) (lf 5301739535)) (lf 1459221259480481796) (lf 16980549861) (lf 837748703581650960)) (node (node (lf 51129237020685) (lf 9002893894868871446548) (lf 51129237020685) (lf 51129237020685)) (lf 53331750412305) (lf 17249050817) (lf 864776896805077020)) (node (node (lf 15637733541) (lf 990902974870536240) (lf 15637733541) (lf 15637733541)) (lf 843877) (lf 3375457) (lf 1080977168320561230))) (node (node (node (lf 4765048839) (lf 1062972120760156228) (lf 4765048839) (lf 4765048839)) (lf 9076653868811560468630) (lf 138554371817700) (lf 981891934036115520)) (node (node (lf 44533509398541) (lf 8707628891700623392780) (lf 44533509398541) (lf 44533509398541)) (lf 1908873) (lf 16980598971) (lf 79172891050000)) (node (node (lf 8117288054694580748428) (lf 9002776810074652622884) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 16443400389) (lf 3391773) (lf 100063611633708)) (node (node (lf 1053937981793255562) (lf 9003074055346641010738) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 1876069) (lf 3482023) (lf 1099000913752653832))) (node (node (node (lf 1122439) (lf 129749620613200) (lf 1122439) (lf 1122439)) (lf 12550824107) (lf 1974385) (lf 702640708586242064)) (node (node (lf 14161191059) (lf 8707745985290935238668) (lf 14161191059) (lf 14161191059)) (lf 5436432397) (lf 139104664527069) (lf 119852807585816)) (node (node (lf 2214830105) (lf 9003001990056021557284) (lf 2214830105) (lf 2214830105)) (lf 104576584825608357357895706) (lf 3457325) (lf 138546787385388)) (node (node (lf 61026184060943) (lf 8707854105766852788298) (lf 61026184060943) (lf 61026184060943)) (lf 16443547845) (lf 3506559) (lf 1004410478975811604)))) (node (node (node (node (lf 1138821) (lf 122606686961702) (lf 1138821) (lf 1138821)) (lf 62126769446929) (lf 16175145189) (lf 95668450738200)) (node (node (lf 3020038157) (lf 8707601867903835865096) (lf 3020038157) (lf 3020038157)) (lf 1581121) (lf 16443662547) (lf 927820693310373904)) (node (node (lf 1269787) (lf 9002758786880050085908) (lf 1269787) (lf 1269787)) (lf 44535523139655) (lf 9445859000902036996286) (lf 113256140750872)) (node (node (lf 1351717) (lf 882803388063301680) (lf 1351717) (lf 1351717)) (lf 16980353181) (lf 3162439) (lf 927843785873408058))) (node (node (node (lf 4630683653) (lf 14965932080) (lf 4630683653) (lf 4630683653)) (lf 7852154901) (lf 1941613) (lf 13087211564)) (node (node (lf 11745239183) (lf 9002677717688710758412) (lf 11745239183) (lf 11745239183)) (lf 12027736546106338197510) (lf 7986667575) (lf 8855301925681393827856)) (node (node (lf 10478164980977407000588) (lf 9002920916466635718676) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 7583965201) (lf 3219847) (lf 864786790262095916)) (node (node (lf 15570616484) (lf 129749620490288) (lf 15570616484) (lf 15570616484)) (lf 1892581) (lf 3490145) (lf 131949449314400))) (node (node (node (lf 13355786375) (lf 1004423676470984774) (lf 13355786375) (lf 13355786375)) (lf 4362526745) (lf 7584210991) (lf 105564055994432)) (node (node (lf 79724190736521) (lf 909804095509233676) (lf 79724190736521) (lf 79724190736521)) (lf 5302214667) (lf 16846119099) (lf 1134986279257047056)) (node (node (lf 1319063) (lf 1044925280483147812) (lf 1319063) (lf 1319063)) (lf 1810581) (lf 3359007) (lf 1080969471201902636)) (node (node (lf 59926672416811) (lf 8707773037675025088580) (lf 59926672416811) (lf 59926672416811)) (lf 7047258149) (lf 3252619) (lf 1004411577950584844))) (node (node (node (lf 1138699) (lf 1062972121699680338) (lf 1138699) (lf 1138699)) (lf 12953542813) (lf 70926084153393) (lf 837748699420622864)) (node (node (lf 14161240211) (lf 8117477196528920117260) (lf 14161240211) (lf 14161240211)) (lf 7315628107) (lf 9445872513900345131228) (lf 138546786959384)) (node (node (lf 2214797329) (lf 1062940778772693030) (lf 2214797329) (lf 2214797329)) (lf 9224371956933029675162) (lf 3211569) (lf 837765196256067630)) (node (node (lf 131403384971431) (lf 1099008059235991632) (lf 131403384971431) (lf 131403384971431)) (lf 7047274567) (lf 878301992559493136) (lf 1004418175557320724)))) (node (node (node (node (lf 1204359) (lf 1004413778718703654) (lf 1204359) (lf 1204359)) (lf 3959873587) (lf 7315742763) (lf 107215269134360)) (node (node (lf 702640716170477700) (lf 74772159791112) (lf 702640716170477700) (lf 702640716170477700)) (lf 581699) (lf 16846315731) (lf 7084333429808762830864)) (node (node (lf 6107144219) (lf 801722100888240148) (lf 6107144219) (lf 6107144219)) (lf 999912930287337614) (lf 8658067553) (lf 131949449314328)) (node (node (lf 10847144907794593103878) (lf 909834881834975280) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 778327) (lf 3457359) (lf 927847084408291392))) (node (node (node (lf 11074084997) (lf 1004423675128807474) (lf 11074084997) (lf 11074084997)) (lf 7852040213) (lf 7584194605) (lf 864791194952532022)) (node (node (lf 11745222791) (lf 738667310071709708) (lf 11745222791) (lf 11745222791)) (lf 1630405) (lf 8121147497) (lf 8855364976076177129488)) (node (node (lf 10537361549) (lf 1098959680724140052) (lf 10537361549) (lf 10537361549)) (lf 12470512453668770955282) (lf 3293449) (lf 95665565057068)) (node (node (lf 15570600072) (lf 1062977062656868400) (lf 15570600072) (lf 15570600072)) (lf 1876131) (lf 3195235) (lf 1004379691844468744))) (node (node (node (lf 13356032135) (lf 1004418179181199434) (lf 13356032135) (lf 13356032135)) (lf 991297) (lf 16175194319) (lf 1080977171206242382)) (node (node (lf 87970662170760) (lf 1062926485121531916) (lf 87970662170760) (lf 87970662170760)) (lf 1053962173398212802) (lf 14020102025499227553884) (lf 85768349646872)) (node (node (lf 1269911) (lf 8117369123332002562084) (lf 1269911) (lf 1269911)) (lf 16443482309) (lf 3227941) (lf 113257751363628)) (node (node (lf 26941055082509) (lf 1098986069003206724) (lf 26941055082509) (lf 26941055082509)) (lf 6778560549) (lf 3375485) (lf 1044957718492545036))) (node (node (node (lf 10403029131) (lf 1062977070374420584) (lf 10403029131) (lf 10403029131)) (lf 12886425756) (lf 111225898279995991730552880) (lf 79171279847440)) (node (node (lf 1946329107) (lf 1044912086343876620) (lf 1946329107) (lf 1946329107)) (lf 7315529797) (lf 115457138689183988937637950) (lf 95663954444312)) (node (node (lf 6509830161) (lf 1044926379995037734) (lf 6509830161) (lf 6509830161)) (lf 6510321755) (lf 3506491) (lf 927837187193028654)) (node (lf 1071961176664260750) (lf 16577798375) (lf 89619862126608) (lf 1099000914557960212)))) (node (node (node (node (lf 1597587) (lf 1044957720237375526) (lf 1597587) (lf 1597587)) (lf 1089973376620322978) (lf 16846266603) (lf 131954482479128)) (node (node (lf 85771370446980) (lf 882780299124572168) (lf 85771370446980) (lf 85771370446980)) (lf 1630403) (lf 2007157) (lf 783705508053106704)) (node (node (lf 12550627475) (lf 1062930883168043028) (lf 12550627475) (lf 12550627475)) (lf 6510223439) (lf 8657969249) (lf 1080949679992438812)) (node (node (lf 12282290311) (lf 1098986069003108400) (lf 12282290311) (lf 12282290311)) (lf 12986944728738600452128) (lf 3424599) (lf 1080969471739166784))) (node (node (node (lf 13221666949) (lf 122608700489796) (lf 13221666949) (lf 13221666949)) (lf 855784546461073558) (lf 1135039063399416036) (lf 1080971125167358006)) (node (node (lf 1187857) (lf 747674509326467084) (lf 1187857) (lf 1187857)) (lf 1630345) (lf 8255135803) (lf 981863890047156240)) (node (node (lf 14832378013) (lf 765702099828031524) (lf 14832378013) (lf 14832378013)) (lf 1810643) (lf 3457297) (lf 100061329932332)) (node (node (lf 90068884532266470469812234) (lf 9002920932959310135346) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 1990891) (lf 3309929) (lf 1004413776705437704))) (node (node (node (lf 1188963496839159814) (lf 1099000918181838922) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 11584834533905444192282) (lf 16040911055) (lf 10939727968)) (node (node (lf 5570207763) (lf 7453367388276404027404) (lf 5570207763) (lf 5570207763)) (lf 8634058124478159274122) (lf 16980599005) (lf 102258474057752)) (node (node (lf 1826967) (lf 990882084149657636) (lf 1826967) (lf 1826967)) (lf 12618104422856248672278) (lf 3309863) (lf 1080983764853276716)) (node (node (lf 11068532859376786292748) (lf 1062958370958999622) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 15638241445) (lf 3539325) (lf 1004393986301149204))) (node (node (node (lf 13624270987) (lf 630578719991365640) (lf 13624270987) (lf 13624270987)) (lf 532543) (lf 140753663541484) (lf 7084252365015470014480)) (node (node (lf 10537312403) (lf 8707908114877520871436) (lf 10537312403) (lf 10537312403)) (lf 7315529741) (lf 2105567) (lf 864791188308672536)) (node (node (lf 12953329809) (lf 990885382684278826) (lf 12953329809) (lf 12953329809)) (lf 6241869853) (lf 3506497) (lf 95665565466670)) (node (lf 26941189365777) (lf 15503777959) (lf 1080971122617221136) (lf 1004411579561197604))))) (node (node (node (node (node (lf 548869) (lf 1062972118612672548) (lf 548869) (lf 548869)) (lf 35737416605713) (lf 16175145191) (lf 4496654360)) (node (node (lf 1946263563) (lf 9002677715489687502856) (lf 1946263563) (lf 1946263563)) (lf 1564859) (lf 7718199347) (lf 783705503087034384)) (node (node (lf 12282159251) (lf 738671708118220820) (lf 12282159251) (lf 12282159251)) (lf 12249124504285802479628) (lf 2023647) (lf 105559559241752)) (node (node (lf 1368227) (lf 8707773023381373927466) (lf 1368227) (lf 1368227)) (lf 16980353243) (lf 3260741) (lf 8855301946572114755638))) (node (node (node (lf 1409392645) (lf 1004423674591936554) (lf 1409392645) (lf 1409392645)) (lf 958515) (lf 16846250187) (lf 107215269134380)) (node (node (lf 5301985295) (lf 8707908112678497615880) (lf 5301985295) (lf 5301985295)) (lf 1876165) (lf 138554908754148) (lf 7600923328666862616592)) (node (node (lf 10477894764999764770828) (lf 891794095449096212) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 62127843434513) (lf 17248952513) (lf 981870487116922908)) (node (node (lf 15637733513) (lf 1062960569982206000) (lf 15637733513) (lf 15637733513)) (lf 876647) (lf 3408225) (lf 1135026961187078234))) (node (node (node (lf 9597689991) (lf 1099000917779185732) (lf 9597689991) (lf 9597689991)) (lf 532535) (lf 138554573168868) (lf 107215269396544)) (node (node (lf 44533509398537) (lf 9002776796880513089548) (lf 44533509398537) (lf 44533509398537)) (lf 127556637982856) (lf 16846315739) (lf 1134986279256850448)) (node (node (lf 270363) (lf 801730896981262372) (lf 270363) (lf 270363)) (lf 14161584277) (lf 3473693) (lf 102262634922028)) (node (node (lf 1053944578863022218) (lf 909834882237677636) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 7315726437) (lf 3506545) (lf 1004384090159480844))) (node (node (node (lf 9731907717) (lf 129757338239056) (lf 9731907717) (lf 9731907717)) (lf 12550758555) (lf 62129722695761) (lf 79167790186512)) (node (node (lf 12013723795) (lf 9002893890470824935436) (lf 12013723795) (lf 12013723795)) (lf 6241738821) (lf 16980549869) (lf 6442811416)) (node (node (lf 2214830097) (lf 8707908128071660404772) (lf 2214830097) (lf 2214830097)) (lf 121510733439179) (lf 3359023) (lf 131949449314348)) (node (node (lf 91277957943850287122169870) (lf 1062970465587003472) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 16443547813) (lf 89619861536784) (lf 1004411578487455764)))) (node (node (node (node (lf 1204357) (lf 1004400584578973734) (lf 1204357) (lf 1204357)) (lf 11215908654132681342992) (lf 1908965) (lf 95662008287256)) (node (node (lf 3020136461) (lf 8560054936911655288840) (lf 3020136461) (lf 3020136461)) (lf 11806492703664705503264) (lf 16443662515) (lf 79171280011280)) (node (node (lf 1946378259) (lf 765693303735009300) (lf 1946378259) (lf 1946378259)) (lf 100949364644900102929465358) (lf 2105473) (lf 1080977167783411736)) (node (node (lf 10773348923200854310916) (lf 97861903990832) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 138553297944732) (lf 3211591) (lf 102262635233338))) (node (node (node (lf 4630814725) (lf 122610311200816) (lf 4630814725) (lf 4630814725)) (lf 303125) (lf 7584194667) (lf 819750800632234030)) (node (node (lf 13892722831) (lf 6272631652368769122316) (lf 13892722831) (lf 13892722831)) (lf 15503843527) (lf 16577880247) (lf 864770301345923088)) (node (node (lf 10478164982626875768844) (lf 990873288056635412) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 62128917192721) (lf 3178761) (lf 927837185984806956)) (node (node (lf 127554490237064) (lf 134148203872304) (lf 127554490237064) (lf 127554490237064)) (lf 1925349) (lf 3514795) (lf 1135039055815114848))) (node (node (node (lf 11208351879) (lf 1062972120894373958) (lf 11208351879) (lf 11208351879)) (lf 8120705079) (lf 7449731119) (lf 107215269593152)) (node (node (lf 720655664502898824) (lf 76971183046668) (lf 720655664502898824) (lf 720655664502898824)) (lf 50033081278475) (lf 68727329366109) (lf 85764859985944)) (node (node (lf 1319055) (lf 1062939679261065252) (lf 1319055) (lf 1319055)) (lf 2007237) (lf 3490079) (lf 105561169854508)) (node (node (lf 24741897609229) (lf 990899676335702084) (lf 24741897609229) (lf 24741897609229)) (lf 7315693637) (lf 3449251) (lf 122604942393356))) (node (node (node (lf 2885787659) (lf 1044957723861254236) (lf 2885787659) (lf 2885787659)) (lf 16980123835) (lf 62129454063665) (lf 864770297587499024)) (node (node (lf 14161436819) (lf 8560199054298754662412) (lf 14161436819) (lf 14161436819)) (lf 6241738765) (lf 1056891) (lf 837765192095219736)) (node (node (lf 4362346521) (lf 882796791798988838) (lf 4362346521) (lf 4362346521)) (lf 9224371956933029609626) (lf 3244337) (lf 864786792409727022)) (node (node (lf 131403384971407) (lf 8707908158857985982556) (lf 131403384971407) (lf 131403384971407)) (lf 7047274535) (lf 864780748316999696) (lf 1004423673115541524)))) (node (node (node (node (lf 1204363) (lf 122606687223846) (lf 1204363) (lf 1204363)) (lf 102816619585683) (lf 8255266859) (lf 119859854393368)) (node (node (lf 702640716170477700) (lf 990866690986606600) (lf 702640716170477700) (lf 702640716170477700)) (lf 614467) (lf 16846315699) (lf 7600842263873569800208)) (node (node (lf 6107389979) (lf 882786895388868628) (lf 6107389979) (lf 6107389979)) (lf 1071978770998050958) (lf 8658034801) (lf 1135039055815114776)) (node (node (lf 10847144912192639614982) (lf 107757508788272) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 778319) (lf 3490127) (lf 1080969471202164800))) (node (node (node (lf 10000375941) (lf 1062972119552196658) (lf 10000375941) (lf 10000375941)) (lf 100617327796375) (lf 8389500973) (lf 878307492667850806)) (node (node (lf 13892706439) (lf 8560027917512914272268) (lf 13892706439) (lf 13892706439)) (lf 15637995717) (lf 8121131113) (lf 927820696129224720)) (node (node (lf 88521223348365) (lf 8707908119275567382548) (lf 88521223348365) (lf 88521223348365)) (lf 16309248211) (lf 3326217) (lf 1135002771930857516)) (node (node (lf 1400875) (lf 1099008059235991600) (lf 1400875) (lf 1400875)) (lf 1925351) (lf 3342691) (lf 1004393985495842824))) (node (node (node (lf 1122313) (lf 1004423676739420234) (lf 1122313) (lf 1122313)) (lf 991257) (lf 16175194287) (lf 113262784872526)) (node (node (lf 87970662154376) (lf 1098955282677366796) (lf 87970662154376) (lf 87970662154376)) (lf 981897982089117834) (lf 14020102025498824900700) (lf 1080949679992307736)) (node (node (lf 1269903) (lf 9002812838871671652388) (lf 1269903) (lf 1269903)) (lf 14832672917) (lf 3309861) (lf 131948912230444)) (node (node (lf 59926672416805) (lf 8707854102468317904964) (lf 59926672416805) (lf 59926672416805)) (lf 15906709733) (lf 3391869) (lf 1062972117002059788))) (node (node (node (lf 11476770955) (lf 1099005867393450088) (lf 11476770955) (lf 11476770955)) (lf 16913006778) (lf 132507192107241) (lf 1080943082922508304)) (node (node (lf 1946361877) (lf 1062926485121794060) (lf 1946361877) (lf 1946361877)) (lf 5436383245) (lf 2105595) (lf 1080959575597105176)) (node (node (lf 6510092321) (lf 1062940778772955174) (lf 6510092321) (lf 6510092321)) (lf 68725987057755) (lf 3522875) (lf 927837188803641390)) (node (lf 1071961176664227982) (lf 15638257831) (lf 1080943082922598416) (lf 1004393987374891044)))) (node (node (node (node (lf 7158066364012550996100) (lf 1062972118746890278) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1089971177395601554) (lf 15906726091) (lf 10939727896)) (node (node (lf 85771571798148) (lf 909801896888844296) (lf 85771571798148) (lf 85771571798148)) (lf 1663171) (lf 8389599349) (lf 7084369458605781860368)) (node (node (lf 14698111123) (lf 1098959680723877908) (lf 14698111123) (lf 14698111123)) (lf 7583965263) (lf 8657969217) (lf 85769960390684)) (node (node (lf 15503646887) (lf 108857020432432) (lf 15503646887) (lf 15503646887)) (lf 12987084341976450695200) (lf 3359067) (lf 1135012667536113728))) (node (node (node (lf 13221798021) (lf 1004418178778546244) (lf 13221798021) (lf 13221798021)) (lf 1107989974220161190) (lf 1135039063399416036) (lf 100066497855542)) (node (node (lf 26939175854093) (lf 765688905688498188) (lf 26939175854093) (lf 26939175854093)) (lf 1908933) (lf 16980599027) (lf 8855419019271705673744)) (node (node (lf 10537312397) (lf 765702101975515172) (lf 10537312397) (lf 10537312397)) (lf 1728709) (lf 3277077) (lf 981884780365135916)) (node (node (lf 102816082649227) (lf 1098976173398556722) (lf 102816082649227) (lf 102816082649227)) (lf 1925315) (lf 3342697) (lf 1004418174752014344))) (node (node (node (lf 1188963496839159812) (lf 122610311200848) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 11585104751532957909034) (lf 16040911023) (lf 13087211616)) (node (node (lf 10134659219) (lf 882782498147827724) (lf 10134659219) (lf 10134659219)) (lf 5436432453) (lf 17249050869) (lf 105557411594264)) (node (node (lf 1826959) (lf 1044925280483409956) (lf 1826959) (lf 1826959)) (lf 51133398278219) (lf 3162411) (lf 119854821228588)) (node (node (lf 11068532859376786243596) (lf 990902974870585418) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 16443613413) (lf 3359103) (lf 1004396185324437524))) (node (node (node (lf 11476885643) (lf 8117197971152999383048) (lf 11476885643) (lf 11476885643)) (lf 516155) (lf 140753663541480) (lf 7600761199080276983824)) (node (node (lf 10537312389) (lf 9003074034455920082956) (lf 10537312389) (lf 10537312389)) (lf 7315628101) (lf 2056439) (lf 1080963973643681816)) (node (node (lf 303139) (lf 1062942977795948586) (lf 303139) (lf 303139)) (lf 8389402717) (lf 3522881) (lf 1135002771931267118)) (node (lf 62125695688749) (lf 1908841) (lf 107212048367632) (lf 122606553006116))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1099000915631702052) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 62126769446957) (lf 1908967) (lf 13086588952)) (node (node (lf 24740957921293) (lf 6272631650169745866760) (lf 24740957921293) (lf 24740957921293)) (lf 1564855) (lf 16577896691) (lf 819734300642869264)) (node (node (lf 12282159239) (lf 8707601874500905631764) (lf 12282159239) (lf 12282159239)) (lf 12249124504285802430476) (lf 1958111) (lf 1080969471201902616)) (node (node (lf 1400995) (lf 1044928579018293290) (lf 1400995) (lf 1400995)) (lf 14832853149) (lf 3293509) (lf 864791192066850870))) (node (node (node (lf 2483134469) (lf 1062972119015325738) (lf 2483134469) (lf 2483134469)) (lf 3422855189) (lf 15772246187) (lf 131948912074796)) (node (node (lf 9731956875) (lf 666609713886167052) (lf 9731956875) (lf 9731956875)) (lf 1613957) (lf 8121147479) (lf 8043645186436697161744)) (node (node (lf 10478164982626875818004) (lf 9002902902068126203924) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 7584096337) (lf 3162371) (lf 9298140883638609985564)) (node (node (lf 15637717129) (lf 120952453726256) (lf 15637717129) (lf 15637717129)) (lf 942183) (lf 3440993) (lf 9298239996915272777818))) (node (node (node (lf 10134560903) (lf 1004413780866187334) (lf 10134560903) (lf 10134560903)) (lf 450585) (lf 1957999) (lf 1080969474624847936)) (node (node (lf 82209907356971112272592904) (lf 801717702841729036) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1663051) (lf 16846315707) (lf 1080943083460100112)) (node (node (lf 86441664369572614215221262) (lf 882795691481890852) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 1810629) (lf 3490077) (lf 927847081589604396)) (node (node (lf 26941055131685) (lf 8117477227315245695044) (lf 26941055131685) (lf 26941055131685)) (lf 7852597349) (lf 3539313) (lf 1004393985764278284))) (node (node (node (lf 1122437) (lf 134155384815696) (lf 1122437) (lf 1122437)) (lf 16845856939) (lf 62129722695729) (lf 783705503086870544)) (node (node (lf 14161207443) (lf 891789697402585100) (lf 14161207443) (lf 14161207443)) (lf 7315480645) (lf 16980549853) (lf 131948911886360)) (node (node (lf 4362346525) (lf 765703201487142950) (lf 4362346525) (lf 4362346525)) (lf 9224371956933029675210) (lf 3408175) (lf 1135039055815114796)) (node (node (lf 91277957943850287122137102) (lf 1098999263142838352) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 15369543845) (lf 107212047581200) (lf 1004413777510744084)))) (node (node (node (node (lf 1597573) (lf 1004410480183771174) (lf 1597573) (lf 1597573)) (lf 11216124835161333678124) (lf 1974505) (lf 100066497314840)) (node (node (lf 86321394720907) (lf 8707628889501600137224) (lf 86321394720907) (lf 86321394720907)) (lf 140750441922720) (lf 16577880275) (lf 1080943082922672144)) (node (node (lf 1946378251) (lf 8707628896098669903892) (lf 1946378251) (lf 1946378251)) (lf 100949364644900102929432590) (lf 8658067577) (lf 131948912312344)) (node (node (lf 125355399856260) (lf 990889780730806320) (lf 125355399856260) (lf 125355399856260)) (lf 794719) (lf 3391821) (lf 927847082797678656))) (node (node (node (lf 9463472261) (lf 134155384815664) (lf 9463472261) (lf 9463472261)) (lf 958501) (lf 8389533805) (lf 864786796906020910)) (node (node (lf 11745222795) (lf 738667307924226060) (lf 11745222795) (lf 11745222795)) (lf 13893165191) (lf 16577781943) (lf 9298023783451228373008)) (node (node (lf 86322065875085) (lf 1044916484390387732) (lf 86322065875085) (lf 86322065875085)) (lf 1728595) (lf 3211529) (lf 95663954444332)) (node (node (lf 127554490237064) (lf 1062970465587003440) (lf 127554490237064) (lf 127554490237064)) (lf 1990885) (lf 3539297) (lf 138546787582048))) (node (node (node (lf 13355835527) (lf 1099000917913403462) (lf 13355835527) (lf 13355835527)) (lf 8120623129) (lf 16175194347) (lf 1135014321366990912)) (node (node (lf 79724123619464) (lf 990868890009862156) (lf 79724123619464) (lf 79724123619464)) (lf 129207314800843) (lf 14020102025499227619436) (lf 783712100156669976)) (node (node (lf 1564833) (lf 1098968476816900132) (lf 1564833) (lf 1564833)) (lf 1613973) (lf 3178789) (lf 113256140750892)) (node (node (lf 59926403964965) (lf 1044942872669454404) (lf 59926403964965) (lf 59926403964965)) (lf 7852564549) (lf 3187075) (lf 1004418175020449804))) (node (node (node (lf 5033517067) (lf 1062972122370768988) (lf 5033517067) (lf 5033517067)) (lf 16980074653) (lf 111225898279995991999184976) (lf 927820693310210064)) (node (node (lf 7748434236364146507923) (lf 8707773006888699510796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7315480589) (lf 1056879) (lf 864786790262095896)) (node (node (lf 6509830169) (lf 891803991053746214) (lf 6509830169) (lf 6509830169)) (lf 9224371956382669815962) (lf 3359035) (lf 8855301942174068244526)) (node (lf 855780147877691534) (lf 6912794663) (lf 878307490117713936) (lf 1044957719029415956)))) (node (node (node (node (lf 1335435) (lf 1004418176765280294) (lf 1335435) (lf 1335435)) (lf 133603213631667) (lf 7181262891) (lf 13087014936)) (node (node (lf 79174300680324) (lf 1062924286098276360) (lf 79174300680324) (lf 79174300680324)) (lf 680003) (lf 16309182643) (lf 783705506442493968)) (node (node (lf 12550643867) (lf 81369229557780) (lf 12550643867) (lf 12550643867)) (lf 1071978770998018190) (lf 8658034785) (lf 819740897712635932)) (node (node (lf 12282355879) (lf 990899676335603760) (lf 12282355879) (lf 12282355879)) (lf 1827035) (lf 3162451) (lf 105561170116672))) (node (node (node (lf 11074117765) (lf 1004411581708681284) (lf 11074117765) (lf 11074117765)) (lf 135801968418983) (lf 139104396091627) (lf 100066497658934)) (node (node (lf 13892968591) (lf 8707601870102859120652) (lf 13892968591) (lf 13892968591)) (lf 13356277897) (lf 8389615707) (lf 9298086833846011674640)) (node (node (lf 10805813397) (lf 9003056024455457079316) (lf 10805813397) (lf 10805813397)) (lf 14698569875) (lf 3375377) (lf 864791188308672556)) (node (node (lf 32438747504683) (lf 9002893911361545863218) (lf 32438747504683) (lf 32438747504683)) (lf 1990887) (lf 3178857) (lf 1004410478170505224))) (node (node (node (lf 1188959098322862084) (lf 1044957722653294666) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 8120705049) (lf 16040943823) (lf 119859854639194)) (node (node (lf 1204243) (lf 8117369110137863028748) (lf 1204243) (lf 1204243)) (lf 1053955576127045770) (lf 16980599029) (lf 95660598984728)) (node (node (lf 1564827) (lf 882795692287361060) (lf 1564827) (lf 1564827)) (lf 16443285653) (lf 3326245) (lf 8053768236)) (node (node (lf 59926672416781) (lf 9003074065242245660740) (lf 59926672416781) (lf 59926672416781)) (lf 16443580645) (lf 3416479) (lf 1099000914021089292))) (node (node (node (lf 13624254603) (lf 1099008066416705644) (lf 13624254603) (lf 13624254603)) (lf 16912957596) (lf 1153054011731837160) (lf 79172890460176)) (node (node (lf 1946329093) (lf 1098955282677628940) (lf 1946329093) (lf 1946329093)) (lf 7315628113) (lf 2105591) (lf 95665565057048)) (node (node (lf 10805813393) (lf 882798990016774186) (lf 10805813393) (lf 10805813393)) (lf 53332555816989) (lf 3350935) (lf 95665565384750)) (node (lf 8781505959233624260750) (lf 16040911015) (lf 1080953530431176720) (lf 122606552743972)))) (node (node (node (node (lf 1409359877) (lf 1099000915765919782) (lf 1409359877) (lf 1409359877)) (lf 1089973376418857106) (lf 15906726059) (lf 13087211544)) (node (node (lf 1171471) (lf 990866690986868744) (lf 1171471) (lf 1171471)) (lf 1728707) (lf 13724936103172250681444) (lf 8855256889685120040976)) (node (node (lf 14698111115) (lf 801722102901522452) (lf 14698111115) (lf 14698111115)) (lf 5436465169) (lf 8657838145) (lf 783712103512260636)) (node (node (lf 8486322024707295297670) (lf 1062958370958917680) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106390194929471084095471648) (lf 3490139) (lf 1080977167783559246))) (node (node (node (lf 2617319431) (lf 1004423676336767044) (lf 2617319431) (lf 2617319431)) (lf 1107989974220161174) (lf 131957302051044) (lf 878307492936286266)) (node (node (lf 26939175837705) (lf 765688907835981836) (lf 26939175837705) (lf 26939175837705)) (lf 1613961) (lf 16980599019) (lf 9298140877041540218896)) (node (node (lf 14832345237) (lf 8560054952304818077732) (lf 14832345237) (lf 14832345237)) (lf 2007251) (lf 3326229) (lf 100062001020972)) (node (node (lf 837765199679471754) (lf 9003001997752602951730) (lf 837765199679471754) (lf 837765199679471754)) (lf 1990851) (lf 3285391) (lf 1004423672310235144))) (node (node (node (lf 9731907719) (lf 127558314950736) (lf 9731907719) (lf 9731907719)) (lf 11585104751532957909018) (lf 16040714415) (lf 131954482544752)) (node (node (lf 10403094675) (lf 8117450174931155845132) (lf 10403094675) (lf 10403094675)) (lf 6241787979) (lf 17249050861) (lf 113254932512792)) (node (node (lf 8191210140627507527822) (lf 1062939679261327396) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 50033349713947) (lf 3375405) (lf 131948912312364)) (node (node (lf 1433647) (lf 1044946171204337738) (lf 1433647) (lf 1433647)) (lf 15906676933) (lf 3383707) (lf 122605479002132))) (node (node (node (lf 13624369291) (lf 8559919828922833928200) (lf 13624369291) (lf 13624369291)) (lf 516151) (lf 140753663525096) (lf 702640713149677584)) (node (node (lf 85771907383428) (lf 6272631656766815633428) (lf 85771907383428) (lf 85771907383428)) (lf 6241689613) (lf 2056431) (lf 100063611633688)) (node (node (lf 319523) (lf 1098971775351783466) (lf 319523) (lf 319523)) (lf 6510321693) (lf 3547567) (lf 1080959576134516782)) (node (lf 35737416622097) (lf 1621357445551800420) (lf 107212852920344) (lf 1004418176631062564))))) (node (node (node (node (node (lf 1106053) (lf 1004396186532397094) (lf 1106053) (lf 1106053)) (lf 62125695672337) (lf 16175145189) (lf 95660598911000)) (node (node (lf 1946296333) (lf 738665111048454152) (lf 1946296333) (lf 1946296333)) (lf 1564847) (lf 16846332147) (lf 864770297587662864)) (node (node (lf 1677893641) (lf 9002749779680795328532) (lf 1677893641) (lf 1677893641)) (lf 1695823) (lf 1958079) (lf 105561169854488)) (node (node (lf 1466531) (lf 1062942977796210730) (lf 1466531) (lf 1466531)) (lf 139103053766813) (lf 3342661) (lf 1080963974181027894))) (node (node (node (lf 4630618117) (lf 122608700391472) (lf 4630618117) (lf 4630618117)) (lf 7852154917) (lf 9224444023324234301610) (lf 10939727916)) (node (node (lf 9731956871) (lf 666609716033650700) (lf 9731956871) (lf 9731956871)) (lf 47834057990151) (lf 8121147447) (lf 864770299735310352)) (node (node (lf 10478164982626875817996) (lf 909808493958610964) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 6510223377) (lf 3187075) (lf 1134992876326617116)) (node (node (lf 11141415048) (lf 127550328799280) (lf 11141415048) (lf 11141415048)) (lf 106994141370981130044981282) (lf 3473761) (lf 1135026961187274842))) (node (node (node (lf 11208302727) (lf 1004418178912763974) (lf 11208302727) (lf 11208302727)) (lf 991287) (lf 7584211023) (lf 1080971125838446656)) (node (node (lf 82209907429036952849072140) (lf 882782497342357516) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 6107553867) (lf 16846250203) (lf 9298239956233342550032)) (node (node (lf 1319067) (lf 90165322580004) (lf 1319067) (lf 1319067)) (lf 2007261) (lf 3522845) (lf 105559559241772)) (node (node (lf 26941055131661) (lf 8560199085085080240196) (lf 26941055131661) (lf 26941055131661)) (lf 7047258181) (lf 3277173) (lf 1004410478438940684))) (node (node (node (lf 1187977) (lf 1004423677276291154) (lf 1187977) (lf 1187977)) (lf 9224227823600260169882) (lf 62129722499121) (lf 819734300642705424)) (node (node (lf 12013756563) (lf 909804095912099852) (lf 12013756563) (lf 12013756563)) (lf 5033730061) (lf 16980484317) (lf 8053424152)) (node (node (lf 6509830173) (lf 91264834207782) (lf 6509830173) (lf 6509830173)) (lf 8191345281055680184474) (lf 3506479) (lf 138546787581996)) (node (node (lf 91277957943849737030778894) (lf 1062977062656868432) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1892455) (lf 819744752043212816) (lf 122605479264276)))) (node (node (node (node (lf 1138823) (lf 1004411579695415334) (lf 1138823) (lf 1138823)) (lf 1466419) (lf 1925227) (lf 105564055535640)) (node (node (lf 86321394720901) (lf 909801896485978120) (lf 86321394720901) (lf 86321394720901)) (lf 565315) (lf 16577880243) (lf 79172890624016)) (node (node (lf 3959660571) (lf 9002776801278559600660) (lf 3959660571) (lf 3959660571)) (lf 1071978770998051014) (lf 8658067569) (lf 8053850136)) (node (node (lf 1368103) (lf 1098976173398310960) (lf 1368103) (lf 1368103)) (lf 778331) (lf 3359055) (lf 8855365002464456196160))) (node (node (node (lf 10000343173) (lf 1004411580500721714) (lf 10000343173) (lf 10000343173)) (lf 958485) (lf 68727060930605) (lf 107214061633582)) (node (node (lf 13892706443) (lf 7231862344203410636812) (lf 13892706443) (lf 13892706443)) (lf 1035941177349128326) (lf 135805928259766) (lf 927820694518611984)) (node (node (lf 10537361557) (lf 1062930883168305172) (lf 10537361557) (lf 10537361557)) (lf 50033618214931) (lf 3260681) (lf 1080959575597105196)) (node (node (lf 15570616456) (lf 1098999263142838320) (lf 15570616456) (lf 15570616456)) (lf 1876163) (lf 3162467) (lf 1135039055815180400))) (node (node (node (lf 11208417415) (lf 122609103142986) (lf 11208417415) (lf 11208417415)) (lf 532505) (lf 16175194343) (lf 113260637192270)) (node (node (lf 87970662170764) (lf 1044912086343614476) (lf 87970662170764) (lf 87970662170764)) (lf 120410416439435) (lf 14020102025499227619420) (lf 864776894657298456)) (node (node (lf 1826977) (lf 801730898994544676) (lf 1826977) (lf 1826977)) (lf 2007189) (lf 3195173) (lf 1080977167783411756)) (node (node (lf 59926403964941) (lf 1062957271447371844) (lf 59926403964941) (lf 59926403964941)) (lf 7852564517) (lf 3219847) (lf 1004423672578670604))) (node (node (node (lf 9597722763) (lf 1099000919389798492) (lf 9597722763) (lf 9597722763)) (lf 16980123805) (lf 111225898279995991998988336) (lf 981863889643962384)) (node (node (lf 1220629) (lf 990868890010124300) (lf 1220629) (lf 1220629)) (lf 6241787973) (lf 1007727) (lf 927837185984806936)) (node (node (lf 4362346513) (lf 909818389563260966) (lf 4362346513) (lf 4362346513)) (lf 1810525) (lf 3391803) (lf 864786794020339758)) (node (lf 1071961176664260774) (lf 16040927463) (lf 927831143100301328) (lf 1062972117538930708)))) (node (node (node (node (lf 1597579) (lf 1004423674323501094) (lf 1597579) (lf 1597579)) (lf 837769598262853778) (lf 16040960235) (lf 131952334995480)) (node (node (lf 85771571798154) (lf 9002812823478508863496) (lf 85771571798154) (lf 85771571798154)) (lf 1614019) (lf 9224480056519836713138) (lf 8855220860888101011472)) (node (node (lf 14698127515) (lf 990873288056373268) (lf 14698127515) (lf 14698127515)) (lf 8781650092016033906830) (lf 8658034753) (lf 85768349777948)) (node (node (lf 11745419399) (lf 1062957271447273520) (lf 11745419399) (lf 11745419399)) (lf 1827023) (lf 3359063) (lf 1135012667535917120))) (node (node (node (lf 11074183301) (lf 1004413780731969604) (lf 11074183301) (lf 11074183301)) (lf 135801968320663) (lf 139104396091621) (lf 1080963977066709046)) (node (node (lf 7600842263877932630150) (lf 9002749775282748817420) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1908935) (lf 8389615675) (lf 1080943082923016208)) (node (node (lf 10805813389) (lf 9003074038853966594068) (lf 10805813389) (lf 10805813389)) (lf 1089990970752647314) (lf 3408145) (lf 927841584031383596)) (node (node (lf 90068884478223274941366282) (lf 9002902918560800620594) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1892547) (lf 3211625) (lf 1004411577682149384))) (node (node (node (lf 1188963496369373188) (lf 1062972121162809418) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 1531963) (lf 16040943791) (lf 131954482479200)) (node (node (lf 3422724115) (lf 9002812825677532119052) (lf 3422724115) (lf 3422724115)) (lf 1053962173196812426) (lf 16980599021) (lf 100059182366744)) (node (node (lf 1237135) (lf 8707745998485074772004) (lf 1237135) (lf 1237135)) (lf 1098999269451923604) (lf 3162407) (lf 119853210615852)) (node (node (lf 59926403915789) (lf 1044943972181082182) (lf 59926403915789) (lf 59926403915789)) (lf 15638241477) (lf 3506557) (lf 1004392886789505044))) (node (node (node (lf 11476787339) (lf 7453115184498247565320) (lf 11476787339) (lf 11476787339)) (lf 16913006748) (lf 132507124990184) (lf 1134986279256260624)) (node (node (lf 10182728842672787832836) (lf 8707854071681992327180) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 6241787917) (lf 2105583) (lf 1135002771930857496)) (node (node (lf 12953329821) (lf 93463857463338) (lf 12953329821) (lf 12953329821)) (lf 8389369947) (lf 3473729) (lf 1080959575597514798)) (node (lf 35737416622125) (lf 16577781927) (lf 1080943082922860560) (lf 1004410480049553444)))) (node (node (node (node (lf 2483101701) (lf 122606955397162) (lf 2483101701) (lf 2483101701)) (lf 417829) (lf 16040943819) (lf 878307490923020316)) (node (node (lf 3154255887) (lf 1044909887320621064) (lf 3154255887) (lf 3154255887)) (lf 1613893) (lf 16980549875) (lf 819734305072136208)) (node (node (lf 14698373275) (lf 882786896194338836) (lf 14698373275) (lf 14698373275)) (lf 62128917192783) (lf 17249050865) (lf 783712105122873372)) (node (node (lf 11208532105) (lf 111056043720752) (lf 11208532105) (lf 11208532105)) (lf 12987084341976450596896) (lf 3318163) (lf 113257751511118))) (node (node (node (lf 4764803079) (lf 1044957722250641476) (lf 4764803079) (lf 4764803079)) (lf 1107989974220062870) (lf 138554573168874) (lf 927848738507571264)) (node (node (lf 44531361882121) (lf 8560054939110678544396) (lf 44531361882121) (lf 44531361882121)) (lf 15637979273) (lf 16980599003) (lf 1080943082923098128)) (node (node (lf 14832345229) (lf 8707628904894762926116) (lf 14832345229) (lf 14832345229)) (lf 1728661) (lf 3375389) (lf 1080963973643681836)) (node (node (lf 1053944579064422562) (lf 9003056040948131495986) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8929278100447367282850) (lf 3457393) (lf 1062972116733624328))) (node (node (node (lf 9731907719) (lf 129749620490303) (lf 9731907719) (lf 9731907719)) (lf 11585104751532957843482) (lf 8855513644349823500462) (lf 138551552344184)) (node (node (lf 12013707411) (lf 8560172032700990390284) (lf 12013707411) (lf 12013707411)) (lf 7315529803) (lf 17249050845) (lf 5771722776)) (node (node (lf 1318945) (lf 1098968476817162276) (lf 1318945) (lf 1318945)) (lf 67626072629275) (lf 3391789) (lf 8053850156)) (node (node (lf 26941189349415) (lf 1062960569982255178) (lf 26941189349415) (lf 26941189349415)) (lf 15906676901) (lf 3408255) (lf 1004400583371014164))) (node (node (node (lf 13624500363) (lf 8707493781512778776584) (lf 13624500363) (lf 13624500363)) (lf 516143) (lf 7852679251) (lf 8855139796094808195088)) (node (node (lf 5838675991) (lf 738671705970737172) (lf 5838675991) (lf 5838675991)) (lf 7315431437) (lf 2056415) (lf 1080966172666970136)) (node (node (lf 352291) (lf 882798990822244394) (lf 352291) (lf 352291)) (lf 68725987057693) (lf 3178821) (lf 1135002771931463726)) (node (lf 62126769446959) (lf 1621361843598311524) (lf 2953076760) (lf 1004423674189283364))))))
set_option maxRecDepth 524288 in
private def p15630 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x165c2d0839e950308cc10d4a7f858e112e225830a891f123c2844a7d8896078a53dc037127129e6294854e94ef0dfc288819294eb043c25b825e94e710740df49f988a602a423d89f901a122f60e888bc94e3148c23d49f9834627e2537c1ed03e6115c0e14a6d897a168c1cc4a6b8aaa161a25cc4b9058e0d82534c4c906d9299e2298a65881a11ea531c06714a529860338a248217042c0924a5f916222f40e288ca94bb00cc0494a5b814e034251bc42d0a1e0e0408884b5058e134451b83608bb313442a3c5470bb1296620685ca94af019c0664a55881a11da529c0ab01a1294617b81d8949f14441bd84330bb7176c0c94a43822e0daa51bc5750bad27ee0b8844713f611ba50cc11f09920daa2bcca190af216a41cf4a2f815207c20edc27903b615842bb4a198a3a09e250bc541024d284e05485de9423043c0934a09932a0bcc46649ff80ea02624fec2f1118d27ee1cf85e18b52170a2efc45303e1177622e81f08a87110c2a145db89a217562d985a28ba70e442d042af855e0b0a2e7c17705190116021804502b9173622883148b97114423d45ad88a607ba2b9c25f0ae616b2075c0eb092a08722e4c38d13f912761e2849c8b8f007c50445c1942628422dfc2ed146d16de0108a4283cb09fc0f24415830628ba036c41500d916ae1c78a18829b05344fd459d852216da2bec2df142d0e761e489fe83c709fc0f141b782fe06da0c9c38d073905f60be8192832305f40c8425b84f6096a0f3c27f03cd0aa614882a886c30e3c1b0430b87260c2a2bdc57d0af515ce2be8572828b16ac0a245458b5615122c9c5ab0b2515d62d5859c8aab15d42aa45338aea14ca2dec5c10b7d16462e085908ac317042b045998b9616622d9c5d50ba516362ea858c8adf17542b7455f8baa157a2a5c5dd0a950e462ee83908b3717742cd45978bba165a2c7c5dd0b1d15b62ee856c8b6316f42e3456b8b9215aa2b4c5cf0ad115262e68548800b173400245958b9a1652278c5df09e116be2f084f08a97176c27843a78b620e9a2a4c5af074d14962d983a6828b152c0a243918a920512002c5250009096613d825884bb09ec12e425f84f6097a1acc39106b10c361c9830c86630a54198439b871a0e6a1ccc38d073127de1ca89f6945b05e45164a278536289a515c4951455285614d8a14941b09ec5064a238536288a199c395066527e614389f88e0f0e1c38341ef850e07ba0fac28703e90c5e1cb8316837b06140de41c1830a07020dfc185037d0d961ca836485b30a6c16c42d385360b4a168c29b05a10c461cb8310861f0e5c1874315872e0c5211dc285047508fe142823e84830a1412042678506099a0cec1830339070e0c281c2842f061c10b421b830e086a19bc29d066d08e61428238847b0a1411e4219830e086210ec18704390abe14c82ae85ab0a6c16a42d785360b5a1b6c39506d90da61ca836886cf0e541b3436b872a0daa523c299148d29160c28a44949b0f542514a4b80520a82524c435086e0efa523c05107f20aba058c0b1015a006a150c28f0541151e2be8546873f0e341cf44fb889e11341df43f789ea13ec27443f587ee0fd4284459f8b7214c62cf853083cb027c0f24a45884a01fc0e144cf8a1a126c26741f3850e07ca0c6c18107c6063251fc3c707fd116e22d8457077d06e60bf806b037128f651e8a3f11ba0b9447b4a3f947a28fc17188e094870f1c1504a41830208f40ce4a3f85d228f647688e905f6236251dc2f705e60b844e24a39806e03f251bc2eb05ce274a519c181146516162cf8584946b0f8c2514a33806a0632518c3db09c6128a29ec5750a7928be1e983f3097528b605480ce81a70a641cb82ae80db01b40db40cd81a6052c0664a2b81d60cda514c52d0b01013614c804d016a0aba513c07505a5158e2ee85628a83168c25ec5d50a8112ee25e84bb077d28960bc809b8152034204bc0970012026a511c07505a928864d482e5133d287e50f89cf142e270a50fca1f05ce0b944794a1f93be0bfc4734a1d91322284172889a851b0a041464a1b853205e4068804d01560aba50cc11106c1285e17682e511b50c4e1cb80b50625285603a82d68667130c19983689427284c4e782fd11e5284e17d830111b5284647789e305fe272a507c3d3083610f22d4c5ab0b51283625c811304b9282e0548179019528260c58a0780aa28162a7852d8b9e14b2501c51f09d12806273843e93ff07140c549fd82ce05141cd85490bba168229dc5bd0a7527ee0a5814903e6140411f49f988a607ca4fbc4bf06d127d6039809088fb0a6c4fa447788ee13dc23e49f5884a01fc16a49f381ba036c0ae431388ba0c4a0f8c28703e127c60c389f092f70e5c189458987ca24e2293c5270b11156e2e6855a8007000c00085b787d20aa2294c5290b6d12761ff83a50939162e294858a83db0a1c0f645578b9a155a49cc181031914e61f583fe8887170429c443f88860eac21f4785820a040c00d4707897e045c1b443038866022418146fd88f20f4c23d428b8ada17742e8427984f20a2a37cc6fd0e0e094c12386f88e0f1bf43c282450e0d1bf61288243049e1bf245dc8c11176075c4bd48c183a607440e288c0915b22b44a581cf127127c606f848b0435062e0bd818a876b060c1da8215033927be12782510c3927b6025804f02b9) (q (ReplayFast.packedGroup 6 0x12043f48ae10fbd0a561a480d283af034c00783490f8506e60bf83c31555034e27f84f901a606e457581b901a6003c0eb8a17052a13e40a787d502760a3413b429589f2053c14682a709960a543e942a78f9e0a5609d827683af06e4069850509f211d401b87d1072a06340eb8295105a12cc3d683710f4d0a560a784f9051a0a54232887509661d9c102879a852b075c1ca87a506e21eaa0ebc86d105621bc23284b30f5d06e6069800f072a0e5c3e187ef0fd6289c17487e481a7003c56f8a4f0f85003e1978add001e034c0eb83450371075e00780d306021faa0dcc2ff0fc1034e007834d05fe0be441c400f865e1fbc0078803072a0e5c16883ab14f5003e19787d101a60a9c00787ef03ae06e457e886883af0e5c1f583e9160106e614a8afb03ae0f240bd8395072e06e420782d0852b2bec0eb8025079215340c54257802603f20dcc2950ab615240dc848308fe095c419886b10e9003e00787dd001e0c0417f882b06a6209a153c32f15f6003c40f41d783ae072c41240d395ba0cba007c32f15ba1f443f1854f0a520f24197800f0fb22ab43f7400f8a0a13e423a87d106921f8c2a681d1004a05ec1ca839715fa0b4c1688069001e103c1d980d30a4a11943a987590e9e18941808867054e2122292c555079205ec436886910960bf414a83e9108214941aa847f10e92c1606f80fc8fc700941e481d103150cbe19783490fc52c0e1e4818a9603212c523881a95ff10740e14ae587d60fa4438c7f3148e1fe23f1c32f0fca0d1417387e0865f0cbc43847d9872e0fac1f487d9148e1f8a197cae505d60bdc42742a7865e0a9c0024af7872e0fac1f48835901a291c41a484d872e2074523884c95cb214c1a68ae495eb0e5c1f583e915d3205c523884895cb0b9c41e4873883a10ea438c7e505d61faa435c48b10bb037c10e485587b6138c569483f87c6200601889388fdb0e541cb8a268fa31f441a3886b10ba20fc1718ae88fa3217441f8ae510aa0b9c3e88af510e221cc57b88010fd92bde42e883f15ca2154171834910d5217642e8aff0fa20b8417c8af695ff0e541cb8a2710aa0b741a2886a95ef2bdc42a40498092034a55ec3a915792006118880095fb0e541cb82d305a2004c1dc833695f70e541cb82d980fe109416c4af98916087257bcadd10e12bd657282e510a92bce192870a95e32b7c527814095df0f8c5194aed872a2b82575ca1709d12006527880095d32b9442a4ae78a0a13e423d4ae5872a0e5c5138add0fa20bfc43845e18bc211c2571ca0500b52b8614e8a2a8f931f2452387c495bf0f7c53d4add872a0e5c56dc41b05a12b660c1818103512b5e0208190958f106c5634ad5897e0d92569c41d08812b4620e843c959f106c16a4acd87d20ffa565c01301312b26009809494eb106c220428385060a0453a4a299452015a049c00b0026024a563c4e708812b160eb818a85530fa401f83fd00aa0c8c154446387d2118c1fe4ac388d60ff23b6c1f904061db2560c3e907f92afe09d809894d700ac535818a957b0ecc2204439877210e255dc46107f92ae620d8a22956f0a1414086f8956b00fc02b4ab38772128a558c58505412abe01f810700ad2ab623283fc955710442a44a05940a062a0a2c39301460512554c667049619aa553c6bf06321ac2028c3f900a2067254ec41b14292a06007809294fb106c21c4a75827609c2528c48b0431293e1ef8a32942f00dc0c649f980e606f24e2c3e9147d15d613d84b70a95124e0c2818303dd123e249848e89a312dc268444b8146112a1b0c5a90aea064c0a1836092f305c40508a9d073d132608f84c906d1043605280a70035020e041810d024d25261b882c70632276a467c1b514e915be07f84a506b113c62b784f08bb30dfc21785d88f53059c08883750f43285c1cd4573821e059c53b84b70ae51e46126873e8f171e2c0eb81d512911e2e46781d311651e264b189b103a223e2392c42f09a515de25a85da81d328f42df89c505fe2782072c0e901ca05722b2c4b7149d158e1bd837d06e21c922b0c5610d820c643594561864e0c743cf44ed850604540ae42ad8166114415643b5876a2a0204ec4ed013a158418d879e8ac30c9404ec09d0abf1e843d4455d88ba02d418a42b3856a0acc0d844ed813a2a940f1c17514c5076620e81c0813b147c52c8aa704de05d428f89f914aa10a421a84ed04da078c04e87950ebe1de43cf81f7036a028c53e84e70aca25e42af8a50813b0c643b987910ea207dc0b98067019a0344040809d03b113b60e0807700e6033a0f1c78b06321e220ecc1b503b215742b085630aee078c2768278954f147c5538319064e29643594aa78d820c7452c879e8f430c643d04aa5954a1b0419286c4954b0c9c19487a88ba70e3407f85d3073d2a4e22e8a92954707b40ab8240954312d426845438a8604aa54fc1ed03761e12058c21301612a7618585918b22169a54dc0a1013e1dca2edc5110bb52a662ea8192952f02c40f94a95853a0a6c1b34a93816a07ca548c313148a042a008c01101f92a3e14684f509ee2a2a546c56f0ac9176608784b70bb2049a2eec19503de07b428085dc951706540f985dd82ae08fa085c0b50bb903c6078810a9513019c0684a8782a60342510ca2113252a160188a8387be24e2156c2ad062929ae53582a08b2f) (ReplayFast.packedGroup 6 0x22aa435caa704061e3c190879290d325740e4893a903f054c40f81ec909b19cc0fc86f2816302c40ab8a9e8163141c282850102ba02c4120476d8eda1aa40fb86969097212c23584671265212e49784651259211e0ca82490e7d210620581b09077001c540421d82060872413c253104d203e407874104861d2a41ac245049e1cd2419c0c306361a22417c13b012d20b609880908fb30eac1d487d8905301c40988098904f198c10086d48f6f209c3db8962904f119c232895a904b043c093481f84c601ec537481d84c6070a40dc7f50f8f13dc2808817051a1fbc0a4881b04a6198c10086d5048e1f1c36b481b8fbe1b9c12287c70e81205e40b881984a6094436d48178dce2056127874a90271f94129880a90231f543f28195101f091c128873480d301a416a480d80e607b2405c6db0412198a404c26f012d201e079812a9007094c33147fd82ee025a3fcc9f301f91fde3a482510ec51fd63b182530dc91fce0ab80ca8fb328943ec459f8b3e01523f7c17905191fa637387e7848a1d023f2c74b04121a3a3f0c28d026e025a3efc68f0fbb080439847db91e602f445047d994a6117a3eac7d5040207fc34347d58e52082434147cd827e025a3e4c377058e27823e3c195047d1f16190874e8b7b02a40f6446d8b4e16f423647c384a2093c38847bf83fa1cba3ddc20503f61dba3dbc46b12b91ed605487b382ea03423d8c2f105f222ba3d7c07301291eb60ba80ca8f1707a40df45d382da174a3c4c3c3155915de1b985768e4b0c844bc43b5809e0ed229dc78b0f11143e287872487df0fbc29d47a7804a2b123d2c3c71495051613f81448973028c53f4113822612e23a9c1cf0ea514be291828c820b0414297479b803e2c0a2dbc16714ed0a3e14785b680db05fc036429581de0a52383c3950e0d06e60dc88188ecf0ff41f483eb12de25b415a82e712d5045613b811504cd1d661f28a328ea701ac20881b68c4b0fbc1f885088b2f069c1ec81ae8b2b01cc03781f08adf064c2c8830c8a93045c1b4453d8a0213f424b84fa82a305440a481408a77105c1e983be8a5f066411f419187d60642292c525044a08c44dd45259262089c48e4481891e0872231c3970156057221cc16902da1b021f3c92b07c7256411889e4874311541df439d80e6070a198c4f709fa13a20ebc1670249049e0b3812681ef14540b685970add008e1fd81d70696008c07b822b0fed048624584a281ef0d2c1fd80d307c6008c19e81b901aa20ec06c819f0f6a00740838aaf0a5e14ec07b8a330f8e04841a3883c80470fec0eb839d00460e8406a83c7037201241fd80d3033e00a406c82a10b0e160429e85330a522abc1ff87b1068e0cc4090825301ed0ece130823c80470e8419e87cd07f6003c01180d5078e0a842c385330372008c55787bb0456067c3fe43a187f6075c1d0839d873a00a41e382a10b0214a402483fd08c20e941158802874b0f6c51884e308710e861ce80d5078e06e41fd80d300520a842c38533033e293c55787be873b03541e3804907f60e7406980290542160429483fd08c61194414439d878e01241fd834f02f600a415085810a520ff4232822b0fe906e61fd81b901a605ec3f9839d045a20721cec1590a0608fc10f83a083730f9c40683fb073a0f1c15085810a5201241d988170372206c2738abb087d06e61d2881507ce20341fd839d078e0a842bf83b3102e0d1c40e847f03720b9440841b981aa0a440248afb15ba201c0dc881a87cf0d1440b83b390260b7440887ed0f8a2b7417c881a874b0e5414e8a2b10160cf4114881c873b00a401580d30fe50cc63de82a7803a2aba06ac0d5078a21341e383e681ab035442683fb054e149411780d281ab0d2c153852501aa0e5c52383a5073a0cc4240439d949e2b741ce82e710210cc61cb80d5148e0e941478331076616dc2c0852900922ab440440d587f60a9c29280d301aa08bc42640d5874a0a3c19883b30b6e161c29e83fb054e1494069801d07c60d1c424810701aa03dc0908a33073914961cb887089ff16ec2aa8b0289030e5c58043e786960e961cb883481ab036406b80d5090212541d2433185720cc206ac39501aa036419b84808663203c153819f0ff10a9e1fd822b045a13fc0bd404987f60f9c1f583e906620ecc02482a702f6149427fc34f10990a9e1f583e906620ecc407822b033e0a9a1d2c39709fd0cc61f483eb07f61494426833103ad0e864f8880a86630fa41f58525109a152457b802107420e940838347067a0a8457a84810afe161c06c85950a7a0cc41bc80f68a930fa41f5852506962132292c3fb045a08bc06982a689ff20bc523880a89030e5c40a8a47108d0ece1cb87b7148e1eca1cec3970f910cbe1dc83ad08810a9e1cb8ae4852701cc0e041d7869e05ee06987d10fae075c3f7817b07920d2c3f0802b0542160429485870aaa0f6c24087db073a1f720bdc7f1054e0e5400787c303ae1fbc54e87e505261f4406987d7079205ec3ec87e7065e1f841ee83b3074e14a43ee848387922b0a240c3c90fb2107455d843c8767075c3f7850509f2103c23d843c865f0e5454e82db0fc9075e00787c3072a0e5c0eb82df0fcd075e51387e481a70a540eb80d3149e1fba069c29501a60cbc3f040d3868a034a197c295072e075c1ca8a2705ca1f92153c39508fe))) (q (q (ReplayFast.packedGroup 6 0x1b940db8069109a117438586730dca1c34190843f04de1b4c04b837d010a0f8a0ebc1b70826075c10381fb00d20f4c0db821d07be19d4332845d05da199c253866d072610a41d68671063e0f9433b826f04d6139c33080970cd208641be808b042223521f2c513088a126c1f2866104d2133433441d7836e087403483df07b6143c137826b09ce075a1f1c4e711dd075e37186cb0db214640b3832506fa043c0c985a3097a0f8c0eb450f887e01a21f2c49b07c913c63af824d0e79133625b857509990e8e129875e843b0e8c10e8711074612c612987e6874708741d183ff04a611b6362876288d30c9c34643ff84a60ffa1d1c3a300d1117e4a081c7116d10ae3e2868c882705e403387d8882314944af89030452253a200c8f1096623d21ffc7df061b07ec1038698836f0c340db83ff00ce100433982030e09100618687c3061a0ffc0db806700d20f7c1e9876d115e09340d481950f05096e278825a87ff0c343fb43b1849a1a6a1d1c3df07a60bb2186c06907be0f4c186821d1156081c102866b0eda081c102824d05da1a6a186c06907be0f4c10e880b0fca1f5412685d105db06540d4421d80ce06da105c76d0faa1a343df8748836f01a41ef83d30361064636d86d503fe1b920a1c59f158102c628c846d073d01a61d880690162062403388408177007c571406d803e1e6c01f8a0680d302c40c484f70a82102c03488c1036206a43c581e902920a343b6406981621504034868d0f0e01b4193875c80db1b9402984f700da117439781fd013e1d24146875d02ee1c640438169018a14dc22184bd0b4e16dc3b28143100d01b61d583a908be02ec1d583a908be07743a786e502d2102c0368195048a1cfa036c0530782111403681910f4e15342a7855b0a521d4c3b383fd07d611f44b241918142031445c853507d6163c1fe830d0b6a155c2ea40bb83ba1b9420583c111e6279c3f185510a9e15ac294820d04aa1002034c06903a60744205850e80d703cc10e4069881601a43be806b08ca119c47882ff057a2732035c45d0a1e0f04012818b0a9e14a403580c1064a1a2a035c9e7104e0ffc1f482b913b101a620583ab07820ea422f81dd00d201ac233846500da07a447887a70a9a156c3a9898480db0f0447887a70a9a156c2ab875312e226142ea847d13ae277415a857c80d70eac1d4845f03ba102c27b8191051206241e0844503520a340f4815f0a1e00940c5854d0aa2153c2ad856b0a52082c06080bb13ce218442f898708d201ac03681b70746104c1ff84b10b5e16a42c9839f06161d32034c3ab0752117c0ee840b03220a240c483c1035607a42158465101a15342a8855b0ad60bb445f841100d110ae1d583a908be077414483c10fc21cd40c585510ad61f6c10542ed83ba07a41058753017a222a0c8c1890322074c0e8840b0a7506463be82bd08161f5422e81dd078210ac012818b0a9a156c0c884650ea60bb417f89c708fa26020c8c2b90faa11743db840b08560c6c1e0802503ba20440c5854d0aae27644f3819112e510ae20587d508ba07741d583c10a1e119440d88df0a9a156c21582e500d223ac23e88be8a1f143c47c481b83161e9c01588de901b062c3d3801f10f901a63a9806d036e01a447547e1803e009443f47b78e8a082434445418a8213dc3f0454181621edc0e981c50eda11742a0881b005a0254039880c903715043db876d08ba02c40e281d3081606240d581e9101b21ac4c345418f6e1db422e80b1038a074c10282070d462034016809506361502406c2070eda117410286a3038a074c2058189075613f40d581e9012e288c3e6813113060b1c1b586a48f6f1e1c3db87490d1a07f439786e5005a0254423880c8f6f1f540168095102220323c3c0b10efb0624420473588d620cc45145d587da2b5a2e8c73504121a122a0c073130d050e27e84f706de128427441298252050c095453b8a76143e23588f2899b174426643e586fe16dc2ea850e843b0dfc2db854102550136523804d03d902c627b881b07ca02c414681490f0e1df4438821d0f170eac1d48501008e07a43c583b3876606723c3c4f7051a05243f78501033e08fc388c799040e1c423bec4f70f0d02c61f2806710361df41f280b110e21db40f4821d881606a2058c067033e00c43b6881f0d3a0ebc1d68501029a08fc058821d04751a7634e8205040e22ac123869a8efb0f94033881b07ca1df420587b69157081410386aa8f6f1db40d481950f6e1c423bec0670ef91ff609f82768efb067c3b6802d115600b43d781ec87cb206c27b87fd07ca1fbc2cb893f0e22065442682530d8b1df40fc86c4927f081c0fd8799032a1a6412986648f331e6412982470ccd1e6634f82450ce91a763cc820304861a723ccc799048e1e0a1f2c0cd0eda165c22e81e910e20f941ec8933948e0b0a3fec4f712661e1e14687ef0ff91c463888253048e1bea388c787048a1c42499c93310351db63b68205040e07ec34849338b2e24ac496c1950df124ae49587bb840a07ec3dd492b923a07dc128877c923b1c1412987988f771eec442c2530dd921c643888848aef10cc2bb419180820642416c071105922d603a8094915f1b141018798915702b404a47b18f62255c17988b48f1f1e4c18c878e910b24fc0e388b4901b02b4406487583922212438c1d50392) (ReplayFast.packedGroup 6 0x140410a828d029208f20e4c8fd039224121f2c0f7029a1eec27b814d0fde0ffa1d0c03513e90d860e981c5121905360a686f914c20e820a6c3a106c2115c280806701520344066814902990e8622980f707420f94457845989a61c421f2c3e50742114c07b82530ce6080c2698704874303dc10383a11156134c3cc43a187420f9607b84530e210e8607b8207040a094c269866a86c30e840338069080e116c00b800d015203441b080cc8743114c07b806909ee0e841f2845b08b212541038639049a186224ac5e9049a179222cc65d040e17ea1f2c185030607b40a5828d07ca17d4101864487cb081410385ea8743114c28084d3071a116c1d08647040617e21d0c205040e17b21c6c1850306061c551436d830606040d34101889a01a4080425d881a06c2092c17106420e7a07bc0f7024a03dc40a881901ef13dc3f780f682bf055c06841018882295207bc0f7020220640a2c3e50e9504063e380f700d213dc28081010e621d8c31386290d1e1b9c3af809f08a213ec0b8875106420a340a481770e361fa43a8827f047a083c10a8743021e1d5407f85d3028a13ac2b8825c82030e3427b828d0292051c0af85150f8e01a427e84450a02094c37286630c0218142268451089e13ec36e83210e4a0e7c16285a1048e15b436b823d041e040410a836d0db22834370438d84a61b8a1afc49f09d1033e09f80ce86bb00cc07e435b8306061c11d4359882e10f2196c459074109f603387b281ef114c07b86e508a61d8c3c884d304aa1d22120c00d002e0262084c1090ebd05360ca82410b7a08541ce410984aa1d1a07bc10901ee049640c86e6821303dc41a819501ee01a42ee814d03d6204c03381a71466032a080c187053a12541df40f789a6126c22e84cd09a613dc222838d0a3203dc3aa86e70ea21d0407f816d04fa12a41cf85a50b4216642a58359065a04043f7868e82030e3427e844501421c941c882c506be04241b6875a81ef13dc3f7851908ba133426980f7071a13f422286dd0dae198c36f827d0202129c0b880a1073e1c942d285a1058a16642a5839106b20d7c084832d06da1b8207bc51908ba133426984f7051a051c0bb824d02da0e7c2d184bd09fa111439b87390d0a1c5407b8725065a0b141b6873b06b60d74079812489a72a3c267c19502991336266874d0646298434544cd863e0cac5308688893713c437144618c0218141df44138c4e18a41df4407830a060c2de43e58d1e07f439840c5818a1a2a1c3c38710d102de05b815c84b70f7c23b42118422096a1f1c08b0f510f0603b81c0870f074c4c381c512b90d860ba809886730b1c25a8aa106c2175a106c33906d901ae27b87ee80d301ac0348407041a0f7c12fc067036108362038476836f07144464129918221c2035c25f00d601a4228845305920e1c09481d703ee06da0ebc3190d4504a6229838705da093c0b6845108a613f43518691041a1ab409481d70d5504a62d085a30b1e12f422584b9058a1a9410e8679011603cc1be8128841b14441bd81930b4616cc10686aa870f1a9c0fb869485db19940fb866a85931a1c127866284bf01ac034845304be0b2410181f90edd0b2612f806b00d2114c07a82c903fa1d2a164c24f0e51097e035806908a6097c10181f91109097e035806908a6094c07a421d870e290a07ac6d503fa1b6a062c74703fa1cb2035c069081203140358477086e11442b0845101e213dc2e780f4836f1a4c18c869481eb03d40db850d0936087433683190ce106de35a83190d8503d633e83190cf503c634483190d1501ae07a80f1018a06dc33a84390d8201ac134826f0d421594364406b8d8219d421c8681011603cc1be806b02521b2429f84bd04d615b42d186a1032606d408784eb04bd087604580f3043906de07a80f1018a01a422884fd09ee094c3368671024e173c33041278a2a059c045837d032616842d1858f097a16cc22584b9024e0834162866f021219dc1c1836a81eb0314401868e81e3031403484530cca114c1298698818b03d40fc806908a2114c0628327063a1dc2062c0f503f201a422981b70dea03d40fc806908a606dc378808388a2114c37786070c1611140b88515018a020c36640c584d209bc37585650ded020e0b880a101120df42b781930b46169c25e8443010603c406241b781ea07e403481b70592114c3bc42c989ee173c0db80f503f20224034840908a60bb438e80f30ef6143424d821d88660e04094854709a506de0b480f503f201a4129821d036e0f0210ec45304d209bc16485650ed106de0b4845108a603cc10e808515360df40db421d81e605a405e821c8783114c38f42c988a61dfa106c5150866126c1bd84d283af14541cf40f580d2114407a812b8256094c18e86dc82570c743a840f5841a01a40eb86e30dce05c428a80f50d9609a413786d90dd212dc1bd8a99099d03d6373851502e2114436e86030bfe027c222808706fa064c2b785a10b46169c2c784bd0886112c06282c901e300fc09580f101ea00142958ab483af13dc2e781d704a61c6a0ebc1d707450bb621b847683af03cc043837d02d2075a106c28900d2118410685690a9e1144229872b08120c7423b845307820f6c1ef83dd086e1ccc398849b12be2744015818a843b0df40ebca6d025506de2a180c480d306dc209821d03ae)) (q (ReplayFast.packedGroup 6 0xa6c321851909d610a4510431788ba0a6414d80b5062d15be228830e8adb045c54a411d89ae2af2087c4f50fdd022e087837d011604721bfc37f02ce176a20bc4170832142205bc071016d15ae1e88a6a8a8b114c2a2455b882e107451741f7952607dc2ad456987562aca2adc47d03dd154e2a982450ab515960a581f08ab7090c3824555952611f22a9c6fb049e1e0a2a8c48314f21f8a03bc41d00ed153618e878c8a8f11dc03184410a8b147c23d45318b2a026203bcaff037e01dc0f9452b815207ca112c98f044a246a28ec19503e510ae1ed843c87fb0f7c0d843cf805e147216bc2d70e1a0c6c38442d786322bca165c22912990afe27b828c83ff14843f7414d837a01dc0a641fd8402112428c805b065617820b7c16f11f6238c17888f483eb0bdc17a88e082df05bc17982ff13d105be4ea82f913a1056e20d82d680ab0bc402a40d785e60bfc4ae4073830a07d202ac29f0b820bcc17788f6801f05ac0b78670800b00143de80730fa2216c00787ff0a0a056c27c814f072e20ac23d846b033e019c0f9828d0eda10ac0fe4005801e1ffc03980d3003a151402980d70fa2012442d850502b613e40a78395072e20ac23d80d108d6030c35885f30bee015435d852b0a6600142dd82cb0f120f3c429407380e620f442d82f30a621f3a039c85b001e1ffc0ad815909f2053c28182bf105603440d087bd018608fc14681fe801f01cc3e883c9001e216c235882a81b30c943a6407381b20aec41e400f801e036441e87ed10a601cc02483fd0b6a16ec293855503161e6c00087bd056a21242ce830910b514c61ca839705b614c206cc397001e0e5406c8531944e214a06cc2db10b5003e3e780d90f7a14c441e800f069608c4437400f857e003a298c7cf05ce214c17f83cf95ba21b206cc0d910de0f3c3e78545004a01cc0c585530a62015405e882a81b31f3c06c885305c2216a2a2c397007a00fc57440d995ba21b417f834b107901ce06c854510aa01cc2a2c823038a20aa039c86f04621fac41581d10f9e01cc2a1c033157d036643681d31055035e06c80d710622bb4433414982920a322a0c179151104760b387a08237047408d4525805a149229fc4e308810b3626183bf059a0daa263c2b70b95046e08d801a823f047c53444c38986131c1df453b88a225ea29bc0ab062914d603e82d688f3147c23c4091806a0242292c075003501be037807512f51476070801a807700ec2c4451b80d21bf222fc45f03a20714461451780162b22248c9ed03391236248848d0a11121e2918a66890b121c24285088a1f1304133450d881a29c202dc51902e20cac1cf405980b6000402c41f5830607d2278c4190875102627e84f308e9100e20184090975008e01187d0828700fc23283c302850ed607183b4839b04a40e643938a2a0e4a10ec4bf043913ae19189fa89a3287c26882f105f20b7c46c44e985de0b744c841cd915a073445d81cb11a1134626882e105e62722268c8e105b623b2266c2e311cd12a617b82fd1325129e12c823e839b22b40e688ba89370f741ac449580162b2a22ac9a9039a25da145c455142a0a2a225c2df05e22642101c975039a25120b2c165040509e6394844b0e89097628d843104f1080e12e8202835b060c0c081ac88df0954125860c88db05cc233c51d0af109e623785c50af609e20b2c25d02d60594368445b864a157a226c3db024111161c184e881d328f407485bf06020bf44e4408589721644042435f87060d7a020c04102f90e4e28b839288730c743ce441f864a1aa21f2c2c1034d0ec61d886ab04a619aa1d8c24f04a219d20ffc1ff155209541d841ff8d5619d4124869e83fb07fc0fe820907c907fe0ff86be83fb1e4c0fe877687ff281402b43e584021daa0ffc69503fe1a9a1afc4fd09ee0d7a1c9c50d0f2d0e4623389ea86eb0ccc50a42ed85da11ac23288a085db227c23388a2851702ac188427b807e171a12ec17302ce05b4367425982921fca10ac927125e0b9448f421193de083e32582530c21057e0a4815e84071c0c0b0872083f31e3c192831b0f1907de20f82d483cf122c51a407180e201bc0ae41b7836e22220a6c07b02b903de0a38a868107107c511406380c603dc0a6892b00d6020a0eac0e101f906d62268440824f190c18c863e80c701a4041806300ce0972031c9391466018c066408586320e62041c14d01ee0214091808303f207ec33a8673036a19c413781270cc106d6041808501ee07e40fd867300d2178c2f284fb0cea053409181b50cc2075433841b58cee1434228866d072609fc22282690cd2085425b81b50cce129c10841d5810a03dc04181f90cea07ec093867282030dfc46781010ae207542a28824824f114433684fd0632049a041c14d010a1bd4378866501ee048c10386f308a21bbc190808282470bb40fc82030dd90406467828b09a102160a683e5010a094c080846c810b03dc0a6808501e7094c051c0a30d32080c3b740a383f207dc355408587ca053407b826f04a611b4228843901461c7c34c8773010a03cc54d839304d61da413d810f024614fc1c880ff0ee9028e12980f703f205341f2846d08a21acc051826f0d021114280852f029209ac350810f036a1e6411f823d031e083c0f38a8d04b1085627b8215051a05dc13a411186ea04442e4421589ee) (ReplayFast.packedGroup 6 0x572069c005025a1fe2024c293075628ca011c0bd0d0500460038010800b001401181a1029e056427c828d0a0608fc37c4023800a1f4414a80d3045e012401181b90076210c3d285870a66067c0bf80d50f81012628184f902b2063c11f814f051a1be2002c291009200141a382a7100a08bc3eb42a7845608b43f8429180920d2400240d5803a015c15380d482ff1fc408387c081fb00bc07e40d5807a03520bdc3b9075a10f2024c17f02f6012418e417b85c6012416e883880930aec0bf804905ba0b8c41c834b05220d340bd4291861605fc02482eb05ba1f2c4328231149e1fea0bfcadd0599012618e82bd0606213c168841d104205fc20787d100921ee4158834b069a0cec422885902f6214414883c508fe00741d3858b0a5214b415442d185a20c0c186c3dd08790b46573830d072e0e5418b82d105760c7641b82ef109d0c3617182dd0a0a13e418643178a0a13e418b82dd05c60c361868838862f0c2c20d884f05de20dc28284f9061b0aec23d430b859a0c0e18182f505d2213a181c85705ba218a166c395072e289c16682f506021f2a166c7d305ee218a165c301132d0b1e1b682c115b1089e4c589ab044e251a02dc5a900b50afe48d8911044e23fa0e0c1770a5d01fe03f842503810976223820504b90a76059801a802f12d41b9854b0b42005a006c00d152d0a6e00683ce853300342924297801a0b32145c00d0985046e006811a85130034201424b801a0cb2124c00d0a79090e00683ee821b00340864241801a2922109c00d09f5083e00684148413003425d41ed801a1e1200dc00d0035061600683be82e70c3436241498292071445e41499276071c45841258596250a08fc4fd08f5046625f8444813f046404f400f82e6003a085c28b0a6d04062888100809b042c02640cf88aa251a05ac0ab12f50286237863b0492092c30d40738142047c0928407016a01cc19080cf0be90496050812503060614203849303da140427b814b071a0a342f582430bcd04960508125092614041c68185030607b40a584f702920a343184149814204940a4860f049a19220a4c493030a060c0f6814b057d049608f81710142049406784930a020e3431b82490c2d01ce0398183030a16b432841258412119a08fc0a1092614041c68635048e1962067c183030a16b2063c50f04e102d60508073018e02d42f840c7814201cc19583230c9d02d618f85ee80e702d422e807281430284316824f0c110286050862b048a1822050c187030608ec11c84f50291027e1098266811726ac48a8231128d021604284e913420b6c4ca4085933e2694171899280330f3415040178a220e6a006c00d0cb6003400c85fb013e194c19089ef011618bc30e8169002e047c32a80a10109027e04f80cf058d027e00680190bf6027c092805b0482194a04fc9ef041e003400c85fb002e169c22182890ca60c9c04f80870615027e00680190bf627bc045862f013e18740b482990536084406342898b42163c00689ef011618bc00c85fb002e047c32a832109710906067865c8033006400b421180c60c3a0d9c38906ad00660ff8210801b005c006826f0421003600b81b300320a5c006829b053a03f41ab824109c613420d9c253002e0ef41d783bb076e0e241c185fd0c2a184c28a83e308c1005e10883bd075e0eec1db8303075e00340d98939002e0eec144808b03820ebc0068441013207320d9c3af02ee0ef425181b3002e0eec144808b03820ebc0068939077a0edc146852308760734181c60504a6104a0d9c297053a04fc2b8412781521472088c511022102861b7837b06e2197c050865480830fb4020411f87060282067c299053615ba045c3170116033c181831d0c7e187c32681270c8e047c31e84b7085a0c6c1bf8642823f0c0c04580cf063a19340938647062e18fc30f829b053a047c51b8640824f033c0458303063a187c3218167142606cc326829b053a049c2b9863d023e19042bb8622824f033c045831d062e049a18ec24114590c0e04581ff063a190405084e706050c7618184e70c860c5c31f829b12910c0e0678017052e003414d809909a1033e18b808b060618fc00b83bb05360a7431184870c9a033c50981c30c86049c08f843306f6144419c8640819f022c18184870c9a0c7431183170c7e05d405483af002e0eec14d829d0c8e10ec217819514de047c0678640890f022c18e80a9002e09b40ca8a6e819f033c14d87c8863b022c1818633048e192a181c017077609a40e1806b80d628ba045c08b090e0ebc0068017077610f404a8302861709bc3104303852e0a6c26842c7858e196c28c865c858f144c28a865683270b944ed411392c2088c4a840a185360a7456a408b8c8617b418b863f063a0a6c14e817109d60dbc0508641023e18f4045864d0a22064c2d184bd0226021c508408b853a0a6c0508641023e18f4383861f0c961454045862282270e1430f40a1862e18fc16384eb06de17b40b8831d014215b40c985a10b46163c2cd858d0616044c311830309de18f432685ab04da187a2b6c5150c9513ae2f684eb002e003404a83170c7e0c7414d856d0c820dc416388e90112188a2b6c29b053a047c2b68a9506ca18f430f8153097e177c32681b30ae515c609d835689d7191c2f684eb040e188a275c5ed062e18fc3238323052e)))) (q (q (q (ReplayFast.packedGroup 6 0x2c43f784f503fe05e4297800d00c604f40808089080a019c12c80cb087e029c0b2827502520ecc0d3414d829a04a209ec089026304ec09e40898112295a080ca0b034614aa044c00d011202c4031852b03462892044c067016207fc0bc852f001a0db409181a707e60224046813104d2023c21f89f90736040405582d7070d022609180b10fde142c0ff81790a5e02040b689f9011210fc080416d816207fc0bc852f087e02c409181a702f214bc3f784f502f20a0400680f702be118c074823d04c206dc0e48387020e0b5a044c08902da07ec37886f70dd6059c2ec416d811207ec366416587b229ea074c3f3037102c6058800d07a603cc1bf816c8163019c0668067001a0aec0b680630a5606542ca8a2f01e60fec3da839502ca00cc15b855d08fa05cc16b8553040a10c40748701088e02c20b9c553040a07e450e8431020e24ba0b6c0f31255048e006811587b228ca080c1b7020e0722079c40d0019028e25989d0812b0b6c47440898da61bfc379870d02021c4a034c51f08e9003603484770112003404c406980d2018405184d709c6137404482c7001a018c079828104de09ac0968a8514e606a40a7819d0956025c120809502e503ce03180a309ba0224006847b0ed9028e21f80630112003453880a28113019c034c069011211da051c0f30245025622f84b3037d00160988071000a001c04a408980d2022421a84370a8d022603481b500d2022421a81b107be151a044c273001a06c41ef8939001207640bb81bd058e2af40b68115014611341d88089054d06fe0e381c503a222fa0dec06908ee05dc06641b58a4629c428d81b48337147c13b4177949e06c208fc4f3023d01a60068069013305cc129809882b306f40df8009075624e2034c06901990266426820703f61992034c069013206c401a8aef105a025c28b87cd012a05dc09d80750eb228cc14683ad09e60dac0e1409983a601a4140800d02f206c40c0803515de1d6451987ef02b2066c1d584f509e614840cc8293013209a4046813f027607b4520824d81d60d5a04cc829013209d403883b504cd074e0e9821b8eb206c20e9c1d3006a086c416800d00d20a0404b817714660ea40dc81ae843701a40e982c314660ea450d41d3801a06ac02882c280d300343b68069019906ee0a781b880df139c0dd4069801a1db40d881af0eb201a40ba8a63126501a60d88a3300d21d6401a81af013201bc49941b7836e074c43a41f789b20a2a0f4c4350a3e10dc26b81dd877e04b20e1c33706ad04f624a835c801b00342298a71027906ee0a5815315e104f6006813d125a16b20b6c419098a061209ec00d08a629c409e800d02da00c412d41978772070a0b6c92d035104f60068545001a11dc0d883df15a503a63c0824d0f2901ce0b6866a80d70a441ab400d801a01cc269806b0e2101ce00685dd00c628bc34e400d874e00340748269027a00c40cf8072827b0e9c00680e904d20e2c2698a0b0e2103a600684d3074e03a40d7819701521c42074c3a7001a067c0f48459141600d429840e593d212cc4f340e183ee1342006c0e5074e086c0dd800d077a09b4522803b00e600d4268407383ba01cc49c83ab00d20c740e1400d874e0d840068031035d00361b08a9304e60994131826101ca06ec1d3803b04360774039893900d200340f9814b02ae165c3d780e102820c5c076836305b1038609e80e101d2152416c436181ca0ef20ddc3a701ca0e8413881bb04360ef41b081f7062d0d861de81ae81cb0e9c054819701ca0d8413687ad07170edc5194361874e02a40cb8361006a03321b0c3a70152065c49c80cd00d214c2072c3a7015203940cbc031033e0e2c49c40e5815209dc0ba827303760e9c0ee8073050e1eb401a83970a56065c00d80e5074e09dc05487ad15de04fc01d8570862f0af4268428b89be04b210dc21b074e0f7c49c8009051610fc26e80630aca0a32145c28b04d62bfa10dc3a7150a0e9c1b08adf07be0a1c03181af032a24e400583cf03e2054c0a583170282139c21d827309e20ee410d8114862f09c413b84dd062e143a1e7c3df15a10efe25684ab03090d8652783a683930d840e443bb864a0eea1dec1950d390eee1938aa6876f0eac1ce43af857a06c203bc07703dd0e9e0d880670352065438841c7927a071c459438b80d207ca126c24d0e05096e12d893880fb01f456742a78802030c43e84b311010a2e1ef887282bb2adc0ae8235054e0612106c38b051608321cdcab701aa07b40dc439780d228ca1cac0950f6a02621c6c31f12050dfe2ad843c86e71034105436f87a62b4219cc14f0339089606f801a824b0894092432d845608bc4a643238456251a190c11b06d1028605086490c1e0934318431f845608bc4af42258462089218ec0130019033e1c380ce8293297c0408149128e072c4bb431782ba086a185c0eb14322b82181c8c713260b844c842d594420b4622589a305b6265a0acc7ef034e165c27a8a33094d013e0ba81588097013c02580d4859b0f1429c40d986360362154c3cd149502de16a82d308460da2002c005016d0a9e0028416829b00140a64295800a1202038c00500e10a46002848c847f001424241b9800a12420bfc0050c490576002848e82b3001427640e5800a0392022c0050089053e00283f4825b001428440d5800a) (ReplayFast.packedGroup 6 0x19c3d7419d85b224c20c2c19f1236018c48781ef150a246c0cf890903be00341608935126e119423b872e82d300b445a4137808a246a077c21f007d038e16d8a0f1251001621a843701c60014206854706b5038e152843712720b72002c0050a0e0cb2002c099012e10dc21a840d058e0cb4227845308a2018c11f813b026e09b40028a4f02ae03bc0b4831301c505a6163819c81df0dac07740e781ce085a095c989122608a44cc40f1825603c20aec30f03d60c4209fca4f027e097a0a6c13103b904fe26e8067019a04fc0338100827f02640bd820f156e060c121812d029a0f4c0c183f3030a106c103824302ba06840338099019a04c40b4413383f2157c22d81c481a7106c1864065850a2b6a022c00d09fe120a021c02f03a900fe0228953131e00fc10189b4807f00fc4c789bb0186034a01fc043136a00fc44b806700ca26ec17982db11ae22d44dc403f808a00fc02981b08087010c069c2bd112d010e0228953131e00fc4df800d00da010a01fc98f0582225c069804512a600341e882b7137626dc061827a803f0f2401f801e81a70aec4da4045807626d402288d7006a293c4e082fb05ca26f409f89b8808b020401d89b505fe0bf414089c1137a0f7c5634043856226da003c0110086001c0698133008901ee1ce807b02810db61c0837d0ec10dae0d9826d01d5085e38d82530d95065e20d842a8027085c10c8013032d0d8e0428ab905390ba64e789c305d2272a0c9c2fb03250d86187831502ae056a00fc01f07fd0d761a282c281cf0df4073431988d60e4213ac30b06ad06460068099032105f61f5817c83f707ec489416981de003406c8410816302c40d840e786321d5a06cc0d901ce1d72039c2750b45003e007807282c7003c1ae81690d4d05860b0816286bb003c039870285df0bbc4cb4145801a05121adc4e705390ce619c868e850f018c105828702590ce600687dd0ec50cd645288d3045223120b8c8b111ea08c4453407382e201ca196c51f14c90c9e031829c863f05ec42e431d89c60b2e1ed832f0945095e12b89ae857f0afc2b1872706ee1c8a0aac1550d720ddc36142a7854e0c74165415586f60dc435e40d382aa034a049c83b01250afe1be82be84830e1412041eb884207aa112c1870449005e1c7801682bb061c0ae40d3828e034a0edc00d03b506ae20282c307f206aa12bc9170452263207dc2b906350026004825681f303ec07c801a863b030c060887a86370adc0d8431986f21c5a134c327083d093e2aa807e83d707ac1e0415b84d2093c0ad4317862e0c9423443178d160ca43ae4313846606a2166c4b305990c161f281a88607092419383b085bb0aec1d742d992520b8445440e381c6085a15fc381057d0b2e44980bf11990a6609a812f00890a461488325064e1b1a145c28b05320c42049c2c701260a6215fc3790f450a9e4d288ef017a2272102c205058507b61dd81ec853b0a7450489a4853b12a446382ef119501e603c8ace83db07b4357831b154d0a4636183290f550a2e057829c851315ac4ac4285862a02bc0ad428193720b9c46b42758b1a0c12013c027116109a620d853484cf2b3c04a42658846288a12ec4b104b9098e1448a0281eb003407a41cf801a073a12ec6d7048e1b9a12dc40d035d073e48c890b039e2292127c07901a9092612782490e05093e129824f0f290926128870e84830cd42a4416382c619c211fc49f094206120e2c1c50f3d081e12580b483eb08b40b9c223128501562e0805502e507b6194843883af07b419381d683db1534353417383ea274c17c88dc812b02540b9820703d9035e3d880d6840f0bf426642058626291a073c3190e9d038e07180e6840700342b541fb85fe24620f9c1f3118e0b2c4ca41f383e60bec17e88d083e726b417f88cc81af255406b88b083db236c17589c283bb0cb447f822d12350766191891483a708bc48a41d1922a08c44d540ef81de0afa0e4c1c900fd072e14281dc8393157423e41c7862a140427e84970495071618d825c83870b1c0c240e181c20c0c4cf82e7119506fe4cc89450462244a0dac48b036906f617d89a4836f08f41ad81ec825304a40c1823882e702544ed88ef05ce272a04ac173012905de0bb88d113fa232a0bbc17713260bfc4d4417785f20bcc4cb40e781ce035204ac17714760252084c1090dc504960d48a85035d03be0778124836b122407641a3811a023c00d404f82be09dc0278272818f031c13b414f956e053a0cec33b049105de4e58a3b11b905ce17b82dd05de23620b6c8d3129a072c4be416593562454114898a827f04fc4ff411d801a04744cb414d87e212ba08ec00d040503ce55b819d023a0ce2070c30305e60b6c46440ad878e0f0c4cb409994ae2954033840d02ed02261c6831f045a24c2006c0890132018c00681f102960a3429080f3087e02b2044c06301e602243b6800d01c207ba006c0ad001a03cc1b7413d883625ea094c3bf0479048e1e9844080f701ec40e40ad8112026405684d301e61c42056c0f3015a026400683e501c302241de40ad801a026403181a103e602b4091803b01c102660798089013104060d380e98b2e28ca035c23f00d5032e2138184816303a40d3405f80be296a044c00d0162018c09e8101011205e4140852f03fe032c134816500ce096421f814c8197)) (q (ReplayFast.packedGroup 6 0x152046c4e509c607ca045ca5104d61be203bc00b012d012e4ae822b125d00e61638212801700e4271826f0116027405786a700161e4c04680770652012a057c09d011a002c03b808b04de09a4025c03913520d2c025409d815e02342368251013902be13782488153136c26a80ce811b09bc023c00d102d002e23c807700160aec016c06300d1002e01c800b15de06c415e81b1001600b40458063008d002e031800b036201dc046400b80ee00e450b850104de09b40a8818d00162be411e86f880ef139401c4069809626a417789ac8097012c4c982f51329012e17881bc80730e2401c404785aa22d40bb403980ee0b1c01c804b00d202a428f840d035206c402380f30286018c0ee40a9809600e4045807704de02a2034c3f7009600e4045807704de0b1c19880690153082c0ee404b815200ec136803900960f7c5278a8302a2002c0d980eb047a04a4255841b0165012e01c83f7007609b40258a33075a00d4057823d036e040c03a83570167087419b40af81d606ca025c151049a08f201cc039009604ec045807704de032410581ed1352269418088ca807300e4025813b011601dc13780c90416023615e81f28073012c09a812f0276022c163807704de03241058039011a02bc06380b1034e06c411981f306860acc1eb81c68073012c136813b07ee022c03b826f0192082c059803903e502ce09a812f016629ec07c806f016102ce1d483ad0b2e21740db80e880df08940db404b80ee032407684dd025e04d426b8adf016606a408e806f00960b1c11b80f5018d03e609a812f01f102ce1e980c906b202ca07cc15b020a02c2059c0ed01920b1c507897b016603d605780f881db09b4064808b00ee09bc10581ed02f62b7c07a40c9865a0014198407b95be06c203bc38900ee1404198845308ae09b405485dd099e065403d831f047501de0548389151606541fb826d00ed02a613786f880df135c045826f09ba0a1c0374069825a098c034408f93320bc44d5408d807607ca045ca57011e02340f182c704fa04340a98157015209b4064808b00c6043c1a8835507c20d040da80ed016e138c26d84d502ba0862087c0c9021e04ec01d8088811703240878117027600ec045411786960326087808f0192045c09d8915031a0c8a08bc0cb02762452065c22f1355032613e80c9011e078c163810d022e032c20580a70361045e04682d304ca0902065c06304fa02a4064815702a6023c163810d022e04ec0da8aef09c613540d580ca822f04ec047810f12720222054c27d015209b44fc410f82ea298c0ba8a5700ce036406880a5018b295c271813e80df138c26e826d02f601bc07a8adf07be2a0c0b283590016043a037c1ed018a0f7c0378359027a10f2062c26d03da2a44539831702f6138c0ee885d027607d406240f5844e251c42e81d0818b00340b64079827202640ce81690836048c0c982c7057201940a7811700f20ab416783150296050414d84c914e209ca03cc193033a0ae420d8099027207240b4804508820f7c09182c500f229c42ef800f08f6142c0dc8149053a03140a282c9073e03d42d082550b1e09e20dcc0d9001a0a720a7c41b0246064c0a741398836048c0c98139029f29c413b4139833a0ae40c98139070a053a0cec41b0882048c1fe4193883606740c9844107be018c1a481dc833b106c2288a23008a0c9a0a7c14f15b5064e1ed853e830b23c423288f2826f015409b809482ff018c5324167814a03420b1c1a100ce0404066415d884e072a0adcab70531053e55b836081632adc0584143956e07a209bcab702b504b655b81f680d72adc035411d956e06ea025cab70095043e55b829480e32adc03840e9956e06e206acab708c5033e55b812c818f2adc06a40ab956e05fc0a781ae810f04dc4ef82e313c501fe2ae807f02b901ce043837d00e60e62053c0a7019202ac08a875914660ea41574049956e02a40248181006a043406f80a702ae054c53d813b019e0ea4063810f1481029605280e903421d6406482c30156291a074c0a5019f032407440a5814a02a403f800d05ba0b52052c0cf001a02942a18143023a0bc40b0c94b045624620a1c2bb019206c2078c4b31599036606c809901e1001e1418006826f0bc40c9400f801e058a071c16702c1030e016828a802f144400b408187a6106c206843c80db08b44a3404587ba29d2001c931008a24dc00182f11241011649880450006248409b80e2808b01140d883df0006248409b8a4f11520b9c21e841b1251000e15d800280a70ccc14b400380060af444140039236030c49a8081115201b449b8003026e1194006868c800724c449a8081115201b449b84650786014c07b82b1124a050c56082df0b6a24a4293807500060cec1ae8307016d01b6061806d05622492036c00d00da293c4834081810206740c28937026e034a0c2c2f9126104de0c28921057604dc23b4185826e24dc17889308187030c4984137881a01140d88137149e22a209bc0451106103448d80bd1236018c006809914e20b22022c91b03aa16d429382c1126a04dc49082b5124a0fa44988067030a241c2a880451152000c18481c483ab0b0449a813712420ad449283e9126206144838483123504de1608935030a241c01582b9126224941f48136838b05a44944185833e00c40c2824f033a) (ReplayFast.packedGroup 6 0x23d41e6803900e622c40cf88b9059a16d42dc85570b0a0a84122800102f9013615c88e4807321e401c88b1020e229c116834f11e900e643c8107114e003c14f834915be0152007c8db0696236c007803b1161003e0c488db069a05c2004c43f000b01bc031847300a2013404c800f05860024002803907be0f6c0ee406f8a1a0264181805180a22a140288099001201bc1a3808880f322c4039c22d11e901be0548051057a0264003817f0a3e01e401f405180a2001c006809907ba001401c829f085202a410b850d01c6003416480730211014620682c3009b01bc15c809b00f6131c27a82b104b60aac15b8091058e0ff45698441009a106c028853b02a6055c11e827500fe083204dc091059501ee15b807a8123147c52c806f948e0ae412d4059802e01ba025c023015e012c1e580b900b2041c15b890304f6248a02cc0b900b202ec299890312be161c1544085830a001a041c0f7013602c2011c007010602144e789cd001a024405780230d1e0e940514023810602144e78007004602940cf889907be02f451988da8123001c048808300c629c40cd847a814b02940418085139e06c40338008812302a404840a5923e08ac4aa40918016020c042843f139d020e01181a112aa00dc11689d08047020c01183e48107021409289ce804710340d283d90046020c56889ce804722641ec896b000e018c4bf81ef03be28cc003800d11b6295c0114083810a06842148115010502162148007139a11dc05f4083849e1342040c22f0446244202bc075012100de1a382bb01060f542068037010210fc15b8057010a15a405b40858422018c18a8153149a15a41ba4083881a020415d8083010a202402a40838102029404082c707aa101410482bb010a015415b855d03da021c513847d010607c40a9833d06d102de0f68a23010d02961b9805681030b0406682b7014a020402b40a5868e0aec15b82c1015e029404c8049010e289c19e80f7016d02961608a2507aa150452b815f01ee05e41468053014e13d411e80b0810b10341d2408180c614da02bc2c1000e0214206808102be03dc06a817900ae0c94124408185760202042c2bb010a0d8c0344085810a0b0415d80cd000e02bc1688a270706036406080a50a810306513838504ed0216003840d03d9020604080850f9a05da042c40d140102060348081010902fe232800d0fe902be04c80c5087d012616b81f902d6036412a8132807f025c04a4003800608b401f404381260b0a019c3c501e100be024882e8023010c0c8400980fe00bc19f834d01fa0d3c0088009160a0d2406d80dd0572297454180af029600cc0068217026e01944fb836c815f0894541834f069200cc031831504cd00fe111822f1201000e0018221007d022e0b380cc80db003c003405d84e6002c13840578f86247201bc05514fa0252019c0c102e6253200bc00d006e00bc01981b1034e0fec206802b032a295c0138253002d00ae006825c804f003419c4025804e00ac01288da804f009c4aa404586920152021c067144a00340318127101d00c60068007800e26ac1a58031068e0a7452780688063001c4d5834f03b1001e03684990062032c48a8007008a269c4c988910342015c4b34031869a074a003c2bd000e245416089930062010a003c2bd13260b0400389ab142e010a003c2c1057a264c0218223000e262a021c1d9011604ec04581b1053e076456c802f00860ae41a4808500ba106c034408b853e07641a4829c80ff002c054843e80af015c1a789aa80af00f401080190afe161c2ab853300ae09144d38041056e266a022c07f122a022c11789ab005a011203fc89113260a3c2c085290b0616c403f8a17135501fe01b84b3093a01fc1a489a4800f264c117891501be060451c8349134a0bf4465882f000e068a045c221131500c6018818d019501fe2658a83135101f6161820500a10196060811280a700b40904045922a08bc0ec82211356079c4c540178dca198c36a81fd0dc5003e03e834506760ac415d82a50546003c2e6856f08a2054c00b806508ed005e15682c7064227dc0298abd0811003e158833b068a01f415d804500fa0aec23b809306960d341a2801700fa0af415d82a301920264163832f0426036456d84290ac229c400781d7072601fc0aa808b11a6229411881da811702fc175808a80ff233417089a080fb0ac403e81ed015e024c18b807f00760732057c0d309360c3a03ec093057a033200bc07d002e002c00682b1057602bc06c401785760d1419d82b1002e011403ec00d0126033a022c477023e0d941b481530b9a01f200bc00d0562034400b847700c60364022830e802f034415f834501260ac415e80cd054e2a940f68291087e157418c867f0ce6038c35d86b70d7e1a5c07f84a504fe04440f0801681a300341a2834b01260324067c2bd019a0c5a049c2bd019d01760498a15016e017408d40cf8576086a063c0a701a102de1b4836709fa01d429b80b6818308b407740b3914e247c17f892e80ef01dc21f40af8ade01e423b40a9838210340058477102e0034057803b07be29d405440af902e11dc006807905ba02a607087fd01090016002832e813b0bec1788958811721dc44d80c1111d021e04382e8805b022c04e8aef005a02a411a8304805b1394271834b005902761a584e509c6))) (q (q (ReplayFast.packedGroup 5 0xd4c468800705ee26b200ec03d003a0aec4d8401d923200a444a8107003a0ac44ce8ab50a6616ec019834b136500a615e8161132e246416089b1015a00a40cf89690572267401f8ab10ab100fe1f5802900820a842c08529048e28fa01ec177003601a2009c26100260564269805c8073003c017403791fe087c4884005800a00da01ac005140200240058011006a00e414e4035801a00e401a8009001600140088a01005e000401182fd051100e616e8035807600242738adf09ba00e4031806b09ae0f7c00588010156070c20d803480730024005801106b60022001c00300ad00de0018076806b000c01f40278006009a018c00302d100be001831680570b1c0614025800607b2010c0030a2d006e00187cc8033000c331401580061a3a008c0970007006c52b8003015e00940338011002a0064021810b0a6e102c125835f04ed0066033831a802b009400c401182ea02bc00880670041000e0128067030600540c380030a86096411c80a08007019c0d68181006e061c00140258022019c0bc81ff001200860af80f70116035406c401f812e006e033801f00360334005803502c600ec01081008037007c0ff8067015e033401a801f002206045198759020201741d5819503321304149809f003601d400c80b500c60b42010c9ff00f9007e03380cd014e007c033804e803f019c0bc80c714ad006600880990091004603380cd0022007c08380250042006405783490429006600c800704be00dc00f800d004201d42a1804a804b00640108007001a02bc011856b013a257200cc067019a058c0088019000e0034057801f020e212c0178541102d00460038067002203340af81790fde150402f807109ea029c12f80830816016411e80530111008615d825f069a006403380cd000e02bc176884b020e00440538540803f019c057801f0032001c15d82ec803f00c40118067015e006400382ed02c615ac4434019813200c43fa400f881a0092000c00f11ea000401b8024801f12640074001803222c40008072801f006403c4001801e0a7c000843f032e138404a400180621fd400082c101090006018803711e221e400c88b10002007c47280fb003300640108025800a11da010c0070042006406688f1017e23cc0128027074a1002012c019004206bc0ca802b000d0086003800d00320004373883f080100660d0800f058221e40108001117200f451482c1001e00dc47a887900420062000c253000200dc4788039001e00940cf88b907d628fc2da8557057223941228040804b00c400080391162003c01b88f1078e0a7c012818b0a9e14a44e2804c800300e416088f1001e) (ReplayFast.packedGroup 4 0x63c1fd8001035d0016001800e800300040018038800300d415e800505720b040008023000e134402a806303920bfc00580d7033e07bc00b834701c9002e01180030ad500260018816800b0af400480050062006c043400980c20ae4010802b0021000e00180090016024c005801b001a01a2005c00d00da05da001c003001a002c01d8aef0119002e005800d044208ac01689428017007c006800b003a002c18e800b001a2bbc452803b03f5002e00681dd0066020400580350026073a00fc34f0005002e005800d003e0534098801d805a00da007c00f0fe9005e00780268023003c01240038016000c00e8029001a005c0738b05002200ec1a980648023002c01a8011008900a600e800b006a00441a4834d03e5007600e803b005200d4005803c8053003c00e803b006a002c008800d005e05bc11780b2803b002c00e8345005200d401ec01102ed00a6007800d005e022200ec00f0016000c00e800d01ce00bc1f3401d806a002c008801d005201b41ab402980062b8419a830104ad000e01a81190a42011c014833f000500a625f838309920da402e81470a420a32001c029006a00f41c1800b06ae06fc09580350616000c0f9403d870600cc01e82fb003900f61178916806700cc01a801c8067023c014c03b03b9007600e803d0262)) (q (ReplayFast.packedGroup 1 0x972006c00307461b8a005c4d300150006195805b0001002e00682530015003600187308017000c36a400780060062000c2010892159c2e181e508e2) (ReplayFast.packedGroup 0 0x6000400382530029000600280090006003428c80010016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15630 : (runProg 6 (evenMask 217) (s15630,get4 s15630 0) p15630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h26 h28 h38 h84 h86 h88 h90 h94 h100 h102 h104 h106 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s15630 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6224,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1192,(R (R Z2673 u20 20) u36 36),(R (R Z4058 u76 76) u86 86)⟩,⟨⟨Z247,Z6730,Z247,Z247⟩,(R u127 (R u79 Z1589 79) 127),(R u49 Z2921 49),(R Z4766 u124 124)⟩,⟨⟨(R u15 Z531 15),Z7040,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u38 Z1944 38),(R u127 Z3257 127),(R Z5004 u76 76)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z7450,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R u38 Z2368 38),Z3633,(R Z5604 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6320,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u28 (R u26 Z1291 26) 28),(R u113 Z2739 113),(R Z4184 u124 124)⟩,⟨⟨(R u15 Z309 15),(R Z6867 u104 104),(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R Z1736 u36 36) u42 42),(R u106 Z3008 106),(R Z4847 u124 124)⟩,⟨⟨Z689,Z7136,Z689,Z689⟩,Z2039,(R u127 Z3294 127),(R Z5144 u112 112)⟩,⟨⟨(R u84 Z1000 84),(R Z7542 u88 88),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u49 Z2509 49),Z3758,(R Z5835 u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6564,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1393,(R (R Z2804 u86 86) u102 102),Z4536⟩,⟨⟨Z369,Z6944,Z369,Z369⟩,(R u108 (R u100 Z1864 100) 108),(R u127 Z3154 127),(R (R Z4899 u112 112) u124 124)⟩,⟨⟨Z719,Z7201,Z719,Z719⟩,(R u106 Z2170 106),Z3452,(R (R Z5350 u86 86) u124 124)⟩,⟨⟨(R Z1072 u86 86),Z7632,(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2541,Z3830,Z6028⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),(R Z6647 u104 104),(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,(R u94 Z1478 94),Z2859,(R Z4733 u76 76)⟩,⟨⟨(R u65 Z441 65),Z6999,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u38 Z1928 38),Z3220,(R (R Z4947 u76 76) u86 86)⟩,⟨⟨(R u15 Z759 15),Z7289,(R u15 Z759 15),(R u15 Z759 15)⟩,Z2319,Z3531,(R (R Z5414 u86 86) u112 112)⟩,⟨⟨Z1139,Z7813,Z1139,Z1139⟩,(R u113 Z2575 113),Z3885,Z6132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6240 u88 88),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1202,(R u84 Z2686 84),(R Z4062 u76 76)⟩,⟨⟨(R u38 Z263 38),Z6762,(R u38 Z263 38),(R u38 Z263 38)⟩,Z1606,(R u113 Z2946 113),(R Z4791 u86 86)⟩,⟨⟨Z618,Z7067,Z618,Z618⟩,Z1978,(R u127 Z3263 127),(R (R Z5032 u76 76) u112 112)⟩,⟨⟨Z864,(R Z7491 u88 88),Z864,Z864⟩,(R u106 Z2393 106),Z3642,(R Z5685 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6376 u88 88) u104 104),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u26 Z1298 26),Z2753,(R (R Z4308 u86 86) u124 124)⟩,⟨⟨(R u79 Z334 79),Z6900,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1788 u36 36),(R u63 Z3037 63),Z4856⟩,⟨⟨(R Z696 u30 30),Z7151,(R Z696 u30 30),(R Z696 u30 30)⟩,(R u38 Z2046 38),Z3320,(R Z5316 u86 86)⟩,⟨⟨(R (R (R u84 Z1018 84) u88 88) u92 92),(R (R Z7550 u88 88) u104 104),(R (R (R u84 Z1018 84) u88 88) u92 92),(R (R (R u84 Z1018 84) u88 88) u92 92)⟩,(R u113 Z2525 113),Z3762,(R (R Z5869 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6588,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u28 Z1400 28),(R u63 Z2815 63),(R Z4546 u124 124)⟩,⟨⟨Z380,(R Z6951 u88 88),Z380,Z380⟩,(R u38 Z1875 38),(R u127 Z3166 127),(R Z4903 u124 124)⟩,⟨⟨(R u79 Z743 79),(R Z7212 u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u108 (R u106 Z2175 106) 108),Z3460,(R Z5370 u86 86)⟩,⟨⟨Z1080,Z7746,Z1080,Z1080⟩,(R u49 Z2545 49),Z3854,Z6068⟩⟩,⟨⟨⟨Z194,Z6668,Z194,Z194⟩,(R u94 Z1529 94),Z2877,(R Z4739 u76 76)⟩,⟨⟨(R u65 Z450 65),Z7012,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u38 Z1932 38),Z3224,(R (R Z4951 u76 76) u86 86)⟩,⟨⟨(R u15 Z763 15),(R Z7318 u88 88),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2344,Z3546,(R Z5452 u124 124)⟩,⟨⟨Z1168,(R Z7832 u104 104),Z1168,Z1168⟩,(R u49 Z2597 49),Z4000,Z6148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6264,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u26 Z1236 26),(R u49 Z2707 49),(R Z4080 u76 76)⟩,⟨⟨(R Z294 u86 86),(R (R Z6799 u88 88) u104 104),(R Z294 u86 86),(R Z294 u86 86)⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2955 113),Z4802⟩,⟨⟨(R u15 Z622 15),(R Z7082 u88 88),(R u15 Z622 15),(R u15 Z622 15)⟩,(R Z2025 u104 104),(R u63 Z3267 63),(R (R Z5054 u76 76) u124 124)⟩,⟨⟨(R Z940 u20 20),(R Z7523 u88 88),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u63 (R u15 Z2420 15) 63),Z3684,(R Z5730 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6436,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u26 Z1308 26),(R u38 Z2769 38),Z4426⟩,⟨⟨(R u79 Z343 79),(R Z6910 u104 104),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u108 (R u100 Z1846 100) 108),(R u28 Z3080 28),Z4880⟩,⟨⟨(R u94 Z705 94),(R Z7157 u104 104),(R u94 Z705 94),(R u94 Z705 94)⟩,(R Z2108 u42 42),Z3357,(R (R Z5325 u86 86) u124 124)⟩,⟨⟨(R (R (R u84 Z1022 84) u88 88) u92 92),(R Z7564 u88 88),(R (R (R u84 Z1022 84) u88 88) u92 92),(R (R (R u84 Z1022 84) u88 88) u92 92)⟩,(R u113 Z2529 113),Z3767,Z5956⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6608,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u28 (R u26 Z1407 26) 28),(R u127 Z2840 127),Z4638⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z6957 u88 88),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,(R Z1918 u102 102),(R Z3201 u30 30),(R (R Z4917 u76 76) u112 112)⟩,⟨⟨(R u79 Z747 79),Z7223,(R u79 Z747 79),(R u79 Z747 79)⟩,(R u106 Z2179 106),Z3491,(R (R Z5395 u86 86) u124 124)⟩,⟨⟨Z1088,(R Z7753 u104 104),Z1088,Z1088⟩,(R u49 Z2551 49),Z3873,Z6092⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6704,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u94 (R (R Z1547 u86 86) u90 90) 94),Z2884,(R (R Z4747 u76 76) u112 112)⟩,⟨⟨(R u26 Z465 26),(R Z7019 u104 104),(R u26 Z465 26),(R u26 Z465 26)⟩,(R u38 Z1936 38),(R u63 Z3247 63),(R (R Z4962 u76 76) u112 112)⟩,⟨⟨(R u15 Z767 15),(R Z7380 u104 104),(R u15 Z767 15),(R u15 Z767 15)⟩,(R u38 Z2350 38),Z3595,(R Z5484 u112 112)⟩,⟨(R Z1179 u88 88),(R u113 Z2622 113),(R Z4034 u112 112),Z6168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6284,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1283 u90 90),(R u113 Z2731 113),(R Z4112 u76 76)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z6841 u104 104),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,(R u113 (R u65 Z1701 65) 113),Z2965,(R Z4811 u124 124)⟩,⟨⟨(R u79 Z656 79),(R Z7093 u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u38 Z2032 38),(R u63 Z3272 63),(R Z5085 u86 86)⟩,⟨⟨(R u84 Z951 84),(R Z7530 u88 88),(R u84 Z951 84),(R u84 Z951 84)⟩,(R Z2476 u44 44),Z3719,(R Z5750 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6544 u104 104),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1388 u92 92),(R Z2800 u102 102),Z4460⟩,⟨⟨Z353,(R Z6925 u104 104),Z353,Z353⟩,(R u108 (R u100 Z1853 100) 108),(R u63 Z3140 63),(R Z4894 u112 112)⟩,⟨⟨(R u94 Z713 94),(R Z7188 u88 88),(R u94 Z713 94),(R u94 Z713 94)⟩,(R u108 (R u106 Z2163 106) 108),Z3395,(R (R Z5346 u86 86) u107 107)⟩,⟨⟨Z1048,Z7611,Z1048,Z1048⟩,(R u113 Z2534 113),Z3799,Z6000⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z6628,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,(R Z1468 u30 30),(R u127 Z2849 127),(R (R Z4714 u112 112) u124 124)⟩,⟨⟨(R u1 Z415 1),Z6993,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1923,(R u94 Z3213 94),(R (R Z4940 u76 76) u86 86)⟩,⟨⟨(R u79 Z753 79),(R Z7274 u104 104),(R u79 Z753 79),(R u79 Z753 79)⟩,(R Z2212 u44 44),Z3505,(R Z5409 u86 86)⟩,⟨⟨(R Z1100 u30 30),(R Z7780 u104 104),(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R u113 Z2571 113),Z3879,Z6108⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6724 u104 104),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u63 (R u15 Z1563 15) 63),(R (R Z2909 u88 88) u104 104),Z4757⟩,⟨⟨(R u106 Z492 106),Z7034,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u38 Z1940 38),(R u127 Z3251 127),(R Z4980 u76 76)⟩,⟨⟨(R u79 Z792 79),(R Z7407 u88 88),(R u79 Z792 79),(R u79 Z792 79)⟩,(R u38 Z2357 38),Z3618,(R (R Z5504 u112 112) u124 124)⟩,⟨Z1185,(R u113 Z2636 113),Z4040,Z6200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6228,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1196,(R u84 Z2680 84),(R (R Z4059 u76 76) u86 86)⟩,⟨⟨(R u38 Z256 38),Z6747,(R u38 Z256 38),(R u38 Z256 38)⟩,(R u127 (R u79 Z1595 79) 127),(R u49 Z2932 49),(R Z4784 u86 86)⟩,⟨⟨(R u79 Z550 79),(R Z7046 u104 104),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u38 Z1948 38),(R u127 Z3258 127),(R (R Z5008 u76 76) u112 112)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z7466,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u106 Z2380 106),Z3637,Z5605⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6336,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u28 (R u26 Z1292 26) 28),(R u113 Z2743 113),(R Z4272 u86 86)⟩,⟨⟨(R u15 Z320 15),Z6881,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u106 (R u100 Z1752 100) 106),(R (R Z3013 u90 90) u124 124),Z4851⟩,⟨⟨(R Z692 u30 30),(R Z7138 u104 104),(R Z692 u30 30),(R Z692 u30 30)⟩,Z2040,(R u127 Z3299 127),(R Z5183 u112 112)⟩,⟨⟨(R u84 Z1006 84),(R Z7544 u88 88),(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u49 Z2514 49),Z3759,(R Z5865 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6568,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u28 (R u26 Z1395 26) 28),(R (R Z2805 u86 86) u102 102),(R Z4540 u112 112)⟩,⟨⟨Z372,Z6945,Z372,Z372⟩,(R (R u100 Z1867 100) u104 104),(R u127 Z3162 127),(R Z4900 u112 112)⟩,⟨⟨(R u15 Z726 15),(R Z7202 u88 88),(R u15 Z726 15),(R u15 Z726 15)⟩,(R u106 Z2171 106),Z3455,(R (R Z5361 u86 86) u124 124)⟩,⟨⟨(R Z1074 u86 86),(R Z7741 u104 104),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u49 Z2542 49),Z3831,Z6032⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z6648 u104 104),(R u84 Z179 84),(R u84 Z179 84)⟩,(R u94 Z1481 94),Z2871,(R (R Z4735 u76 76) u86 86)⟩,⟨⟨(R u65 Z446 65),Z7000,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u38 Z1929 38),(R u94 Z3221 94),(R (R (R Z4948 u76 76) u86 86) u112 112)⟩,⟨⟨(R u15 Z760 15),Z7290,(R u15 Z760 15),(R u15 Z760 15)⟩,Z2326,Z3536,(R (R Z5415 u86 86) u124 124)⟩,⟨⟨Z1153,(R Z7828 u104 104),Z1153,Z1153⟩,(R u113 Z2576 113),(R Z3974 u76 76),Z6136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6244,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1203 u20 20),(R u100 (R u84 Z2689 84) 100),(R Z4063 u76 76)⟩,⟨⟨(R u38 Z267 38),Z6790,(R u38 Z267 38),(R u38 Z267 38)⟩,(R Z1630 u30 30),(R u113 Z2947 113),(R (R Z4795 u86 86) u112 112)⟩,⟨⟨(R u15 Z619 15),(R Z7068 u88 88),(R u15 Z619 15),(R u15 Z619 15)⟩,Z2001,Z3264,(R Z5033 u76 76)⟩,⟨⟨(R Z887 u20 20),(R (R Z7494 u88 88) u104 104),(R Z887 u20 20),(R Z887 u20 20)⟩,(R (R Z2398 u102 102) u112 112),Z3644,(R (R Z5703 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6388 u88 88),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u28 (R u26 Z1302 26) 28),(R u38 Z2756 38),Z4318⟩,⟨⟨(R u79 Z335 79),Z6902,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u100 Z1797 100),(R u127 Z3057 127),(R Z4857 u124 124)⟩,⟨⟨(R Z697 u30 30),(R Z7154 u104 104),(R Z697 u30 30),(R Z697 u30 30)⟩,Z2050,Z3351,(R Z5319 u86 86)⟩,⟨⟨(R (R u84 Z1019 84) u88 88),(R (R Z7551 u88 88) u104 104),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,(R u113 Z2526 113),Z3763,(R Z5870 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6596,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u28 Z1401 28),(R u63 Z2826 63),(R Z4548 u124 124)⟩,⟨⟨(R Z400 u88 88),(R (R Z6952 u88 88) u104 104),(R Z400 u88 88),(R Z400 u88 88)⟩,Z1886,Z3194,(R (R Z4905 u76 76) u86 86)⟩,⟨⟨(R u79 Z744 79),(R Z7213 u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u108 (R u106 Z2176 106) 108),Z3465,(R (R Z5371 u86 86) u124 124)⟩,⟨⟨Z1082,(R Z7750 u104 104),Z1082,Z1082⟩,(R u49 Z2547 49),Z3861,(R Z6076 u104 104)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6692,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u94 Z1530 94),Z2878,(R Z4740 u76 76)⟩,⟨⟨(R u65 Z452 65),Z7013,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u38 Z1933 38),(R u63 Z3232 63),(R Z4954 u76 76)⟩,⟨⟨(R u15 Z764 15),(R Z7355 u104 104),(R u15 Z764 15),(R u15 Z764 15)⟩,Z2345,Z3547,(R Z5460 u112 112)⟩,⟨⟨Z1171,Z7849,Z1171,Z1171⟩,(R u49 Z2598 49),Z4006,Z6156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6268 u104 104),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1273,(R u49 Z2718 49),(R Z4104 u76 76)⟩,⟨⟨(R Z295 u102 102),(R Z6802 u88 88),(R Z295 u102 102),(R Z295 u102 102)⟩,(R u49 (R u1 Z1678 1) 49),(R u113 Z2956 113),Z4805⟩,⟨⟨(R u15 Z634 15),(R Z7085 u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,(R Z2027 u104 104),(R u63 Z3269 63),(R Z5055 u76 76)⟩,⟨⟨(R Z941 u20 20),(R (R Z7524 u88 88) u104 104),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u63 (R u15 Z2421 15) 63),Z3686,(R Z5747 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6444,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1381,(R u38 Z2773 38),Z4428⟩,⟨⟨(R u79 Z344 79),Z6914,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u100 Z1847 100),(R u28 Z3086 28),(R Z4881 u124 124)⟩,⟨⟨Z708,Z7170,Z708,Z708⟩,(R u106 Z2115 106),Z3359,(R Z5326 u86 86)⟩,⟨⟨Z1023,(R Z7566 u88 88),Z1023,Z1023⟩,(R u113 Z2530 113),Z3774,Z5968⟩⟩,⟨⟨⟨Z141,Z6616,Z141,Z141⟩,(R u28 (R u26 Z1410 26) 28),(R u127 Z2841 127),(R Z4644 u124 124)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z6958 u88 88),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,(R Z1919 u102 102),(R Z3203 u30 30),(R Z4918 u76 76)⟩,⟨⟨(R u79 Z748 79),Z7226,(R u79 Z748 79),(R u79 Z748 79)⟩,(R u106 Z2180 106),Z3495,(R (R Z5405 u86 86) u107 107)⟩,⟨⟨Z1089,Z7764,Z1089,Z1089⟩,(R u113 Z2568 113),Z3874,Z6096⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6708,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u94 (R (R Z1548 u86 86) u90 90) 94),Z2886,(R Z4748 u76 76)⟩,⟨⟨(R u26 Z471 26),(R Z7020 u104 104),(R u26 Z471 26),(R u26 Z471 26)⟩,(R u38 Z1937 38),(R u127 Z3248 127),(R Z4963 u76 76)⟩,⟨⟨(R u15 Z768 15),(R Z7381 u104 104),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2351,Z3596,(R Z5486 u124 124)⟩,⟨(R Z1180 u88 88),(R u113 Z2624 113),Z4037,Z6172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6288,(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1285 u90 90),(R u113 Z2732 113),(R (R Z4114 u76 76) u124 124)⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z6856 u104 104),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,(R u113 (R u65 Z1704 65) 113),(R u26 Z2978 26),Z4827⟩,⟨⟨(R u79 Z657 79),(R Z7094 u88 88),(R u79 Z657 79),(R u79 Z657 79)⟩,(R u38 Z2033 38),(R u63 Z3273 63),(R (R Z5086 u86 86) u124 124)⟩,⟨⟨(R u84 Z952 84),(R (R Z7532 u88 88) u104 104),(R u84 Z952 84),(R u84 Z952 84)⟩,(R Z2477 u44 44),Z3733,(R Z5752 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6548,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1389 u92 92),(R Z2801 u86 86),(R Z4462 u124 124)⟩,⟨⟨Z356,(R Z6932 u88 88),Z356,Z356⟩,(R u108 (R u100 Z1858 100) 108),(R u127 Z3151 127),Z4895⟩,⟨⟨(R u94 Z714 94),(R Z7195 u104 104),(R u94 Z714 94),(R u94 Z714 94)⟩,(R u108 (R u106 Z2164 106) 108),Z3417,(R Z5347 u86 86)⟩,⟨⟨Z1063,(R Z7617 u104 104),Z1063,Z1063⟩,(R u113 Z2535 113),Z3800,Z6008⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z6640 u104 104),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,(R Z1469 u30 30),(R u127 Z2850 127),(R (R Z4716 u112 112) u124 124)⟩,⟨⟨(R u65 Z434 65),(R Z6994 u104 104),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u38 Z1925 38),(R u94 Z3216 94),(R (R Z4941 u76 76) u86 86)⟩,⟨⟨(R u79 Z755 79),(R Z7275 u104 104),(R u79 Z755 79),(R u79 Z755 79)⟩,Z2300,Z3517,(R (R Z5410 u86 86) u124 124)⟩,⟨⟨(R Z1102 u30 30),(R Z7799 u104 104),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u113 Z2572 113),Z3880,Z6112⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6727,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u63 (R u15 Z1569 15) 63),(R (R Z2910 u88 88) u104 104),Z4760⟩,⟨⟨(R u106 Z503 106),Z7036,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u38 Z1941 38),(R u127 Z3253 127),(R Z4988 u76 76)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z7409 u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u38 Z2362 38),Z3619,(R Z5505 u112 112)⟩,⟨Z1186,Z2647,(R Z4044 u124 124),(R Z6208 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z6232,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1197,(R u100 (R u84 Z2683 84) 100),(R (R Z4060 u76 76) u86 86)⟩,⟨⟨Z261,Z6749,Z261,Z261⟩,(R u127 (R u79 Z1598 79) 127),(R u113 Z2940 113),(R Z4786 u86 86)⟩,⟨⟨(R u79 Z555 79),Z7051,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u38 Z1950 38),(R u127 Z3260 127),(R Z5009 u76 76)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z7471 u104 104),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u106 Z2381 106),Z3639,(R Z5606 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6344,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u26 Z1296 26),(R u113 Z2745 113),(R Z4303 u86 86)⟩,⟨⟨(R u79 Z328 79),(R Z6887 u88 88),(R u79 Z328 79),(R u79 Z328 79)⟩,(R u106 (R u100 Z1753 100) 106),(R u63 Z3024 63),Z4854⟩,⟨⟨(R Z694 u30 30),Z7144,(R Z694 u30 30),(R Z694 u30 30)⟩,(R u38 Z2044 38),Z3317,Z5186⟩,⟨⟨(R u84 Z1012 84),(R (R Z7548 u88 88) u104 104),(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u49 Z2515 49),Z3760,Z5867⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6572,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u28 (R u26 Z1397 26) 28),Z2806,Z4542⟩,⟨⟨Z375,(R Z6946 u88 88),Z375,Z375⟩,Z1871,(R u127 Z3163 127),(R Z4901 u124 124)⟩,⟨⟨(R u15 Z741 15),(R Z7205 u88 88),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u108 (R u106 Z2173 106) 108),Z3456,(R Z5365 u86 86)⟩,⟨⟨Z1077,Z7744,Z1077,Z1077⟩,(R u49 Z2543 49),Z3832,Z6040⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z6652 u104 104),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R u94 Z1482 94),Z2872,(R Z4736 u76 76)⟩,⟨⟨(R u65 Z447 65),(R Z7002 u104 104),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u38 Z1930 38),(R u94 Z3222 94),(R (R Z4949 u76 76) u86 86)⟩,⟨⟨(R u15 Z761 15),(R Z7300 u104 104),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2342,Z3538,(R Z5416 u86 86)⟩,⟨⟨Z1154,(R Z7829 u104 104),Z1154,Z1154⟩,(R u113 Z2577 113),(R Z3976 u76 76),Z6140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6256,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1204 u20 20),(R u100 (R u84 Z2692 84) 100),(R Z4070 u76 76)⟩,⟨⟨Z275,Z6791,Z275,Z275⟩,(R (R Z1657 u88 88) u92 92),(R u113 Z2952 113),(R Z4796 u86 86)⟩,⟨⟨(R u15 Z620 15),Z7080,(R u15 Z620 15),(R u15 Z620 15)⟩,Z2002,(R u63 Z3265 63),(R (R Z5051 u76 76) u112 112)⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z7497 u88 88),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,(R u63 (R u15 Z2411 15) 63),Z3672,(R Z5728 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6400 u88 88),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u28 (R u26 Z1303 26) 28),(R u38 Z2767 38),Z4326⟩,⟨⟨(R u79 Z340 79),(R Z6903 u88 88),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u100 Z1798 100),(R u127 Z3062 127),Z4858⟩,⟨⟨Z702,(R Z7155 u104 104),Z702,Z702⟩,Z2083,Z3352,(R (R Z5323 u86 86) u112 112)⟩,⟨⟨(R (R u84 Z1020 84) u92 92),(R Z7562 u88 88),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R u113 Z2527 113),Z3764,(R (R Z5871 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6600,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u28 Z1404 28),(R u127 Z2834 127),Z4552⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z6955 u88 88),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,Z1911,(R Z3199 u30 30),(R Z4906 u76 76)⟩,⟨⟨(R u79 Z745 79),(R Z7214 u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u108 (R u106 Z2177 106) 108),Z3488,(R (R Z5393 u86 86) u112 112)⟩,⟨⟨Z1083,(R Z7751 u104 104),Z1083,Z1083⟩,(R u49 Z2549 49),Z3866,Z6080⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6696,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u94 Z1536 94),Z2880,(R Z4743 u76 76)⟩,⟨⟨Z455,Z7014,Z455,Z455⟩,(R u38 Z1934 38),(R u63 Z3234 63),(R Z4955 u76 76)⟩,⟨⟨(R u15 Z765 15),(R Z7363 u104 104),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2347,Z3589,Z5461⟩,⟨(R Z1176 u88 88),(R u49 Z2610 49),Z4008,Z6160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6272,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1274,(R u49 Z2719 49),(R (R Z4108 u76 76) u112 112)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z6804 u88 88),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,(R u49 (R u1 Z1679 1) 49),(R u113 Z2958 113),(R Z4809 u112 112)⟩,⟨⟨(R u79 Z647 79),(R (R Z7088 u88 88) u104 104),(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z2028 u104 104),(R u63 Z3270 63),(R Z5075 u86 86)⟩,⟨⟨(R u84 Z948 84),(R Z7527 u88 88),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u127 (R u79 Z2443 79) 127),Z3697,(R (R Z5748 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6536,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1382,Z2781,(R Z4454 u112 112)⟩,⟨⟨(R u79 Z346 79),Z6915,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u100 Z1848 100),(R u63 Z3127 63),Z4882⟩,⟨⟨(R u94 Z709 94),Z7171,(R u94 Z709 94),(R u94 Z709 94)⟩,(R u106 Z2116 106),Z3392,(R Z5341 u86 86)⟩,⟨⟨Z1025,Z7596,Z1025,Z1025⟩,(R u113 Z2531 113),Z3793,Z5992⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z6620,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u28 Z1413 28),(R u127 Z2846 127),(R Z4704 u124 124)⟩,⟨⟨Z406,Z6967,Z406,Z406⟩,(R Z1920 u102 102),(R u94 Z3210 94),(R (R Z4937 u76 76) u86 86)⟩,⟨⟨(R u79 Z749 79),(R Z7250 u104 104),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u106 Z2182 106),Z3496,(R (R (R Z5406 u86 86) u107 107) u124 124)⟩,⟨⟨Z1092,Z7768,Z1092,Z1092⟩,(R u113 Z2569 113),Z3875,Z6100⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6712,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z2907 u88 88),(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R u26 Z476 26),(R Z7021 u104 104),(R u26 Z476 26),(R u26 Z476 26)⟩,(R u38 Z1938 38),(R u127 Z3249 127),(R (R Z4964 u76 76) u124 124)⟩,⟨⟨(R u79 Z786 79),(R Z7401 u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2352,Z3613,(R (R Z5497 u107 107) u124 124)⟩,⟨Z1181,(R u113 Z2633 113),Z4038,(R Z6180 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6292,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1286 u90 90),(R u113 Z2733 113),(R (R Z4116 u76 76) u124 124)⟩,⟨⟨Z300,(R Z6865 u104 104),Z300,Z300⟩,(R u113 (R u65 Z1705 65) 113),(R Z2986 u42 42),Z4835⟩,⟨⟨(R u79 Z659 79),(R Z7100 u104 104),(R u79 Z659 79),(R u79 Z659 79)⟩,(R u38 Z2034 38),(R u63 Z3274 63),(R Z5098 u112 112)⟩,⟨⟨Z969,(R Z7537 u88 88),Z969,Z969⟩,Z2478,Z3739,(R Z5832 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6556,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1390 u92 92),(R (R Z2802 u86 86) u102 102),Z4472⟩,⟨⟨Z365,(R Z6939 u104 104),Z365,Z365⟩,(R u108 (R u100 Z1859 100) 108),(R u127 Z3152 127),Z4897⟩,⟨⟨(R u94 Z716 94),Z7199,(R u94 Z716 94),(R u94 Z716 94)⟩,(R u108 (R u106 Z2165 106) 108),Z3420,(R (R Z5348 u86 86) u112 112)⟩,⟨⟨(R Z1070 u86 86),Z7629,(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u113 Z2537 113),Z3823,Z6016⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z6644 u104 104),(R u84 Z173 84),(R u84 Z173 84)⟩,(R Z1470 u30 30),(R u127 Z2852 127),(R Z4724 u124 124)⟩,⟨⟨(R u65 Z437 65),Z6997,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u38 Z1926 38),(R u94 Z3218 94),(R (R Z4944 u76 76) u86 86)⟩,⟨⟨(R u79 Z757 79),(R Z7276 u104 104),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2313,Z3527,(R (R Z5412 u86 86) u112 112)⟩,⟨⟨Z1129,(R Z7800 u104 104),Z1129,Z1129⟩,(R u113 Z2573 113),Z3881,(R Z6116 u88 88)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6728,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u63 (R u15 Z1572 15) 63),(R (R Z2911 u88 88) u104 104),(R Z4764 u112 112)⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z7038,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,(R u38 Z1942 38),(R u127 Z3254 127),(R (R Z4989 u76 76) u124 124)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z7410 u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u38 Z2363 38),Z3620,(R Z5506 u124 124)⟩,⟨Z1190,(R (R Z2670 u20 20) u36 36),(R Z4052 u76 76),Z6212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6236,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1198,(R u100 Z2685 100),(R Z4061 u76 76)⟩,⟨⟨(R u38 Z262 38),(R Z6757 u104 104),(R u38 Z262 38),(R u38 Z262 38)⟩,(R u127 (R u79 Z1599 79) 127),(R u113 Z2943 113),(R Z4788 u86 86)⟩,⟨⟨(R u28 Z579 28),Z7052,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1977,(R u127 Z3261 127),(R (R Z5010 u76 76) u124 124)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z7472 u104 104),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2384,Z3641,(R Z5650 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6364 u88 88),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u26 Z1297 26),Z2750,(R (R Z4306 u86 86) u124 124)⟩,⟨⟨(R u79 Z331 79),(R Z6894 u104 104),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1783,(R u63 Z3025 63),(R Z4855 u112 112)⟩,⟨⟨(R Z695 u30 30),(R Z7145 u104 104),(R Z695 u30 30),(R Z695 u30 30)⟩,(R u38 Z2045 38),Z3318,(R Z5189 u112 112)⟩,⟨⟨(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R Z7549 u88 88) u104 104),(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,(R u49 Z2524 49),Z3761,(R Z5868 u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6580,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u28 (R u26 Z1398 26) 28),(R u63 Z2814 63),Z4544⟩,⟨⟨Z377,(R Z6949 u88 88),Z377,Z377⟩,(R u38 Z1873 38),(R u127 Z3164 127),Z4902⟩,⟨⟨(R u79 Z742 79),(R (R Z7208 u88 88) u104 104),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u108 (R u106 Z2174 106) 108),Z3458,(R (R Z5369 u86 86) u112 112)⟩,⟨⟨Z1079,Z7745,Z1079,Z1079⟩,(R u49 Z2544 49),Z3847,Z6064⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z6660,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,Z1499,Z2875,(R Z4738 u76 76)⟩,⟨⟨(R u65 Z449 65),(R Z7009 u104 104),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u38 Z1931 38),(R u94 Z3223 94),(R (R (R Z4950 u76 76) u86 86) u124 124)⟩,⟨⟨(R u15 Z762 15),(R (R Z7313 u88 88) u104 104),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2343,Z3542,(R (R Z5417 u86 86) u124 124)⟩,⟨⟨Z1155,(R Z7830 u104 104),Z1155,Z1155⟩,Z2594,Z3998,(R Z6144 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6260,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1235,Z2700,(R Z4078 u76 76)⟩,⟨⟨Z284,(R Z6798 u88 88),Z284,Z284⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2953 113),(R (R Z4797 u86 86) u124 124)⟩,⟨⟨(R u15 Z621 15),Z7081,(R u15 Z621 15),(R u15 Z621 15)⟩,(R Z2024 u104 104),(R u63 Z3266 63),(R (R (R Z5052 u76 76) u112 112) u124 124)⟩,⟨⟨Z917,(R Z7500 u88 88),Z917,Z917⟩,(R u63 (R u15 Z2417 15) 63),Z3680,Z5729⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6416,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u28 (R u26 Z1304 26) 28),Z2768,(R Z4364 u124 124)⟩,⟨⟨(R u79 Z341 79),Z6907,(R u79 Z341 79),(R u79 Z341 79)⟩,(R Z1817 u107 107),(R (R Z3068 u107 107) u124 124),(R Z4879 u112 112)⟩,⟨⟨(R u94 Z703 94),(R Z7156 u104 104),(R u94 Z703 94),(R u94 Z703 94)⟩,Z2096,Z3355,(R Z5324 u86 86)⟩,⟨⟨(R (R (R u84 Z1021 84) u88 88) u92 92),(R Z7563 u88 88),(R (R (R u84 Z1021 84) u88 88) u92 92),(R (R (R u84 Z1021 84) u88 88) u92 92)⟩,(R u113 Z2528 113),Z3765,(R Z5872 u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6604 u104 104),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u28 (R u26 Z1406 26) 28),(R u127 Z2837 127),(R Z4634 u112 112)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z6956 u88 88),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,Z1912,(R Z3200 u30 30),(R Z4910 u76 76)⟩,⟨⟨(R u79 Z746 79),(R Z7220 u104 104),(R u79 Z746 79),(R u79 Z746 79)⟩,(R u108 (R u106 Z2178 106) 108),Z3489,(R Z5394 u86 86)⟩,⟨⟨Z1086,(R Z7752 u104 104),Z1086,Z1086⟩,(R u49 Z2550 49),Z3868,Z6088⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6700,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u94 Z1542 94),Z2883,(R Z4746 u76 76)⟩,⟨⟨Z459,(R Z7018 u104 104),Z459,Z459⟩,(R u38 Z1935 38),(R u63 Z3238 63),(R Z4958 u76 76)⟩,⟨⟨(R u15 Z766 15),(R Z7370 u104 104),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2348,Z3591,(R Z5462 u124 124)⟩,⟨(R Z1177 u88 88),(R u113 Z2621 113),Z4018,Z6164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6280,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1282 u90 90),(R u113 Z2727 113),(R Z4110 u76 76)⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z6817,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,(R u113 (R u65 Z1695 65) 113),Z2961,Z4810⟩,⟨⟨(R u79 Z648 79),(R Z7091 u88 88),(R u79 Z648 79),(R u79 Z648 79)⟩,Z2029,(R u63 Z3271 63),(R (R Z5084 u86 86) u112 112)⟩,⟨⟨(R u84 Z949 84),(R Z7529 u88 88),(R u84 Z949 84),(R u84 Z949 84)⟩,(R u127 (R u79 Z2447 79) 127),Z3716,(R Z5749 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6540,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1387,Z2790,Z4458⟩,⟨⟨Z349,Z6916,Z349,Z349⟩,(R u108 (R u100 Z1852 100) 108),(R u63 Z3128 63),(R Z4891 u107 107)⟩,⟨⟨(R u94 Z711 94),Z7172,(R u94 Z711 94),(R u94 Z711 94)⟩,(R Z2135 u107 107),Z3393,(R Z5344 u86 86)⟩,⟨⟨Z1046,Z7604,Z1046,Z1046⟩,(R u113 Z2532 113),Z3794,Z5996⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z6624,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,Z1447,(R u127 Z2847 127),(R Z4712 u112 112)⟩,⟨⟨(R u1 Z414 1),Z6970,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1922 u102 102),(R u94 Z3212 94),(R (R Z4939 u76 76) u86 86)⟩,⟨⟨(R u79 Z751 79),Z7255,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u106 Z2187 106),Z3498,(R (R Z5408 u86 86) u112 112)⟩,⟨⟨Z1095,(R Z7779 u104 104),Z1095,Z1095⟩,(R u113 Z2570 113),Z3878,Z6104⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6723,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R (R Z2908 u88 88) u104 104),(R Z4750 u76 76)⟩,⟨⟨(R Z481 u42 42),Z7032,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u38 Z1939 38),(R u127 Z3250 127),(R Z4965 u76 76)⟩,⟨⟨(R u79 Z787 79),(R (R Z7404 u88 88) u104 104),(R u79 Z787 79),(R u79 Z787 79)⟩,(R u38 Z2356 38),Z3617,(R Z5503 u112 112)⟩,⟨Z1184,(R u113 Z2635 113),Z4039,Z6196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6296 u88 88),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u28 (R u26 Z1290 26) 28),(R u113 Z2738 113),Z4148⟩,⟨⟨(R u15 Z308 15),(R Z6866 u104 104),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1712,(R u106 Z2997 106),(R Z4836 u124 124)⟩,⟨⟨(R u79 Z660 79),(R Z7130 u104 104),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2038,(R u127 Z3292 127),(R Z5100 u124 124)⟩,⟨⟨(R u84 Z999 84),(R (R Z7539 u88 88) u104 104),(R u84 Z999 84),(R u84 Z999 84)⟩,(R Z2479 u44 44),Z3756,(R (R Z5833 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6560,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1392 u92 92),(R (R Z2803 u86 86) u102 102),Z4524⟩,⟨⟨Z366,Z6943,Z366,Z366⟩,(R u100 Z1860 100),(R u127 Z3153 127),(R Z4898 u112 112)⟩,⟨⟨(R u94 Z717 94),Z7200,(R u94 Z717 94),(R u94 Z717 94)⟩,(R u108 (R u106 Z2166 106) 108),Z3451,(R Z5349 u86 86)⟩,⟨⟨(R Z1071 u86 86),Z7631,(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R u113 Z2540 113),Z3829,Z6024⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z6645 u104 104),(R u100 Z174 100),(R u100 Z174 100)⟩,(R Z1471 u30 30),Z2855,(R Z4732 u124 124)⟩,⟨⟨(R u65 Z440 65),Z6998,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u38 Z1927 38),(R u94 Z3219 94),(R (R (R Z4946 u76 76) u86 86) u107 107)⟩,⟨⟨Z758,(R Z7277 u104 104),Z758,Z758⟩,Z2315,Z3528,(R (R (R Z5413 u86 86) u112 112) u124 124)⟩,⟨⟨Z1130,(R Z7801 u104 104),Z1130,Z1130⟩,(R u113 Z2574 113),Z3882,Z6120⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6729,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u63 (R u15 Z1573 15) 63),(R u49 Z2920 49),Z4765⟩,⟨⟨(R u15 Z519 15),(R Z7039 u88 88),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u38 Z1943 38),(R u127 Z3255 127),(R Z4999 u76 76)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z7446 u104 104),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2364,Z3632,(R Z5508 u124 124)⟩,⟨Z1191,(R (R Z2671 u20 20) u36 36),(R (R Z4057 u76 76) u86 86),Z6220⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15630 ok15630)
