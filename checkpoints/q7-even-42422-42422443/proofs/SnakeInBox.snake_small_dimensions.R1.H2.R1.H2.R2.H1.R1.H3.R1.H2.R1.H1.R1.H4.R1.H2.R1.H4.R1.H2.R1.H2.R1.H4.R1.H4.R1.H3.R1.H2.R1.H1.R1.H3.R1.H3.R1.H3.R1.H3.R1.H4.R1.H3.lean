import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s27426 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 878287698908119056) (lf 90117) (lf 90117)) (node (lf 417827) (lf 864774697781821464) (lf 417827) (lf 417827)) (node (lf 6510223437) (lf 115455096930324) (lf 6510223437) (lf 6510223437)) (node (lf 16712130743) (lf 1062926485658894348) (lf 16712130743) (lf 16712130743))) (node (node (lf 756683911430455428) (lf 864783498371137576) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1351139265060569100) (lf 783718699239850024) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 16644735128) (lf 114362027737138) (lf 16644735128) (lf 16644735128)) (node (lf 2105473) (lf 129749620244516) (lf 2105473) (lf 2105473))) (node (node (lf 720655664502898824) (lf 1135012670153392192) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16711688361) (lf 9298276001523035996206) (lf 16711688361) (lf 16711688361)) (node (lf 1892581) (lf 891787497707962376) (lf 1892581) (lf 1892581)) (node (lf 3457321) (lf 114354578407472) (lf 3457321) (lf 3457321))) (node (node (lf 12550627467) (lf 9297915697060171284496) (lf 12550627467) (lf 12550627467)) (node (lf 15503909063) (lf 1117024657037197408) (lf 15503909063) (lf 15503909063)) (node (lf 7584194637) (lf 76969035464716) (lf 7584194637) (lf 7584194637)) (node (lf 3178845) (lf 945866980207509578) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1597587) (lf 981874338628845584) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 1134990677303361560) (lf 127005338443943) (lf 127005338443943)) (node (lf 102158438002440724053245970) (lf 111063492804644) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615707) (lf 114354578391060) (lf 8389615707) (lf 8389615707))) (node (node (lf 13624369291) (lf 878304193596047406) (lf 13624369291) (lf 13624369291)) (node (lf 3288719377) (lf 7896071247040891846696) (lf 3288719377) (lf 3288719377)) (node (lf 1126020867820175514) (lf 945864779774967878) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1157563659344281792) (lf 1062960569982205988) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 46731190542357) (lf 116559172075604) (lf 46731190542357) (lf 46731190542357)) (node (lf 2072763) (lf 102261024456762) (lf 2072763) (lf 2072763)) (node (lf 7852597349) (lf 765686710423339016) (lf 7852597349) (lf 7852597349)) (node (lf 3506487) (lf 936859778536783920) (lf 3506487) (lf 3506487))) (node (node (lf 14832345243) (lf 864770298393133072) (lf 14832345243) (lf 14832345243)) (node (lf 1663051) (lf 74773166424072) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 7231889365801174908940) (lf 16175194343) (lf 16175194343)) (node (lf 3342691) (lf 990907374527807570) (lf 3342691) (lf 3342691)))) (node (node (node (lf 107761535877253) (lf 107212584878104) (lf 107761535877253) (lf 107761535877253)) (node (lf 57727112224777) (lf 6862972507520915324956) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132995624981) (lf 945847187588923430) (lf 51132995624981) (lf 51132995624981)) (node (lf 14020102025499227619420) (lf 990907372917112852) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 85771370446980) (lf 1135002774548742190) (lf 85771370446980) (lf 85771370446980)) (node (lf 62125695639569) (lf 981877084186689576) (lf 62125695639569) (lf 62125695639569)) (node (lf 68725987057693) (lf 1062970465587028060) (lf 68725987057693) (lf 68725987057693)) (node (lf 3408145) (lf 129750157590564) (lf 3408145) (lf 3408145))) (node (node (lf 12282159251) (lf 131952334995552) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 9150566950839874437184) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 882780300735184904) (lf 6912794663) (lf 6912794663)) (node (lf 3227973) (lf 120954064437296) (lf 3227973) (lf 3227973))) (node (node (lf 86441664369572614215221262) (lf 963849491537641488) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59929625469003) (lf 76972189581324) (lf 59929625469003) (lf 59929625469003)) (node (lf 111225344864161882050265136) (lf 76973598965772) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3408249))) (node (node (node (lf 1122313) (lf 864780749122306076) (lf 1122313) (lf 1122313)) (node (lf 1053937981793255562) (lf 1116978477548535836) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12618104422856248573974) (lf 114354578513968) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1007735) (lf 93465468026916) (lf 1007735) (lf 1007735))) (node (node (lf 1433743) (lf 107214866579514) (lf 1433743) (lf 1433743)) (node (lf 1581239) (lf 7822284274044454305838) (lf 1581239) (lf 1581239)) (node (lf 1135028616763703452) (lf 7748263089678137262088) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3440925) (lf 891806189405732906) (lf 3440925) (lf 3440925))) (node (node (lf 1253513) (lf 6198808649475800924176) (lf 1253513) (lf 1253513)) (node (lf 1728707) (lf 131948912312396) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 990866692597579784) (lf 7315742795) (lf 7315742795)) (node (lf 3391821) (lf 8707773037675025088580) (lf 3391821) (lf 3391821))) (node (node (lf 2214797329) (lf 7084306412609045069848) (lf 2214797329) (lf 2214797329)) (node (lf 100344827939107644646129676) (lf 1062926485121916940) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577880275) (lf 8707773006888699510796) (lf 16577880275) (lf 16577880275)) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 878297594512916496) (lf 1106053) (lf 1106053)) (node (lf 6778331173) (lf 954846689524023320) (lf 6778331173) (lf 6778331173)) (node (lf 53331750395921) (lf 6980100116) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577781943) (lf 111055640756244) (lf 16577781943) (lf 16577781943))) (node (node (lf 1138699) (lf 981891932425502760) (lf 1138699) (lf 1138699)) (node (lf 91276186993368266130636814) (lf 9150368779262130241576) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 104576584825608357357961242) (lf 891820484734795844) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067521) (lf 945863679390810148) (lf 8658067521) (lf 8658067521))) (node (node (lf 936836693155233928) (lf 117660831105100) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 32439015923739) (lf 864791190456238134) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876131) (lf 990866690986508296) (lf 1876131) (lf 1876131)) (node (lf 3457325) (lf 909834881834975280) (lf 3457325) (lf 3457325))) (node (node (lf 1286173) (lf 783705505100316688) (lf 1286173) (lf 1286173)) (node (lf 7047012421) (lf 105012488036360) (lf 7047012421) (lf 7047012421)) (node (lf 139104396091627) (lf 936825693676011532) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293533) (lf 1062960570519355466) (lf 3293533) (lf 3293533)))) (node (node (node (lf 1409359877) (lf 1080971122617221136) (lf 1409359877) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 6715371533333206204444) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211795902611) (lf 115455096930340) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980599019) (lf 129749620228116) (lf 16980599019) (lf 16980599019))) (node (node (lf 1140957189) (lf 107214061273134) (lf 1140957189) (lf 1140957189)) (node (lf 62125695688745) (lf 9150449844055423057960) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332555817037) (lf 1062958370959122502) (lf 53332555817037) (lf 53332555817037)) (node (lf 3227907) (lf 114356189265956) (lf 3227907) (lf 3227907))) (node (node (lf 10182981046450943836164) (lf 1135023667417153620) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16980123805) (lf 954868679756578880) (lf 16980123805) (lf 16980123805)) (node (lf 7315693637) (lf 891787497708060680) (lf 7315693637) (lf 7315693637)) (node (lf 3440955) (lf 111058459639856) (lf 3440955) (lf 3440955))) (node (node (lf 14832345229) (lf 8855301925681393827856) (lf 14832345229) (lf 14832345229)) (node (lf 12175328511995280900106) (lf 891787499385962504) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040943791) (lf 765688909446594572) (lf 16040943791) (lf 16040943791)) (node (lf 3408241) (lf 120954064535644) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2617368583) (lf 1116982327987077144) (lf 2617368583) (lf 2617368583)) (node (lf 11342766217) (lf 9297942725255005323292) (lf 11342766217) (lf 11342766217)) (node (lf 64327672045637) (lf 105014769369130) (lf 64327672045637) (lf 64327672045637)) (node (lf 139105067180253) (lf 120954064437268) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1140973575) (lf 107214598144054) (lf 1140973575) (lf 1140973575)) (node (lf 63225878470707) (lf 1116985074618466344) (lf 63225878470707) (lf 63225878470707)) (node (lf 68725718491165) (lf 12818743400) (lf 68725718491165) (lf 68725718491165)) (node (lf 3522833) (lf 882796790993518630) (lf 3522833) (lf 3522833))) (node (node (lf 14429905047) (lf 138549404860512) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705503264) (lf 9150666030031676768320) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16577781927) (lf 8707754990291166740488) (lf 16577781927) (lf 16577781927)) (node (lf 3162439) (lf 945870276460675122) (lf 3162439) (lf 3162439))) (node (node (lf 1564833) (lf 1116971880478933008) (lf 1564833) (lf 1564833)) (node (lf 59928820162629) (lf 105012756086796) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192107217) (lf 76973598982156) (lf 132507192107217) (lf 132507192107217)) (lf 3506553))) (node (node (node (lf 2751537157) (lf 963877533110681628) (lf 2751537157) (lf 2751537157)) (node (lf 3288686605) (lf 981870487116922908) (lf 3288686605) (lf 3288686605)) (node (lf 16577650887) (lf 115455096930352) (lf 16577650887) (lf 16577650887)) (node (lf 909407) (lf 108856349163556) (lf 909407) (lf 909407))) (node (node (lf 82209907356971112272592904) (lf 1080971125435793466) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12953510057) (lf 9298023799943902789678) (lf 12953510057) (lf 12953510057)) (node (lf 778327) (lf 630578722407284744) (lf 778327) (lf 778327)) (node (lf 3490079) (lf 1062942977795948586) (lf 3490079) (lf 3490079))) (node (node (lf 3959660571) (lf 702640713149677584) (lf 3959660571) (lf 3959660571)) (node (lf 55531042086981) (lf 1135039055815114828) (lf 55531042086981) (lf 55531042086981)) (node (lf 16846266603) (lf 76968230027276) (lf 16846266603) (lf 16846266603)) (node (lf 3195219) (lf 990899677141106756) (lf 3195219) (lf 3195219))) (node (node (lf 6509830161) (lf 9150341748868272947224) (lf 6509830161) (lf 6509830161)) (node (lf 14027415695) (lf 105014769303572) (lf 14027415695) (lf 14027415695)) (node (lf 68727597867109) (lf 936825695286984716) (lf 68727597867109) (lf 68727597867109)) (lf 89619861889040)))) (node (node (node (node (lf 1597573) (lf 878304191582781456) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 1116976278525280280) (lf 56628003282983) (lf 56628003282983)) (node (lf 7583965201) (lf 105014769303588) (lf 7583965201) (lf 7583965201)) (node (lf 66528440393833) (lf 6979616788) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5033517067) (lf 1080956280485314600) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971407) (lf 819747497601056808) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003542139083) (lf 990899682979577924) (lf 138003542139083) (lf 138003542139083)) (node (lf 8657969249) (lf 107759924707364) (lf 8657969249) (lf 8657969249))) (node (node (lf 3422724115) (lf 13087014988) (lf 3422724115) (lf 3422724115)) (node (lf 16845856939) (lf 1080963973643862070) (lf 16845856939) (lf 16845856939)) (node (lf 1892515) (lf 747672308155727880) (lf 1892515) (lf 1892515)) (node (lf 3506479) (lf 107759119401008) (lf 3506479) (lf 3506479))) (node (node (lf 10477894764999764770828) (lf 9150368766067990708240) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 7047012361) (lf 115461539487826) (lf 7047012361) (lf 7047012361)) (node (lf 131957302051044) (lf 1062926485121433612) (lf 131957302051044) (lf 131957302051044)) (node (lf 3440993) (lf 945870278742392912) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483134469) (lf 878287699444989976) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 7822176177757792567324) (lf 26940786663461) (lf 26940786663461)) (node (lf 8929206034056162730178) (lf 6980100132) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846250203) (lf 990899676335603732) (lf 16846250203) (lf 16846250203))) (node (node (lf 5167620109) (lf 981880387217866798) (lf 5167620109) (lf 5167620109)) (node (lf 4362477609) (lf 92365419806760) (lf 4362477609) (lf 4362477609)) (node (lf 68725718605901) (lf 111057654505546) (lf 68725718605901) (lf 68725718605901)) (node (lf 3318163) (lf 115455700910116) (lf 3318163) (lf 3318163))) (node (node (lf 3691192343) (lf 1117010368419266646) (lf 3691192343) (lf 3691192343)) (node (lf 532543) (lf 1116998268757835840) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 74773770403848) (lf 6778560549) (lf 6778560549)) (node (lf 3375425) (lf 1062963868517138480) (lf 3375425) (lf 3375425))) (node (node (lf 270351) (lf 963849490866470928) (lf 270351) (lf 270351)) (node (lf 1053962173196812426) (lf 74773770788872) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974385) (lf 882782497342357516) (lf 1974385) (lf 1974385)) (lf 3506545))) (node (node (node (lf 11208302727) (lf 756694358065217564) (lf 11208302727) (lf 11208302727)) (node (lf 7181033515) (lf 864776896805077020) (lf 7181033515) (lf 7181033515)) (node (lf 12544308438262509879364) (lf 105014769811498) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17249050861) (lf 990883183660941348) (lf 17249050861) (lf 17249050861))) (node (node (lf 9731956875) (lf 107214598307894) (lf 9731956875) (lf 9731956875)) (node (lf 30239992635415) (lf 9298275998224501112872) (lf 30239992635415) (lf 30239992635415)) (node (lf 105181121517887267174711324) (lf 630578715964833800) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3326229) (lf 1062940778772693030) (lf 3326229) (lf 3326229))) (node (node (lf 1261025489527685140) (lf 1135043458626453624) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1597507) (lf 116554675683404) (lf 1597507) (lf 1597507)) (node (lf 66527500754985) (lf 8117504215927661133832) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457353) (lf 120954064437298) (lf 3457353) (lf 3457353))) (node (node (lf 1237135) (lf 6198808653873847435288) (lf 1237135) (lf 1237135)) (node (lf 59928820162573) (lf 882782499154460684) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507124990160) (lf 882782499758440460) (lf 132507124990160) (lf 132507124990160)) (lf 3375485))) (node (node (node (lf 2751668233) (lf 1116999920441557020) (lf 2751668233) (lf 2751668233)) (node (lf 7315218445) (lf 1116978477548699676) (lf 7315218445) (lf 7315218445)) (node (lf 16711868629) (lf 6980100144) (lf 16711868629) (lf 16711868629)) (node (lf 2105583) (lf 120952453464100) (lf 2105583) (lf 2105583))) (node (node (lf 82209907429036952849055752) (lf 105564055633984) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711606441) (lf 954858784957300782) (lf 16711606441) (lf 16711606441)) (node (lf 12987084341976450695200) (lf 74770146295816) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3260709) (lf 891806191687614506) (lf 3260709) (lf 3260709))) (node (node (lf 6107127819) (lf 6715371526736136437776) (lf 6107127819) (lf 6107127819)) (node (lf 125358554259650) (lf 1080980466318442580) (lf 125358554259650) (lf 125358554259650)) (node (lf 16846250187) (lf 936825693675880460) (lf 16846250187) (lf 16846250187)) (node (lf 3342675) (lf 1062957271984472132) (lf 3342675) (lf 3342675))) (node (node (lf 10805780625) (lf 9150368770466037219352) (lf 10805780625) (lf 10805780625)) (node (lf 16040681671) (lf 107764957872148) (lf 16040681671) (lf 16040681671)) (node (lf 13724936101522781798484) (lf 945832894541742092) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 107214597963811)))) (node (node (node (node (lf 1597575) (lf 89619861962768) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 981868288093667352) (lf 56628540203047) (lf 56628540203047)) (node (lf 16107839632) (lf 107764957872164) (lf 16107839632) (lf 16107839632)) (node (lf 2040055) (lf 93461709930516) (lf 2040055) (lf 2040055))) (node (node (lf 13624254603) (lf 1135014319756378152) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664227982) (lf 8855274917277769089064) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003407790235) (lf 1062957271447494724) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249050865) (lf 108859436351524) (lf 17249050865) (lf 17249050865))) (node (node (lf 14161207443) (lf 138549404860492) (lf 14161207443) (lf 14161207443)) (node (lf 1581243) (lf 864793388137316410) (lf 1581243) (lf 1581243)) (node (lf 1990819) (lf 765686706665242632) (lf 1990819) (lf 1990819)) (node (lf 3326259) (lf 945864778902454320) (lf 3326259) (lf 3326259))) (node (node (lf 10478164980977407000588) (lf 819734303461523472) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7047094281) (lf 74773166194696) (lf 7047094281) (lf 7047094281)) (node (lf 1957999) (lf 747674510937079820) (lf 1957999) (lf 1957999)) (node (lf 3539297) (lf 1062963868517335120) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630814725) (lf 878297595049787416) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128487) (lf 8855193845887406506012) (lf 57727649128487) (lf 57727649128487)) (node (lf 8929206034056095482002) (lf 7785406500) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727732084845) (lf 1062960569982205972) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 702640716170477700) (lf 1080959579020197934) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583834161) (lf 954855486422417448) (lf 7583834161) (lf 7583834161)) (node (lf 68725987057749) (lf 990907373118521426) (lf 68725987057749) (lf 68725987057749)) (node (lf 3178765) (lf 1062970465587003428) (lf 3178765) (lf 3178765))) (node (node (lf 10268893331) (lf 1080983770423492698) (lf 10268893331) (lf 10268893331)) (node (lf 1581247) (lf 9150539929242110165056) (lf 1581247) (lf 1581247)) (node (lf 7449944167) (lf 74773770420232) (lf 7449944167) (lf 7449944167)) (node (lf 3506497) (lf 1062964968028782640) (lf 3506497) (lf 3506497))) (node (node (lf 188431) (lf 1116971880478769168) (lf 188431) (lf 188431)) (node (lf 44535388921869) (lf 74774576095240) (lf 44535388921869) (lf 44535388921869)) (node (lf 70926084153393) (lf 945832893065068556) (lf 70926084153393) (lf 70926084153393)) (lf 3309941))) (node (node (node (lf 11208417415) (lf 819744752848519196) (lf 11208417415) (lf 11208417415)) (node (lf 102816082649227) (lf 954848888547278876) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832804037) (lf 107758515421232) (lf 14832804037) (lf 14832804037)) (node (lf 1056891) (lf 882798990016725028) (lf 1056891) (lf 1056891))) (node (node (lf 11745222795) (lf 1135014320695902262) (lf 11745222795) (lf 11745222795)) (node (lf 12282290327) (lf 8855256906177794457646) (lf 12282290327) (lf 12282290327)) (node (lf 139103053717661) (lf 7231754255613330292744) (lf 139103053717661) (lf 139103053717661)) (node (lf 3473689) (lf 990883185271996454) (lf 3473689) (lf 3473689))) (node (node (lf 1253527) (lf 684626313297985552) (lf 1253527) (lf 1253527)) (node (lf 680003) (lf 117654187327564) (lf 680003) (lf 680003)) (node (lf 66528037642281) (lf 945830695518486536) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244363) (lf 7748524331441874059332) (lf 3244363) (lf 3244363))) (node (node (lf 2214830105) (lf 8855139800492854706200) (lf 2214830105) (lf 2214830105)) (node (lf 59929625468941) (lf 945832893937762316) (lf 59929625468941) (lf 59929625468941)) (node (lf 7852679251) (lf 891789699818504204) (lf 7852679251) (lf 7852679251)) (lf 3473789))) (node (node (node (lf 92918464454789) (lf 878297596123529256) (lf 92918464454789) (lf 92918464454789)) (node (lf 7315169293) (lf 9298275991627431346204) (lf 7315169293) (lf 7315169293)) (node (lf 14363033752) (lf 7785406512) (lf 14363033752) (lf 14363033752)) (node (lf 2056383) (lf 107756703334436) (lf 2056383) (lf 2056383))) (node (node (lf 88520417976457) (lf 981891934036115520) (lf 88520417976457) (lf 88520417976457)) (node (lf 1384601) (lf 1080959575597514798) (lf 1384601) (lf 1384601)) (node (lf 876647) (lf 747672307484622856) (lf 876647) (lf 876647)) (node (lf 3211559) (lf 8707854088174666743850) (lf 3211559) (lf 3211559))) (node (node (lf 12550643867) (lf 7822176171160722800656) (lf 12550643867) (lf 12550643867)) (node (lf 1630279) (lf 1135024762163822678) (lf 1630279) (lf 1630279)) (node (lf 68726792478797) (lf 1062926485121302540) (lf 68726792478797) (lf 68726792478797)) (node (lf 3490135) (lf 1062958370959196230) (lf 3490135) (lf 3490135))) (node (node (lf 1335331) (lf 9150422813661565763608) (lf 1335331) (lf 1335331)) (node (lf 130855844003982) (lf 111063492804628) (lf 130855844003982) (lf 130855844003982)) (node (lf 7986667575) (lf 8707854071681992327180) (lf 7986667575) (lf 7986667575)) (lf 138549404860483))))) (node (node (node (node (node (lf 155653) (lf 756694357259911184) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 8855301930079440338968) (lf 1368227) (lf 1368227)) (node (lf 7583965261) (lf 120959097602068) (lf 7583965261) (lf 7583965261)) (node (lf 16577880279) (lf 3221520404) (lf 16577880279) (lf 16577880279))) (node (node (lf 756688309476966532) (lf 864783491928686632) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1433647) (lf 7822203205952626606120) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 12818645042) (lf 1794139) (lf 1794139)) (node (lf 8658067577) (lf 891820483057057828) (lf 8658067577) (lf 8658067577))) (node (node (lf 7674566190327676371080) (lf 1135014321366990912) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711688345) (lf 7822257256844736544822) (lf 16711688345) (lf 16711688345)) (node (lf 1925349) (lf 909801896485879816) (lf 1925349) (lf 1925349)) (node (lf 3522857) (lf 6979731504) (lf 3522857) (lf 3522857))) (node (node (lf 14698111115) (lf 6715398548333900709904) (lf 14698111115) (lf 14698111115)) (node (lf 14430036103) (lf 1135039055815114848) (lf 14430036103) (lf 14430036103)) (node (lf 8389501029) (lf 882782497342259212) (lf 8389501029) (lf 8389501029)) (node (lf 3195229) (lf 8707854105766852788298) (lf 3195229) (lf 3195229)))) (node (node (node (lf 7158066364012550996100) (lf 981891930814890000) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 9150666008041444212760) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438020455122562727954) (lf 111057050353700) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389615675) (lf 115454224236564) (lf 8389615675) (lf 8389615675))) (node (node (lf 13624500363) (lf 864786796906020910) (lf 13624500363) (lf 13624500363)) (node (lf 7583703087) (lf 8043645199630836695080) (lf 7583703087) (lf 7583703087)) (node (lf 1126020317460381850) (lf 990900776048754758) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162371) (lf 111058459639844) (lf 3162371) (lf 3162371))) (node (node (lf 10182728842672787832836) (lf 116561319559252) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16980074653) (lf 1080966172667281466) (lf 16980074653) (lf 16980074653)) (node (lf 7047258181) (lf 8707628889501600137224) (lf 7047258181) (lf 7047258181)) (node (lf 3522871) (lf 990902974870536240) (lf 3522871) (lf 3522871))) (node (node (lf 10805813389) (lf 7822284257551779889168) (lf 10805813389) (lf 10805813389)) (node (lf 58829979623499) (lf 105012487667720) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974511) (lf 7305676342096147333132) (lf 1974511) (lf 1974511)) (node (lf 3178861) (lf 1062964968028962898) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1006706695) (lf 981891931351760920) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128457) (lf 783712102170083356) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327135158341) (lf 1062954526560845862) (lf 64327135158341) (lf 64327135158341)) (node (lf 14020102025499227553884) (lf 1062964968028782612) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 85771571798148) (lf 1135014320159031342) (lf 85771571798148) (lf 85771571798148)) (node (lf 62126769446929) (lf 8855419032465845207080) (lf 62126769446929) (lf 62126769446929)) (node (lf 68725718556749) (lf 120959097798748) (lf 68725718556749) (lf 68725718556749)) (node (lf 3440913) (lf 765703199339659302) (lf 3440913) (lf 3440913))) (node (node (lf 14429642899) (lf 131948912312387) (lf 14429642899) (lf 14429642899)) (node (lf 1441187619047604256) (lf 1080969471202164800) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16040911047) (lf 8707745983091911983112) (lf 16040911047) (lf 16040911047)) (node (lf 3260741) (lf 129749620686896) (lf 3260741) (lf 3260741))) (node (node (lf 1319067) (lf 981863890047156240) (lf 1319067) (lf 1319067)) (node (lf 51132458688525) (lf 860278797688422412) (lf 51132458688525) (lf 51132458688525)) (node (lf 111225898279995991998988336) (lf 945832893065084940) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3424633))) (node (node (node (lf 13745036271623) (lf 878307490923020316) (lf 13745036271623) (lf 13745036271623)) (node (lf 1053944578863022218) (lf 1134992876326453276) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14430134471) (lf 114362027737136) (lf 14430134471) (lf 14430134471)) (node (lf 1007727) (lf 1062942977795899428) (lf 1007727) (lf 1007727))) (node (node (lf 1187857) (lf 954870335869190202) (lf 1187857) (lf 1187857)) (node (lf 1499305) (lf 864786792409727022) (lf 1499305) (lf 1499305)) (node (lf 138553297895580) (lf 8117197971152999383048) (lf 138553297895580) (lf 138553297895580)) (node (lf 3490077) (lf 936842186350526506) (lf 3490077) (lf 3490077))) (node (node (lf 1269787) (lf 6420169578360718196752) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 136347495694412) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 1062924286098735112) (lf 7315742763) (lf 7315742763)) (node (lf 3490125) (lf 936856481612562500) (lf 3490125) (lf 3490125))) (node (node (lf 4362346521) (lf 7822176175558769311768) (lf 4362346521) (lf 4362346521)) (node (lf 100344827939109294114897932) (lf 105012756643852) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846315731) (lf 909804098328018956) (lf 16846315731) (lf 16846315731)) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 819744752043212816) (lf 1138821) (lf 1138821)) (node (lf 10773348921001831055364) (lf 981868287690899480) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 62127843418129) (lf 129749620613140) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577650871) (lf 114354578292756) (lf 16577650871) (lf 16577650871))) (node (node (lf 2885787659) (lf 92369916264488) (lf 2885787659) (lf 2885787659)) (node (lf 91277957943850287122169870) (lf 9297942731852075089960) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 104576584825608357357895706) (lf 909834883244310596) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658034801) (lf 990899676335603748) (lf 8658034801) (lf 8658034801))) (node (node (lf 936836693155217544) (lf 119852807847971) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11585104751532957909018) (lf 8855301946572114755638) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925351) (lf 74773770305544) (lf 1925351) (lf 1925351)) (node (lf 3359023) (lf 936856480001851440) (lf 3359023) (lf 3359023))) (node (node (lf 15944730714125) (lf 7822203192758487072784) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294601) (lf 105012756471820) (lf 4765294601) (lf 4765294601)) (node (lf 139104396091621) (lf 945832893064970252) (lf 139104396091621) (lf 139104396091621)) (node (lf 3318163) (lf 8117513262709334491216) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 1116999919636250640) (lf 2483101701) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 6862945485923151052828) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605361361107) (lf 120959097602084) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980599003) (lf 7785021460) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946296333) (lf 954858789453594670) (lf 1946296333) (lf 1946296333)) (node (lf 35737416622097) (lf 9298023796645367906344) (lf 35737416622097) (lf 35737416622097)) (node (lf 68725987057755) (lf 936859779543466058) (lf 68725987057755) (lf 68725987057755)) (node (lf 3260675) (lf 1062963868517138468) (lf 3260675) (lf 3260675))) (node (node (lf 10182981046451145187332) (lf 117658683703382) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 2072733) (lf 981890277923455040) (lf 2072733) (lf 2072733)) (node (lf 7315693605) (lf 936823494652854280) (lf 7315693605) (lf 7315693605)) (node (lf 3506491) (lf 945870276460675120) (lf 3506491) (lf 3506491))) (node (node (lf 990879889489084556) (lf 9150449830861283524624) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 99740291233316286277107722) (lf 909801897895477256) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1958119) (lf 8707628891700623392780) (lf 1958119) (lf 1958119)) (node (lf 3441009) (lf 1062970466124005468) (lf 3441009) (lf 3441009)))) (node (node (node (lf 4765048839) (lf 1116999920173121560) (lf 4765048839) (lf 4765048839)) (node (lf 11342758024) (lf 819740899189112860) (lf 11342758024) (lf 11342758024)) (node (lf 51132995510293) (lf 882810541734133802) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599021) (lf 129749620686868) (lf 16980599021) (lf 16980599021))) (node (node (lf 3154255887) (lf 963877534855512118) (lf 3154255887) (lf 3154255887)) (node (lf 11289920813158002606098) (lf 1134999473396383784) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 105181121531399715726983244) (lf 7785480287) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3178773) (lf 936839987327270950) (lf 3178773) (lf 3178773))) (node (node (lf 7896026202252887867526) (lf 138551552344160) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11806492703664705503264) (lf 9298239982621621616704) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 15503777959) (lf 8707773004689676255240) (lf 15503777959) (lf 15503777959)) (node (lf 3260743) (lf 114356994572338) (lf 3260743) (lf 3260743))) (node (node (lf 1269911) (lf 1134986279256850448) (lf 1269911) (lf 1269911)) (node (lf 44535388872717) (lf 76972189679628) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419347153) (lf 7305793435686459179020) (lf 141303419347153) (lf 141303419347153)) (lf 3539321))) (node (node (node (lf 22541666230281) (lf 89620667432988) (lf 22541666230281) (lf 22541666230281)) (node (lf 7315267627) (lf 8855419025868775440412) (lf 7315267627) (lf 7315267627)) (node (lf 14430036119) (lf 120959097602096) (lf 14430036119) (lf 14430036119)) (node (lf 115457138689183988937637950) (lf 111055640854564) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 82209907429028706310520840) (lf 1116999922454822970) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 12953510041) (lf 954858784151928878) (lf 12953510041) (lf 12953510041)) (node (lf 70925010313297) (lf 74769206771720) (lf 70925010313297) (lf 70925010313297)) (node (lf 3522847) (lf 93466273382442) (lf 3522847) (lf 3522847))) (node (node (lf 6107144219) (lf 8855139796094808195088) (lf 6107144219) (lf 6107144219)) (node (lf 46734412128261) (lf 1135043453861691468) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906726091) (lf 76969035333644) (lf 15906726091) (lf 15906726091)) (node (lf 3227987) (lf 8707854102468317904964) (lf 3227987) (lf 3227987))) (node (node (lf 6510092321) (lf 9297915701458217795608) (lf 6510092321) (lf 6510092321)) (node (lf 16040730823) (lf 12818186260) (lf 16040730823) (lf 16040730823)) (node (lf 68727597867093) (lf 8707800028486463782924) (lf 68727597867093) (lf 68727597867093)) (lf 107212852977692)))) (node (node (node (node (lf 1138823) (lf 864780748316999696) (lf 1138823) (lf 1138823)) (node (lf 30239321546759) (lf 1134990677303197720) (lf 30239321546759) (lf 30239321546759)) (node (lf 62128917192721) (lf 12818186276) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926621122665) (lf 129749620129812) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9597722763) (lf 1080971124227833896) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 7084387486198430908456) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510733373595) (lf 990899676537126980) (lf 121510733373595) (lf 121510733373595)) (node (lf 8657969217) (lf 990900775847247908) (lf 8657969217) (lf 8657969217))) (node (node (lf 5570207763) (lf 131952334995532) (lf 5570207763) (lf 5570207763)) (node (lf 16845856923) (lf 1080963973644025910) (lf 16845856923) (lf 16845856923)) (node (lf 1990891) (lf 8117315064743311228936) (lf 1990891) (lf 1990891)) (node (lf 3244337) (lf 1062957271447273520) (lf 3244337) (lf 3244337))) (node (node (lf 85837127537679366701088780) (lf 9297942718657935556624) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7047094341) (lf 12818645087) (lf 7047094341) (lf 7047094341)) (node (lf 138554573168874) (lf 76973598867468) (lf 138554573168874) (lf 138554573168874)) (node (lf 3473761) (lf 990906274210873424) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4630618117) (lf 756694357796782104) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 7895963154052764991516) (lf 22542605918217) (lf 22542605918217)) (node (lf 8043744303020015894674) (lf 129749620351012) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846119099) (lf 107759924707348) (lf 16846119099) (lf 16846119099))) (node (node (lf 81000833945388945089052676) (lf 981891932828155950) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288670225) (lf 1080956277062467624) (lf 3288670225) (lf 3288670225)) (node (lf 51133398229021) (lf 1062960569982378058) (lf 51133398229021) (lf 51133398229021)) (node (lf 3326211) (lf 1062964968028782628) (lf 3326211) (lf 3326211))) (node (node (lf 5838675991) (lf 1135024766928781398) (lf 5838675991) (lf 5838675991)) (node (lf 516155) (lf 1135012667535753280) (lf 516155) (lf 516155)) (node (lf 15906676933) (lf 1062924286098276360) (lf 15906676933) (lf 15906676933)) (node (lf 3408193) (lf 114356994572336) (lf 3408193) (lf 3408193))) (node (node (lf 778273) (lf 981863889644388368) (lf 778273) (lf 778273)) (node (lf 44535388921925) (lf 1062954524547579912) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722695761) (lf 891789696731316236) (lf 62129722695761) (lf 62129722695761)) (lf 3539313))) (node (node (node (lf 13355786375) (lf 878294296783290396) (lf 13355786375) (lf 13355786375)) (node (lf 3959775243) (lf 8855301932278463594524) (lf 3959775243) (lf 3959775243)) (node (lf 14832804051) (lf 105014769909802) (lf 14832804051) (lf 14832804051)) (node (lf 17249050845) (lf 91266444738596) (lf 17249050845) (lf 17249050845))) (node (node (lf 9731956871) (lf 1080971125167358006) (lf 9731956871) (lf 9731956871)) (node (lf 65424633258023) (lf 7084369475098456277038) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103053766869) (lf 630578717038575624) (lf 139103053766869) (lf 139103053766869)) (node (lf 3375385) (lf 91267250126886) (lf 3375385) (lf 3375385))) (node (node (lf 1261025489527685128) (lf 6198790635077291409424) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 565315) (lf 1080980466318344268) (lf 565315) (lf 565315)) (node (lf 7047274537) (lf 936823496263729160) (lf 7047274537) (lf 7047274537)) (node (lf 3490121) (lf 129750157590578) (lf 3490121) (lf 3490121))) (node (node (lf 1564815) (lf 7084252369413516525592) (lf 1564815) (lf 1564815)) (node (lf 59929625468997) (lf 891789698409218060) (lf 59929625468997) (lf 59929625468997)) (node (lf 140753663541456) (lf 8707745985290935238668) (lf 140753663541456) (lf 140753663541456)) (lf 3391869))) (node (node (node (lf 84122371432583) (lf 1134996726765027356) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288637453) (lf 1134992876326617116) (lf 3288637453) (lf 3288637453)) (node (lf 14430150809) (lf 129755190755376) (lf 14430150809) (lf 14430150809)) (node (lf 2105535) (lf 6979715108) (lf 2105535) (lf 2105535))) (node (node (lf 79724190736521) (lf 107215269232704) (lf 79724190736521) (lf 79724190736521)) (node (lf 1581225) (lf 8855392014166615818286) (lf 1581225) (lf 1581225)) (node (lf 106390194929471084095471648) (lf 936823494652624904) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3309861) (lf 8707755008982864412714) (lf 3309861) (lf 3309861))) (node (node (lf 6107389979) (lf 6862945479326081286160) (lf 6107389979) (lf 6107389979)) (node (lf 116561454579844) (lf 1135023662652194900) (lf 116561454579844) (lf 116561454579844)) (node (lf 16846250155) (lf 945832893064839180) (lf 16846250155) (lf 16846250155)) (node (lf 3424597) (lf 936857581124190278) (lf 3424597) (lf 3424597))) (node (node (lf 12953329817) (lf 819738701508034584) (lf 12953329817) (lf 12953329817)) (node (lf 13624729743) (lf 107758515421204) (lf 13624729743) (lf 13624729743)) (node (lf 2023543) (lf 8707809035685718540300) (lf 2023543) (lf 2023543)) (lf 102265520676922)))) (node (node (node (node (lf 1204363) (lf 107212048007184) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 9150566928849641881624) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728595) (lf 107758515421220) (lf 1728595) (lf 1728595)) (node (lf 2105593) (lf 1062942977795899412) (lf 2105593) (lf 2105593))) (node (node (lf 11476787339) (lf 819750800632234030) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 9150422822457658785832) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1126020867820241098) (lf 107764958265412) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17249050817) (lf 945866977925742628) (lf 17249050817) (lf 17249050817))) (node (node (lf 14161240211) (lf 138551552344140) (lf 14161240211) (lf 14161240211)) (node (lf 12953542813) (lf 864793389479493690) (lf 12953542813) (lf 12953542813)) (node (lf 8929278100447367282850) (lf 7231889363602151653384) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359031) (lf 990900775847247920) (lf 3359031) (lf 3359031))) (node (node (lf 10478164982626875768844) (lf 8855256889685120040976) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1477237857751449668) (lf 105012487553032) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 7584210991) (lf 8707610877302113878028) (lf 7584210991) (lf 7584210991)) (node (lf 3162467) (lf 114356994768976) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9463472261) (lf 878301993096364056) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 9150341751067296202780) (lf 57727112241161) (lf 57727112241161)) (node (lf 1744981) (lf 860280998456541222) (lf 1744981) (lf 1744981)) (node (lf 70926889558125) (lf 990906273405468692) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 702640716170477700) (lf 1080971124630487086) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583703057) (lf 8855392010868080934952) (lf 7583703057) (lf 7583703057)) (node (lf 53332555767837) (lf 115455701016658) (lf 53332555767837) (lf 53332555767837)) (node (lf 3293453) (lf 120954064437284) (lf 3293453) (lf 3293453))) (node (node (lf 10268893319) (lf 1117012567442522202) (lf 10268893319) (lf 10268893319)) (node (lf 1564859) (lf 8855401031261475225664) (lf 1564859) (lf 1564859)) (node (lf 7986815079) (lf 74774575726600) (lf 7986815079) (lf 7986815079)) (node (lf 3522881) (lf 115456506216496) (lf 3522881) (lf 3522881))) (node (node (lf 516119) (lf 1134986279256686608) (lf 516119) (lf 516119)) (node (lf 51132458688581) (lf 105012755857420) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129454063665) (lf 990868890009862156) (lf 62129454063665) (lf 62129454063665)) (lf 3342709))) (node (node (node (lf 13355901063) (lf 878301993364799516) (lf 13355901063) (lf 13355901063)) (node (lf 129205167055019) (lf 981870486714155036) (lf 129205167055019) (lf 129205167055019)) (node (lf 120960574963908) (lf 108864469516336) (lf 120960574963908) (lf 120960574963908)) (node (lf 1056887) (lf 891806189405683748) (lf 1056887) (lf 1056887))) (node (node (lf 1171595) (lf 864793393975787578) (lf 1171595) (lf 1171595)) (node (lf 16577388711) (lf 7822257252446690033710) (lf 16577388711) (lf 16577388711)) (node (lf 138553297944788) (lf 7305541231908302716936) (lf 138553297944788) (lf 138553297944788)) (node (lf 3490073) (lf 1062940778773151782) (lf 3490073) (lf 3490073))) (node (node (lf 10805780617) (lf 684626314640162832) (lf 10805780617) (lf 10805780617)) (node (lf 1614019) (lf 119853210615884) (lf 1614019) (lf 1614019)) (node (lf 7584161833) (lf 8707809033486695284744) (lf 7584161833) (lf 7584161833)) (node (lf 3260747) (lf 891820485338775620) (lf 3260747) (lf 3260747))) (node (node (lf 2214830097) (lf 9150287705672744402968) (lf 2214830097) (lf 2214830097)) (node (lf 100344237589254090412032012) (lf 990868890009985036) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7852679219) (lf 7748542315054057996300) (lf 7852679219) (lf 7852679219)) (lf 3506557))) (node (node (node (lf 92919001391241) (lf 878301994170105896) (lf 92919001391241) (lf 92919001391241)) (node (lf 1351106279309082636) (lf 6715398561528040243240) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 136353804877976) (lf 107764957872178) (lf 136353804877976) (lf 136353804877976)) (node (lf 2023663) (lf 114354578407460) (lf 2023663) (lf 2023663))) (node (node (lf 114908697043081) (lf 107215269396544) (lf 114908697043081) (lf 114908697043081)) (node (lf 2039977) (lf 1116988373153349678) (lf 2039977) (lf 2039977)) (node (lf 942183) (lf 765686706262540296) (lf 942183) (lf 942183)) (node (lf 3227943) (lf 990885384295252010) (lf 3227943) (lf 3227943))) (node (node (lf 14698127515) (lf 756683908678221840) (lf 14698127515) (lf 14698127515)) (node (lf 6912925767) (lf 1080983764853325914) (lf 6912925767) (lf 6912925767)) (node (lf 8389501035) (lf 76973598736396) (lf 8389501035) (lf 8389501035)) (node (lf 3359067) (lf 936859780952752202) (lf 3359067) (lf 3359067))) (node (node (lf 303139) (lf 864774696439644184) (lf 303139) (lf 303139)) (node (lf 130855843971214) (lf 111057050353684) (lf 130855843971214) (lf 130855843971214)) (node (lf 16712130803) (lf 990868891620835340) (lf 16712130803) (lf 16712130803)) (lf 734170311808974864))))) (node (node (node (node (node (lf 155659) (lf 878294295977984016) (lf 155659) (lf 155659)) (node (lf 1400995) (lf 9150449835259330035736) (lf 1400995) (lf 1400995)) (node (lf 5436448785) (lf 120952655151124) (lf 5436448785) (lf 5436448785)) (node (lf 16577880247) (lf 107756703219732) (lf 16577880247) (lf 16577880247))) (node (node (lf 756688309946753158) (lf 963877533915988008) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 26941189349415) (lf 783718700582027304) (lf 26941189349415) (lf 26941189349415)) (node (lf 51133398278219) (lf 12818743346) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067569) (lf 909834881834975268) (lf 8658067569) (lf 8658067569))) (node (node (lf 936828446616682632) (lf 116553870311459) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1116998272919339160) (lf 837769592691966006) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 1990885) (lf 936823494652755976) (lf 1990885) (lf 1990885)) (node (lf 3375405) (lf 129749620244528) (lf 3375405) (lf 3375405))) (node (node (lf 14698373275) (lf 6862972500923845558288) (lf 14698373275) (lf 14698373275)) (node (lf 1035945575395639430) (lf 1135043453861691488) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389501005) (lf 891789696731217932) (lf 8389501005) (lf 8389501005)) (node (lf 3244381) (lf 990902976481296458) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1089541) (lf 89619862126608) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 9298275989428408090648) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410953392339) (lf 114362027737124) (lf 120410953392339) (lf 120410953392339)) (node (lf 8255135803) (lf 120952453464084) (lf 8255135803) (lf 8255135803))) (node (node (lf 1155085) (lf 878307492130979886) (lf 1155085) (lf 1155085)) (node (lf 35737416622121) (lf 864783493874843688) (lf 35737416622121) (lf 35737416622121)) (node (lf 1810525) (lf 108858631249990) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 945870276460675108) (lf 3187075) (lf 3187075))) (node (node (lf 10182981046451145187346) (lf 1080980471888609364) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1581213) (lf 1116994970223116346) (lf 1581213) (lf 1581213)) (node (lf 7047258149) (lf 74770146525192) (lf 7047258149) (lf 7047258149)) (node (lf 3359035) (lf 111057654333488) (lf 3359035) (lf 3359035))) (node (node (lf 121506840682637) (lf 8043645186436697161744) (lf 121506840682637) (lf 121506840682637)) (node (lf 12175328519691929477186) (lf 882780300131205128) (lf 12175328519691929477186) (lf 12175328519691929477186)) (node (lf 16175194287) (lf 7674611223571009454092) (lf 16175194287) (lf 16175194287)) (node (lf 3285391) (lf 1062964968565866578) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 107212585041944) (lf 2617319431) (lf 2617319431)) (node (lf 10920940892388331929608) (lf 783712103512260636) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 46734814781461) (lf 105014769352746) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020088513050675347548) (lf 115456506216468) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1171471) (lf 837769597188259894) (lf 1171471) (lf 1171471)) (node (lf 91882494649641645491159056) (lf 9298140890235679752232) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 51132995575837) (lf 129755190755432) (lf 51132995575837) (lf 51132995575837)) (node (lf 3457297) (lf 8707628905994274553894) (lf 3457297) (lf 3457297))) (node (node (lf 12282159239) (lf 131954482479200) (lf 12282159239) (lf 12282159239)) (node (lf 1441222253865320496) (lf 1116998268757999680) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 16040911015) (lf 7674737322161552801800) (lf 16040911015) (lf 16040911015)) (node (lf 3293509) (lf 7785480240) (lf 3293509) (lf 3293509))) (node (node (lf 1319063) (lf 9298140877041540218896) (lf 1319063) (lf 1319063)) (node (lf 59928551710733) (lf 860280996711710732) (lf 59928551710733) (lf 59928551710733)) (node (lf 111225898279995991730552880) (lf 76972793675788) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3449251))) (node (node (node (lf 1140924423) (lf 89620667269148) (lf 1140924423) (lf 1140924423)) (node (lf 8633913991695749628042) (lf 954848889352650780) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16577650899) (lf 114355585286192) (lf 16577650899) (lf 16577650899)) (node (lf 974959) (lf 3355836452) (lf 974959) (lf 974959))) (node (node (lf 26940249612297) (lf 102265520914490) (lf 26940249612297) (lf 26940249612297)) (node (lf 1499289) (lf 8855301942174068244526) (lf 1499289) (lf 1499289)) (node (lf 794719) (lf 630578721601978376) (lf 794719) (lf 794719)) (node (lf 3522845) (lf 990885382684278826) (lf 3522845) (lf 3522845))) (node (node (lf 1946378259) (lf 7084252365015470014480) (lf 1946378259) (lf 1946378259)) (node (lf 5704884293) (lf 138546787385420) (lf 5704884293) (lf 5704884293)) (node (lf 7181262891) (lf 74774576168968) (lf 7181262891) (lf 7181262891)) (node (lf 3211601) (lf 8117513256112264724548) (lf 3211601) (lf 3211601))) (node (node (lf 6509830169) (lf 756688306724732952) (lf 6509830169) (lf 6509830169)) (node (lf 14027415751) (lf 12818087956) (lf 14027415751) (lf 14027415751)) (node (lf 137455464243410) (lf 7748569336651822268428) (lf 137455464243410) (lf 137455464243410)) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 878301992559493136) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 83569326784536) (lf 1368103) (lf 1368103)) (node (lf 7584096337) (lf 12818743316) (lf 7584096337) (lf 7584096337)) (node (lf 9150697582724241866934) (lf 115454224138260) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5033271307) (lf 92365419733032) (lf 5033271307) (lf 5033271307)) (node (lf 96218744414351) (lf 7084369471799921393704) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733439179) (lf 936856481008582724) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658034785) (lf 107759119400996) (lf 8658034785) (lf 8658034785))) (node (node (lf 1204243) (lf 119859854393420) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957843482) (lf 9298023804341949300790) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990887) (lf 1062924286098178056) (lf 1990887) (lf 1990887)) (node (lf 3408175) (lf 945863679390810160) (lf 3408175) (lf 3408175))) (node (node (lf 18143888187405) (lf 783705506442493968) (lf 18143888187405) (lf 18143888187405)) (node (lf 7047094343) (lf 12818571300) (lf 7047094343) (lf 7047094343)) (node (lf 1135039063399416036) (lf 990868890009763852) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3375457) (lf 945870277937086544) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630585349) (lf 1134996725959720976) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 7084306414808068325404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133604958691475) (lf 120952655151140) (lf 133604958691475) (lf 133604958691475)) (node (lf 16980598971) (lf 129749620244500) (lf 16980598971) (lf 16980598971))) (node (node (lf 42333143965709) (lf 954858784151855150) (lf 42333143965709) (lf 42333143965709)) (node (lf 62126769446959) (lf 954855485617045544) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332555816989) (lf 945866978798223434) (lf 53332555816989) (lf 53332555816989)) (node (lf 3285391) (lf 114356994572324) (lf 3285391) (lf 3285391))) (node (node (lf 1237015) (lf 117660831187030) (lf 1237015) (lf 1237015)) (node (lf 138551351525532) (lf 105559559340096) (lf 138551351525532) (lf 138551351525532)) (node (lf 7852564549) (lf 945830694041813000) (lf 7852564549) (lf 7852564549)) (node (lf 3522875) (lf 990906273405468720) (lf 3522875) (lf 3522875))) (node (node (lf 270363) (lf 9298023783451228373008) (lf 270363) (lf 270363)) (node (lf 12175328519691862294538) (lf 945830694914506760) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911023) (lf 765688910251900940) (lf 16040911023) (lf 16040911023)) (node (lf 3457393) (lf 129750157590632) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9597689991) (lf 1134996726496591896) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 819740900531290140) (lf 1400875) (lf 1400875)) (node (lf 64327672045589) (lf 891817740988891178) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599005) (lf 129750157590548) (lf 16980599005) (lf 16980599005))) (node (node (lf 3154239499) (lf 981884785264377910) (lf 3154239499) (lf 3154239499)) (node (lf 11289920815357025861650) (lf 9150666016837537234984) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 105180088500219139439820828) (lf 129755190820972) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3277077) (lf 990883183661023270) (lf 3277077) (lf 3277077))) (node (node (lf 1253401) (lf 1117024662070427760) (lf 1253401) (lf 1253401)) (node (lf 1581217) (lf 9298276011418640646208) (lf 1581217) (lf 1581217)) (node (lf 1108016365720617126) (lf 909801899304763400) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3293511) (lf 115455700910130) (lf 3293511) (lf 3293511))) (node (node (lf 1269903) (lf 9150666003643397701648) (lf 1269903) (lf 1269903)) (node (lf 59929625501773) (lf 105012756103180) (lf 59929625501773) (lf 59929625501773)) (node (lf 1153054011731837136) (lf 7453367388276404027404) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3187075))) (node (node (node (lf 1677860873) (lf 107212853477404) (lf 1677860873) (lf 1677860873)) (node (lf 2885984269) (lf 9298140883638609985564) (lf 2885984269) (lf 2885984269)) (node (lf 16577650839) (lf 120952655151152) (lf 16577650839) (lf 16577650839)) (node (lf 2105595) (lf 114354578391076) (lf 2105595) (lf 2105595))) (node (node (lf 82209907429036952849072140) (lf 1135009371618508858) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711688375) (lf 95663954690094) (lf 16711688375) (lf 16711688375)) (node (lf 12987084341976450695248) (lf 765686706262409224) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3178789) (lf 7305793452179133595690) (lf 3178789) (lf 3178789))) (node (node (lf 3959644179) (lf 9297861653864642740240) (lf 3959644179) (lf 3959644179)) (node (lf 97926681115943859833552900) (lf 963886874932985940) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906726059) (lf 891789696731086860) (lf 15906726059) (lf 15906726059)) (node (lf 3277139) (lf 990899677946413124) (lf 3277139) (lf 3277139))) (node (node (lf 10805813401) (lf 7084333434206809341976) (lf 10805813401) (lf 10805813401)) (node (lf 14027382927) (lf 6375735316) (lf 14027382927) (lf 14027382927)) (node (lf 112434676557187077582389332) (lf 936825696092291084) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 89620667195420)))) (node (node (node (node (lf 1204359) (lf 864770297789153296) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 954846690329395224) (lf 56628540153895) (lf 56628540153895)) (node (lf 12396716473473078755344) (lf 6375735332) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1693423836756623476) (lf 7784923156) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10403029131) (lf 1116999921246863400) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260774) (lf 837761894768394280) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003542139035) (lf 107759119622212) (lf 138003542139035) (lf 138003542139035)) (node (lf 8657838145) (lf 108858631045156) (lf 8657838145) (lf 8657838145))) (node (node (lf 5570224147) (lf 131954482479180) (lf 5570224147) (lf 5570224147)) (node (lf 138001260044443) (lf 1116992771199860790) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925315) (lf 747672311913824264) (lf 1925315) (lf 1925315)) (node (lf 3162419) (lf 107759924707376) (lf 3162419) (lf 3162419))) (node (node (lf 10478164982626875818004) (lf 6863008529720864587792) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 5436383241) (lf 129755190755423) (lf 5436383241) (lf 5436383241)) (node (lf 138554371817700) (lf 6272640659568023879692) (lf 138554371817700) (lf 138554371817700)) (node (lf 3490145) (lf 8707854109065387671632) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483200005) (lf 878294296514854936) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241189) (lf 8043537106642709839900) (lf 57727112241189) (lf 57727112241189)) (node (lf 8929188018558074372242) (lf 129749620613156) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298289549712696230074) (lf 945864778902454292) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86321394720907) (lf 95668451147822) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583703081) (lf 1116985074618302504) (lf 7583703081) (lf 7583703081)) (node (lf 68725718605853) (lf 990906273606893648) (lf 68725718605853) (lf 68725718605853)) (node (lf 3482023) (lf 115456506216484) (lf 3482023) (lf 3482023))) (node (node (lf 3691175955) (lf 119857706958938) (lf 3691175955) (lf 3691175955)) (node (lf 516151) (lf 954868680561950784) (lf 516151) (lf 516151)) (node (lf 15839568068) (lf 74774575710216) (lf 15839568068) (lf 15839568068)) (node (lf 3440961) (lf 990907372917112880) (lf 3440961) (lf 3440961))) (node (node (lf 221207) (lf 79171280273424) (lf 221207) (lf 221207)) (node (lf 51132727140427) (lf 1062924286098661384) (lf 51132727140427) (lf 51132727140427)) (node (lf 62129722695729) (lf 909804095509233676) (lf 62129722695729) (lf 62129722695729)) (lf 3178869))) (node (node (node (lf 11208351879) (lf 783715955829489692) (lf 11208351879) (lf 11208351879)) (node (lf 7181131819) (lf 9150449837458353291292) (lf 7181131819) (lf 7181131819)) (node (lf 14295916741) (lf 12818202672) (lf 14295916741) (lf 14295916741)) (node (lf 16980484317) (lf 1062940778772611108) (lf 16980484317) (lf 16980484317))) (node (node (lf 11745239183) (lf 1116999922186387510) (lf 11745239183) (lf 11745239183)) (node (lf 11437512784544503578646) (lf 7822239238048180518958) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510733455517) (lf 6272523563778688778248) (lf 121510733455517) (lf 121510733455517)) (node (lf 3408153) (lf 990883184466690086) (lf 3408153) (lf 3408153))) (node (node (lf 10268893321) (lf 6420151563962208682000) (lf 10268893321) (lf 10268893321)) (node (lf 581699) (lf 1117009263874179148) (lf 581699) (lf 581699)) (node (lf 8121032805) (lf 936823497069035528) (lf 8121032805) (lf 8121032805)) (node (lf 3539273) (lf 7453376426261984362564) (lf 3539273) (lf 3539273))) (node (node (lf 855771900466610318) (lf 702645109854011416) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 51132458639373) (lf 909804096918732812) (lf 51132458639373) (lf 51132458639373)) (node (lf 140753663525072) (lf 891789699013197836) (lf 140753663525072) (lf 140753663525072)) (lf 3416479))) (node (node (node (lf 92918464454791) (lf 1135014318951071772) (lf 92918464454791) (lf 92918464454791)) (node (lf 7315267621) (lf 9150666010240467468316) (lf 7315267621) (lf 7315267621)) (node (lf 16711852185) (lf 129749620613168) (lf 16711852185) (lf 16711852185)) (node (lf 2056439) (lf 129749620228132) (lf 2056439) (lf 2056439))) (node (node (lf 114908697059469) (lf 954868679756505152) (lf 114908697059469) (lf 114908697059469)) (node (lf 1581209) (lf 9150539919346505515054) (lf 1581209) (lf 1581209)) (node (lf 12987084341976450596896) (lf 1062924286098046984) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3326245) (lf 936842187961401386) (lf 3326245) (lf 3326245))) (node (node (lf 10537361555) (lf 7084306408210998558736) (lf 10537361555) (lf 10537361555)) (node (lf 125357547602052) (lf 981902372954128470) (lf 125357547602052) (lf 125357547602052)) (node (lf 15772246187) (lf 990868890009632780) (lf 15772246187) (lf 15772246187)) (node (lf 3408215) (lf 8707854103567829532742) (lf 3408215) (lf 3408215))) (node (node (lf 12953329809) (lf 837753098675372056) (lf 12953329809) (lf 12953329809)) (node (lf 130855844004038) (lf 108864469516308) (lf 130855844004038) (lf 130855844004038)) (node (lf 8121147479) (lf 945832895347048460) (lf 8121147479) (lf 8121147479)) (lf 105564055560256)))) (node (node (node (node (lf 1335435) (lf 954870333050617872) (lf 1335435) (lf 1335435)) (node (lf 100617059377319) (lf 1080947480969609240) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033618231379) (lf 108864469516324) (lf 50033618231379) (lf 50033618231379)) (node (lf 2056315) (lf 107756703318036) (lf 2056315) (lf 2056315))) (node (node (lf 13624270987) (lf 878301994572759086) (lf 13624270987) (lf 13624270987)) (node (lf 3288719401) (lf 864783492532666408) (lf 3288719401) (lf 3288719401)) (node (lf 990912328639266970) (lf 107759924928580) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17249018097) (lf 990902974870536228) (lf 17249018097) (lf 17249018097))) (node (node (lf 115459056910483) (lf 981901280086278228) (lf 115459056910483) (lf 115459056910483)) (node (lf 16980123835) (lf 8855301948771138011194) (lf 16980123835) (lf 16980123835)) (node (lf 1876069) (lf 7305676339897124077576) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 108858631045168) (lf 3408183) (lf 3408183))) (node (node (lf 10537361549) (lf 7084387473004291375120) (lf 10537361549) (lf 10537361549)) (node (lf 1477237857751449608) (lf 74773166325768) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 7449960495) (lf 765688905688498188) (lf 7449960495) (lf 7449960495)) (node (lf 3260771) (lf 1062963869054238800) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13221568645) (lf 837759151089598488) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 9297915703657241051164) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132995625029) (lf 105014500917286) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329366109) (lf 114356189265940) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 79174300680324) (lf 1116988376039227438) (lf 79174300680324) (lf 79174300680324)) (node (lf 35737416572945) (lf 9298113868637915480104) (lf 35737416572945) (lf 35737416572945)) (node (lf 68725987057741) (lf 1062964968028889170) (lf 68725987057741) (lf 68725987057741)) (node (lf 3326221) (lf 129749620686884) (lf 3326221) (lf 3326221))) (node (node (lf 12282175639) (lf 1135026963804553306) (lf 12282175639) (lf 12282175639)) (node (lf 1564855) (lf 981890278326222912) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 7305793433487435923464) (lf 7047274567) (lf 7047274567)) (node (lf 3547567) (lf 120953259130928) (lf 3547567) (lf 3547567))) (node (node (lf 778263) (lf 954842292282884112) (lf 778263) (lf 778263)) (node (lf 59928551710789) (lf 76972189450252) (lf 59928551710789) (lf 59928551710789)) (node (lf 111225898279995991999184976) (lf 76972793659404) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3252619))) (node (node (node (lf 13356032135) (lf 837759151358033948) (lf 13356032135) (lf 13356032135)) (node (lf 837765199679471754) (lf 85768350040092) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1761367) (lf 108858027065392) (lf 1761367) (lf 1761367)) (node (lf 1056879) (lf 936842186350477348) (lf 1056879) (lf 1056879))) (node (node (lf 11745222791) (lf 878307492936286266) (lf 11745222791) (lf 11745222791)) (node (lf 16577388695) (lf 8855274920576303972398) (lf 16577388695) (lf 16577388695)) (node (lf 121510666338460) (lf 7453115184498247565320) (lf 121510666338460) (lf 121510666338460)) (node (lf 3375389) (lf 93461844197418) (lf 3375389) (lf 3375389))) (node (node (lf 10805780617) (lf 8855121781696298680336) (lf 10805780617) (lf 10805780617)) (node (lf 1630403) (lf 1080983764853276748) (lf 1630403) (lf 1630403)) (node (lf 8121032745) (lf 990866691792273416) (lf 8121032745) (lf 8121032745)) (node (lf 3293515) (lf 8707755023276515573828) (lf 3293515) (lf 3293515))) (node (node (lf 4362346525) (lf 9297861658262689251352) (lf 4362346525) (lf 4362346525)) (node (lf 100344827885064449117683724) (lf 990868890211549196) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7986896979) (lf 8117477196528920117260) (lf 7986896979) (lf 7986896979)) (lf 3539325))) (node (node (node (lf 6198790635083801870468) (lf 837761900606865448) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1351139265060618252) (lf 6862972514117985091624) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 136353804877976) (lf 107758515421234) (lf 136353804877976) (lf 136353804877976)) (node (lf 1958079) (lf 120952453480484) (lf 1958079) (lf 1958079))) (node (node (lf 114909770817677) (lf 1080969474624847936) (lf 114909770817677) (lf 114909770817677)) (node (lf 2039961) (lf 9150666020136072118318) (lf 2039961) (lf 2039961)) (node (lf 942187) (lf 74770012209160) (lf 942187) (lf 942187)) (node (lf 3309863) (lf 1062942977796407338) (lf 3309863) (lf 3309863))) (node (node (lf 12550627475) (lf 8855193839290336739344) (lf 12550627475) (lf 12550627475)) (node (lf 5839052807) (lf 1117012562409160794) (lf 5839052807) (lf 5839052807)) (node (lf 68727060930637) (lf 747674506507878412) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391835) (lf 8117513259410799607882) (lf 3391835) (lf 3391835))) (node (node (lf 319523) (lf 7822284261949826400280) (lf 319523) (lf 319523)) (node (lf 130855441318030) (lf 114355585286164) (lf 130855441318030) (lf 130855441318030)) (node (lf 16712130791) (lf 1062926485121990668) (lf 16712130791) (lf 16712130791)) (lf 878285499884830736))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 783715955024183312) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751766533) (lf 9298023787849274884120) (lf 2751766533) (lf 2751766533)) (node (lf 62128917192781) (lf 12818645012) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577781975) (lf 108856349065236) (lf 16577781975) (lf 16577781975))) (node (node (lf 756688309946753156) (lf 981877088682983464) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 61026049777679) (lf 8855220874082240544808) (lf 61026049777679) (lf 61026049777679)) (node (lf 67626072694859) (lf 891820491177246788) (lf 67626072694859) (lf 67626072694859)) (node (lf 8658067553) (lf 936856480001851428) (lf 8658067553) (lf 8658067553))) (node (node (lf 936836693155233932) (lf 116561319460940) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1531963) (lf 864791189114060854) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 945830694041714696) (lf 1876163) (lf 1876163)) (node (lf 3391789) (lf 891820483057057840) (lf 3391789) (lf 3391789))) (node (node (lf 8043618171440365453450) (lf 7084333429808762830864) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5436399685) (lf 9298276037806919712880) (lf 5436399685) (lf 5436399685)) (node (lf 110016824881924623630630988) (lf 909804095509135372) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3277149) (lf 1062960569982451786) (lf 3277149) (lf 3277149)))) (node (node (node (lf 872488965) (lf 107212048171024) (lf 872488965) (lf 872488965)) (node (lf 8486322024707362447522) (lf 6420223628153316507676) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 133605092925651) (lf 114355585286180) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980599027) (lf 6979715092) (lf 16980599027) (lf 16980599027))) (node (node (lf 42333143932939) (lf 95668450983982) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941189333009) (lf 8855301938875533361192) (lf 26941189333009) (lf 26941189333009)) (node (lf 53332555817045) (lf 1062958376529264710) (lf 53332555817045) (lf 53332555817045)) (node (lf 3195139) (lf 990906273405468708) (lf 3195139) (lf 3195139))) (node (node (lf 10182981044251920580612) (lf 1117009268907638868) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 2072769) (lf 9298239979323086733370) (lf 2072769) (lf 2072769)) (node (lf 7852630117) (lf 882780298319101960) (lf 7852630117) (lf 7852630117)) (node (lf 3391803) (lf 1062960569982206000) (lf 3391803) (lf 3391803))) (node (node (lf 14832378013) (lf 864770299735310352) (lf 14832378013) (lf 14832378013)) (node (lf 12175256454401242972170) (lf 891817738707189768) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 1958123) (lf 8117333081340843999244) (lf 1958123) (lf 1958123)) (node (lf 3375473) (lf 1062970465587101788) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4764803079) (lf 1080971123154092056) (lf 4764803079) (lf 4764803079)) (node (lf 10920940892388331913224) (lf 8855220867485170778140) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 64327135158293) (lf 93464864096298) (lf 64327135158293) (lf 64327135158293)) (node (lf 14020102025498824900700) (lf 1062970465587003412) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1140973579) (lf 864791194952532022) (lf 1140973579) (lf 1140973579)) (node (lf 32439284424723) (lf 1080956277062631464) (lf 32439284424723) (lf 32439284424723)) (node (lf 68725718556701) (lf 129749620686943) (lf 68725718556701) (lf 68725718556701)) (node (lf 3490065) (lf 91262820941862) (lf 3490065) (lf 3490065))) (node (node (lf 14429642887) (lf 136352529055840) (lf 14429642887) (lf 14429642887)) (node (lf 1441222253865320480) (lf 1135012667535917120) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16577781959) (lf 891787499989942280) (lf 16577781959) (lf 16577781959)) (node (lf 3342661) (lf 129750157590576) (lf 3342661) (lf 3342661))) (node (node (lf 1319055) (lf 1080943082923098128) (lf 1319055) (lf 1319055)) (node (lf 51132727140421) (lf 765688908842614796) (lf 51132727140421) (lf 51132727140421)) (node (lf 111225898279994892218925104) (lf 1062926485121548300) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3473785))) (node (node (node (lf 1677795335) (lf 954870333855924252) (lf 1677795335) (lf 1677795335)) (node (lf 3288686629) (lf 9298113862040845713436) (lf 3288686629) (lf 3288686629)) (node (lf 14430134423) (lf 115461539381296) (lf 14430134423) (lf 14430134423)) (node (lf 974943) (lf 107756703318052) (lf 974943) (lf 974943))) (node (node (lf 82208726765350394861289480) (lf 107214866743354) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 2039991) (lf 9150449847353957941294) (lf 2039991) (lf 2039991)) (node (lf 778331) (lf 8707493781512778776584) (lf 778331) (lf 778331)) (node (lf 3359007) (lf 93465468076074) (lf 3359007) (lf 3359007))) (node (node (lf 1946378251) (lf 702640711807500304) (lf 1946378251) (lf 1946378251)) (node (lf 5167947781) (lf 1117024657037197388) (lf 5167947781) (lf 5167947781)) (node (lf 16040960235) (lf 1062924286635638792) (lf 16040960235) (lf 16040960235)) (node (lf 3162451) (lf 945863681672626244) (lf 3162451) (lf 3162451))) (node (node (lf 4362346513) (lf 8855193843688383250456) (lf 4362346513) (lf 4362346513)) (node (lf 16040730827) (lf 6375637012) (lf 16040730827) (lf 16040730827)) (node (lf 68727597867123) (lf 8117504218126684389388) (lf 68727597867123) (lf 68727597867123)) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 837759150552727568) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 1080947480969445400) (lf 30239724216359) (lf 30239724216359)) (node (lf 6510223377) (lf 105014500835364) (lf 6510223377) (lf 6510223377)) (node (lf 2039929) (lf 120952453365780) (lf 2039929) (lf 2039929))) (node (node (lf 2885804043) (lf 107213658783784) (lf 2885804043) (lf 2885804043)) (node (lf 131403384971431) (lf 7896026211044618059816) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510733439131) (lf 945863680263340100) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658034753) (lf 1062957271447273508) (lf 8658034753) (lf 8658034753))) (node (node (lf 1812111379) (lf 10939531340) (lf 1812111379) (lf 1812111379)) (node (lf 12550758555) (lf 100062001201206) (lf 12550758555) (lf 12550758555)) (node (lf 1892547) (lf 74774575611912) (lf 1892547) (lf 1892547)) (node (lf 3440943) (lf 990899676335603760) (lf 3440943) (lf 3440943))) (node (node (lf 51129237020685) (lf 8855220860888101011472) (lf 51129237020685) (lf 51129237020685)) (node (lf 5436399625) (lf 107764958093380) (lf 5436399625) (lf 5436399625)) (node (lf 1135039063399416036) (lf 76972793561100) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3408225) (lf 8707809073069113884752) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409392645) (lf 1135014318145765392) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 756690504405811228) (lf 1384489) (lf 1384489)) (node (lf 133605361377491) (lf 12818645028) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315739) (lf 945863679390810132) (lf 16846315739) (lf 16846315739))) (node (node (lf 5167521805) (lf 963877534318641198) (lf 5167521805) (lf 5167521805)) (node (lf 62125695688721) (lf 981877083783921704) (lf 62125695688721) (lf 62125695688721)) (node (lf 51133398294605) (lf 990902975072010314) (lf 51133398294605) (lf 51133398294605)) (node (lf 3293443) (lf 990907372917112868) (lf 3293443) (lf 3293443))) (node (node (lf 1677910035) (lf 1080981571400237142) (lf 1677910035) (lf 1677910035)) (node (lf 1564735) (lf 1080969471202000960) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 990866690986606600) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 114356189265968) (lf 3350935) (lf 3350935))) (node (node (lf 270359) (lf 954842291477512208) (lf 270359) (lf 270359)) (node (lf 15772377291) (lf 990866691188293640) (lf 15772377291) (lf 15772377291)) (node (lf 1958063) (lf 76969169780748) (lf 1958063) (lf 1958063)) (lf 3482023))) (node (node (node (lf 10134560903) (lf 1135014318682636312) (lf 10134560903) (lf 10134560903)) (node (lf 3959808043) (lf 864776895462899740) (lf 3959808043) (lf 3959808043)) (node (lf 64327135043605) (lf 936842187357421610) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304224653533) (lf 91262686642212) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3154239495) (lf 981891933365026870) (lf 3154239495) (lf 3154239495)) (node (lf 1499191) (lf 9298239969427482083368) (lf 1499191) (lf 1499191)) (node (lf 105181121531399715726983196) (lf 129750157590623) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3293461) (lf 91266444820518) (lf 3293461) (lf 3293461))) (node (node (lf 13745439023113) (lf 1135039060579942512) (lf 13745439023113) (lf 13745439023113)) (node (lf 2105537) (lf 981901273039798348) (lf 2105537) (lf 2105537)) (node (lf 8121032807) (lf 7748569334452799012872) (lf 8121032807) (lf 8121032807)) (node (lf 3424585) (lf 1062964968028782642) (lf 3424585) (lf 3424585))) (node (node (lf 1564827) (lf 9298239956233342550032) (lf 1564827) (lf 1564827)) (node (lf 51132727140365) (lf 882810539720867852) (lf 51132727140365) (lf 51132727140365)) (node (lf 140753663541484) (lf 8117450174931155845132) (lf 140753663541484) (lf 140753663541484)) (lf 3219847))) (node (node (node (lf 2751602697) (lf 1080971123422527516) (lf 2751602697) (lf 2751602697)) (node (lf 7315218469) (lf 1080949679992864796) (lf 7315218469) (lf 7315218469)) (node (lf 1108003719927611542) (lf 12818645040) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2105591) (lf 115454224236580) (lf 2105591) (lf 2105591))) (node (node (lf 82209907429036952849072136) (lf 1135014320964337722) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12282306713) (lf 1080959575597350958) (lf 12282306713) (lf 12282306713)) (node (lf 12986944728738600452128) (lf 74770012078088) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227941) (lf 882798992432857130) (lf 3227941) (lf 3227941))) (node (node (lf 3959644171) (lf 6420223621556246741008) (lf 3959644171) (lf 3959644171)) (node (lf 125908377182341) (lf 981901273442500692) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040943787) (lf 909804095509004300) (lf 16040943787) (lf 16040943787)) (node (lf 3293523) (lf 1062957271447568452) (lf 3293523) (lf 3293523))) (node (node (lf 10805813393) (lf 8855220865286147522584) (lf 10805813393) (lf 10805813393)) (node (lf 16040730767) (lf 12818202644) (lf 16040730767) (lf 16040730767)) (node (lf 13724918087124272316500) (lf 8117513225325939146764) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 95668450910254)))) (node (node (node (node (lf 1335431) (lf 878307490117713936) (lf 1335431) (lf 1335431)) (node (lf 30239724199943) (lf 9150539907251877609496) (lf 30239724199943) (lf 30239724199943)) (node (lf 16174948497) (lf 12818202660) (lf 16174948497) (lf 16174948497)) (node (lf 1693423836756623464) (lf 91262686642196) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 11476770955) (lf 1134999476013858856) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260750) (lf 837761896110571560) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003407855819) (lf 1062957277017636932) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050873) (lf 1062958370958917668) (lf 17249050873) (lf 17249050873))) (node (node (lf 5570453523) (lf 136352529055820) (lf 5570453523) (lf 5570453523)) (node (lf 1126004372998013082) (lf 1135007169977778230) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925283) (lf 8707610875103090622472) (lf 1925283) (lf 1925283)) (node (lf 3309875) (lf 936857579513495600) (lf 3309875) (lf 3309875))) (node (node (lf 10478164982626875817996) (lf 7084369458605781860368) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 7046995977) (lf 630578720997998600) (lf 7046995977) (lf 7046995977)) (node (lf 138554573168868) (lf 747674507178983436) (lf 138554573168868) (lf 138554573168868)) (node (lf 3514795) (lf 990906275016179792) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 783715955561054232) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 756690505747988508) (lf 26940786663433) (lf 26940786663433)) (node (lf 8929206032956583854226) (lf 12818743332) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2072701) (lf 1062958370958917652) (lf 2072701) (lf 2072701))) (node (node (lf 86321394720901) (lf 107214061436974) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362477585) (lf 1134999473396219944) (lf 4362477585) (lf 4362477585)) (node (lf 53332555767885) (lf 114362028032080) (lf 53332555767885) (lf 53332555767885)) (node (lf 3383707) (lf 120953259130916) (lf 3383707) (lf 3383707))) (node (node (lf 5838921751) (lf 119859854442586) (lf 5838921751) (lf 5838921751)) (node (lf 516143) (lf 8855392024062220468288) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 990866690986622984) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 115455700910128) (lf 3473729) (lf 3473729))) (node (node (lf 221199) (lf 1080943082922934288) (lf 221199) (lf 221199)) (node (lf 59928820162635) (lf 105012488208392) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129722499121) (lf 936825693676109836) (lf 62129722499121) (lf 62129722499121)) (lf 3277173))) (node (node (node (lf 13355835527) (lf 878297595318222876) (lf 13355835527) (lf 13355835527)) (node (lf 58827831894059) (lf 9298023790048298139676) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510330785989) (lf 107764957872176) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153060609606910172) (lf 93461709930532) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1187983) (lf 1135007172595253302) (lf 1187983) (lf 1187983)) (node (lf 11437512784544503480342) (lf 819750796135940142) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 139103053766813) (lf 630578717843881992) (lf 139103053766813) (lf 139103053766813)) (node (lf 3424537) (lf 8707854085975643488294) (lf 3424537) (lf 3424537))) (node (node (lf 10268893321) (lf 7084234350616960499728) (lf 10268893321) (lf 10268893321)) (node (lf 614467) (lf 1135023662652096588) (lf 614467) (lf 614467)) (node (lf 8121098345) (lf 8117513223126915891208) (lf 8121098345) (lf 8121098345)) (node (lf 3162443) (lf 7674737355146901635140) (lf 3162443) (lf 3162443))) (node (node (lf 1318945) (lf 702645111196188696) (lf 1318945) (lf 1318945)) (node (lf 59928551661581) (lf 936825694683004940) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990771) (lf 8707754992490189996044) (lf 1990771) (lf 1990771)) (lf 3441021))) (node (node (node (lf 84122371432581) (lf 783718705078321192) (lf 84122371432581) (lf 84122371432581)) (node (lf 7315267597) (lf 9298239962830412316700) (lf 7315267597) (lf 7315267597)) (node (lf 16644751572) (lf 12818743344) (lf 16644751572) (lf 16644751572)) (node (lf 2056431) (lf 7785021476) (lf 2056431) (lf 2056431))) (node (node (lf 114908697059465) (lf 954870336271843392) (lf 114908697059465) (lf 114908697059465)) (node (lf 2040001) (lf 8855419035764380090414) (lf 2040001) (lf 2040001)) (node (lf 843877) (lf 74774575480840) (lf 843877) (lf 843877)) (node (lf 3162407) (lf 8707800044979138199594) (lf 3162407) (lf 3162407))) (node (node (lf 10537361547) (lf 756683907336044560) (lf 10537361547) (lf 10537361547)) (node (lf 1026937276495052932) (lf 1080981565830070358) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941613) (lf 76972793430028) (lf 1941613) (lf 1941613)) (node (lf 3424599) (lf 990900777458040902) (lf 3424599) (lf 3424599))) (node (node (lf 864779649611399312) (lf 837753100017549336) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 114362766901390) (lf 108858027065364) (lf 114362766901390) (lf 114362766901390)) (node (lf 8121147447) (lf 990868890815528972) (lf 8121147447) (lf 8121147447)) (lf 119857706909763)))) (node (node (node (node (lf 1597579) (lf 963877532305375248) (lf 1597579) (lf 1597579)) (node (lf 96218610196615) (lf 1116976278525444120) (lf 96218610196615) (lf 96218610196615)) (node (lf 102158438020456222141603906) (lf 108858027065380) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389615723) (lf 111055640854548) (lf 8389615723) (lf 8389615723))) (node (node (lf 11476885643) (lf 837765199141748782) (lf 11476885643) (lf 11476885643)) (node (lf 4362477615) (lf 7822284270745919422504) (lf 4362477615) (lf 4362477615)) (node (lf 1126020867820241050) (lf 909835982755938374) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 17248952513) (lf 111057654333476) (lf 17248952513) (lf 17248952513))) (node (node (lf 15944596496403) (lf 116554675683363) (lf 15944596496403) (lf 15944596496403)) (node (lf 1532061) (lf 9150449853951027707962) (lf 1532061) (lf 1532061)) (node (lf 7315726437) (lf 8117333079141820743688) (lf 7315726437) (lf 7315726437)) (node (lf 3424567) (lf 1062958370958917680) (lf 3424567) (lf 3424567))) (node (node (lf 121506572230797) (lf 8855274904083629555728) (lf 121506572230797) (lf 121506572230797)) (node (lf 1477237857751433224) (lf 860280996443275272) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 16175194347) (lf 765688905822715916) (lf 16175194347) (lf 16175194347)) (node (lf 3309923) (lf 8707854110164899299410) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13221601413) (lf 89620398833688) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128485) (lf 6715398554930970476572) (lf 57727649128485) (lf 57727649128485)) (node (lf 64327672045651) (lf 882796792805621798) (lf 64327672045651) (lf 64327672045651)) (node (lf 114852675792889672658419804) (lf 1062963868517138452) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85771571798154) (lf 1116999921649516590) (lf 85771571798154) (lf 85771571798154)) (node (lf 62126769446953) (lf 963862685677174824) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332555702301) (lf 120953259155548) (lf 53332555702301) (lf 53332555702301)) (node (lf 3375377) (lf 7785480228) (lf 3375377) (lf 3375377))) (node (node (lf 14429659287) (lf 1135026965952036954) (lf 14429659287) (lf 14429659287)) (node (lf 1564847) (lf 8855419045659984740416) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 7674728314962298044424) (lf 7047274535) (lf 7047274535)) (node (lf 3178821) (lf 1062970465587003440) (lf 3178821) (lf 3178821))) (node (node (lf 516111) (lf 8855391997673941401616) (lf 516111) (lf 516111)) (node (lf 42336231399437) (lf 105012755988492) (lf 42336231399437) (lf 42336231399437)) (node (lf 111225898279995991999184944) (lf 1062926485121531916) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3375481))) (node (node (node (lf 7305658333200028598407) (lf 878304192388087836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053944579064422562) (lf 1080949679992700956) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12618104422856248672278) (lf 111057050353712) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1056863) (lf 945849385739436068) (lf 1056863) (lf 1056863))) (node (node (lf 1171591) (lf 102265520750650) (lf 1171591) (lf 1171591)) (node (lf 1107989974220062870) (lf 864786791067549742) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 138553297944732) (lf 7674476113383164837896) (lf 138553297944732) (lf 138553297944732)) (node (lf 3391773) (lf 882798990016774186) (lf 3391773) (lf 3391773))) (node (node (lf 1319065) (lf 9150269686876188377104) (lf 1319065) (lf 1319065)) (node (lf 1663171) (lf 1135026961187029068) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 8707854069482969071624) (lf 1925227) (lf 1925227)) (node (lf 3342667) (lf 8117477227315245695044) (lf 3342667) (lf 3342667))) (node (node (lf 6509830173) (lf 6420223625954293252120) (lf 6509830173) (lf 6509830173)) (node (lf 100344827939109294114947084) (lf 76972794044428) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7718199347) (lf 909804097522712588) (lf 7718199347) (lf 7718199347)) (lf 3359103))) (node (node (node (lf 684626317392527492) (lf 864783491727163427) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1351139264657915916) (lf 7084333443002902364200) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 16644751512) (lf 108864469516338) (lf 16644751512) (lf 16644751512)) (node (lf 1153058960071049406) (lf 6979731492) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 114909770817673) (lf 1080971125838446656) (lf 114909770817673) (lf 114909770817673)) (node (lf 12953395353) (lf 9298239972726016966702) (lf 12953395353) (lf 12953395353)) (node (lf 106994141370981130044981282) (lf 882780298319003656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424553) (lf 107756703334448) (lf 3424553) (lf 3424553))) (node (node (lf 14698111123) (lf 9150341744470226436112) (lf 14698111123) (lf 14698111123)) (node (lf 12027736550504384708614) (lf 1135026961187078234) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8389533805) (lf 765688905285795852) (lf 8389533805) (lf 8389533805)) (node (lf 3490139) (lf 8707809069770579001418) (lf 3490139) (lf 3490139))) (node (node (lf 352291) (lf 8043645190834743672856) (lf 352291) (lf 352291)) (node (lf 1712209) (lf 115461539381268) (lf 1712209) (lf 1712209)) (node (lf 16712130775) (lf 76973599424524) (lf 16712130775) (lf 16712130775)) (lf 734172510832263184))))))
set_option maxRecDepth 524288 in
private def p27426 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x41023e6c3c5202d18a63148ff886630cc480647c586a640523dec03720251ebe0fd8ff08f2f00ec7f0478b806e3fca145c33705150eb61ab83ac8eff079c7e144f389ca13ca16bc33505ad086e0fe821a85130cdc14443a986ae0ea2105c1fb04150b3610082cc8e7b0cc47d7434786620d1a1a2c33106890d0e198834286db0d4c1b6442186b210821bfc35506fd107e1ac841e8917139c24546e78e7a1b9a39dc73d0e751cb639e872c8e471cf439147038e7a1c0a364c73d0d9107063cb81c08dc71e5c37147638f2e1d8a3a9c7970efd1b1e3cb86c68e5f1e5c3a946db8f2e1b6a003c72f000d1bd639786f48d7b1cbc35e47198e5e1c62357c78b0d5d1e263c587888d771e2c35d476f8f161dba3d6c7af0f591d463d787508e131ebc38447018f5e1c023b9c7c50ee51dde3e287768e9f1f143a747b78faa1f4a3bec7d50ef91d863ea87608e4f1f5439347078faa1c1a3cec7e10f391ace3f086b28ef71f843bd47258fc21c9238dc7e10e351e963d287b68f0f1e943c347858f7a1e123acc7bd0eb11c4e3de87128ecb1f3c3b2479b8f9a1e6a351c7cd0d451d9e3e687668cd71f9433547a18fce19aa3cfc7e30cd51e763ef866a89ff1e7427f479b8f3613fa375c7a109fd1ba63cf84fe83831ba40e046e78dd60702359c6e70381001e35980068d5f1abc00346ab8d56001a354c6a9000d1a9e35380068d471a8c003430b86660c2a186c33306191226273848888bf13a422f446189d211821d3c357074d0eae1ab83aa874b0d5c1d2442386b2108a82ec4e509e113b627284ec89df1394277504383d6410a1bbc35b06ed40961019024a0530814814500b83d2402a1a5c69506953ff61af8ffc9fbb0d4c7ee4fcf867e3f3a82dc03f0b2d3f1e26b8fc6852b0cfc14a429b867e0a6a12ec20504b90986102826084bf081412f437386b60dca1b8c35b06e10b7e19e82de88630d84218431786760c5a115c2030455089e1018226845b080c1164263840a098a21cc361087110ce1b08432844b080c112438586ba0e12132c20504c90ec61af83b0886f0d8421b5021840a408282cc5a50ba5415e0848055045141560a890538f221b5e3e286d6a0a3093c72b4297844a08ac2a282968dff1f1437f47798f2e1de238fc7c50e3d413e2d285cea09b07c4084504b8d9e1ee2824c5890b16146a823c1830ba9411606e80d90045410e272869509e1410615982b5135140fe19f80d51f9d40f62238f64a06f03440ea47758d1a13a481b841d0ef61df43f087d50f1a1dd427881af08bd40ee34684bb206240e60ef8799032a1b9639e86e4a05707ac815503782e6189420e848889eb139427a4377807a0dda81ac5a10b3e146a819c7910f871f143e1503189ca077c25d84f0a05f39247b684451f4140b678a8e2b088a3cea815c4e50d2a13c47fd8348a0530d7c2ba851aa04f408c812c0510455408e2a485450cfd0b2e10082ca9ff31a647fc443586c210d2810c5750146098a14cc33f0531407e2d685a90a3540764ed80ab12bd406e80d901d1b9e0ef46fc501da03640741dd8dd2a03b0f0480dcde11bba0f4c6e6501996ba2da42558b60a02f0f0c1df8f6aa02b14a41b647458f161d12367c78b0d9d404e1a983d5031e3f747f987470da31cbc36847d18a961f42808c7d30faa1ea2807c59b0afe170a806c689068d402e2728691082613ca38ac7cd0e29042e2bf858116c9041608581c702090b5619a82d486970cc41a55009828a008c0ba81d4a00f1cc4385c7e10e1540160e481d30205064e27284f30326400e3c786df8faa1b7a800c6290c4e146a061c0d5021102fe05f800b018508a610182288fa3080c3e84fff8b360aa42e24fcb81c23f2a7fec09907613fee39c87958f2e1e521a5c1eb06953fe62cf867e9fef0cec319867e9feb03540fa81009fe7113c08881289fe314941054fef831213827f6c1fb0dda082a7f5c6990cad3fa632a81409fcf19541964fe58c7a11342f84fe3861e07527f0c1a30eaf03e405c473f8eae1f3439f4fdf8eae1f343764375803e002c1ba4fdd8a5a00dc227836c9fb7111c08981289fb3077c0e084f10dce1f843c64fd786b2176408984229fab04a47e9c6f10d9b1e943664fd182a6185c36d87970f913f3e2d282989f9b0cd409885f705ae185c38d87e10f7d1756315849e810f021c13a827319cd021e66982771a1902160438009010917462e886710ba93f2e2d783f89f930cfc14b476d8b5e0ff23aec05b00451d363c5874c8e931f343ab46a58d4a1d22356c6ad0ed91be63e786f885270cfc14946b18d621d7237bc35b06ed1b163e686f68b2f0d6c1ba45938f26051e3d786c4828b050c0a380228283165c2818592827705140a08022827304ec09c80229f8f18ac7e2c17b093d3f0e06582ab01dd1f4602e822a837f06fc0db8623061a190c35bc7250fc21f421a4c33106911ad62cd84070d22139c06581e909e61e343c986b70d6a1dec36287ad091603b41e285c29f8301d403c80229f7f02ac0734fbd9b56367413c8ee89b5709d413982671b553eee6c08e7504e2395a7dccec11cee09dc6c94fb784f209d46e04fb59f6a23fc40b82af11493ed67da88bb055620a27dac2ad058620227d9c05500b20752013cfb11f66009c0158d689f673ec4675803119a13ec6014802f006a334a7d7c1eb068d) (q (ReplayFast.packedGroup 6 0x473623191cb80a60e128e4c46308f130f632a81a9065930ee31b84e2981f062461e4bc3981e30ec60791c523862f0a61ec637065930ee61d82671879471e20b8108a38b0cec19f91c0a3870cec19f90dca37346e410551c1812e09728dfc1271fa61eba8dec035024e3f4c10551bb8bbe045c21051b98bde310e3d286f09787310c13c8bc2a36f00f42cb51b58bb617ba8d9c5930bf146c619e833f235f0144112512d8b3644b28d6c4171fc946ae19986230f3946a638d8730a34f08141018294a34b1a742e751a3881e265a8d0c6230c851ad615786b4a33f02b40ed8196a33b166c20882af0b89466e35684fea33319bc33d85cea32f17d409984608ebb075408c875ca2530614319849e82ef1a1c89440d181a2034c011417582ee05d4039c07700e6008a846d08d0691029e0538167032d461e34a85f983d2103c27a41378bf204dc16b515f849e43822d6c33901aa16b48c38293064a0bcc8af51958982065a8c9c133232317d422f47298e3e1ca28c7cf1d07163c428c6cf431ac608f475e49eb93d615fc4f3518b9cea34cc1208f42a22f05a488b51898c4642928c3c325230d1c8e27a91830e461e628c3c2e105e616b404b80d5063216a4131850b04560024060518583be05ac2569087a10e41728a2c1df228916b617985aca30704c42fb82d6a303460413c82771ce546066de82751b1d45fe75e8f4304e637f2085c10b170616145b0517d8aae2b1a8bdc55715a145e60a4846ea2ef1884852517583ca054a8b9c5f50c2945c609891608237406c3e68f5f07ae3e0a08cc11b023207528b7c623214d45b654c8acf21c228e28b5c42508fd29b625e84bf095229b28b4c03d010542ae0b590aaa2cf09dc75c516585ea1202533c4bd097e12dc53345ad81aa3fd42d6831905ea0b848b2829900a2409428582630016020a8b2c0d5051e16a48b1c00b0026020a8b0c68d20a7079482945ad9f920a4c2d682f305c240928afc2e122bb0a5c8adc009002603020bcc33b02f207528acc66d0ba5455e03690f8a2ab16bc07083faa2a709b460950ad849e42b28a8c097229f15b41305007a00e0a2a8a6c3ff0ba1452e392830c8e0b093c13e87050e121c2c39b828b0cba0d228a4c401081e26e28a3c2b3015636028a2c1690c4a12b48a1c30d222f445c0cb47e7899215f434281df080e438c3f390a4a283438c89fc59301d944f61c283fca27707a4860d0c101dd44e601d80b8a24b16bc892513780da054a89ac57304c544ce20c8f30a26306d4186512f8c42190a896c2af0b8529c68968a7109922d8a896c4c1097a2982895cff300fd44a682e90130c8110e621c845aa14b1a1c852512786c20d7c24e512581c20a62891c1b901dd44867e5902120c1447e0bf81d4a23b19b4338911b894244660e683f88dcb1b940cb51178dc61caa3eec1690c461f740cb47e78f26198c3f35115808a14fc7f851138dca1902888c1cd094141860709060a21f404c82e510d839a0422885c03d06e544261ff8104a20f06d40cb508583d64212882c7770f21440e1a481970dc61ce2880c17502ee3f0287fc0b7201143f60ba8177004543ee2298480a1f304c40a946c98ab601bc36450f78d1242ca87acdbb1b620eec6da50f3877e3c4a878c6030cfd43be35886e8a1db014c03f50eba1d60f541e18f08a1d73c3c1df8f22a1d31a241a450e7828e1e4c27750e581960aac07650e389821a1c27950e182d2437e311830ca1bb15b412f4da584e6369286dc1eb0d2a13d286cc68921a9435e34f85d2a1ab0d24869c64321a31edc39950b383ce0adc05790b28ea31d443c950cf849e0c32866c06d01dd432e0f4806d20a713d48298152a19300fc1b950b18d2642c22d4c293053216a413150c782d243160cb86df0f1e13ba861c6f50e8d43062c984f4a0d70d1c8358152a17f18cc25150bd8946128421284e2a17717e409b8460a17301ec85bc1f1020142d66c48da504ce36da859c349211a03b2858d095215f41bc2e147dd8c861b9637287dca15b05cc855c625061942a60288228a14f1a1c25e8585214b405427950a38a660dc2850c1610109427e0998152a13b05ec250509b8a960e12081c1cd020542660b584b509171884245509783da06aa834c1b704da0c323efd06d0b85171e31187df0b36093c3d3870b0e4a41a414545c18b8e19742e0509583ba4242844d08921271ce43ca84f4a1231a4c1a4508f849e0a2a846c6c70e71422e06a8fc8a1131a541a45087a006065a831c0d520c5421634a834921073fec279508182d2065a83fcf0f079636ea83ec03b20f702640605079879236c283bc197200613ca83ac6e3032d41ce31584a0a0e319641a4506f8e761eca836d06509e941ae36d8738a0d306dc18650679fe60202832c7950f61418e2d28fc8a0c316bc7e446c981de1b242e2505f8d5a1d0a820c7a50d55409e3108488a02340443215017a0ba405632190138f6e1e3a807c23b1ce5403639c879520853fe63ce878c9fe7013402781d49fe31abc37446c98d921eca7f2c5a307f53f862d185d29fb31a1c7e1c4c120b93efe2218e1c9f5f33ac2238d0e8fcf1eb42e147e58b4a0a52396c72d0f311f8e2728fd88d6b12a435a429784060a5a3bac5f50ee91f8610190268327077c0c944f18d1a13c23efc685201d1f562938fe48fa7076c7df47cf8562) (ReplayFast.packedGroup 6 0x82c3768767084211741c283911bb12b6e17d84808df3147456d8ec11ace2eec7a946a78df21a9a5ddc241022600942ef91bf0416053437687671747108422e847896070e647ce4adb95b609e46874adb8732009413c8ead15b60f1475183e507223a6256dc3991d5a044c1ac890507223a641f28ea3011a15841d4875f0da2001c033812695ab0f141d4437b89f20dec29bcfad1d7e09e46ff437b8226140c28e8501004a002c004837b1d7a358c6fe8ad50bb2044c012800b00121084211845d09060e141d88f791f0e011c04688ac86f7176408985030a3a14041ac85371b1e33940fd8ad50842108c22e8483070a0ec46ea8ddf06f611dc307856123d213fa56ac7710da21bd40938071041522b60fd85d902260d6435180070d961ed43b8855f824e17bc210814d0abd1d1622e847c8a6f09e468585d9022614dc21087710ece1b443da8fdb0be21f540c4863709c63ada29bc2790bb2044c1ac845d070a3a540238745120a0dec29b842309060ec474f808d0ac23fc229bc7710ece1b443da81270bde053429b474582260f1474f83b1090611e4211814d0df71dc42b1c6d1024d157e22e85378c1e11f227cce4b1c2209e46bb443388ba11da197c60b22f1095638986fa843309541054215865e085421d8219179a2eec5f185db022219e48fd843284330cbc10c8215087647cc2b191c523e2044433c85db086608c411a8c6e86770cec19c8c3c8433085421d832f18f62fc408886791936176c8f28432842b085410c8bf0850b14bc2ed820b0596095638a86ec84330cbc10c8bcf19364714625844d192206a42268c9106760ce4196865504de325a10ccbcf050a31ec5e78219238a312c088833b067e2b6c1648c9b0a5e0cfc456833b15b600d433c8433042709541298212850b471462582850cf110ce01a852f0e8a082a10cd1c5189619e419e833f050a2b5210ac32f04322eec2198be3179a044429880390cf2176c3a291fb0415084e0fe8213042a3fc2219c44f17c5086610c843317de113c642443384322c0c5d184330896301a219c21916062e8c219844f199110ce33c8c03181a10cc1188bea8867110c5ff8531007219e4105855f0dda13e429b85410e922fd42318385002a10cc241848d17f202441d64ba38cf208d429f8ba317ca300c606855f8a6200e41a9867903fa176c221820b17fe1bb43cd855f0aca473c5fc4be5889230325d1c44b089e2e8c0d48cc2976f07748814ba386720cec1968cc30caa09bc6664b03a38a2fa42278c528433471410c8be9238a31240888531007219e462985db0e8a082c1188c448e8b0cec19c86f30de21b3c3d28129181e17c210cc2190ac7320c1cb839307122e8c6408c7f061300ec07d805305a7058403f42198a6200e41a9867903fa2c0c0888219046a14fc8df820b029a1bb437986f10e2a1b3c3a287a502520db41cb818903b20e4c16985db0be217bc3cd82cd09921a0c2b187dc85a72edc65b91d684332c0c10c826718ed0866088853100720d4c33c81fd06760cfc2ed82d3041608641098215041e2b6c12982551fe10b4e2ed81110dda1bcc37887150d9e1d143d282cb059a1e2c093836d0be217bc169830903b2132434181970c2e1f0c3704b0384ce2faa10cc33b067a0cfc581824f15a9085e08b85df0845022633c81fd06760cfc10c82170dd61a8c2af808904c92efe2b5859497370b3438c86ea971b1a3c1a4432f9832305c5df920106760ce45f28c37022200dc2ed8b8d0f721b3c0948189065e0cb25c6c52d006e0cec19c85f10c6e0cb40c481a9025230ac366874306da0f1c1dd8c25184230bc1c49202865f30dc2ed852d006e04441a98bbf171a19e419786370be247143da87b90f76304438a86cf0e8a0b2c1668129024e0db4098830903b202fc04786b30dba065c1e383bb184a308407d8b9b0716480e1f28c1c811f07f40478049000d48065f2844f186d47fe2428422a3fb1d147ee51fb84622f228fcc0130179475e01d91d6a3ef003400d80baa3eb062405f51f397d647141338be8a3e331dc1338c52a3df006c06051e58462315a2ebc5d70bdd32de5db80fb196d0a161428c56a3bf12141d551db85420adc5724c878226049a628c60f0bdd2f0e19d833d067e2e9e12f91db04b919e633c8bc3190e47945d38c6f2386099c6284ca78a1616325d3cbc30cf2479464391ef072e329c8ef8ba6a3df19e48e18c4b04ce315a8f6c5010a1616428f2d1df1832479461751e98f4a17ba8f3c50b0b29329e12491b0990f321c6538c2e998b002405e4ca7998a09d46374c87990e479c6538c9704ea315a653d1df23d20e2465351e9a3be2e9c19e833f00a208b428591e8a3d70e2462d4ba787122e9a8f4c33b067e09d4137825f1889479e8ef8c1923cb0e2460e4c87a3be0e441cb8c86a3c715d4051826497671bd43d74b9f80561eba33ccbc323be19e4299833f067a140411680510676140c0098265173e2ecc1c88c1d194e09bc6264bb3985e33141378c50973f2ecc5cd826f173d478600485968cf32f0c8ef867d03a60cf419f859706e200240058679045a142c1d883fc8d6b05cc31286b4a37f04448df46798cf2073c22a8459093d477e19e833f23bb152c02e822ca3b7142c009822ca3b315ac7fe51d780fe475600980baa3a7183c24051d188c60e128e7c48d1ff9))) (q (q (ReplayFast.packedGroup 6 0x30f227bc4f709f6153c2a991b89887310c1054b9b83f62e6c3cd80031fd932461249024990b144c28285949907025c1304745887a0eec3a245ed8c7a17b2640c117059931fe2fb879c98f715b41314c53a01a0d22628c16108fd312e22c84dc98931b4c0a94c3d849230de0288082986741942e14c2f8bb22fd47ed46ab8d5a1aaa354c6a90eb20df2615d0330c2d30962ed85f0875704cc0f2868720aa4172000c3bd0ac21dac35687590e860eac00087c4984301143514c198ac20f0424283a4982f14048f34c0f8a66416a606c3bf06d9301e299874788b20dc21bbc45506ed158e2b187469807314423f4bff8656136a5fcc7c30c2d2fd682585f097e341942e24bef801214042cb4be58d0e191a5f1c5f502661a3c1a487350dae1ddc3e18153174711841c88616973f1a2431090d4969f43ac87a4ad580ba426a278c4e5097217ac27890330c29040e0e18102843322b456a8ba3043200f467581130bb210ec012800b173e340c1d8848308461dc43688b4e973f00f4675843b004a2e7a5a7cfdb031e2d3a10cc02517c62b5429788ad08762fbc5d185d9011e00f4005827904da2f9413c852f0bb2063c10c81290b2a1b3c31b87b90be12f9621d8bf117ca098c18382cd0e2a1ed42f886370b2a11646af4bf188b234da5f7c03d04e633ba5f1c03d0226045c6784ba3807a2e8c675827919ea09b42b68cec974722b45d1843b007a00945f18279007a09b41398d33007a15b468c4be9811a0f0c8ef4be39a062e7e5cf8b4e97472e8c01e856b0aea2f8a5f2c4591a3d2f8e13c8bcd84da348a5d1c03d0aea15ac686827119f52d3e22c8d0895ab00f46878ad504f2359a56ac03d15aa3534456843b001615ac1d88483169e1d9c10b8d3a969f22b401e8cf702260094365843b169e04a256ac03d19ee22b421d802515aa2e7e0468113031e0f0c24281290d961d243b383ab09fb13f42114b4f831e2b5622c8d60920b1d9c365476f8ede1c5a456c08f06e11f8e315849a8e8b12145a7471d8ada165237cc32104c51ba62b685908a6f181c28d44ff84c210ce28582288433111c2ec8113031e3f6c36587670846120c242826d1a96348c093c5750761023e01f803d001614cc1b7808f024e111c10c8d671f5e09e467442198016009409384470a6e10cc70084470a3a364c1208503022609bc6d68263060e08646e444338016049c22384331f7113e61218e768867002c0938279086508662ef8219059910ce22382731e8d049e09384f886f712042bd81bf8d3a19fa093c1bf024d057e0af815903a906fe28181bf086613fc13c8e090732382c1f2837a8d9b136c0bd84e28d63136c271861182f6128a2bdc4810bfe11e227fce39072238dc1f283991c7d10ce27f8e4d1c2617642a886ed0e2a10cc2b28e1b1c5a045c166830704c510ce2a886ed0e9210fc723808d075a120c219455184822e7a27fc27904ee380a1bdc3911c0d06fe6bc85511ad1023e281851d0a020094005800906b20dec0478127037e35e46b48d7b03f6176427f86ed0ece15ec6b785610f3614f46b6838508ba107c2418485086635d22bdc3b10906107c1c8845d070a35b22a8c2751ad513fe12087ae837f140c28e850109fe393470981bf072238da0dfc2410bb20e1422e87af0aa21bb471c8767037e0ec22a8c08d048217643d786ed0de21d243b387a50af6107c1e184830aa115ee2ec83a7090612142a8ce4709b618dc2f844ff8a3a14041ac839904f2385470585d90722381c1c283e508ba38242b083c506fa24143ad86b10f4a1ab4374841f0a9e120c24285ed1c1e18dc26d443389b60cac26e437d811a158456a41bf8906107a093ccf519d609e4668408f8a06147428080250016002408986f90bb2023c0938d0d19a606fc3b887670da21ed468685d91fb617c43ea81890c6e138c68441bf86b21084211845d09060e141d88d011a0614f40468561078a24141be8ff0824f1764089835903f6049c67381bf0842108c22e8483070a0ec466d8cdd0a7a158424284ff19c61e9436685f11fb618dc7f741bf83f61dc435687670dea1ed43d785f10bde15442bd84fe824f176409387710ece1bd43da818d8f5e062e2ae85ee824f09e42ec81130842108c22e8483070a0ec46a48d4b011a0df4456408f8bb2044c28e850117462f342ec81130a3a140404786cf0ede3f6c0c4818f07222f8a047c7b90bb217bc307808f0d961d9c219408f8f7217642f786110c1e023c2f886390c6e1f5408983591fb6049c0c4818b029a053c0df86ad031a138c73e418d8e2e0804165818d059906fe3a28420831b157419a86830dfa063429f8045043613fc35580cd0af21f8c5a8418d85ae1c7439382710619023e2ec811306b230d46198e8117ca0b2c1668be90f7217c42f786830c46183c30884330ee21b447ed8127031a062c0c7814f0c861f5c3ed871f038206fc04782d697d31764089876f084211741c28bce97cb176438b87150ede1ed42f7860f08652f8e210842308ba120c1c284dd1d2510ce2ec8113086610825e7c3911d2d2f36120820b0dda1bcc37887670d9e1e942af4ba39746090c1208d80974717640898ba3024e1b2c36687670de210843d7845d070a2eee1c88d84974705342ec811317461d9c3da91d30bdd1be6089851d0a02009400486f91b2633a41208dc90bbe) (ReplayFast.packedGroup 6 0x254908522385d2488c9035239813202f2911c50324460bfc91c912b1ee60e341c9925700a601fc01e92591d1d490e01e807ea25743a401d921121d219f401d87972255481e17492532486481c92a525d9d1e36441df8ea0a40f481c1f5867b02c2120423f853522d21154027846ea4b70a8c15a85571511440e92b8f730712440c92cc2771b05481e33b867105da1f8418180fb1ee603dc07f83ff0a0619dc29a920722d2004c1f382612216490422c845519e2126c92c829d04722bbc57f85851ca949664f38acf21aa2b1c56181e51fa9495e6c282771d2d495692982e9248603dc07f900d240f14d401e8553240d489e72a82771af945fe91382bb05460ad44b747cfa2fe1f3c15c82bb12e9494e174924324960d3406b810700760d3433e816124a3020c927d2091fe5483e01d920ea49b00ec904520f81aa0d349079206a49716bc8065243a1420ba291cd22d2472488404b831b227148fe1c98d82a4433aac13b8d88a43b0ae4151921ca40b15fc599500da4420ae415182b514fd0ba6174900d2496490c1f58503247e481464182771ee62eec04352438496490c925c24b0a0216bc06b85352426492602e924785c608b2921c3eb051e48d28d6c185062d403680682e90a06491c1a691ad239e490c174900d0b5a491a91dd23b1d79491e2d79221a4422a9c14f8a86a48b01741144cf999f208e4685520d80b24832914c3971d1d403690182e90a0648a41a691ad201a490e641923ea01b0ba4914834d235a403428191771a06025c18d8535247b00fc060522f8afe160455b522985720a8c15a85af14fd4036921920285d348f4917922907d616bc12585030a02476c1749235201a08b2914d23d2451490e819923f87d648d691a920504d639841c88e5aa47b48bc15182bb0a0219f491e834d247e0c04174824b07d616bc116899107de4814004801300b2155c8c0921103a949067b985b51cc7398c1348d90a47f0ad415182bb0b5e25ba91ec2b505460aec15c8975130e092c1f5828f240a16d491dc26b1cc148e6755922d04ee340c6c45237864a02fa91acd0d246709ac67d522fa4460bcc917523184ee09ac6bf522fa40648a28d4c68f03c646a2916ceab04d63972911d203244548ae0f191f0a3f717dc2784293839a47ec14952298b5e489e913897d053a263a913c2a105662a1a912c05b08d60e128c2cb43053e2be257bcae5148e2bdc34a9184a3b7476c4d4829f131d488e91189a9053e16bc4c75223856e0a842d78ae4a4430ac414e8ae4a43f2b1c8498aa6a2ff45fc3e7897ca43b160456f521b80a2013c16f52198d1a485e0f284f4a3ab00248ea5215a4123722909c10502120fdc0f78e4aa2073af48818e96a423067405c52078cfa45dc908808302aa075404f9206a42319f400992071fe5483e33b86710fc201441758082a40f481c8bb520d85b208aa901d20d0b6e480a906cebd0b763aaa905c4592191482604a819d0181481e18785a8a40b3af45e78d0ca40716d475450e9801643a2900c14908fd46a68c191a9068d47fe22a832ea3fb119c0ea47518ea213d28fdc30f013e16a28f9c68d237147c61a38bf997f21cd28f4c1e32125479e0f591b8a3cb07ac84951ada35a477e0e88100a39f035c0844f5d87220e5c7ae51c5a0863fec39e50938d2a424c39e4ff98c4a3fe28dfc1a9017d46e661584f4a35b19f48728dc8a32b17dc30b517f856e0acc55351798d1617dc3d5c5bd0c2e1f0c3d5517781aa0a4a8b9c7930f5a16f28acd1fd0e2d455e5a4829f15f944fe15c82a315cd440e1c48e8ea1eb03540f781089d0b43d474283c51b0543d61eb83bd1b0d43ae04b80bca1d3004c03f50e58386073408050e381f600ec05e50d59566161456750cb8266414a84dc5db02220b32819c5030a0240ca832c1ef0201412e08882caa0670a3c114900d80260982617c447185d1c1614f87049fdf19dc8ac44f7807213da2f6c5270bd913c634184f09fab12ac8bb4faf806a46fa7b9d18122fd3d8e0ef91949eb707848ab4f57881e432a3f0d1b10fc139361508e4c9af7077c6bd4d4b83d2352a676c4ad19d93d4e01a820a981b00cc6064cc38882330a751c1e721c93a7e0ee90e89d33077c871473d8d2a1cf2749c0d723593a06179832c9cfb070c0e681069c9b0a744014e4b807e41ea666c447199938de24683b09c5b16a412e4d4789aa351a70dc5f705a9376604b80931f91351e2128fc49a8b19ec33b85e52069015e02b81d4936f3514207840d080226da6a2cd45138e100c4da4d45882210145b04d3f83de034c0ea4d3d9a7a34fc6ec83911a8d34fe69e8d451a7e0e346a04d3d9a7a376470d8d469a7b351469e4e1b9bb20e647ab4d479a8e3d8a6ecc3951bb138260888c9a9c0f14fc10d4dd9872e0e2c7b94d4787320e3c7ad4d459a8e354c1c48d449a8f0e4c1c38d469b93035c0ea4d7b895a41726b6c7850ed535a60f581e3143d358657d80cb139135362d3851a9a970abc0658413227e402a69dc57f0d0a170a69bc2b92129347e05084930761340e04b826299e319c433b865699db05ac675c1df032d33a6346917299a31cec1a54ccd806a30ba165c5db059533262558a129987044c8ff4cb78ece108264dc0351faa082a5f4c68d230913f624284fd17d1325e19580be8317113c0c54c3d888e17ba2a9c161007a)) (q (ReplayFast.packedGroup 6 0xac4542510fa21e468294dc29f15494a6622984a2a0af11fc82b84809a2b08fc1188d14a52f1a1c82952958226326a949c45508dd0e7e2ae839ea0af10941974e53a152415a3cfc62325121e7a11bc243046e08f47294d2384ce348a6d5c7b7225d0fbe6d583eea523269c947c29f131925564aa829f12ad4276090819889af135c84e4a7f8d1a13d24b7ca7f12de0ac414e898692df29fc4b7829f12e929fe15982b7054229fa946c14905bd2f960ec86830982443c5f249ef93de0a744f349df856a0a8c4ef5285a50a28e2945cacf0566273a944c1310dae1f0c0a9824323294a1e030824aa50b0acc4b552838566271a913c2b5244d4a06801905ca4ff1a34566527d959a0acc4e64af784d2360a12ac25515ee49a6193814084d710341354af795ee492a911c95d056e280a57bcaf7244616bc8ed807b1de5488e2d792692446461414f91e908022bba934c2fb24462d0c5a48af700c20b8c585926922e149de0f78dc8a4d31004597525789824712911d223249549561b284c51b9d488e92a8af704aa0bec03d85770b5e484e90992229a833a3411e8d40a2e702c425f90809a0b45cc121823f1a0948560988e1aa103077c84051739d5208f46a95083897e2d9a39ec69521061cf2391c68d03ca1c8a865c69109e940ce34884ec8f571a2c3d54fcd824249a257bc5af15ed3a2e2ab8fcc95ef40348ed90cb0a0209541258af70a6615dc779917307fe0fac0a09033230a3a2c116805905f619ec23f848108de109419591e514a62d2459f8b2f01622fa2745c67b05e20b6423f848124ae11bc21291e5167e2cbc2548d091d6e0e5c7454e83872e0e447414e879a0a3a1c1cb8ea8a4270a8c15c927d25022b8a865c5010496432c57bc0d70cfa0bbc0f88af72171432e13982670496140c28090cb020a0fac93982610026491a865cef30a0209542bb9033230a09cc125867d22e60ffc1f580fd23ca2bdc33e867b05e20b645a4847f090237242378425033a432a8b9d213049540ce2cc82a305722b8c0f2840d22e60bec93e4af7845a002402c921484d7155c8b942558b5e142412a903304d601ec57b927585e63bce779922385460ae44f64ef394060a7c4f7429385260752135d2850a1209ac12a824b04ea099c7794f7980720db257bc5af15ed3bce1478f7895ef142412a82f30a12095494280612066140c06b927f04d6099c13a867d1de636ac12f826103022bdc1ff80ff03aa4614096916124ea0bec5a44af78a1209ac12a903304ea099c2818501250a3bcc6d58261014609cc12f818100ea035c33b81071bd60fdc0f78385230a100423184a315ee0a7c5974ef380f201d406b85090a0e140c280867d0cee19c407d80f919064a0c77e838d1de6488c93b8385244a195c7e090091b9205f474052858a1209ac139826704ea40cc2818f79190604141f58dd69ef3348c77e83911ef23bcc1f58ef6a4ff142412a82f324fd4a0e07d8c831ded49fe94185af24fd45e65a2917916114a0e284825505f61424135825505e609d494085af24f94a060f28599081a45ca93fc2b905462b8a93ec2b90546155c57351738d2245cc27a527b8d2a414a93bc0d724ed49e6348840d20a549de04a80991b9248941fb52758d2a1d328b5d16b090149b62a0837ea4930ef43e252138a02492406b92131a7940ce13590330a0616bc6d5926d23b549ce66a8da3072236a2938c45506e53f363458fcca4d700e4105525b802a01fa903cdfd24d6374a6ebcdfd19ce0e446eb5033a46e49527bcc3991df93b166b18f6f07163de26cdc1e909ea03a62c980e884ab09ac9038ec52496496c13982751b5640cc6cd823103ea0ba41f58dd7009615041a080e30a060954141926d8632097a12ac2550435496e17b8f730b5a496a907c1dd06611df63be87329d8b481c135827504ce492c9388231047a49b490785030a02320c8548ec4a4e3492c903826b04ce09d42819273158e2acc2d68c8324e203ec2008ef6a4e307d493891cea4e709ac1338275240e140c15185af19062a1454084071dee03ec938c3eb24df49bc69146e582d61b94897526f9de60e4477e526d9a4640cc68b4199833206b40cd526b8712375a934c169207506560da8194a4cf130474c90030335499615a82bb12c1498e2d79244a4c31034596525f88ba11fa92bc48108fe114c23752558b5e476a929c2b9057626aa920c17d1f8148c634781310e9948a6347874ca44f25fc15d8acca40f16bc8bf51dba3b60ae415d82a3130d432e5298be9167d398e02c822a8b733af49148d0c87df48c4731426ba40e0bcc135425584aa0b12174c0d7020d09ae174920704d60fbc03d867724820ffc1f585b9220616bc1f391852216479422c845514062cbc678849b03ca2d2c59f906b8b0a3f523a6c1e320d516e61749207049209ac913924107d6495c0258f730a7e0fbc03d822f00c20ae415185b91c0e1bf43a685af07fe27b41bf90cb15c549061359221240616bc91dd18508022cbc14f8aeea44714d4895c45906e509ae17483ef01f603cc07c920700f201ec12485030a0219f48958c83245a48ec1c6826b244a4852895c5070cfa0a4c8bb81d5012e051474bc2fb08fd0fbe174920707de488a135ce5b04d63a5a1f7c50305e60fbc0b090e90b5e098492091da87df19f401d912b02b605541f781d52423) (ReplayFast.packedGroup 6 0x2cc45a28b1f03ca45fe206917e9deb3bd44e9826b218f2cbc52992e925d62c7405890c69deb2d0c5718b2d1636100c2ab824f1de94bbe5028b49168a079420692ed8d221f7a975cb2f097e294a619cc3309dd4ba6597840116851b863bb86e0a5cf100450752e583d648ae34a90888f67170c3d9873b06912e6e4eb83ff0ace15dc2cc85910a3a4ad434783490e6a1ce439987370e3e1f0c3ca87070f5a170c27a89438d1e2d845898a6f143a2be44a180b10bee09f48d4921504a20a049158615049e14fc2ed8b9aa56b166452692e2a1071a4c2df4a4d8e6e1eb495a8a4d0d2a420c20685c2a107420c53a52e393ae0d2c8488b80a56b1ce439b87950f5a410c526cb8116c61a4c97144eb8d1e293427592b50aae16fa95acb71098a2d82526ca4d09d713ac8f24a4d8d1e293495a8a6ea5c7100c2e149d793a6078c0ee89d6a5c31204214847e891318840b584b509111cb674c872d21c140ee25e84f2a03719f42b782652076026c0ea4a3f83d228fa0bbc5eb097205da3e6d01b02361f341ec83d51ec128fe0568a3e9f871a0c7e152df8afa468283bd07721c148c63479230a5bb0b6412552db86f20cba96cc4c9136929fe0f48a7ea5af07ac27a463f8f6e18fa074c0e909e530ae3468c2aa5ab17dc8f8526d809649b2969c03b00fd46e60f491b8a3cf1a3c8f351b98d1a103c8dc4d9b8d1a01b42078f570372366a968c6e3033132062ed8c80a54319dc33d92a0a4631a0c5a34b11965e48c4588510f8982443a920c18124814b263498346a077027c81d52c7a0a648a45a147518ea20e72962c0d707ed4b0e346868f168547c634791f0a4571a3c9154a6b897e12a453549d383d6274a94fcb4323522c4a4e9c1df03ca274a81dc56f04c913ae200840d09d6297c5b38a0f20762d4a8efcb4303ca280a0e2c1c523bd4a260e292c8a4eb28040ec8a50a4df17ac7b6526783be499a8bccb430aae45e291ac4c9096a2d6a8c2c67d0cee19c44ef4fa99eda3ea41c48f76a21b137c22d4fcd8cfa0a4e04a809303a90a4633e828f05220a4a691c67d15d24a947f14b3b9a463432572c56f04c123f625f8aac833723f42d1819b05ea492a56cd23504ce09d49374a7b813e07524f7c32309b9277e811822c91fb0be40cd479f812a024c14ec15d03a9066e2d7819b0b460a744ef89ee853b16bc0cd85a324e9066e2d78a7b0f3e0a742d1819b201a2b3456c8319064e076454c8acf0d062b942648ab28337066c195819b0b461e7c14f8a7b05e62d245a58683063e2c745a181e5165e12f42c29289202646820cdc5a30f3e0a7c53d82f316924a9c5298b4303362cdc47e8b4b06422c7412792bd165e33c405884d3228a2cfa522c1c3221923f614f867b1686066c59b868d03b223fc47e92a70cee130482e87910f1e1ddc3db8a45167e2cec5f2c5e51a992cee20d842523262cea0cdc19b16960c847e68b1c83371a34818878f0dbe12ec09081d90bd62f9413b819aa2ff02c425f90c6a0eb167c2ca4afd91f610044794aefa0b6116a572d15f02d245fc395827720e91e7e53d85af254e168c3cf8a47257a2bbc57e8329230a2b949628af295cb0ca457284b723892bf62d785a314f62bbc3cf8a4715fa2bfc1928ae503c60cc439c8795230a4a2634184bd20b91e7e53d85af0b461e7c57f8aef064e2b948c29281897e4712903c68f240d1e7e53d85af0b462bf43cf8af924ae2b9290ec1c5258d484e260915f22fe1cac13b86e3210125564aa82a1056e27b28bfd15f20ef1adc8d04991a0ee264415b8ae6a0ef0a8414f89aa9ff313947fc8d7a95b30c941798a38948b13043468be904ee44ba3cfc3270f3d290694f905c947f12fc83b479f8b5e166456c832506320b841798a3f149229145138a41066a17dc34184e503ca1e7a56cca7b0b5e168c0ec8af915fe1a34260905d05c20bcc3c88ad925122a1a89fc4c125023d8a544c2f322fd29ee2d78a7b243a484a53dc3270b5e0a8c15a8a7b15120bcc89f4ae98ade097a53dc5af05460ae453d8ae90afe484a53dc2a3056a29ec1798a8494f70bcc15182b5151629ec1928a2694f70b849618a7aa40f04842628194a207440c1399206a59f09d41398d78a50b0ae4502527d8576257a82ac0830076041a675c1df09e61e443c7871f0dbe0b5c0da8ceaa07741540da8121207530ae53f85f5185549969329284a44f489c93e528ba5160ad415d8980a59b416c69e4ba3826617d40f1868f06621d3439a87770f862e8a0cac1d9032a0d1a965c12103c6131c19881958e6a1ce436b86e303294b260e88108a58f074408352c58cee19c426c8656a58707942fb868b098241743c887c30aae185a2c7c5670b1d4b062b78c82832b06540a852bf82c6128a95ec5670b2135362d58d4ca5771a0c2f58614a573004400f80c0a56f061419652b58aae4652959c73b068d4ac601d8082a0ab0794090905520613a5674a838b1d194a762fa8616a45b4a745744ef79dee48b2948d29105422b8a954c68725514abe0bd81aaa55b188c2f5864088a30d9422852ab83be2592954c4bd09d94a9e2d1825499db077c277878f01621b7c67652a581360982951d2a3053e0a7455552a395d20ac454552a18946072c2374ef784ea3bda94fc78f01621b7c840529d95ce17ac5704ef79dee099c755529ba53a0a7494d529d95c6)))) (q (q (ReplayFast.packedGroup 6 0xa8c2e34775894e1dd27dfc5c925c5148e29885229dc31a349184ed58d164b0a26bc62b09ad37862a592448ebb0d743ae46c988221b226e6cfbf219515162a29262973742ac55647459bc20f241e883b71b99123e0068015010509562d1825484d70f1c1da8f0884ab09540b0924f0e8a33c413585af064e09545cd9179201a458c7f885a70a6a123c269847107623b8407d8ed4891f09ac2d78327201a035c12a8479256a13ac07f83e7091d4ad633b867b06ba014c23180830bca003c6a65179864e19ec8bc524f84aa1d14678921f807a44aa7b0c2450dfe1cd220ec92f127210744924de19bc20ee41e58f609bc3374c1d98de0a393003c00b8082a05b1a545544ee18b56472c9624ecf88062b1a3a2c2550e8a3b2629991b6973701447674745a49e195413583270b5e40349748567064209540b0916304c60cac2bb85990b22140485489d30e8a0ffc1f5921f25ea4bcc1368ee107123b9a3a2c67b04d609540b083270b5e493c2b385910a0242a48bc900d1cfa48743a28471239613aa3a2c655064e40348e492e90c6e166423c902d0e8a118c27547458cee19ec5cd846f093e0fc43a2823507263b228e4c43b1622472495a47418f0a1d028bcd17908fd4ad670e92eea05b2ae455689e3157607943ef4005831e04a400280b296234ad4588902ca5eb36f411a8d9687ab0f3c1ea8f0aa5e709b476f4e1da5e638ac2248e1ca5e711342258f14a5e30a9415f8af2a49f09540b0825504d600ec04180f90cfa493a977cf3d1e360e2478742558b460952973c5c90209403e1f78ed59f764bba689cd13201e09041198ed49a2315141134c338d2230ca67cccf91a21492e87281c51b91488622a86f684ab09542d78ff084ab0954925922107de3eea925c32704aa488497982fd24964b9c1588087056a01c450152e7a5e2492e979832b05fa4b9c13589d324960ffc2cc921ea5e74b9c12a819b1a663d0c1c883eb1e3d3ef615882b5165d3eee7dd826f1f794bc612a918aa5df36fc73a826d1dd13fc61908ae89db734cc1208e7499ab3354138827919f5345e68b8edb1d7a08cc6b14d179fe2343411a8d169fe309047f84b1d963a4242975c1eb03be28b290fd2eb243d336e66d838919c92f8e0f18be2963b41bc58e52eba5d64bb451b52eba5da42c45524d139a26342411a8d5ca5d336047338e651c0639dc3de8e70a5cf488408252e38a664af2807ceb70476394268aceaf1c1e111c75d4cf9846e345467c4a8395062a7c1568aba9fe3395411d8ebc8a5314bc7a345238a52148c75e4f6f8a4a14ac2988f6e9d9f15141144d31809607f40488ff09a23393c6988d1119f9393e767900f1c9d3b3e12082331d9d4ad68168447089e3c328f7c00d23dd344612082351a214a4e2ec85f0a4eb34cc67e826f1a3148862d19221064e09ac9255221a4424a4c33b867107d649d46945293a31e488433b867124eb432422c8656a443168c12ad2bd04aa14cc910926187d634a2862c1df2189488612a918ea3bf0cbc23f518fa31e34ac79783971e15463e8c783930732349a8c7cd31072a3c42783d289148a37223a2cf251e223cf43a28f369a533c1c6988d290712349a783d18f07220e5c783413f890211dc09f846e9227477c200840d1225477e48784031281123e195848ea2f34a3418251438b4e3ff496250c78642061a855c55d0ab62d9a66accd504de334a5e6cce7179a3432841c28f15c937ae295820a84d7168c1354ccd81f61742591c1df0fbd09ae17c826a9643488413a8deb04e64882526ce6d04f236da135c5af04d529067398ee704de3d0a135c2fb04d5123e33e867b08f2137424791fd2541275e76f826f1ccd1ece734826f1dc116fe7988ee304de39b2135c32b03360bcc13589d30cee19c42cc84810cae0c8425284d31482333481587b30e621cdc5268b230e4a1eb43478557164216fa275c4eb1e163c5c1c48f2e93a7275c4e94fbf8d222fc2718c24f1b412cf6974840324c12c8e5b080b117022c8c3478169176d123e0e5847909ba123c23747b39f7e29bc20186930b021eca595c481252611fa58ccb530976297a3efc6910fbd2906190832b13a62cf47188a410d1641743c687250fbe2b7c5278b191656093c8554b3d967a2c6c5288b2d15c605ac31280b1049e450a590c58116b62c848568aec93a7274c93a4a419686477c9618a409f7f40ac52e4f1d801e007406047df880e16043ef4ef5a196155c5f84e418aae1712526ca4d16c616045c04e3196622d145a48b4114aa101c6764ccd93ae2e349714c539c82110c7184b9b9b6e39b47968f331c423cac58fc52f031e3332135c5af04d52c7634985c292871b5c8ba426b8b4609aa275c94309d52c467df8e2292870e341c98f0689d73c441c38f1c84d70be4195826b0ace164412a82fb07fe0bcc2bb822f0b320b8c5cd8b1c84d70cac17d826b05e6159c2bb85990642097c58f426b8ace164477a80610a6614740cd82f30aee4ad44eb822f0b320b8c4a1826b0b32275c62984a50d1e0d2439b87ad0e721e5439a87c309ea13ac973845b162211fc2128a6a98a71a3c62949438d1e0d2439b87ad0e661c1c39a87c30e3e250c2ab90829deb092c08282e322b646126eac38b1ba92c7697782e322f2274c34687df0642431a520cb2f14a64bac5208b1c963f3bd45028b4914aa) (q (ReplayFast.packedGroup 6 0xcee04e84e709d213945ba409d831a023c314833b013a0ec40058597192906f62d18b5b08062dea04ec33b0c5206f404e838781420ec20dec33b070e18a43dd41b38cce06cc0de865f1fa10e1e19d84e709ca071c1ff846308a60fec2d18b7b16b6137420581ef248902761c3846307fe02740e9867d07f502761c384670c52075404e8e36870f2ee419d862909ce13947fe83b1013a0e1c5ec83cb16b50e1e296844309261ab43a18387079600cc1b6438797160754235838717a51eee0c68bb91976302422184930d5a1d0c7ee83cb1ffa2f7a3abc39517110cee5dc833b08762db424986ad0e8613540c686290f762e4c6048fdd07960e1c1ca8bdf194a2ec4235875696db12340c68cba86772ee40c687bb091a0cec2218cba8677023c0c686290f760d7c2728b5112420f241e5833b071f0e3c663433b97160cec5ca47bb831a1eec22c8c948f7706340478371192918a61d7856b031a331c31484e709ca16045ad4629811e139c2728b7b16b60f241e88747171e2f4420289c31d2606a4234862909bd10c62318453091a38dc28984308f07055c1494099807e026405d44cd8f3e063c3ad87870999152e2b4856b093514de2a88c2c876b139c048856507590e3e2c885950b461a64315867f0c0614da0c6c08f17720e4c1c68399071e32245d283b51836152c647818d088e2fca2a5c46302c211e21dbc46316d90ed61c9838d011e0e641c78c89174a2ee421d83b5191e47342318bf30a9630fc5dc8161183600d411a87af0dea1eec1db85db18f90ede2908c02876b10ec1da418d89261d9c3da87710dea1764290818d17e50ed624987670f6a1dc437a85d90a422fcc0c68c1a871f165c82d91b706e22e5c10c931c811f2ee428083b50a66023c6638c35071a0e646548bb5239a00f402991cb197a442c21d84730926302c0418771006a08bc5d9408f876e14141c78cbb011e321c8958cbe871f11541b9910b001a2ec421a838f08c632921dbc51d071a0e643c18b910a022ea421d836f08aa32b41db83a522561d6c98f8cb899970e9498b87648f070e641c685010f06333c7ef8ba908aa332a98fc7870ec94c7622a8bac97530dcc8858009175247445d64fdf973a307c8e68c28999f14745c8c08f06e62e44667478387320e3428e803f2192333c3c18b91a2563f7a3c1d0c908aa10ec01f912b0a022eb465c8ca1079a014c8e583f3244a1d943c18b909fbf10ec2ec84930ee21d9c37a87b5190e30140c6c0350319333e8958455185a30a4643c3cd1ad930e60298082876b0ed45dc49059fbe0eb23cfc4e718711d9627384e5199d124e27384e90bb2107a1dac5030a3a140427384e9076a0e541c983871762329491280532396118c65d84430bb2107c35687430ed21d942498fdd1811124e5c983cb078e0ecc5ef8cbf1962417c2498ffc8ed313a42ec84e70886107c3b886d1029a302401b8c868ecb4b4c03f8bdf004a0f2c1b643b5992a0e346448399174a0ed45e88c5904e6306a20ac9051fb50ed628091cb02c2014c5c785090a0e0ed496980d7016a07bc87f43b5807614048e58463191e17640299225171e1424283850309ce13a4272931d192610fc20f87690eca1e7c07180f920be316414985bb004610540bf83b51ffa322a98ec03b0a02014c9128b8f0a12141c28184e709ca0ffc3ab879f01ae03e482f83f918b20a4c2d185bb004605fc5bd479f807602ec3cf91d6a0bf03e46e4475780763ff41f9809909261d5c0ea4d6d89ce13a42ec843f20be35b420f505f89ce139431e843f0995327604c80228f8b139c27484430bb232743e24ccf8c7a132a665c27917b12e465c885090a0e139c272803b0132008c665807f08e6057488f8b6e9997139407184150b6e31a264ed05f083d0e962738561074930e604683a697732ee46658c9c97732ee401e9311199e30e413a8c78a63710ec1b95319831e133298bc7490f012ee698b8bb899970e4c66553178732332a882d0cb220a118298ac69109e51cf60f5873c9ddf2ba48f183f88c030cf4300867e824f028c0934eeda54e174a74ac00f003a02f2741cfb30459346e7768eef0722346a680cd011d063a52680cd0b19fe0e24680530f8b4a3f3c9878294a627004c06c822b1f9d178e79f8f23078a36ea2f0c5e30bc219fa89ac31122694c462998596a61f036413146b78d6e0c32986c16104920212985c1db0156065a984c5db022e0b2c3b78420a60f079c15b8348a60b39043328616a1131a4c0f5840d211117ee2fe85fb0a354c0e1a481b90e6a1b5c89b530188324482846c1e7211a03ba836c2c321213ffe8368ffea26f078489b527980e249e297ec69125f94bfe34b8656a5fb07a420984f4a5f7105c97cc5a325ef1a642e947838eca1e0a97ac69f0b464ba620b85d2a5c714b43c585db17e94b0e2a3867ea34f2b542d78298a08b469c011904500a20a6214dc203053539063458e409fa700d41058fd30245273615b89cca56b494c5a44e1d9c3a3c3c7a0844f1c49329e2808ca6a4c73c3c1cb8d2e98af315c8f5d1eb18dd2fe65fc8348a49f19dc33685ce9deb1a2c2068ef4a48b270c20389b2a15f1a3c0f5908882571a4c8578344824b1a742e940038256000c09252319ce639b41c68e68a2f31a443438b4aa157156c2e04ee79b7a09b47734ff19e2236f41df8f248b8f) (ReplayFast.packedGroup 6 0x66c5d84c87856e2a724d1c2bf134531f680f851b0ada3f22621c5670ada422a61fc2b105722b1a61dc5e52051148e7b785231d1e147c74649cda56a494c4e649bf937e2aec15e8b3685870b041618a9e98374bc457082a9166d2ee62b68bb8847308e46c74c038bb60b325f8c45d08412f962e8819b25ee165250bcdd9018127f650b89fc97b319bc33d85d2977331ec12f809b05312ec606a8298915b22b41b94ba981ae168c20b83f8972b15b46814a258ab61a442068ffe943f182c9464a1b81fe05748744a1983aa03fc0ad808488670ec4219812720c128463b8842093f3123421b49db855a2c72372c4b50dc9257e2d1838307f5212612e80db1ddd03c60788a2324fa2e54078c849140a0adc4af841701e21a6482c4849864e03c236ed14b0db903c65d48a0501e20adc4af41b1897a4292078ca1f142210045088a25143e06c42c280f113b6287c5d48a051ad228948528623063e27e2078c84901e22892424ca251752281450f84c1031216bc06a8fc9049a0a646b48687067e212c4248bd917ca27e412c82b90562288c4f4821f176204247e08bb91436041c0528a190aee1b925d8c3ff17612f9687081690e5a1cac1ff86e3020e02947b14bd98b5e03547e48ba9140a289419f884b1092188c31089f91436096415c82b1144627a45dc8fc1238d2ee60068119036641ec5d9c417020d2ea65d485ad12bd2ea650f81e9144a103c5d489db063627e43118bb1a14e28425d4c40f144a062474c9003144a276c26080e3203a420418c89f8972b288c2d6928493e315fc61941b1897a2842078c1f5140a07bc4ed8a1f098203c48428e9905720a7c3c78a2313e21d8420b8fcb07422844058858507bd03c650f8401142103ae07581b101e12e4e34587350e6e1f0c3d693048dcf0cd409886e697231a240b584b5176d0c2e330830a942f474c17b8a16971f0a8406580ec947f102451f4b8b8d0a4b7a5c4c0b10b0a0a0253dc58114111ca6325867e8e1b188c127870d036e06e4186872905ad1c9e12e870f813629ea386c24f0c460a24387870d0e3e1c9c89882d691e30abc2cd869125fa104c5f8484191e623c4011483f908220fc0114b7d8ad60ec25bdc5170a1216525bcc67508dd2dde102900e96eb145c284858c96db1454283858c8537081414d46a78d4e086a52cc2690429286666692d29383078c0f3895a92831ce43ca918683ff29645ab84c116a1022e0ff808b0d450dd62818374926b025c871492b8a5e310c9494921880e4c52487c113088e176421148258d3e173a3ebc0e11bc11eee97e8ffb20d918be26485850fb9060e0ef908682ff060c0bf4629807632722c7c7d70f864aea1d7d113233d0cee4bd840b158d05fe0bf8022837b434c1a3409da36e0412000c3ff013a139c2728001037a0fe406b89c3080a2d6a0dec4e50002139c0de418d87ea0fdc33d808f83a211ba000c09d031a0ebc2d18361011e000419d89131255000604e818d075e168c2d5867d000210ec27484e507fe118c8e6847916ee10444e081f11e0d0ebe27484e507fe0fe41fa80d708c61eea0c6c18d013a023c27283ff0b1e0ebc1ae862907f218bc0e689490eaf18ac2514629813a19dc30883ff0eae168c000843b09c609544db458f87fe13a42728b790c56128c5ac81cd08060fe42d18b76831b000421d890f013a20941ff808f09ca0ebc1ae818d07f218bc06b858e831b00045dc818d013a18a441286770c2210ec61d482587fe023c04e8001087613941b0890f08c610bc1fa92c50b46353441284111281243e23b82fd08f11da61fa83f70cee44423abc49b093a19dc88c41b3830a42fa000c7690366027404784e50eae11cc23880008eaf0ffc49089230c5e168c5b6400187fe023c04e81b300021394240916b0eae0fe41fa81cd06ba127431784d312911d5e0d9916b0902000404e818d09ca19dc24d845909a61d5c5b241b3813a063427384e909ca0ffc5ba8b6f08e611c450c8b7d03660fe40cd8c70800302740c6808f09ce13941ff876900022dbc239847114322df40d983f708c6243a0d9c4e509ce035c4e1806d0365243e27284e7126a24dc1fb83f908d219dc5f2400187fe023c04e876909ca00041fc83f501ae0d74317858f904a10144874001811e02743b48637031a2ee427386770b462dec212849b196232ec22c8493192a163c0008cc696f7168c2728b6d96e2100c5a8492b885e35323b4c4e909ca0ffc04e876907f2035c3ddc9c1080a2d623b4c4e909ca168c5bb840316b11d5e65883b3192918be1fa83f908c60e040e6838f09450ebe95083f4871f18bc318851a837f168c1fc409d8ed202740c68bb909ce139465f81bf192a0f1c2248b5b16a2109422d41bf831a023c3ab809d031a32fc5dc84e5079e0e3c65d8455037e2d421c7c4e5013a063465f83cf09ce2d6c1d7890f17261da41af808f1772321c1c7476989ca13a45ac809d031a023c65f83c7079e32543abd05b17bd199e06b83fa8cbf118c5fb4629997e06fe2268c08813b02740df833b89d213945ac8403080a2ddc74989c0837f027427484e516b202741af818d09d2139419d848d09220ebc1f88629197606fc2018b76837f13a4272892b011e197c2fd81be8cbf06345dc847708fe11643b48c948c53063404786730c521d1c8e58757171d18a62a38b930cfd))) (q (q (ReplayFast.packedGroup 6 0x252c258893691ef0c0c21948f38d0e44fa46ec255211522fe2cd8809115122962cd8863901222fa420c8d9065e24ca40bc3ff1d511f7e2bb8fba886723ec6be886303be10cc40488a506ba3a4c47f88f30b360a8c3ef408f811e0ff2219c8fb15fa240c47b8e7b11f223740528809086623fc45288170042006400f80111a9612a442048f791ba029421988ff102e202445284a51a9623ea46ec8fb086623fc40b8809114a23dc2528d4b102e2bf4481836111ba23e47e38e1091bb205c74484831012229421988ff102e2bf448188f309ba1ad419188dc9d132bf448184d91c2323cc056886291ef205c75681e91012229421988ff0b363ed4744857725d910ce0108019003e00444208afd120620244528817019610cc25288fb03d23ab470581cd09de1e4c0a387571ffe23dc26c8863015a38423abc35f06c21d5a7ffc43b09ba35f657e832b120510ce219880906b60d7c6be8b4e9d5b0ffc2098ea911fd38466be80ec95fb2bf42c288f295fb2bf47084ea986ba0d7c7024e1191e623ec25e86871c2240542764e1186be0d843118e108b530c7c2d44e91863e098a744c35b06be1f34479492d85b608aa468c8d1065e24b240fc80d065e207a742ce85128e1a444a64e858d161a344a24e7f911212b4447486990b60cbc4344e7b86be0d843f14e799cf2131c26089229cf3219c25c886c901316bc4044e1191ba18840d988f890130d741af80e107f90aae15582bd054a2022155c805055621e2705c35d06be168c1fe411b86b60d7c08d8910873b1a541ce4e058b460fd26ffc675027d371e0bd91269b8b130c257893e9afb205c15088a49aef0adc14f8808999f0d6c1af87cd120d250625489068ea303843b64433803e004405e439d92824c1a0c5c4070afa30ca0adc053073a168c2198161010600f420b8dff02b6062c5d981ef0ba61a6434f8751199e28b40588a9c999f288c0588a37147a12f48e24a239afa2ac23a8d0871b1d1a6e3e8912488671a6c8928fff0109062e34d818b22490a16667897a8317014c142818b004a0c560b08082850b37fc292853104e6154c6e8418b873a168c34d833f0fa2151c0c5867f0d3e1a043aa831508660b3c6ff815b0b620a0c029806104e60a1463d82e5063e082c042808313a61bbc071803d0e260b141a387390f2a1b8c231837b08b6129482e89e5146e441c3a6428584ea09cc9678dc702220a14700415b82b637fc3a8823f1ee528660f681788fcb0acc15889a08317168c18a857303151d4634d839d0b4637fc0ad805300c20de477785d1209e209404083ff07ca1a0434e803d0fca288c84087508fcb3a1492e418b8b460c543aa833f03150c563f282cb8fae3f220c5c7d70fa2052421982631fde0c5450c415b8d361d541ce85a3067e014c89280e120c21f442b682cf029210cc1318dff061e0c440ea8a1902b6020c01e818b1aee37146c78e7f1d523a3475f8111079645641654dc58d360cfc1ce85a30eaa44943e882cf20c215b4070843304c60c441878149143207540ad8053010600f40c582731b8935de34d833f073a168c3aa91250fa20b3c6ff90610ada0384219826306220c3c0a48a1903aa056c0298083007a062c70882731aed062e11f8e790316382c1c98e049cf33ab41c98e908317062c73d83931cf1062e22e81110bb60b2c38a87b50316118c1bd8e8908764c220c5c5210315421e91f8d889bff014c0b092b09b8b15b413187d102920b3c070845d067e014c18781d502b61e5c6bb80831b8a00f46e88dff089e4c242318df08ea326e44d0868f03d61d42840c2bd03d21d44598501d83da4aba511c9b5057a2cb23aacad5224910ce0b09162873b1a6c80e91250fa20b9c2a390610a8a458c1ce8c7b010a16b48b18a22873b014c34d901d010a035489287d105ce151c95890610a8a469c041803d0b5a458c1ce906d0eaa10cc8108ff706421a823aac08520c2123c8b18fcb0f9a03fc06a8754a0db2acc15c8a9ca03b1a6c8928fff85ca1f42327c00d001606840c344978cfe125c7ff46498c9e192433f439d856a0e723aac149067e075424085ad0eaa06840c384d3092a2d9e350867e873b40743e882e7203a058404291630fa2151c34d90610a8a0e742d68a23867e0c8435091350cfd1d560a4833f1fc50e760b080850d3601841ce85ad1702288c0f28b49212610045b3439d86f216b41ce83ff22410e7676a906d168628742ae839d03c64acc3aa506d9daa1d4482ac1e503d6280a80ed1250d35400e3468a3e8d371a6c8504fff8bc210da6beca2f24ae2ada34dcd7d1bc21a6c6478eef02c237846be869b191e066c20b85d31ffe472c50f83049fff1a6460b472988c6116a34dcd7d0336014c0b092b106721a6c0fa833902c235f402991632562403c12e847f08d60c3c6e445478a8e182c8e5469b8d36151c23491ca8d3707d434d80d7020e105c0a0469b8d361ca27fdc64b182d3f7e0b484bf0162060a7e8c727201d1d462ae87509767035c5d94eef882e17426ccc4c103be42922ffc5470bfe472a6beceef05ee403211ccd7d046208e26becd99047e35f2777c4171ddd3dbe25e84b715793bbe7778f638d3a3f82777c05301ae403418181f520a93a3e24b845a8acf159c2b4867e991f323c8064d69826245d2667c2b71549329625c8ab6993b12f455a4c8f8f9e) (ReplayFast.packedGroup 6 0x16744a381df0042249c48b84b7129a24843cc873b064e34dc21945bd840213622cec4d900420d742718e9302e115566ff848a89b320ac4a389170812008449384b703d213bc3c98147015e2e3c431448b86be0d8425186cd093511be19b88628823404c89744038be604fa0b8c917129a0084493835b06c225445b684c30afa043e7cf8f6b08863eaa010c021037605c44a3810f0d2a4b5c3cc873b03d60d240cd8287056e20aa1d5c55d2371023e1ae835f06c219d433b808e87470d6c1af87cd122105c601083a30756209c2018171126e3ed425284d910da2444058816b03b6202445b8b8f0d821b7c8cf4403902e10444a243ab87460eac207840110350eae1d580210d1a17e43cc873b064e10cc15b834a87570e8c010817110463ed425284d9100233b440d43a380420aa612a828786ba0d7c708421b8d1a35ea0ddc327086505c62698e7a82a30d741b085f5115d046e40b840d129d043e1ae835f07fe103c962882a8043008417c811b12a200842398933021e22642ae815110ea077c2fa835d06be46e4615823b105d054644c855d08e624cc2fa868d064a185c21987cb0562334208dc10f004211cc343811b037605c444a88890c4212ac0a8835d06be086c3c684ed04770ffc962421b910a17d4272821b05ca21ea10dc35d06be0cd43ce85991c21054634388050bf21e6439d930702a105c60dd8171127612ac19291c5086505c6010855d08e60d6c1ae832508660b940b8816107fe34f20b8c1eb23ce30ac2fb88ca82a30bd4219411b86b60d8422d84df06c2141c00f851506be06cc13185952572403a087c10f1296054443689470d06223c2ae8171128a046c413821b06b60d741af8809258a22dc48880fb05523fc210dcafd0aba04bc1ad835d1a7a0ffc3d5857d1221046e57e81db02360b043644171911e1574436801f002205c4100882700de23fc05d8ce484030d7c5d44171803200441af8ba90101054617c8020821f251c4a581bb126e1884273812f0d0635f4488810f128a2bf42be879d0f4e155c20185bc821f3ab41af8ba902e10086010810f10da054449b81bb89aa371a0a8c10f004221b44a589470d062114241891111f20544756818b868e1ccc2c28daa82e3209c08d89111296141c00f851506b600441af8595017a1d1487b415183c63ab2097c35d06c217d42fb88d0821f00844a58021021e244208dc0cb1205043e01089470d0621140ec818906c20d7c264810f09be06cc47380b10c5d043e28385150b2a4ae408d4021821e155401081890a0e14541ad835f06c2116c26f859525721d140ef868706be0d8485380b10c3a4afc89f410f8aaa0084260868703be41743c6872506be0d840878809115224340d9915f11c1043e0c4835b06c2120c886404386ba0d8440f40218aaa1a1c0108019003e0d6c0088361008620c422d84a509aa20fc4218621101220e419b884b09ca0d741af836108fe100419784ed10761e343c985f7028e1e742cc83fd01ae1ff40f480af171d010e2aa868709ca0d6c1ae835f06c20794021887108b6129426a905d122e24ec3c6925f1262043c70583fd129a16640cd818a821f0d741b0832f11aa04c419a80c50d6605cc18f88ea808707942aa868706b60d8402186d70f224174252845a808715541ae836123be079434384e508760d441ad835d06c2116c252905d0f221e343e180430ef635a40a9885b0fe204b40da81bb026604bc26a88cb1192233c23786210916409c2f9879d074605c430a86170a7210842f4919a8087079434384e506a20d6c1b0871f008605c408781310bee48548ca918302a2185410081110a4208ec29f804500523f6c22d86cb094a1b1438a879b20ba381c143878d0b3a46aa087c687008605c43bb843b06b60d8422d84a5021e044c01481290d961d9c210919707224a720b8c5dd0bce1852087c1e506ba0d7c1b08151075604b4465846f0cf601b41fe80d71019010e38f835b06ba0d840218e2f071638d2021c1e50d0e139421d835106b60d84014845b094a41743c687990086043c09486cb0e2a086c420817302e20a1c3f880670d450a1e2fb92151806185210dc35106be0d840d984d510be1fac42d816f1842460a021c77b094a00a421d835f06c2409c42081b309aa217c434885b2356185c90a86e723060a1c29c8111008608ec10d81290d9e1bf2420c35b06ba0d84467919507220e5c7ac455588760d6c1ae8361109e25440f2868d10823ed4252905d0f221b5c38f87c30aaa11fc19788d9242a35a48ca8c2f19d2054497183911eb130be420868d03ca35a48ca8ce902a200a42908c2e8aab0d7c1b0855502d605a449f81b311dd155642781e512a21a347da84a520ba1e443e1871f0dae10ec1ad835d06c23eec08f847f08ba0cbc46c92151ad246542aa8ce90bb60e441cb85f11eb232dc3da4fbb83ca1a34252903920b93ed61ad836108b521061ae8361026604c44204ce98d1a0d741b0861519d222be2fb8840913b0d741b0889d065e22ba434c35d06c217d42fb88689d5b0c94219463f8c7e1e3a754c35d06be3a2620c8e1181ae0ff26bec33712052ede130900e95fb166c481c809116d23fe1ae8e93104e02b448841939a96064c1ff84091d522452118c2330462349247dc2b701562eda43cc53124d50eb64048878800f001c3af83ac91f3)) (q (ReplayFast.packedGroup 6 0x4bc1ae8e93108e01c4449415185ce007a097c151025e20d20b1c35f10122ea4155415180e201b4402413f8e6e0d0a097c06f0ff9046e0408d28821f0d741af81eb021d045e0418d28821f08ec91540bb8156023e1278d9c808733545e64021872e3bc200fc01f00862384190810f02e202ec00f8911011e008400f804306be0d8447081b31219008608784b9090600841ad835d09b63ea2087c01f0042241a05dc5eb011f246c00fc01f102e043a00fc08f0042007c25281171cf6046a00fc04306be0d8400f81b311ce02ec1b0835f0366010c7e3885f03be1d5c0b181710d1a13b43c786df06c20d7c0d9885f0162065a05dc361003e00841ae8554803f043c0478043004204bc4738365027e27bc1ae8e93003e0d6c008832310da02ec47f9254827f023c0b8802106b6136c937894a825f043c1ae8e93004204bc26d8507003e14541ad801106be165405e87cc825f0c84087835d1d262024021817110220fd4450410f811e010c0b8802106ba0d7c1b0810f11d206cc49c84e7095e3a144a2813f083a0cbc46983350bee05441ff84ed0f1a04bc243879d0b323aa2097c08f021e0d841af804311d206cc0108939095e0d94097835b1ebe0c8c26d415186ba0d7c1b0818c827f043c4a28e85025e023c1b0835f008623a40d98939095e05c40a8813f07fe13b43c8877308a104fe0b8808f021e010c4748361025e05441ad8f6702e2023c087804311d204bc09f81518bd60c8c4a7413f86be0d847c083b31f2104be0878945021e0d841af804311d206cc49c886f02d6023c25781710042007c1ad80110d1a137440488bb027e02ec414812f015a373c22281928237100c261811b10e904be1ad835f06c23df47b283bf1bdd043e087808f06b60d84588410f8086043c15c82a3101210cc18e88a0822f12dc2578936821f023c010835f06c22db408b81b31b8a136c2c0835b06c2043a08bc02102e21a2c047804306b60d7c47388ef097a17ac2be8f891ee23eac08b84db0c3a122a047c171025e1a3c010836106be010c47181b3123a023c433816b096602c40c18922811f0084047892900860c8c471412f8042023c494804311c60c74219408f8042010c47181710d0616141b0835f036624742588923011e104410d408f8042010c471831f10cd010e0108151011e05c434181bb0086248c25e85851246219c75691a12026410a08bc4bd07660ef431f92a8808706ec047830702e2006400f851506a20d6c287835d06be0d842f584c3050e2024132822d022e05c404781bb098604bc219802100860c94271412f82e604bc341858f2559045e7c28fa11eda3ddc7a88efb1db2177c08b836906d615042b28d30850f0d741b0832f004211da0ddc1bb02a205c4047886d0042219c2f58e790d06188c14381770c820abe0d686b6850f0544404824f10ad06ee0108171011e241c4888ead02e7188c0f58176823712946e38dc4811f046c021815110ea0d7c1b086110042023c23b411b8086252c021893f02e6054443a81bb02e2008449484a702361e34392830d1012093c461411b8d1a046c27641bb86be0d8430e86250c2224fa0a8c04302a2188c15781510c46010c0c48021075e13842018171050e05440b886830c4605a4010892303be443c89f8577014a06ea143c68306b60d7c1b085eb1f0a3e847b68641077e111496887da82a3010c1d7833302e2054449f862512961a347fc8599050e0e8a201c4030992131449444039236131c48343af808600841ae83610aa90e8e00f8011031202ec0dd857702d2010c0b88021055e0e8c491894b104e131434185eb075d0e8e0b4868d03be28fc887882e855f05c401089111236241c0ef817683770084021818909c605c41ad835f0746333c3e681df02ee246a021c04306c23f1c00f8011018206ec0218757039a070c010810102c212020ddc0431cf612941b08fc702e206ec43688010d1a07a482e87990e761a3420141bb82e20abc0dd891110361a3481887990e76100e1939307086506ee0b884030d1e06ea201c3270866010c73d84a50eae058c47d8fdf104d0abe021875702c605c40108923120e400c40e42a988da1832021c17100860aa449b890d0402208c1fa880911650aa61548043055e06ea1d5c5f707550fd620481e914fe02bc3c98147171d0abe01082af06be20245d48d7720550abe25389408553010c0108923101222dc00f83070a2a0994488835b00220d7c5d4882706ca02f40578e3080873a14199817100420d741b0813f0086241c4888915117e243440d877509ca129c312900b05522422021c17100420d741af8361008624944a289390eea24bc20c818c80872024742833302e2100c2738625008604bc45b8afd104e19ac157840b0f5a3902021c62509ce2024742833302e20d741af84a9080e13b43ca80430f42166420c83f4808717d42fb889d0d6a010a201c02106b60d741af891d126e22cc41184b7080e13b406582af11e2166c0f48d4b0f2630cc0a383c507ae03bc1c88f5485530cbc3c68c7f119104fe010835d06c20a1c33d813e82e300841ae835f06c2249c4a384e508de245c25b859d0b7a253474288a5080e40cc3c6878f0f6e05c44758b8b080505c62de802106be0d840d982a909b605c2154c2a909b1100e4a884d712761894201879c8b3b13641ae8e9310e2) (ReplayFast.packedGroup 6 0x1f520b7c08f04ca20b419587ff016220620b6c08f04ca20b4193835d06561ffc190880f02d2012c127881303ba085c19b877305f20b8c1a187fb10161cc4098870b038219a4145408f8096032c10b801d001e05b41938321065602e40b7808f04f6219420290b284f70cac34a886a83b7093c06587110e721972047c21702da0c9c190832b003a003c05c816f0bd6012c055808f03b61ce43638ea3080a237a0edc34b11c9023e055816d0656007400780b90bd6012c102808e82df05bc2f5804b01960cdc101820506c2218446d80ab049e1dcc5e38d9f1b2a070416882e3118d05be0f381db10c105b6132816d03ce076c480832510e505b613285eb02da23b408d831f063224f4439816b015624041a187390dc60d6c0cb416d84ca17ac02580cb042e093c3ab816902de05b44398325120209ec35f81470e161cdc32ec28b0cba4c1a13dc3251202012c12787f90bd6032c0fc894906961cc4399870b0e0e0a24360870501ce09ec01580450d5d1d5e02580cb0ee61d5c27289488eaf012c19b81c10eae0b8c46b47738096093c388872b0516198c867475782620be44264745a22e457a132c637040a3a5413246fd8156450210bc017001e1d1437e807d042e010a37ec4af009608140a686fd10a20c7c43e824f1c32395c76e81111fa614bc77546fd8e8a225c257880301560bd437e4745895e200c025801d040a003c190832b10fa02e405d88508d5f1abc3798dea8dfb062431b8881065a2e4408d88868dcf012c401820f1015085e10b880300da20ca36ac409097a4212366c1e901d91b265bd8b768d8b1b7c98546c1815e24622f5c2a10095048617c807e80b717ac0908cf680af016c02b46b785722c7235ac4bd124119d631781aa8cd7028c2ba826081bf037c011417783d205da0c5c6890315191e7e58de08c8b044c21145438a864b0a008c01118f918a60088628871f00441c7417f802205fa320c011208918fe00890fe8c5f004487e45fb802217ea312c0112481185600891008c2300446a645fd80223512039c01100e505d6008817481a3004406845e98022407a2efc0112091177600890348b8b004480445bd8022400209dc011027504e60088138828b00440a2459d80223f02011c0110045146e008851a8b33483c868821a850f1cd4398871f0e4a0a1a2c7c58f04ce36922c7ce5d04d236222aac5551f7115be13982751ba5155613982751c01145e025824f118a155418f811b063221644668517118d1556462832111ad15063f687f517221fda28bc1dd096a2e441388b9e8a2b073c33f441183be1042287c1df11e5141e0f28a24875f07ac3dd429185220eba26ec0df12bd136e0f589c089b31a548bc44af9c9a012a253c097226900060008bfc89170004632448780023232237c001196911460008c4e888b0004613443380022f5a20ec00119550016017800488231a1c887440b895233b2201d1430ccd0ebe2b78d22875b1a1c9094237846e393a1d1c1d91f850dae347919486d3395c7618233010234621b2c0d707f10d8646d816910c10d7e50f847e86bb012c14f82a110250abe311868923420abc86c435b896624621a8c2a503ba4362199c85d0156203a021ce9516f6010a14dc5590b8909ae344930680970384025425389824212021c2050085085e03780710ff5038607085af0535012e00b85090a2e07e41018511040a1fbc13588a3114e0ccc45c8591057216041ad8f1d03520d440c488c11e7e39d47748ed11e0a38a425884c3006a044445888ab0252046c365889f0ece094c10b86a31e72012c21283851e3d0d6e19985170a1216445bb435186563c7219ac1eb080e48aa199c26b11460ccc1a88335100e079c91588b4866b22d41a88333114e09ac451833521090d461a888a7040a0fbc5bd8655116a0d6c42a80b1097e369c1338d8c86b708141a883ef06562dea1a8c33304d6228c45a873d1d2a22d44538335897a4bec4604333914e100445a430b881e42ba16ac407058712fc84242ab88d20e12135c26b064a2152135c26b064e2302143c30b05a909ae17b826b05ea20da135c26b0992229a135c26b05e621da135c26b05c2226a135c319113e22f434181d904d601c487c426b8c4605a436986d50e4a1b7c3db90e1032e09c4321426596f6403a08dc185023508ee347908c8437191c32c864484030c0c180808483771a348ca419388c62b520c6c0d7238d060e11a8fae82e717f42a64171807a02020b1c16304d63c8c1d98f0e82c73c8479683bb1e1505467c885df1e9504be0ef81dd03b6269a08dc2050c660c5a08bc1dd03b6204a074c1df097e102405680e8821f2ae45188a9f24ae2af200fcdb51e120f5c7934019937e0b0c4d189788023007c087801906b600441ae8171022d007e17d801e821f043c15182b50759043e00f82fb025e043c1588151003d043e087801906b600441ae82010235043e0b1801f105205cc47b810f128905ce00c835b00220d7408b4163802200640718081025e0d6c1ae8d29003e0af40a8c2f7086504be0978151112621ec1008805102e007c0b18183106a05cc4474183826244dc0f086d9028e03bc0628e0a82c7058c41a8131226e078436b8791111e4a5c93d84ef113210cc25283291cf639fc4294163803e0c0c0b1843282e74b9447b412f825e05c617e801e825f))))) (q (q (q (ReplayFast.packedGroup 6 0x1b9c180819b05fe0d341a7824b043e087419f9061100e0a340ea81410c960c7433f846d102d1b9e373833f0b5e050432587fc8dcf092c10e820d0dce1c6436d46e78496087410688010db7273436d82f90f551b6e373880f1d16460c09889a90e421b6c89b48018336422c12588010082066c401908a90372ee414a4819a1e211fa40bc33f051a201c63d81d51027006c0a548119cc209a46c7480f932e0aec58546e7856e0ae4373447d83aa11f40a5811908b52036236847e828b0a0c025833f04c605147f1480b862219fa404c33f1f92057c403c30f013e31ea402c3212041200e06a8fe92172087c141804b0902116c0c992e10046028c3b648018ff62e523ffc64b0ca219fa3fec6190c3619fa3fdc32102811fe604f851684630cfc09c82308fef11a430647f595a60a844cb41c98392074c08447f389024b8422d45179436145a3f8c6730cfa173a3f7c2fb08fe1ca4240412997ea04a23f6cec51eba350c1c48d488043346c3f680211a391fb61c4838b1a411fae31f847e875b2a645438a39158e0eb456747e995fe291c56e841115f11f7e0b4850e8fa725ac4cf89c7139e0eb44c747bb856e0acc0558a2c8f67152449647ab8f560ae491147ab92ae0aec501429f853e0adc1508ade8f4f3ef4836479d89be138c1c792988ef72d0c529840b167d1dd617d819a8ee7005432047579a1a3aac1cc8ebc8e573a1c3958cff07323a32395c393072a342a0cfc1a5033e075238ccc4301751c5e12a82988e2313540fb81d48e0b052c0ea46e7a352266a365cc8712ed1b2629985948d8300fc05e46bf807e43aa357c3991d550a7e4d0829f131119a617191dc8cbb07d408345eb88d22b522dfd0e9053b055c14e458f852602f22b1cae705462d222a0ca1b21d2145e0ab81d489fb28b414f8a26895f12bc6c8851f1b1d12be292852b1bf910f673b8fb71e8d06067358e711cde06046c043b99e7e3c9c6df81811e710da65908a4d1e610d866c691671ce10d760e481d3020d0d6e1c7849a830f061c0ea43558f663c7a1a8ce711dca09bc79f43418a5e3d4a19bce031ad609e471443339cd209e46d942f186aa0d6478c42ef9dee16fa165d0b5014a163c736826d1dc50abe7b083488303044c0c7802f03821b2c094417d830205f401142a79a7e456a145cdb11e160ee478442878ba202766078533013909ee20690da84cb103c972413d867a04f40ea42519ed2442c6ae423183e203540ea40118a66004210bc17f03a907e60fc823d047e3592108c02f031e3f6a104c54505963782103c207041239142248e2e841310f421f8e32840f314c72441f99cee3d141208d34819f29b406741db85e20bbc23f41c18e921d9c27e41918a5e30920b7c5570ab628ea0b6cfdd006e158a09fc8790a62430c7bc4123937612ac4d9411b956e12ac5574117807602f4009808081cf332450540cf819a298c2558a5a819b12b42608b5e817714cc2c840b9801247e2047c4911d1d01f68d48131041a4a1c9144043897a1cf200ec3390d3e178200bc0e70086005c00e831905ea20f200bc08f00960334153822f002e080c102800f06d1007605d801d014a1b2200ec0b90096094402180e7011e033415380bb00fa046c08b801c8173023c02580cd054e08bc00b8203001e3b1c732820f0462033c28b401d8086039c047804b019a0a9c00e8203001e35ac05c831f1c2e20f410782e50a2d046e02180e7011e012c06682a7003a003c08d831f0172370208dc04b040620f417288c5041e3b4a08bc111011e012c06682a7003a07e4101800f0bb60b3438b87190d9e045c05c81a90312048c0018207089a39c208bcd811b2e082410886ea80fb1fcc3fc811b063e1502021c08f019a02ec1178017001e0534035807d0085039e047804b019a0a9c117801704060814007813f01ce093c7618d19041e01f417282f5118d039e04780cd027e012c15380cb03ce045c05280e70d8e076a09fc04b054e081409f823320a104fe0258203040a04fa08bc08f009603341538203040a045c09fc24f1d85045e047804b041e03340f382a7017608bc00b8205001e0d0c3988725022e01f41278d18822f0c1c1a0832d0096081417288d7049e1f7c85682af119a129480e40cd819a02ec416808f045e12bc025801d040a003c127880f02360c7c18c88210ffe02e44098621096a1f7c1a840cd811e08bc257801704060814007816c8177023c11784af0176023c117804b002e080c102800f06420cac42e824f1d86395c1078233019a2162067c2e500f902ee047822f03120c9c19084af022e02ec0b48361101e033c0a3813e8177023c117804b002e080c102800f064212bc05d880f049e05b67618e570dce08cc066c2e500fa346205dc32706420334363801d0312003c05c808f045e12bc02582050176033e02580cb003a062400780b9011e08bc25782030666451c3e982331b2d0336047822f095e012c39c80cd01961dcc1a188da819b1ce4395808f045e12bc0258813019e203a047c04b04ca023c416832706420cac409880f0ffe07740b4835d019a1cac39c80cfa0e2433a066c6e3009605b406680cf0372023c132882d064e0d7419587ff0642203c0b4824f1026077400e800f01721fa410b81f9040a0b8c1a1880b0e660a1c38382c7059205bc6bf8197032236b413e80352082) (q (ReplayFast.packedGroup 6 0x9405f80630ada165428e81410b4a00442e986810d3a039415882b312ca26840588239051a2022072c14d10520a1407282b724ae2582072c0bf153a25d45168aa9081228fc3dd81651b12499c07291bc80c700942bb801100c60c7c89083ff01d20ac4159899d12ae26b44d089a70c4607940d840e990520a1407482b709b625dc8b7897281d32a744ba8a93097a07a48c44063804a0044042832d062205042d2833f058a172c33f801100c6065467c4063858a0ffc012856d0b2a14742bb824d002220a414280bf0d0e06d454e8975110621fc51689e1147e1eec74c81b702ca059c933878f01d23ec438380630d463fb413f4043808625da162c0250282169440380110ba61a740428011067e0b1467c828d10390b1614281b512ea278455487bb1b3506d615b8961250225da0cac2db0ffa0c12012c141082e0504008802500b7056c7494025828216942e9869d0d0240fc06a856d0b2a14742d8842d182e15dc00890f5209a04148ad89d3014a025c11582cf004a0ac46828e9317522b5422e8195036a29445008b2d168a1cac03884c90aba07e46ae805b1a7210c49848d58836b341415881b50802293a0dacd050562143c7ec81b50e5610043c8823d128627ea0cacb4708022cca012c10521ea285c1968025060e029406a904d13a6038c0088283105a0b1451b8ab1154a2b244f283651a7a1cac90384c9068e2e8c1d0812715aa082c0878599032a1ce437684250bce047c3b187150ece0b3421083df07c20e4c7a642c58e56082c3778713058a288c20091e4905b28f45558acb25022ada415d023045520a655582b71301209e4bd82bb158d208e33f90230c0a08aa0bbc1771b0520866e58dd10722336240fc2db0cfd20760fb830505b207523b9caf71cb11b6e6c282691cb5112e22582068bcb081c227902e8023004483044f1a4e6099c4088bbb19a511960048772881743c4303851a87f326b44d28fd5134d004638c801082ef36141c48d8e81e315ec22d846508fd03960f481770cc213c2008c24b051a087c10e820d0816169417982fb05f2004418f832b07f2174482783ff0cda203c2f286db0d7e021c23f8d4701e20adc40f80e51039207e0368a00903b01b450389fb20d627fa078c0f10e47269c4cb89ab0e46255a36dc24b051a0bcc008832b101e0fe417c82fb067e11fc2b781a90c12068c8fe845a8bcb0a0c025833f20ca07bc05b8dd90352340c01185030db50fe6008832b0ada1b24008831f100e092c14682fb05f20cac810856d0902092c110840b0b4a0cfc23f83f90b96179422d8425084e205e23286350cfd179619f81a703aa48943b643f9881616941fc442d8a661c720a2c1e512ad03c68f2881c80230be417d82f304960a3410f821d0442102c141804b067e03c4008904f0cde19b434c81f71d02096c12c830f03aa12040a2851b0a6a0dbc2f541458bca0464213814a802303c417c82f3049605140fb82210506012c14680110a66189c2b682f9043e087420585a5067e10b417d8be5081510b62e586c921e20c8440b4145885a03c4125828d0082203c17c82fb05e607dc403833f03aa15b423f8467028a116c12c8fe6903b256c4e4807d1331189e32583111d0110b605f80f188163bbc20582f905f60bcc125828d043e087411085a50506012c19f856d01e2071408285cb085a00443648627103110b640385a50506012c19f804109020e5419685df0caa10a62f0845a872b0a0c025833f04b20c44011867f023a10a4216860c81e3201c17982f90816274c17d85a5181e129c5ca8321101e1c7450b851d004a092c2d280a50aee038c10e85b1045e0cfc141847f103a116c25284df217a105c1d090590e561a0410586ef0e260b148e283470e6a1ce43e18763072a03c450689f307be0f841c9836a872b0d1c39c8763238a207c5b18b1507be0f8409883950e99207e1a387330f6e1ce43b191c500fa2c3c58b83df07c2190c1c9866123e120760c984651a7a172c33f480f85f22b6a401c11908692006329867e8f57069c0fb4609861e182236dc11915dd18260ce832c8c0b1824302851a8817102c3d586da8ff70a0c025833f04b20c3c09c81d48f570c64980477b8ae219fa36dc6db0e33092489246db85f6092c205821d041a1b6a373c27306c117ae0a2847e88170bec20545b988ce1792205c40b03362ec4110821d1921102e373833f0496088410e821f20c20a3c20583011fea0d3c04b84a70cfe1eac91e84a70cfe17ac3f6440b85f616e4125821d041a0354373819b21161fec7b9808721ca419485c83990902116422a87190ef6028c24e840a8ef744d424f840a8e330ae48f2871888171dec2ab8a5516822cc42058b448ef71dec59747fba116376401f905b0182140c18f8d028e434b8408e45b98dce0cfc83085af0ade129c3fe87208adf3dcc04383970ade49642dc472184961b9c3f6822120c2087c2d787fb15aa0354141804b067e376407e863f0dce0be429a87208ff7041425387fa8fdb340413a87ec8e43129c6ec833f10021c8433f48018d42194c190847f030f12043f9845b08ce45ac0c347fb81aa0cfc69e83f915aa408419086a10a6a43c481447ab83ea0354141804b067e0c6c31f8d030a261832390c33f08fe11a487890290ed91c6650e929f17011b9e17d86e70492066c3fd881a8dcf) (ReplayFast.packedGroup 6 0x408c33f8605045a00248ad931104e90ace01082b3056b105c08242b3802200848ad8eef06420ac61258073982e491a010c07300222a24039802105470ce40fa924a8543004412591dd174e018a142c5130fee159a13fc27f0fa60a843f4427f85760a8c4b18993130a10444c6402180e60b841428073064a00840fa803f1e3a47bc068810907fe09fa146c2ef240616dc2dd82671df909fe039832506320c9c179827e850b48dc039426980ae0e12010c073002200845444139801248447d9402180e60c9c03981f50672008478380f504d202d405b819d0352075423592250a0214443ae813915de11e2134c28504d201cc19c81f51e0e0ffc13f4285863201ca13fc01122b6089467c83ad054629f45138a8515162a0431181df214d09a6179807380e60044171900c80e700448ed826921ca403412591dd00c601cc33582fb03360ff213bc1ef035509d6008824b23ba03a6680827301d109a6008900d04960b8c00891dd0042303c11c8ad88043004468087ed04ce45440104239990600fc118c5030b2d061e8118e8282f32cec13a923282cf116427041078c9a2002039cbc3038e01ca06ec0fd01ea0752040c6a1101501ce952850b1d05018e278827304d2204436d839119f500460089060804b162434c858b0c96181433f401180c60374175807300c60374181819b01ca0094008815b020e02040b8803b02ed041e03180dd0606066c0f9807300220cfc06a80770ff60a64812850b1a06098c3fc810681cb004c23240dd8022018c03985ad010901ce031807305d60392039c063004a0394176819b104a018c07282ed00e63fd41268011244e0c9c192928b24ca037415982b512ba4a0c1d1878d0e4a0c64870899e81cb01cc07240e99042336c1cb8dd481cb004413f40dd81ca209c945926507461e34392831921c245b415d897280e7018c039923681b30c6454c40738b5a018e012806300e603a406c80dd05ca059a06ec5a500220a6481f80dd02b605c40bbd10304ee09d40bb4167802203a40ad807300c600948278699051a4094280850b02f2061c0b391b70b0a440a0bcc0d901d2018c012904f0d321744141804b067e01dc07f87fb065a098c0ba851681b3004407480d9010903a60bc82e502f2018c012904f0cde1694074829903a20b7a0dac32d09c6137c22981b281d30a340088063004a413c34c80d9030e059c2c280730d3a17441ff833f1ee6021c12180e9061e065618f881c830f20a415882b3135905e6008802500e606d20b3c7e50d95036603180251ddd01ce03180250ba2025c06c90e305ca01ca06cc063004a413c34c8609012e174487180731dde02fc0d1912500c60094827869d067e0a3490081d480e744940088063004a3bbc35f823880c700443e780d500c607c403990b702b601dc3fd80d880e700443e780630506012c04b817923de01cc89282e502cd05e6141804b033a02dc118416780221f4404b8025018200fc3f64063a24a061c00887cf01aa018c0b3906503de1e9c012833f00a245a416c817903aa40840d087cc830f449400881670f9e03540319065204a142c8b18e9082cf025c00887cf00c603542d4809700221f3c03180b70506012c0f7833f01aa06740ea813b1cc6142c74840638022059c03181870d2e458c89a9125051e18043f0418780c600443e7815b22aa03fc06a833f060a48040ea830f01b340843b6406382ce00443e780d500c60b9c89287d1100a1db2031c011004a061c0b387a71ee6021c12182850902116419087cf01aa036464790e5049a40843b681930baa065403186e6850b061c012856e830f059c8ad828505ce00443e782c501fa059c8ad8097018200fc01d8285191e066c25380d5004a0cfc19087ed15aa182c33f8653030d0b160b383210022025c060803b007e34f464790210c8d0a16253809700221f3c06a833f050a1a5c4158716850b0044647822b0a161be20b3c0110f9e035419f832d061e059c0ad915501fe075414282e724010a160088305065a0c44892833f051e1ff20b3c32d06220cfc0b382e703361a840b2c1650cfd059e008816704ff00940dac69b03633dcc04381b10722375c13a8d8482cf0cb4188830f04b2096c01291ef0182456c01f803b036a00443e780d505ce066c350853502cd06d600887cf01aa0a0c025833f036a03f40ea814b04fe0a6433d92a70b7217a213fc01104731f443f641b580221a6c69e41b184e609dc7b98bcf010d06560ca82b9056a2a4c5168aa3228a03620cac19505622cfc5298b4917d22d0a0cac0d9158628e45f48acc82cf0a0c025833f0cfe0a64302854904550596305847e81cb254c15d89e6804b15b4008802506421944325832718f6004c0b280e50f9d0596141804b067e16942c58823261d03961908c7b0026192c328833f04aa2ee43d9867e81b330fc552406394d612fc15c8a2c804b00440a08c17004a0c6463d82e12625010e517872d1529009660b8141100e00440318025063e07b463d80d9027a4c4a012c063029a00942b685950a3a05042d28577049a004419f832d017e0c4407283ff0b9619fc2f9804305620acc4d689651342269c05884c10d0e08e410682e519d6265a021c829050a059415b804282cb1a1c54e8975145a132451f87bb1d320594933878f0e0e1d843db827f07c6086c22791bc81cb))) (q (q (ReplayFast.packedGroup 6 0x1a6412a85d2856b0ad40fa8bb2856b01ec20b8fef1cfa168c5d985d303de1a640f942b3802231148a98bc8850b083433c822d1ff6277a100c28b07960ecc6da407b9dde080403d8c0f043b004420b918e80f7454406a80970ada01ec03c80f90bd50806777856d100e08041428105038a4b9c2e582b301aa40fc110821d043e419431382b50d923a04020839509010ad62e591c3040a20642ef42b3820a172c8e1914f04ea004c17189df04950a16124903f05090aae21d837a803b117478a8eff08c60074786420180f607c485c81c501aa0802154c52b0a510a7e7998f01003a3caa146cc7b06421c7213fc51b21e210a423d426781561f7a0b6c44f02d907ce18b832c82ef00fc22d40bda49a2912043c0d12099016e346868317050076640876f23750046008801d010e02f401d805b010a25bc908833903e6419a0adc0f90076494202dc01d017a03ec043815b01e605dc008805b201a0c0c0cd83fa82ef021c00e80bd002203cc07d80f90076056c958805b201a0ce47f9819d20f60fda02dc01d010e016a05ec01d010e02f485040e99fc61c9a05ec0bd02c2007205ec01d010e458c00880bd07de0984281815b236e05da05ec0bd03e2021c00e815b0022055c0748201a29e201c8e19036817b021c008801d02b6458c8a780e8810f0074043827f0402099c3f880bc84cf09fc1008c9704fe00741008087051a066c13385d30ce602f601d80bf017a068c3c190e8851b1a741598267a1c605848744201810e080434c827f003a004413385d10fe2173c14f83ee84cf021c100827f002e0074008858b0c9646dc133828d0552066c074805305410aa600e80870402162c8db82670b12192c34c827f002e17ec3ba867e85431a64162867e840309fc043801d002208042e887f107fe0fbc14f91a502c22094008827f056e264400e806112aa11fc8f491710492287c3fa429f8b3e2ba457292a5061e1502100c27f010e007400882010eea174c339829f051b453c403856d05190a7e00e82cb054203a41c98053057600f4169428da54a16fa100c27f003a00447648267051a03a414f801d010e09fc76482670402014c17f807f07da17242e58c17244a472c8e68469090219fc22d834d03aa0c4c24a864e853f007413f80111d92099c14680e905f6264400e801104fe3b2413380870b92172c1ff8061053e305c8e58469056e19fc30e816123ca25540f29171214e0b8c586428da29e201c2b692a50a8109fe17d819b003a01e403a807b010e004413f8ccd01f203ec07991511fde174c339869908fe0a347409209062d0a3605a8b7b0c7d09fe17d819b003a01e4043827f0d32173c32a864b26220a34133d1c304cd0a3603d85cf00f24c44078867e84ff09fc777808684ff021c008827f050b19ac5d4427f85f6066c043827f1d024ba433685cb1cfa0c5a13fc08703de2eca133ca59182209cc5e240e987de007476480e8810f0bec04341b1816a18fa043c01d0022021c03d82ff23b504e618c825c810f007409c808700c2004417982e31ee63bcc2aa826722ae184c0d883ff258e04c458991e5161509d62b982b484cf0ae42ab856283633dcc59085bb036104e6008801d027201ec91b91da827304e400e803b0022476c90890e925a60ce43cb8ff2842f02d43f5413985e6007407d808702720a3477b81b1802248ea0bcc633235904e6008801d040a025c12e859d063e47ba043c011010e476c1938011010e476c2bb8325063209fa074c2a105760e2409c40878022050432586550ca20074043832121ba3b24150801d00f60aec1c480e882731b6c13382731b4503a60cd847f090203c422d867f08c630741338c4c810f00740a080fb00f2066c195907b06c9008614980c0803b008400e85d1010e1a742e780e907d62b62074c011004200742e892c107d606c2043c021003a17441ff82750022066c412896f049608340bc813901d2021a0bcc01104ea008400e819b104a25bc125820d0ba20ffc07481788273092c13a8021003a1fc405f81a3027206742e8801119061afc28587ed07da08b496e81d481d30adc8f2896f05f20b8c4aa806d0e45007613a801101d225bc19380e904ea00444b782f70039018e0098812803b0084008827501d225bc0cd869f0672305c154801d181e14cc2cb86c90012159c1558062803b0044074827512de008434f819b0552305c86b8339064a0b8405f8063050a305c9128325017e01040cd82f5064a0d3419c8017003a11fc1f68383042e137a154cc17069a0ce4403856d0e3a4a9415a82ef0a0a0754154867e803b1a7c19c831905ea120423f845b084a007440b42ef900e4a9415a81d505ba19fa162c543070a180c2ef42bb8ee6099c1398da0856b0c4412f42a19022099c1398da881d30ad417180e906420a82074c01104960b8c8ee80e9056b09d464b82b4856f4a4415b928e856b004413a80bf182e068c0ce82b484eb008413a81ef03190ace15985d2856b092c10682e30cf23a0a159ceed20e909d60108eef004209d415a40e980c610b4074427580424bd401082750d32095416285d284eb456c008915104ea15dc010832d182e4a8c1148cf909fa0acc15d8316858b105c01042bb8042070c0c642b3802218747f783ff1b324a6a13ac0110042092c1068203056619e4740869904aa173c325858b0b12) (ReplayFast.packedGroup 6 0x20e1c78083007a46dc8b18c370a0644945db43cb87b20f046da438f9d92020a1aec55d0cda2d22041c01101050a5e3368aa682e7198c86c40838796020c0da801f06ba0f9c247861b0c320f2c29a82e7010606d400f842b22c6021462b867f0ae244d41c7829702e5123e1e58083036a007c215835d091e458c04285550a360c142d68523836a088c00f451b81fe146c19e847f20ae052419590c71b91146e170833d08fe415c35083e70c161dec1d843cb8aaa146c1ae83cb22c60f9c5be842b028218ac62b87fc8a3715548b183cb16fa10ac0a0832720ae0c12215c35d010610ac0da83e5003d10ae1ae83e50797020c2aa8fe9169d0d760428083079615541ae8667084f09540a0435d810608041e58427010a0d742aa85ff07e21ffc0a04427810a48741ae9163010608041e58e7d1b9207d45be830520ae021490e835d22c6020c10083cb1cfa37240fa830516fa15542a383f1028219248b585d486bf0c8489041b5836a43cc6df41b5877a0f146d84139a0c240843a840d187263dca041c011010502f660d8a82810702148e4848f027200f40688c37010602f48b1835f03690fbe710844d1e650cbe33b825503e506d6027900f072a3dcc716830f0b320da4918838d1b6609e478f4139a2c6472409c835f0a4614d4307900f066e10f41ca85eb226a113c7ee87fd0e862b943d285d70bd104e68b181b506be0cbc1708139201d0cbe182916308fe182c50f921b09fe403a09cc1390609088e335900e836b02142d68305044600f400881b48447123c8b180e10c8219ec1f741b5810a16b41af842b0a6a0214070833f08fe12043058a1f0292088c2cc81b5065e109c2f4851b211615d43a841b588c615141f2845b020e06d2215c53522c611fc3058a1f044613ac10484630c8e44d461d435b88560d6a1afc01106bd11ee10b87fe86bf15548f6835f0cde3b24042864d05ce1a5c2b1916304aa2ec48a7847b0aee1554301861923d61ffa301c2f707fe014c1c28471239a2c445758b531652180c5044563810a158c14b466f86be0214326835d0c3218ca0b7c16f14ea157451c435f86be0c9c326466d8ab6155c554464f94be2cbc5b0925716d10d7e182835f010a0c1419e82db0c6619362aa81408c7f39dc6c087bd1cc90a5e8d88051235e035414b463384aa1ffa2aac01d010910f62aa843c86a300441a8435580220d520c5c4b10315180e0f186028c5f004452040cd897e0332313c011164518260088d3a84fb004413e428180220a0202dc68b00b510de24684570a060ec400d8505086d125e1068496800f0d5c003460783fa1a9a302c0110e19180e2cd89da8bfb00445c445fba56e07ca2f9ce031c3209b46b545cd8b9a130c539428b89761734532420184020a2c79083bf1b6d17ae7338f1304f236c219bc011066d010e0218ab08bcf0f4c79645e5968e2cb42618b348bc32ccc2608a4e8bbf3b843438b4c8943128c250845709c5112e220844b1ecd0f2e1e58dbf20f236da1e5c3cb1e160f5c79843cb87a20f2c789434788fe4b84197404380862ada152c347054a401a0eec1dd25aa47c42fa8a8e8b9b13142648b72837b288450089f70c4606f22decacb13ca2ae455292cb146d16ee5b28a5d25962d420dec689037916e60f289fa8b6f40bc2f2903d040d12ee53381ff097212ec531423d847a3ada2d4c4bd097e295a1c7d16323920e3c1d8459f8b161a642ef85bd21e1166607f80f703a9102e205867e8b13169468845739f6608a22b7c0b5016e008a2b1d1630fc218b463d45418d1e0d12232c62f08c905d60ba829c8a53083411384978cf2408a1d9c4550bf9023e33f84970bc2023c1d945178cda19dc2e645119dbe0e5c68c450f8022463a278c17f0939138625484bf14690aae25e82aa870f05fc1c344b78d0e405a20bc2871e790c1e7f98704836b06840da42df96524b945a8418d83e2473a00ec4171ec600720b2d3111a5100760b281f1003a0632167c2b3145e12dc51842b3897623f210ecac1096628da0b2ceef043a14cc03d82b3003a303c9738eef067a02742e58164843b007410e42b3a5ea13c2155c4c9146d0a1e69783911e3502f601e8c3880e7181c2a6401d803a03ec07980bd00e60a1c00e80f301f602f403985d30ce60a72143c67d053901ce00e80fb017a03e4039828709c100762d1801c853f288c54e401d803a07c45d9401d882e0a1c77785d30d32305c86b921d17b23fbc10b80730022458c27882cf05be42a4155906318f60c1c1598ad508ba007414f83931e8a3c0c8e693091e6d0a7e8e6829e89fb004427544f180e60c12270c0a5256208547f94495802211ee6d892f31ccd0fbe61b83ee88cb05f41964431849e2a521fbc17906590fbe8b1813b05bd0b1600882c4876715c431a43ad802608921d1cacb25ca2aaa118c23104c10e560088bc918e609e4609437b844e2fbc112437580220c5e55892e51539097612f837504b90bbe7898f4305a70e5c69942c585723c4a15dc01124e909be0088c4518e609bc60942b7802234a215ac393027e39ca159c011050e13aa10bd1c3056501ee32585690b2901ce17d82f9042e0ad403d90630496105c52292890ba20adc1068679054e01ca15cc01113ad085e1798079056a482403d80fb0ba23fbc07980f900ea168c2e986730d322dec10b81f2856f)) (q (ReplayFast.packedGroup 6 0x72603b847f04060074830828f02720c8412d825906221a84011840b06de01020ddc24b0bc20bec17190e5003a072418f83210d42403c111827513be125c00982612106144c33f860d002242f426f80cd06c206ec0f8c2791b7507265d3900e82eb119c401415988d2041a061c5270a3e3d12060c48100ef058406181c900ee030405280b706e60852061c1c901860564079819d053905660f882e9018603dc0e4801d065605d41028562818707c417a82f902b2041406180772192463a0acc0c101ea07240ac848e8a87150c1c245158ca60d3a215c72b0cd102862a2842a810f0f9c05080870a29077614b81dd0aa9158e5ba900e89f3158c37341c982c20722162c2c509330aec1cb862e88ef3fdc09c41c985fa0bd40f884770392056417c80c10186008401f918e88ef0bd4060807721920be400882e50fca11dc00883ff08c61f4467c8b110df10a4637d8fd683a7080c02e80228377357c7ba83911f4d021e24c83b080ef05840ac80870182029403b821503e206746e4407785ca01da0aac0cd06a101de03b81d303a207340f88dc880ef1fdc052808703e206ec0aa8077042a00820ddc0870fee02940f8847305f2085400e847502b2057c08483ff05ea06ec67c8ad50ff60a44187902109f11fee0f88473003a11d408483ff037633e404387f7014a08548ae47f98cd6095419083fd04bf097c28592248fef0584060426f819a3cb2060c1f10201021e0b080c10fee056422a905b0a1209bc05b819d023a021a137c0c10fee416c2818c0f02b203d450c8d0304de123a3fbc0c108b2439484b47cf8c823af42938ebe8c831494290851f1d8118c61548e750a3e39ca2f2c21d0c8115062ae85e4831b44a481082630c62126a069c0d315922a9456385410aae2e4a080c0d70201034e97591e501a5030e00e80c32019034e5508aa9052e30aa060c16102b211cc0f880d3031a392c01f905b01ea1404060915b1f9a44f2069c16108ea11cc08282f9003a0b9417a83ff216e034c06a822519f206ea0eec55d0ab61f3a0ddc1bb03ba3b5481641bb83ba4bac8f2829703762aa20eecac9146e2a94563855703b9155697285548feb16140d041bb89ea30ac3c88a8f0f8606ea26dc4db028a07844d3457d958e2ac42be8aca8fe3074408e80da828b136c0a28a008fdb26944d384ab13590f1e1e38f128e571cac6a0458f9dce39ca0d2c0bf034a163a0a2c1e90289062e4e589c30316269a3f5c0af062d1a6e6fb8ce304823632314c3f709bd05e60bc832c8bcb29c43f58b6a8b9b130425f89ba8a8f25a44b384bd12d9033e155869b1479033606680cf14ba29cc2588a688247048c4e185471369048e31481228a8f12c44e544bb9e7a39c47a08f351c4a148494a41ff83fe12ec2f285cd0a8d1fae5388a79097e2e1234dc4bf159518a625e84a9138917ce00885f28bd700442f542a7854e02e2259c0110d350e568ea8628819b033425940738b5601ca10bc21707291b6e17186da8fd3005c00e88908fcb058469447e1803a325a3efcd751bf6111c6f747d3a24a19aa3e7cb8125ca2d22263c4c703fd1ef60f492aa896748d425940df8fa21d4406f43ef87de3cb237ec16f09921bf23ddcf351c4a111c7a047a78ffe329a3c6d01b07f91e0e006925a8ef7027c341477582c20bec0414629802e47dc314477382c2020a337c66f1b610d3e1a786a08edf41848ee4381870211fa3b6d2631e7912ce5b284b316fd13e607a83fc83f307e475f84f91a1d1d765688ac9098228ea396c243047e3422395c243047e33fa391d061024e1d42334ce671e22090469345e18cd237822d4c5a90bc10f561ea907f1e590f561ea8db1078e36da38bcd051cda3cbc1208d2a8e2739c479e82411a5d037e6f082251a2201541fe405b80b61a1c3488b8681b7036c06f43fb87f6036c5be421d89c20872386c46308fd01ce1c080728863347c218412b8b3604aa382c01316f91bf68bd8ace898f1bf426384c5156d1bf651e84c3145d1bbe3779090851705ec24e41ff851607fa37ccab925ca2a7a377d06f0b811b9e8aa87d105291b6e172808281cf27ec073902a8d97056c27146bf9562329455646a792ee19242078ab082f3138c26f845302f11a6e0f486fc8be316142f8468380ae075404d8022836742ec550417982f219ac0d946818d3a180e2d185ce88630fa40ea4043950210c402144398c0628bc0558976885311c421484388cdf36f41cb8cd6882325ec4b08981082225ca336c97523ca25ea326c5a310491926202840112f506ae0e381aa8c8f289c1278a2a856728c454f8ab905664212320cab1153a28bc55784ad2109182e004838484e3397c6c582711d65180e05880af12c10a562d782948bd30e1400985e88bff007405f45e9803a33141c245d7863216b48e045bb99fa09e466b45b7a40a2cba2d0c59b25d915c691790d48ac740847e54555a2fa2b222a6cae3041e2a922a3c5bb1419069e4bc8abd153e1b5455c41a1816209f20adc1a703420752041c01102b6020c9588053010a03ec6318c5b071a31ba2a2c4011d9d146e2b58d1e82b702140ad8082894705fc251448f834606740ea444b803a05021aec5a10a99081e2db8207089a112a14bc35d052d06d671b851313f1007e0da801e88572acc2068ab086770cec204840712f90e3e8e585ab06c9) (ReplayFast.packedGroup 6 0x39a08dc11b159612c4558411b8952046a0e7c75522a903a60e581cf01d1018e031870e8433176461e41dd881e0772104c68f057a2fe2100c55d06d5048603881e30d26156c7b0812083bb1a3403790c083a7130425b41c78492020a0dec029034f090449541a3a37e1954225419584921dca0c9c3ed091d062e2058542830f2a4c9728a968307166c6e64179935e103c5a8415b86e20dcc280860a82b31d041b6414b965a02c45284145841a449209dc1b9227504a62ed81110251048615f8348823b0784036868f26064232084d005010103be041810481cf01dc041810881b7036c348927e81b72b1c3458ac8811f01dc041407380e62cb40f18a0c80e707ac2dc40438b2603aa020c041004a143a020c04104920be48748025136e44948a782ca8083009497c824905f243a417982fb045e009460b8043224a453c0088481244a10ec020820107aa15ac5be83f31a3e1c42021c02509f9010616582b5092900960128041014a303c10a4041842e0096012805d004a005c020930d02c2021417d847f00e610642e4859e808310640128ec902c243a49868085224a453c407843b05e60bec11787830db60ffc2e585c9190a004424a85f301b60c7c02080f108b6010c0478b4e80830c7c00880610aee129426a8041101a056c06280ef028a06f407392e513da28141fa895681df004408e81e101de1b0c0a386d70f261cdc7ad84ef162e09ac584411d802204740f292e507f1047626d818b1369036e179817907ee03343f792ee80bb00ec05c8121022d010e09f863f1ce101062b3867f063e18d2012c025017202fc60784190b960c948df81a306560c7c0ce8c17172a4184020857305c60a12020c41907fe092c67c896f06ea34a470e81a70e5217a2012c0430832172c2e4802505f20b8c17d82f3101e04ec020805d08fe005c08e845b22d64b8439180db050a1c141fe411d8caa1eac2298c170296146c0ee8e8308da11dc391405d85f20bec23f82f3002e1fbc2f0805d032611ac83081590f56119408e868282971d441fe81cd038e07445bc8186804b10642e485cb0086005c0c1804103a6052c17282e105ce009416d9057068e32142b3867f0c6a036c18981948297037c0a583e90e46418409c8807063e0c647fb815f0c3220720eec56b07d2146c218815f069a1eaa0e9cad50fae064c10487d108d6201c17282e105ce075424087ab08b5060e2e485cb0a664c4400487b300f619fa056cf031a4a09047324043849610641ff8cf9008619b400880ad0fd619ba056c01119f20ffc299837106ea10ec0578d971b0236f466b8daf1ad601b40c1404399f217242bb82f505ee0c9419383190902206c208801103a610ec1ff85330e8e1b2422a80430a96087405641d3887219ba0e2c723075a0ec20d9cd570432338a056c4bb015a36ea0aac18f1b71052e1138ffb0a5104ee299807b2622002400589df051a4182080cd8119ae09046de40fd83a611ac3bd40e183662a32069c5b70b0a038205bcaa720562b1a025c0d3010207bc192832b063e01dc182804b20ca071406a8fd080970ffc05b80f5016a123c16c813b19f2012c43e88970b8e1fa2069c08100ee0404193830507fe007407e8a1f19f2004406940fd810201dc0808327060a0c8412a80fd05b6041c03b80110296408470882230901052e1048d28820303f40a581f50202175c162414b81020cb40aa830f003a01dc182801107fe07747b9847f0292037207ec14b064203f412e814b01020c9c12a83ff04fe004400e81dd1ee503f6040814b064e0954807801100ee0c141ff803f01fa4824725802105ba0b640838cf920e617941a8414b8102052c11c81f50b5a175c18c81c50e4d08e600e834f00ee0c14196830f0622004412d866b0472128406684df03e339c40f88f3e84b744942d7881e829702040aa81f505c216b418c83ff00ee0074080837b007e456c8f78e4b0042432467c814b0086004412d845908d6105a12dc6fd04b509fe01f8a1684b73d0c1e08f24843f0b4c789415985f611fc0ac87ee83e719948f9415587ee18a40aa418194be103452e4177877604fa070c5811695020607080812512291408282a7020a092c171822d0bc2140496640e182ee092c10f808121ea041407082f305f647bc174803f06be007428a8105030243d452280e100ee050419681f30a6a096c147840b08fd05de0408105003a05dc13f429d9a560e4478b427f8496087c110808121ea041407082f305f647bc174803f0a6a0d7c082818121ea29140708077003a0cb40f986a104b60a3c13f42238326116a040c2e301020a7400e824b044600248ee9311056d0a76040801d0282310c05d8fe905f618cc03b80f08447461411685490f4d05de0a0832104aa2e54845408185e6092c04082fb044617840c0805d01fa03d4101875507d606c403b801d08d205dc5b3422380220b8c040824b053a34a407e8222853b0044040829d1a510ba6904856f0046285c04b832e853b04e43a8831f1c9509661c883548447416c01f850124123a0a0e4cd3303770e4478f417788d611a423187fd0042041c0bb8480830319dc253908a810308bc12582fb0376087c06a9065004e07148728077003a203c23f872108760044807843d066e0a3c0e483e508d2118c0c080810659060631b810703020ee449582791b71)))) (q (q (q (ReplayFast.packedGroup 6 0xa865ea8bc1172e1544376874907220ed45e98bc70ada1ba413185950c5a0a82000c433083a0004603846e8003139c27283c30f3e1d6c3c38001089a4c620bbc00702ee10cc1b3c44504e6122a0bbc33500220d9c29983e518e205dc62c43678ad61654638863706ce2e842328c59214611545f68c15087606f463443679d9231641f281778712317208fc4551959045e1df879f0e7e303204bc3e51945001e008848b000e05dc60783e501f634a2003cc0f000e02460088c58800f001c033c01118bd001e0bb8451066a025c08b81410c6e001c008843b188e0ed43ad86ad0f0e124c23b8c6908a631b2003c0fb028201dc23e848709ce139448f8a6516a228541b380111742311c5f680670122159408f8006890f139c27284d716dd11f6227847b80222fb2228cc0f083a121c19a8451089e0002228c09708a20ed43ad8787022e050431b8477034611ba23bc4e709ca0eec2654177802205da236c449089e30120bbc1170832122a08bc011066a00745f691bf18da31c46078c59182a11341cb8ba1022e088c117817718bd025e008848b002204e404b86c1126a31645d08465872e31c221fc01109150e961de83a4866b004463c427b82164b94069425780ee020c0f791ce83c3145c7f540bd8ea2095a00cc0bd00320a0c06041218022048413d82f715c1054e03681e10f221e4c36b814702a606e41af427b8182262c1328af08413079c104412195e24594060898b073a2b82060c3350182048455c807713c6078c00e8abb0d26004484887390f2a2ab420384f482430074060801102422dc4972840116a5048603b80c1024207ac0f18a1482430304008807721221cdc3d68121142a103453d90aa8243030419a801121221cdc3d687390f2a01dc038812104f608345788295027211b42328b73010610fa236c3ff215616045a84465852a20147e5443f8ab615fc6b1433581020cd48928077038d0cd60088af1003a2bcc060833515d50306060843f05ee004403b89fd166a079400e8b371652101c2c090cb0f261eb485582fb153d110600889f08183183c060443f967216b457a430f8f760c3c711843f033d04a6757818f1c1902b60c7812901590c3e3dd8441089a3cea03ec07d061d10de03e927680c701f4031443180fa16fa026c07d0099064e03e8192885301f4387418b80fa062a040c07d0101104603e854281fb01f407e404b80fa012a0bac07d02e9069603e81a4881701f436543f980fa10a20d8c07d03610fde03e87fe87eb01f42cc430780fa0c1a083c07d020d09a603e826887e701f423e402180fa008206ec07d01b90a8603e82a080af01f402b43b980fa159a0afc07d02bd0ece03e8726875b01f482f429380fa0a4a1bfc07d1b910dee03e911e823301f408c437780fa3fca1b7c07d0b890d8603e867e83ab01f40ea435f83c243321adc1e321f10d5e0f281d914b907ce77a8557081a07ca19fc07d0ff90cf62bb914c867308bc3b98cf8862b00f418a4257a3c61e3211ac22f0ee5085e4dd840f16c908262ae82088007063c36886bd0dea0014001806b068108562ec84470226157a0b3d0a1231d02de11784ff19f102261ab808d0d5101f60088c7718262fac01a82150cf214bc63782350f5e1bc43d28c550bb601f42f7844d18d6482c10b407d8cf2304c637823517d6083433e8673067201f4226808900ee05841258557056a02da044cbeb00fa1134635860f02ce43ec633407d8c1e2fac33c8c1318de08d401a87af0dda1c540b38c6718aa412c84d85db0222085422a86f10f4a1bd429f852f03fa0cf419f8339032246f431b814d060a01f447a922d0dd6022412b8c4482cf19e46098c6f046a2fac01a87af0de61b3c3768767042a1764223892b0c8a3f6c31b8483096a06240b38c6a842b085c052821486ab007403b89e6869f18f41e68b688523044c148431580a60c521a6c6090afe1a14808429b8d160a6a028ce2700a2380a1a3cffd2216115407d80991f8a493c20c4051845e090411a8cef1c2e00f4028432f86ee14048e641b5886e115c37b800b001a06d2188c52b0ece1ed4188432d86fe13ec3ea4313864e15c2188c58525250c3e271857b020d0ba629385d9088e243c3b387b50be10b8606a8e5281d3073407442d38a1a0b4a16ec03d21d904e600e813885b707ac4e980770f7906c60f781b085b311ec80742d38a0a0d6a162c1df22fd0afe30a90e4856b174c01285ce85631f7c158819f088237d2158c43f089a35ca147cd15051e38542208eb4851f10fc2268e0c8273050415a82b1051e0cfc19087ff02720af62348754856b4494158413f9cda04fc78542b182820c8486e42a786560502146c2052252478c278428585e6020a13fc533177d03be03b80ee805700ac01a8cf284d709ac349868916d109ae59786851665096e20791b30d9901460288314849344941304223807648e20cfc0111c5501662318dee8083007401280590081015622c801d004a0be402c8041009a015405f84d523b23f2a026d2d323ae0134027819e80b319cc111405588b20074125820d0cf20104124820d0cf2475402a8059033d092611382b0847326e44ac89a117c626c2113c2270b1600740128699003a005c1d985d2844f1f8434c801d00820094111c67d0ba507c631084ab096d06ae0e681aa81cf00440f840d581aa) (ReplayFast.packedGroup 6 0x293c00e839d12cd05e617a8a4e82ef297c52e8413002215fc31b814101c644ca0b6c01114ba0d5c0f9415d84560ce2021c04314fd056625e8ac0808f1a74023860282af00742c483050d3e0ad209dcee10c2d043601a810c805338a479c8029027505366c88d791c02009c0868df2827712941878e291e8e043473a411f9d42043471c4117802236e2086c3410de61b3c37687671256243c25a8fda8133151c2e692d91395025e874803b25a648443cb8376801b003489c40958582104c346806b02764582049c01d002e1772000c0010d65024600087a080ff01fc79883c71e7d01fe03f8f0b079a3c3a03fc3c90bcd019e7368f011c420fbc1548e08809b05e420084051379011e00e80251ec500ce2ec8311084100b61f6815e801b024c04a8430800300341da802d006610fc0168001066a482c8648455009a019c0238cbb197a32e408b8450808f0cd424987710dea01fc0238537197d01fe0008c350aa2331a023c0470669019e026802d087e482c000833518163024602811707222fec1f28bf6809b00b421f90c908aa482c000833509ce13940268b991816300460280fb092618f408b876b00fe2fea026c02d087e4324905804d01f6019c01690c908aa482c000833509ce13946148c35185a124c31e81170ed6308c03fc785013206242674067887e03ec01690c908aa482c000833500fe32f40338cb880ff00d42738415052206240a691d680cf10fc01690c908aa416c281920b00020cd408b8047068e32b2023c4e7008d01360168001066a139c98e8bb5175e011e1748d6c805b0cd4026802d008e02446494047805a01342368334805b0134023807f072e32fc03f8047005a000419a8097198d011e033804d001a000419a84e709ca2f4464c8c930c7a011c3c0810c808f00345e88335000232640268c930c7a019c27384e5008e04368fa84ce808f1e243dc83350d4a10fc0008c99009a324c08b8c8b00fe2fcc02383e51911011e2748047065901fe033804d001a000419a807f17a232646498ba5021a045c1118c8a822f0f04665410d80fe01346498335012311345f9407f809a0cd42368091009a01fc5d78c05000201346608067006e045c1118cae80ff02440008335023e00dc04b8bb500020cd401b809700ce331c01d8335006e025c00b843f00020e24654805300fe05340ab815d0526008c08681b502d9047e5f38001066a00e404b8c0a81230cd4026800d17ba11240ac80391781019e0338091023e00345de411f82ee10fa048c04d01220cd41df846d005a10fc19a8117012e32bc1f2838b1945025e296811e80cf019c030801d009a000404b8c990102316464a84e50b6a090c5634097805210fc19a846d034a0e2c150811707a6025a150c43f0002330465481b5877610720d2c029066a11b4000838b034a0e5c66341a5866a14b41b687430f0e10fc08b8765012f025c6574067809a10fc19a806708da00dc0ac817781f600445d04159866a14b4006800117c22f7408fc3d302b21d92033c43f001a2f4407d8ba4809b0244033843f009a06941f2811f17320e2c5fb411f82ee000419a84e7089e11f40da838b176a047c5d641b5887e0f94000833509ce32a408f81b4834b019c0268177066a139c1df81a517562fec1c5844f193e0a8408f8cac854313a42728453076d06960bb84e909ca0ef408b87c516b2113c5cc8c010716197a026c43f007603ec0268157034906d6000833517ee3284654844f08fa045c64f4177805a00dc5cc411f85d21f1208bc3a50e7e4922033c00d076900ce21d90c8801b0d9c19a83bf001a00cc1eb87c5088e0cd41df8433001a00cc29383d706da1d0c3c382a1022e0f940338ca3071232fa08bc0330a4e0f5c1b687430f0e0a8408b84e508ee32ba006c3bf08de024408f800d08ca10cc23d83be801b12940da845706e2442c1b98cb10a0a2eac00684350722118c0bb411f88de0efc08f82791845047e048846f08660efc19a83e5023e111422184930ed61e14150845908c9110e6508cbb088631041c885531759111688588ad197611145d6411f8e961ab43c38493054209e408f447b87b2139423d8b5088fb139c272848d08a62dba237c433066a0efc237809088f7139c27484e516b210945ad447788a62d42237c3c506fa1d6c3c3876509ca119422c8b50886710cc048847d0669111e0088c68888713a49364433887610cc1df8443088e119613c8c2c888f1d1c895921f0a0a003421a846304f230c460f83911739110e1df83350876110c22382791851114665683e5088b0e446504443915a3002219c335089a0efc13c8be6882b1054249441d87ca32ca1dfc001002231d2150c3d90ec905de64f81b51945047e6118c2d036a30a2033c4e709ca12345ad4007815e2d8a000c00101220cd42968067000e045c22183bf023e13a42728c0116b2118c604838917ed001e00383b480cf05dc033411f82ee019c19a8001000e05dc1da82a10a42047c04843b580222f2a150cbdf076a0a8465843b5889e3252150cc950a5a045a08fc44f022d0006000801118e1000623d8335000e05dc00090a308764c44007800b001214cc8db8fbf09ce139460382a1083a047c61183b51859107627384e517562ebc1dac3c30999047e27385510dda1d9c487811f09ce1bb43b3890f0e921e7c1e184551971)) (q (ReplayFast.packedGroup 6 0x22c351890f1df2023424181271f0500ce231845502b500ae008802b2216045c08a83e50aee00cc90f817d236e140c284846b08e2022402c83cb0bc5016601591b70a120c54885811702fa11ac90f8053007a15dc019850308e202241488059045e10ec149806a822b00ac90f910b022e46dc2848577006605f4281846b08e202242bb83688113035c029803d06120eb40d8838702fe0d94678819b04dd016601591b70a12442c08b832f243e00cc2bb80590612090a02cc053007a0a44150806b00223cd40aa8e22805700cc01590c9115a0dc4280837300120e14231808908d2489400585030aee01646c58ea507ca0fb41f58e9b022a0f1414781291d5e01ac31e8b5704e20c8c1314059806600ac86488ad06e214041b98009070a118c02c82e91bc9016601590c9115a0dc4280837300120e142318469244a0fb41f5811504f237c402c82b105510456083840a81133ad413c8df4805700ac0198089002239b2044c089007e416c2808577012100ae044905b0a0200fc22c8455087600cc2bb802b01230fb41f59209244a064c06e81d523aa0e1420c882508e607da015c02b1f22353c7c58f8d0c7a154437887a503223d22015c02b20b6140c28e80a506f2024408a819f1f363554120820b0dda1d9c0a88cc30c8a3dec2418ffc822b0de4052905b0a3a0244015863d022a33cc0d38e3c822b1c5c086409180563e4c6a88f971c76090410585d90226326c37686f1237a07643b387a5121e108410c816b232e1b840cb408988b210ec01982230112024475382791bcd02460488de91b12337c6f68d7104820432048c0111e6639b431e8011163e3882044c22302da009c22c8455087600cc1f28091029e04540cf8113031e01ac14581bd011a12140e0890b04f21ae40448d0f00ca02ca0dec0111e510456008843b06f2149c31e81151cd62c7c70f414f8aee0de4257814f1b0e04546c9414f802237042bb84af06f204546ef81c5042d045631e85d90ac2121460c875b0e921e9435687870f4617b4211841f099613442c385f5022a077c882409186b2009c2bb8379058212bc6718df71aea37ec5ed869b1b1a37742a881bd022617640fd85610dda1bd431d8639237a1bac3b3814f0a7214ec21084610ef20242160c3590aee09e43e78eb71c1e342475d8e9d022617642b0808d06fa1d6c356842108ba2b5472881fd2229088e22c8455044637bc13c8eae844710ec22a822300660aa416082e907ca09e474d42c1806610ec22a822305520b04174c2791d490b0621d845502da116411182a9011a15842bb8641004e09e475a81290c7a0ea43af87490d7a1e8c05980e3083216c42c342a99b1637d4670863d0aa21bc43d281911b8505b622c8455006605b4150c2a107820f646ed83e51bc90a866f78f8b078a0f947be416d887600cc0b6918107820f6410b82a1038a361c1f28d88838b071408642a19bda0f946f142179ae20f946b741c58482337c1f28cdc82db460422c843b006605b41e282791d4e0f9474e416d99c635d46fd8d8d0b0a06f2019c033067a26da08bc2dd08e605f2019c16d022e071422c843b042e11741c19109236e00f418a850905420f441e68d8d1aea37ec089803285430a44117806b002215dc149c337087a039c0c7810d1b010a460f78674842f05b41ff810502fb46dc28091ca82db0ffc0e285770ba205b482d8501244a1424281803f08b226dc148808100a6085c1d680f902fa16bc80d835085230c5405081e180221c4a0b6d05b0a3a045c0e2843b002205b47398e271e8a0434089863d0bb24a4c19c87b515aa1d9c5f8416d879a004482d85090a06140401f8117038a116421d85770b660a4414981e116d20cac1cc8cf1042e34d4677810d045e0ce450b816c842f48941ff8216852716cc1e6801120b614049128509007e15dc31b863d229a0e6469a8053136e40640bf83ac8523004482d85010a12140c01f81c508b239dc2d983cd002248941ff85770c7a07841a7839919e233f410bc053136e0eb41c3836483c30ffc00e81e1042d045e0e2845507fe15dc08b824300223cdc1cc8d2c8487416c28092250a12140c01f845908aa014c8e5847308e20b7407983ad036205fc1c3836519e2066c0668f34822f071422a8117038a115400882791cdd088e1118eb0838b22b4885837300120dc4280838508c6090c86481c48487341c1cc8eb0838b0714111c2791be107161cc827919c106d67ce8f95036a10ec22a8f8f021a38fa0dac37106e622b4280800923a23e3a0d2cd5b19ea359c0868d5e830300a46994001800231220bcc40d219505de0e280de82db456c82d850104510516912819282631a542ef406b80d629740988a4f002242bc1328181003a259a098c06b0262259c00e807714be05b44ea41318262292c035801114ba1a3420785f902a60bac4ea4131826227540bc813113aa01dc4b3806b00220c2c52e413182622974035868d1eae05b44b3801d14bd01ae0a2896700d601dc4ea406b94ba00440358a5f02ee4224527417780d6297c52e8a6105da292c098830124f228ba0a2c06b034a05dc0a241a594ba004452792e500d606020a2c32714c501ae0d28a6105da292c18189d5026200744b38301145e01ac52e801122ea1b4c36c86d70e36051c3c8840f0bf20d7c32d80cb05ae051452141a594ba) (ReplayFast.packedGroup 6 0x22636a8ab4810f01cc4bf8409156901ce00e8acd080e2ad201dc687207500ce0398011006627ec9728a0c8067283401d8a130066283c039807b064a01aa03dc1df098215fc22086631b3101ce5068033081a283a032c0650192423201dc32713f600cc507801121122832019c033003a25645068327064a0c64509806b04ce27d2019c01d12b2283420791e513f5008600080332215003601d907b001a03ec010802b01f613f2010c0f9071e00ec235802080cf0074153405f8832000202ed261231d01667338cfd072e39ca029c56b0b2a16443288fe080930ffc70289b6807b0cac03540298052175c03b82f301060a8a014c2f3007a012400e8053062618bc80780110052087a029c0490c5e00f415d82370b5a378412c4049803a49a201ec077050900de1ff8032806b0044000c001006a000c8c740359e5e0a74000cf2f000200f498d803d24e208d47108e6d1e660d0437887a50de61b3c37687671e5e149401a8f2b00a6085422c8f2c80033c2c71083971e6634ac0ca8f0b089e00dc2968339000239b43d786f10f4a46d4780400186723b2c785844f1cda04fc78580390f5e1bcc36780010f163c02000cd2b031200041ea907d02c50006785844f0c2600e43d786f10f4a1bb438a84f703f614b41a98c61094a3c0408885db0322412c1668faf0f360b440b481d90af200043ee90770092022a022c2db025e294201fc1e50d1a13d43c88777232e1b5c2fa909f072247ca019c03f08b211540018033007e000c70285a307f6174201fc9b70056035c32e80030cce19ec03b802b007e0114015845508b2000c96286670cee16ac2d391550eea040c084849f01420ec400580130b2e08a42998d17079a344a022c02b08aa116400192c50cce19c433b83a10022011423881051d9200f48db87730cae142403a829104d601ac03b8073167a193c1a4840d0e6a1ce45b28a0d16b21b5c3a9909f213201845ad8103093d011633d80770056000c01fd21d165500ce7f7849f039a3f92015c029005603ec8858003007e487c22a905b0a06142401980452589014e7958f331cda04347104045872a3ff404780fb00a601d40bf4033805200ac82d8509011e03e407980b5007e01d41b7877518a100ae02e8029a41600cc0148045065618ac60792ff005629147259072808b00cc022805921921154033802901ea072c001803f20b61424019817f00be140c040802b0c32186c173808701bd019e725849c80b30114019803f0052020403b80a500060d8c9448a4500a61154910850100b20ce417081f503fe1c4c396823d04a101662638077003a1da41bf83a103ae07d414f85bd021e136482e878f0dbe1d841ed83e1080e27ac84e8a3880a7127c33b8666808b00a404082570052303c0408011006605ec0c4801d20b6432406e85010876115490683390ae2060425d4033807e00a404080030066011482d93110056140c1738ffd02ee384419c8cf10062004420b40458052000c201403388b22ffc625402b805200fc988804a8053432422a920b000602fc82d8503181e00fc0148419136e1c5c015403182362abc0ac8ac48057062400880668053067400b924f0c063f143388ffd0fe20ff2007c6bf000b3dbc56584c31571000e001905b0a02489428490c9007e0014029817d022e03e407981b1004100160028003181e00ac3ab800f231a08fc76d400f8056000c60780050eae174490581b5136e020405040058006416c28090c9181e00fc0484003805600cc0018459115a428c0088f38800700cc00185331d92165c0048005036600a4216800f0282172c165801107323cf2007c0030a66165c0048029001e00be2d1801d0569001600185330b2e002400280298ca2192c208846907ee168c95e400f994e16341c284690771001600185330b2e003c004803300f600140a08c85182e126c2ee838508d20d8406685cb035606fa002c56b0a66165c1f8800f001201ec13f86510315000e019802b0062000c6f98fa51d66390c2268fa30052356c18a822f06821bcc36786bb005e442c08b80e3000900be1e783c31f1e0f947bf40299d660904759852f1be6390c226818f193604447a74003806200cc01588ad0876000c56a817d1a2e009c0a680291d7a384c6868ec11caa17640fe8045005e3a841f286ae805f044c1ac808d0d56330a014c8ad087600ac018800302fa00cc56a8d17034a00440144003915a10ec0188033005611740178115000637f467382410299000e0158033006222b421d845d005e0454013847300b2000c08f808d07861214094819f0112044c0c7828b0382282c35c806d016504a624283c3011a176420f876b0eb20e9a08fcf871f12090408f4003805600c4456843b08ba00bc08a805907ca000c1e78f99048206d202cccf500b2359a001c3e5115a10ec0018b031f59000e0088e290bb2044c0018a10822b36447098ec100b3044c2ec84210ee21b44108402f915a10ec018802b236e00f40298315022e14241178291011201646c88e13031e00bc03583cf07863aac1f2811e811338040cf818f00d60f3c1e18f9d07ca3e2202cc22f021a35e41398e28806300cc0158df91d723eac7cf88ad0bb210ec7238fa7022600c422e84210ee21bd42a88341046a357a018c11306b23ae401881fb15aa05f476b8d131abe01141a086ed0ece))) (q (q (ReplayFast.packedGroup 6 0x1601f832b000a00fc1928053097a003c4bd803108ea27940218aa50d1200ea021c13308e22afa01dcaa513ca01b43a6403180a612f401d8069007e00c40bd8aa5001e25ec04280c500ca07b409e831f0022010a032c03b154a01944f24085954a43dc4bd4069801e1922029c00f007e0c944c08acb0812014a007c01d001e2b2c56784070052014e00883a2801f00c4007803f097a004400e80a100ee2794563857d02f60504029803b05ee2a940f186b70662199439a87370dae1ddc3d684370b8204b42388abf08c20e4484f4053803a2b1c2be85571e8500fe0678069007e129410e84c515720214043862b111602942c5802500a602cc308911a814b18ac7f5408780220cec02f4085864e01dc4f2801d158e2a9400890950162160439a87390e661ddc38f87630e0e06841268087030a2a5c1278a8504aa0a5410680a5007602143f1845b07420d8c01b83dc814b18ac34b84710c022afc09b8a90810f00745638011212a1cd43bb807713ca175420d8425157e04cc050845f0cca42c2042c41b084a464c55f4069807e28da032c011023900fe25284bf09c20b3c315806913a2079403292ff00761a347f58a39080e432c3c8874f0f8605bc043803f232a0f4c5198a290736109496d406593a2019400e8961002210e405f801d00da021466b406593a2079451c806502f21e6439d8029259228b2043c7930f5a28e40b780110b81019651c840712c228e44e8806d08320214032847102de354a032c69112c215dc4e881e502f21e4c3d6912d00c901a616784bf00ee25840f4847500761a340438a3902f21e4c23987ad00d1021e03b84390022129427084bf059e2584204847500761a340f4825b09ea021c0dc8791083610943bb91911465021e89490470fc2004421c818d20c2191c6ce406992c205bc51c8419233a01960e78a2680731df484c4007863e0be400882e500ee001c01c868f00ca0d1439a87c300d24b944bd8201133101a6008868f068a1cd43e1806906d61574043406987fe1a3c0088999132a25c41a581eb0aba1cc48f8872509f219843328983219e093c0db82a480cb00e400382f900220b9417a807704ca079c5c687310e16010c1ff8065160a2a4410484f90cca2b5c065908e80cb0ffc00881e7171a1cd43e1877704ca17dc1b58209071a0e644db8a97217613e44248abf150a13740b3824f02e23462021c1e7171a1cd43e1871f0eee09943478065008617dc1b582090a9e061c44680d700d20e4485d8abf08e62ae495d832b159501a62fb81e7171a1ce436387350e3e08ec3bf80eb0372031c054860705ad010e0f38b8d0e621c9439c86c70e6a1bfc1328b051522157403782090476091c075866120d100e600382e505f20bd403b8043007201a4546806f132d01a603b80430bee02bc4ba89a7133a20542ae80690d1a47cc8ca81af035a1f243df87c10f2a1c6c392870709da035c16b8e1b094a08cc164832b135a1fb4311901d061a02941098583050102be2fb806f154a1a342fc91b903d21e441c8877701c211cc54f91fb06562aaa021c3ff09f20cac02185f7015e036c207854c81b725d41078986815f02bc207899d130e18144d640af96362b8c3028b468087468c5844039800e0be400882e505ea00e45528b090aba17dc05782450e021f1c02140af80720bd417c8aa5041a0ce2021c32b027500e600382f900220b9417a80770d1a010c4ba899d132e20542ae85f7232a47cc3e487bf0f9606bc0d6872f0e361c943818e1b05ae0e7c06b8247059214c401c821300ee0cac86f89ac8087004402180af153a0eac583400785f20b9417e82f500ee00ec0038b45135601bc20780db028e1e4c2fc832b0261036e00889ab01d602bc598400780760044003806f13924b9420089b8800f001c8a483ff007600444e48b15164a079c1a184f90e622bec6b0870b041e093c144400780224b944e481e706861ce4363800701d5035e16381351c3503564db8000819307d406a40b5838603a2059c51905a502ae0e887f88133004416f4091840603f2046c0110b1d022e156812a8113077c0e940878c921a9a02bc07701020c1201ec087003a00f41ff808902f6022c333891303de015c252807708f2035c0d882768117129401e8087011205ec03b86771f8a022c2178478811707bc06b8175086d02262008087003a103458c408787fe26dc97c840f08020ffc4db8099007a26ec25c89af064a168c04381ed002204947f78d470471021e4dd84b9135e004401e809902f626dc2d184a507fe174c2e88fef223a305c13f8d4704d213aa01ec03d010e103c00e8122807b022400e8401081a00f45ae40898802103c4d9803d895a00f2043c401081a4062039c173163900ee564803b00e61d745688a3b01122b3400e897f010e12cc74c81b70d8a1e3a044c07315a200ec51d80110fce2ad2039c03b147601cc25f8ab480e7022403980db159a00ec51d81df01161e6482e408b8e7634dc18e8aa881132a6c0398acd007628ec1628ab480e700744bf8ab5081200ec51d84bf015600440ef807321ce03b2039c03b147606dc862403b80762aa4008807312fe0cac0448ad080e700ec554801100e60cac5688c9d210900ee55a831b06522a6c56886230d0e161425e91a10fb61e54045897f00ee01cc4f481e50075022e0f48409214d) (ReplayFast.packedGroup 6 0x6401e800b003a2e0c5378b4306621ce43a980350e661c1c3b186e307fe00745b080b1099217f486c80a707be0f8c43c861f1209002e00d803d003201dc4e9822f07fe002c5288b4702962cb434286e50992010c2e1834d0f621ea430f86e30ec61c1c3db80a703320f7c140821b120a0d02021c6850cc6166c3218ae30fb24184384824d04f9002e00e81410016008c1ff869306921cdc3d6821f0b8100f600d8019007a010c00e84d900ee274c1ff81410b5213cc3c987ad0b82002c011821e807b007426c8019003601dc4e9822f07fe012401e921725ca1e3c52986df0e0e1d843db84c1011244bc30f83ff165e02c405383e30bfa0f7c4828878809b0ffc02690850982014625e806a809b007453b82c316d1012600e92e51695010e1ff92e4807b0ffc03b801d13b228741298a0280370cac2258011064a002c01182ef00220cac00cc3ff003a09ea00ac023064e005400c824b0022006c1ff8011003a00fc0058023062e1604177401b8016008c1ff86550eda001418b40198016008c17382fb0fa20ada00ac2550016008c0128619002a10ac0fc8449020e078200ac22f064e008c00e8015003200f48c5401584aa0cfc30c862b05ce08bc34b82550016008c08383f90036005489a8cf92116089201ec255067e15dc005802301820a0c13a84990571009e03b801d20aa2d2c0f88b3e801700a401180770016120402180568017008c040802b005200941ff8027001600f4073400b8046020417387470a0244ac004822b0a06002c01582490071009e0158023004e02040128011009201348c581f90c620404028863d089a02b2026c02303c10126173912b0e8e0024280815c808300940254023804603ec01cc025201d008e102808f00ea01e407b80ff00ee0104051812707ce15d41c3802306f6050c23f803909220cfa01cc0f7040a023c03c8075004603fc08c828d0072127a020c04102720814047807500f203ec07b80ff009201340e582bf0c4a05fc05e84df0006081c3e6845b0061013604780771d2e0fd4047814905f6023c03a801d009a3a242d58751045a01541028079009219dc2518041027203ec0cd82f100ba033478d8f3f1d9a3c8c7a08f3d1b763cd429e80c303fa15841be85d921dd0176102808f00ea01e407d80ff0ce9015600e804d1d1200a433b83f5025a01240208139011e01e407d83ff00c201dc89586b100aa11c40cd801f04d600cc3a690531659015604780771d2d01361fa808f01fe01dc912846b0a1601340ed806304c10126102808f01ee03fc03b81190b3a027c214846703b60c1a020c04104aa0cac07f8077003a01f426981271d120c8402482bd020d012612f83b2808303fc1909021008202ac1d94041a24a023c17d825500f203fc03b801d1d1211fc00187f3012100e607b80770cee071c14c4037849e3f7c8b981690cb21b7201ac039091212145cf402580aa00ac024832b182e009401b801d006a017417c82e300824b4c116824a80bb00dc00e80b900a9009602e8049006a00dc00e802500823fbc8308fcb039e15b47fe8d47101d01766078055806a00dc020853323c200dc01a801d05f20104921824b0a660b8c024832b182e3214851871d045a024c02a81ab1f9101361109124809300dc01a8049044e428c0264049806e00740128048809b01042ff8036809300dc00e80bf006e00d4020803505c609fc6078533006e0074764871d04961dbc02482ca806f00dc00880d5083200de01b813900ee00d40408ec901f6050417d825505b219540784037809a00d401b824b181e04e4171876f09f9013601b803500f2019c83d842706c900de09c809d011a0b2c1c98494806b00dc0088001006a009201bc3ff006e00d40088166806f14cc01b8370808711fc00191fe806b007401a80ef181e004403b8083231d00f60028374806b00f401a808f005204e4008857722ee0ce401f808d009a0a5c0218fbf017615a419f404d87fe022c8f28a84806b019c01a403d811e04e400891ed20c208a46f0800902c900d68f6915b181e05040478029027201dc1ff80110346192c70e803506720acc22d805d1a520cfc386403591ba08a2018c04d16a600445a8840d00be00f45a88035006607940268b530062004406083010b363bd45aa4035809a2d4c5a8840d00690136018806505fe0074026809880cb019401ec03d165101965a8801d135e00cc008840f02a600744d7840f006229fc1808b54807b00445a892e5007a40aa018caad00ca011c018406596a200445a9840d0002106403b80c10a0e00ca018caad16aa00c40328b51003a26bc037855d00221a340f481dd09ea0314065879102421bfc7e7820d04890196018801d009900c60328b5317362ab45a8803100ee26bc03483af165101a65568b5317360bd4018403580ee00d2018cb5116aa0044019809503ca373401889ae80cb2d4c2068b5080a7026c05183fc80870234337805904da144201fc03f136e00d620c8034807f00fc553806501922a1c1aa8053147207640218acf1566001405883190e8a2a62032c0531472010c567803f154e0ffc5638e990f1e1b7c559917301b1014e0218acf007e2a9c1aa831b1532188c12b83ff158e07948538ab2808700fc1938aa6807f004456380a125c900e601c8e9e80770b7459540318b360302007d12322c1)) (q (ReplayFast.packedGroup 5 0x157434780cb00320aba00bc01116c608ec0144013801a00440098027002e009401040138e32004a013c00300560044013402b8026169407281610069009e01380170b760e441994027802e00940e44013802e009400980110056009c69980030375009e01680170022004c0188027072209e47344031800600aa016c02b0022004c00b8cd70722000c6d9402b8022009400b80130043087c010866e804f09e467e402184f20162009c161002600d4027802305f600ea009c01102c2011c00a83ff004a006c0108033001e47940158026801300240098230805704745b14027801e47940144017804a00347b9400f802200040238b2d002e2cc40078027153a0eac1728b06804f0be4007c017165a2cc420781e9002200cc036800e803b00c416d801d007900860088522803b079c013400d80220004023802b001a06740108037003a0e046944021802a00b43f240018002008201dc001007500f60008044806f000404b40358002490a005c00b0f3900c6000812e805300044da4027800225a200bc0011341003600080be8017005c000c00100160414015800c801f48643c98147001d008e0129198804326dc02f401d9a5205148c7400d80220004005918e80030004008800b00410006012801d000206a4006401d80ee020c03a8079004a0044005807f003a03e407986db0eea482470e81d50062116c23383f2803b0094000401b804a193200ac0250ba10006008800101a217aa000c001001700940058023002a012a00cc20d224a2bb2005c01d004e00645c1801b14de01dc50e81d900522d0c344800b00220d2439a86d7007e01c401a835b05ce2c4a01ac0230081009e00c800b003600a403b89d30022008c1ff801d0282042c0138035154a28040388d32806b004434983490e6e1eb48558acb055601ca013c9d315622cb42ad86ee803300a400c801b001600d41ff8e990f1e1c1c260873d00f601dc4e9801d165e034c3fa90a7004e093430e85fa806b01dc4e9801107fe007401a8a2d14a615fc03586b50f261eb4855403587fe014484240198022006c1ff8019006e00d49728a56806f00740268b4a806b006c0058019006a01dc4e98011003a13641ff84f50f261e643d6873b1a6e034c85540358022007401f8a3d15560b5455b40198016004400d83ff003a16b400c803f147a2a2c0ef85710b4100662d682f700360ffc03b801d003229dc4ee8a4914f2079401a40198b5a0bdc01b85ad00360c6400c403787fe077c00e805b09ea1e4c3d680370b3607cc580403787fe189c14d8b6a806b15640c14019803a29dc57f8b27006e2da2005c2f3002208bc00d807713a6) (ReplayFast.packedGroup 3 0x1100020064017869f005e1a6434e8007002a0ffc0068013004a3dcc011900f000600440108671003a02d4004825d07fa014c27f92a5016e0d7418f850306ea002c0028286800f011c01280110042003400f801507fe001c972801b001d001e00a83ff004a0044010800d003e2d8c00d8027000e00541ff8016803b00840018750800b15040024017803a004c008800f25ca2ac4014806f002d009e008800f00664b9408e802880430054010800d00710086810812707d20f943e9818500260094340815f20ae055a00cc0130ee5005e007801100262d8c5588029002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27426 : (runProg 6 (evenMask 217) (s27426,get4 s27426 0) p27426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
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
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h86 h88 h90 h92 h94 h100 h102 h103 h108 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u92 (R u90 Z1315 90) 92) 94)
  have u82 := (R u94 (R u92 (R u90 Z1325 90) 92) 94)
  have u74 := (R u94 (R u92 (R u90 Z1326 90) 92) 94)
  have u122 := (R u94 (R u92 (R u90 Z1327 90) 92) 94)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u103 (R u79 Z2447 79) 103) 127)
  have good : Claims4 f s27426 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3980,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5008 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z2041 36),(R Z6147 u74 74),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u127 Z3051 127),(R Z7036 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z190 u100 100),Z4210,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R u22 Z1102 22) u30 30),(R Z5213 u102 102),(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),(R Z6422 u89 89),(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨Z3264,(R (R Z7225 u82 82) u89 89),Z3264,Z3264⟩⟩,⟨⟨(R Z400 u88 88),Z4550,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u92 Z1438 92),Z5508,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u113 Z2525 113),(R Z6755 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3512,(R (R Z7494 u88 88) u89 89),Z3512,Z3512⟩⟩,⟨⟨(R u79 Z658 79),Z4783,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u103 Z1808 103),(R Z5869 u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u22 Z2769 22),(R (R Z6903 u82 82) u88 88),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3742,(R Z7807 u122 122),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4030,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z950,(R Z5053 u112 112),Z950,Z950⟩,⟨Z2107,(R Z6202 u82 82),Z2107,Z2107⟩,⟨(R u63 Z3127 63),(R (R Z7088 u74 74) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4324,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u22 Z1185 22),Z5262,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R Z2345 u111 111),Z6579,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R Z3316 u112 112),(R Z7270 u82 82),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z472,(R Z4658 u112 112),Z472,Z472⟩,⟨(R u94 (R u90 Z1533 90) 94),(R (R Z5676 u102 102) u112 112),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u49 Z2543 49),(R Z6790 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3578,(R Z7539 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R u94 Z707 94),(R Z4850 u102 102),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1871,(R Z5975 u88 88),Z1871,Z1871⟩,⟨(R u127 Z2837 127),Z6936,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3774,(R Z7839 u122 122),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R Z4088 u102 102),(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z986,Z5090,Z986,Z986⟩,⟨Z2143,Z6271,Z2143,Z2143⟩,⟨(R Z3200 u30 30),(R Z7159 u74 74),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4366,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1201,(R Z5303 u112 112),Z1201,Z1201⟩,⟨Z2364,Z6695,Z2364,Z2364⟩,⟨Z3393,(R (R Z7292 u82 82) u122 122),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z550 79),(R Z4710 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1606,Z5745,Z1606,Z1606⟩,⟨(R u49 Z2610 49),(R Z6845 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3635,(R (R Z7563 u88 88) u122 122),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z741 15),(R Z4890 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1932,(R Z6035 u82 82),Z1932,Z1932⟩,⟨Z2882,(R (R Z6958 u88 88) u122 122),Z2882,Z2882⟩,Z3859⟩⟩,⟨⟨⟨Z141,Z4146,Z141,Z141⟩,⟨(R Z1072 u86 86),(R Z5163 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2214 u44 44),(R Z6373 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3237 63),(R (R Z7199 u82 82) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R Z4480 u102 102),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5457,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R Z2399 u102 102),Z6725,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3454,(R Z7402 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u108 (R u92 Z611 92) 108),Z4751,(R u108 (R u92 Z611 92) 108),(R u108 (R u92 Z611 92) 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5811 u102 102) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6880 u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3672,Z7746,Z3672,Z3672⟩⟩,⟨⟨(R u15 Z763 15),Z4926,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1949,Z6095,Z1949,Z1949⟩,⟨(R u113 Z2952 113),Z7014,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3992,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z877 22),(R Z5022 u102 102),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z2045,(R (R Z6159 u74 74) u116 116),Z2045,Z2045⟩,⟨(R u127 Z3062 127),(R (R Z7045 u74 74) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z194,Z4236,Z194,Z194⟩,⟨Z1150,Z5220,Z1150,Z1150⟩,⟨Z2318,Z6535,Z2318,Z2318⟩,⟨(R u63 Z3268 63),(R Z7251 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4600 u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1464,(R Z5604 u112 112),Z1464,Z1464⟩,⟨(R u113 Z2529 113),(R Z6760 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3531,(R Z7523 u88 88),Z3531,Z3531⟩⟩,⟨⟨Z671,(R Z4804 u102 102),Z671,Z671⟩,⟨(R u36 Z1821 36),Z5875,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2781,(R Z6910 u82 82),Z2781,Z2781⟩,⟨Z3747,(R Z7817 u122 122),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4040,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z966,Z5060,Z966,Z966⟩,⟨Z2113,(R Z6211 u82 82),Z2113,Z2113⟩,⟨(R u127 Z3152 127),(R (R Z7093 u74 74) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u22 Z259 22),(R Z4336 u102 102),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1189,Z5266,Z1189,Z1189⟩,⟨Z2350,Z6595,Z2350,Z2350⟩,⟨Z3321,(R (R Z7275 u82 82) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z484 u26 26),Z4672,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u94 Z1542 94),(R Z5718 u102 102),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2547 49),(R Z6797 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3593,(R (R Z7545 u88 88) u122 122),Z3593,Z3593⟩⟩,⟨⟨(R u94 Z717 94),Z4856,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R Z1894 u39 39),Z5995,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u127 Z2847 127),(R Z6943 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3827,(R (R Z7850 u116 116) u122 122),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4114,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 Z1004 92),Z5101,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2153,(R Z6298 u89 89),Z2153,Z2153⟩,⟨Z3211,(R (R Z7169 u74 74) u122 122),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z305 15),(R Z4436 u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1248,(R Z5308 u112 112),Z1248,Z1248⟩,⟨Z2368,(R (R Z6706 u116 116) u122 122),Z2368,Z2368⟩,⟨Z3399,(R Z7310 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z557 79),(R Z4718 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1630 u30 30),Z5750,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2635 113),Z6854,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3642,(R Z7612 u89 89),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z745 79),(R Z4899 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1936,(R Z6046 u88 88),Z1936,Z1936⟩,⟨Z2888,(R (R Z6970 u89 89) u122 122),Z2888,Z2888⟩,Z3863⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4168,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R u22 Z1079 22),(R Z5183 u112 112),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u108 Z2223 108),(R Z6379 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3244 63),(R (R Z7206 u82 82) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z375,Z4504,Z375,Z375⟩,⟨(R u92 Z1425 92),Z5463,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6730 u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3465,(R Z7409 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z621 15),(R Z4764 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1729,(R Z5815 u102 102),Z1729,Z1729⟩,⟨(R u113 Z2731 113),(R (R Z6884 u74 74) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3699,(R Z7763 u116 116),Z3699,Z3699⟩⟩,⟨⟨(R u15 Z767 15),Z4935,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u103 Z2007 103),(R Z6110 u74 74),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2976,(R Z7019 u116 116),Z2976,Z2976⟩,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4004,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,(R Z5027 u102 102),Z924,Z924⟩,⟨(R u36 Z2049 36),(R Z6174 u82 82),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3073,(R (R (R Z7050 u74 74) u82 82) u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z213 1),Z4242,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1171,(R Z5243 u112 112),Z1171,Z1171⟩,⟨Z2329,Z6554,Z2329,Z2329⟩,⟨(R u63 Z3272 63),(R (R Z7256 u82 82) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4608 u102 102) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1482 94),(R Z5622 u102 102),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2533 113),(R Z6765 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3542,(R (R Z7528 u88 88) u116 116),Z3542,Z3542⟩⟩,⟨⟨(R Z692 u30 30),Z4811,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u36 Z1828 36),Z5931,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6915 u82 82),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3760,(R Z7822 u122 122),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4052,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z971,Z5066,Z971,Z971⟩,⟨Z2130,(R (R Z6223 u82 82) u116 116),Z2130,Z2130⟩,⟨(R u127 Z3164 127),(R Z7133 u74 74),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u22 Z267 22),Z4350,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u22 Z1193 22),(R (R Z5281 u102 102) u112 112),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2356,(R Z6619 u116 116),Z2356,Z2356⟩,⟨Z3326,(R (R Z7280 u82 82) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z518 15),Z4688,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5723 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),(R (R Z6803 u88 88) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3614,(R Z7550 u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z728 15),(R Z4870 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1922 u102 102),(R Z6019 u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2859,(R Z6949 u88 88),Z2859,Z2859⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4122,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1027 22),(R Z5144 u112 112),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z2157 u44 44),(R Z6338 u116 116),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u94 Z3218 94),(R Z7184 u82 82),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4456 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1355,Z5312,Z1355,Z1355⟩,⟨Z2373,(R Z6713 u74 74),Z2373,Z2373⟩,⟨Z3420,(R Z7318 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4732,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1659,(R (R Z5798 u102 102) u112 112),Z1659,Z1659⟩,⟨Z2656,Z6865,Z2656,Z2656⟩,⟨Z3656,(R (R Z7629 u89 89) u122 122),Z3656,Z3656⟩⟩,⟨⟨(R u79 Z751 79),Z4904,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1940,Z6063,Z1940,Z1940⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z6998 u116 116),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,Z3873⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4184,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u22 Z1086 22),(R Z5188 u112 112),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u108 Z2271 108),(R (R Z6391 u88 88) u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3250 127),(R (R Z7211 u82 82) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z379,(R Z4518 u102 102),Z379,Z379⟩,⟨(R u92 Z1429 92),(R Z5490 u112 112),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R Z2477 u44 44),(R (R Z6735 u74 74) u89 89),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3493,(R Z7458 u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z633 15),Z4771,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5847 u112 112),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2743 113),(R Z6894 u74 74),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3706,(R Z7768 u122 122),Z3706,Z3706⟩⟩,⟨⟨(R u79 Z789 79),Z4964,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u103 Z2015 103),(R Z6130 u74 74),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2990 u26 26),(R Z7024 u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4014 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,(R Z5047 u112 112),Z935,Z935⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z6194 u82 82),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u108 (R u92 Z3107 92) 108),(R (R Z7068 u74 74) u88 88),(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨(R u65 Z227 65),Z4252,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1180 u88 88),Z5255,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2341,Z6563,Z2341,Z2341⟩,⟨(R u127 Z3292 127),(R (R Z7264 u82 82) u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4618 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z5654 u102 102),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2538 113),(R Z6779 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3561,(R Z7533 u88 88),Z3561,Z3561⟩⟩,⟨⟨(R Z696 u30 30),(R Z4834 u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u36 Z1837 36),(R Z5959 u74 74),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2806,(R Z6929 u116 116),Z2806,Z2806⟩,⟨Z3764,(R Z7830 u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4064,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z977,Z5070,Z977,Z977⟩,⟨Z2135,(R (R Z6231 u82 82) u122 122),Z2135,Z2135⟩,⟨Z3182,(R Z7150 u74 74),Z3182,Z3182⟩⟩,⟨⟨(R Z294 u86 86),Z4358,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u22 Z1197 22),(R Z5294 u112 112),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2360,Z6659,Z2360,Z2360⟩,⟨Z3372,(R Z7288 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z539 79),Z4700,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5736,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2595 49),(R (R Z6815 u89 89) u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3618,(R Z7555 u88 88),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z735 15),(R Z4874 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1928,(R Z6027 u122 122),Z1928,Z1928⟩,⟨Z2877,(R Z6953 u88 88),Z2877,Z2877⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4138,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1063,(R Z5158 u102 102),Z1063,Z1063⟩,⟨(R u108 Z2173 108),(R Z6363 u88 88),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3232 63),(R Z7192 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4468,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u92 Z1375 92),Z5440,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2393,Z6721,Z2393,Z2393⟩,⟨Z3436,(R Z7394 u122 122),Z3436,Z3436⟩⟩,⟨⟨(R u108 (R u92 Z601 92) 108),(R Z4742 u102 102),(R u108 (R u92 Z601 92) 108),(R u108 (R u92 Z601 92) 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5803 u102 102) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2665,(R Z6871 u116 116),Z2665,Z2665⟩,⟨Z3665,Z7735,Z3665,Z3665⟩⟩,⟨⟨(R u15 Z759 15),Z4918,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1944,Z6079,Z1944,Z1944⟩,⟨(R u49 Z2920 49),(R Z7008 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3877⟩⟩,⟨⟨⟨Z179,Z4196,Z179,Z179⟩,⟨(R u22 Z1095 22),Z5192,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R Z6399 u88 88) u122 122),(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨(R u127 Z3256 127),(R (R Z7217 u82 82) u89 89),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z390,Z4536,Z390,Z390⟩,⟨(R u92 (R u90 Z1434 90) 92),(R Z5503 u112 112),(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R u49 Z2514 49),(R Z6748 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3500,Z7484,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z647 79),Z4777,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1765,(R Z5859 u112 112),Z1765,Z1765⟩,⟨Z2761,(R Z6899 u74 74),Z2761,Z2761⟩,⟨Z3722,(R Z7794 u116 116),Z3722,Z3722⟩⟩,⟨⟨Z811,Z5000,Z811,Z811⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z6138 u74 74),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u63 Z3037 63),Z7032,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3982,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5009,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z2042 36),(R Z6154 u74 74),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u127 Z3056 127),(R (R (R Z7039 u74 74) u82 82) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z191 u100 100),Z4211,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1129,Z5215,Z1129,Z1129⟩,⟨Z2295,(R (R Z6438 u89 89) u116 116),Z2295,Z2295⟩,⟨(R u63 Z3265 63),(R Z7248 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z401,Z4552,Z401,Z401⟩,⟨(R u92 Z1439 92),Z5591,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u113 Z2526 113),(R Z6756 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3515,(R (R (R Z7498 u88 88) u89 89) u116 116),Z3515,Z3515⟩⟩,⟨⟨(R u79 Z659 79),Z4800,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u103 Z1809 103),(R Z5870 u112 112),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u22 Z2771 22),(R Z6907 u82 82),(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3743,Z7813,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4032,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z961,Z5054,Z961,Z961⟩,⟨Z2108,(R Z6203 u82 82),Z2108,Z2108⟩,⟨(R u63 Z3128 63),(R (R Z7089 u74 74) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4326,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1186 22),Z5263,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R Z2347 u111 111),Z6587,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3317,(R (R Z7271 u82 82) u122 122),Z3317,Z3317⟩⟩,⟨⟨(R Z480 u26 26),(R Z4660 u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u94 Z1536 94),(R Z5702 u112 112),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2544 49),Z6791,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3579,(R Z7542 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R u94 Z711 94),Z4852,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1879,(R Z5978 u89 89),Z1879,Z1879⟩,⟨(R u127 (R u103 Z2840 103) 127),Z6937,(R u127 (R u103 Z2840 103) 127),(R u127 (R u103 Z2840 103) 127)⟩,⟨Z3810,(R Z7840 u116 116),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4104,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z989,(R Z5093 u102 102),Z989,Z989⟩,⟨Z2144,Z6286,Z2144,Z2144⟩,⟨(R Z3201 u30 30),(R Z7161 u74 74),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4368,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1202,Z5304,Z1202,Z1202⟩,⟨Z2365,(R Z6698 u122 122),Z2365,Z2365⟩,⟨Z3394,(R Z7293 u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z551 79),(R Z4711 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5747 u112 112),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u113 Z2632 113),Z6846,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3637,(R (R Z7564 u88 88) u116 116),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z742 79),(R Z4894 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1933,Z6038,Z1933,Z1933⟩,⟨Z2883,(R Z6965 u89 89),Z2883,Z2883⟩,Z3860⟩⟩,⟨⟨⟨Z146,Z4148,Z146,Z146⟩,⟨(R Z1074 u86 86),(R Z5164 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 Z2217 108),(R Z6374 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3238 63),(R Z7200 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z353,Z4488,Z353,Z353⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z5460 u112 112),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6727,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3456,(R Z7404 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z618,Z4753,Z618,Z618⟩,⟨Z1712,(R (R Z5812 u102 102) u112 112),Z1712,Z1712⟩,⟨(R u49 Z2707 49),(R Z6881 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3677,(R Z7751 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u15 Z764 15),Z4930,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1950,(R Z6098 u122 122),Z1950,Z1950⟩,⟨(R u113 Z2955 113),(R Z7015 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3998,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z888 u26 26),(R Z5024 u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2046,(R Z6163 u74 74),Z2046,Z2046⟩,⟨(R u127 Z3063 127),(R (R Z7046 u74 74) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4238 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1153,Z5221,Z1153,Z1153⟩,⟨Z2319,Z6539,Z2319,Z2319⟩,⟨(R u63 Z3269 63),(R Z7253 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4601 u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1470 u30 30),Z5605,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2530 113),(R (R Z6761 u82 82) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3536,(R Z7524 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z676,Z4806,Z676,Z676⟩,⟨(R u36 Z1822 36),Z5879,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2790,(R Z6911 u82 82),Z2790,Z2790⟩,⟨Z3756,Z7819,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4044,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z967,Z5061,Z967,Z967⟩,⟨Z2115,(R Z6218 u82 82),Z2115,Z2115⟩,⟨(R u127 Z3153 127),(R (R (R Z7094 u74 74) u88 88) u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u22 Z261 22),Z4342,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1190,Z5267,Z1190,Z1190⟩,⟨Z2351,Z6603,Z2351,Z2351⟩,⟨Z3323,(R Z7276 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R Z485 u26 26),(R Z4678 u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z5720 u102 102),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2548 49),(R Z6799 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3595,(R Z7546 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R Z719 u74 74),Z4857,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1896,Z5999,Z1896,Z1896⟩,⟨(R u127 (R u103 Z2849 103) 127),Z6944,(R u127 (R u103 Z2849 103) 127),(R u127 (R u103 Z2849 103) 127)⟩,⟨Z3828,(R Z7851 u122 122),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4116,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z5118 u102 102),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2154,Z6310,Z2154,Z2154⟩,⟨(R u94 Z3212 94),(R (R Z7170 u74 74) u116 116),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z308 15),Z4448,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1259 u26 26),(R Z5309 u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2369,(R (R Z6707 u116 116) u122 122),Z2369,Z2369⟩,⟨Z3412,(R Z7313 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z562,(R Z4720 u112 112),Z562,Z562⟩,⟨(R Z1631 u28 28),Z5751,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u113 Z2636 113),Z6861,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3647,(R (R Z7617 u89 89) u122 122),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z747 79),(R Z4900 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1937,(R Z6047 u88 88),Z1937,Z1937⟩,⟨Z2899,Z6992,Z2899,Z2899⟩,Z3864⟩⟩,⟨⟨⟨Z158,(R Z4174 u112 112),Z158,Z158⟩,⟨(R u22 Z1080 22),Z5184,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u108 Z2224 108),(R Z6386 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3247 63),(R (R Z7207 u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z376,Z4508,Z376,Z376⟩,⟨(R u92 Z1426 92),(R Z5474 u102 102),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2468,(R (R Z6731 u74 74) u82 82),Z2468,Z2468⟩,⟨Z3467,(R (R Z7410 u88 88) u122 122),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z622 15),Z4765,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1730,(R Z5816 u102 102),Z1730,Z1730⟩,⟨(R u113 Z2732 113),(R (R Z6887 u74 74) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3701,Z7764,Z3701,Z3701⟩⟩,⟨⟨(R u15 Z768 15),Z4936,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u103 Z2009 103),(R (R Z6114 u74 74) u88 88),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2977,Z7020,Z2977,Z2977⟩,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4006,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z925,(R Z5028 u102 102),Z925,Z925⟩,⟨Z2050,(R (R Z6178 u82 82) u88 88),Z2050,Z2050⟩,⟨Z3082,(R (R Z7051 u74 74) u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z221 65),Z4244,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1176 u88 88),Z5247,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2330,Z6555,Z2330,Z2330⟩,⟨(R u63 Z3273 63),(R Z7261 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4610 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1483 94),(R Z5647 u112 112),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2534 113),Z6775,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3547,(R Z7529 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z693,Z4812,Z693,Z693⟩,⟨(R u36 Z1830 36),(R Z5943 u116 116),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z6916 u82 82) u122 122),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3761,(R Z7827 u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4054,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z973,Z5067,Z973,Z973⟩,⟨Z2131,(R Z6225 u82 82),Z2131,Z2131⟩,⟨(R u127 Z3166 127),(R (R Z7136 u74 74) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z269,Z4352,Z269,Z269⟩,⟨(R u22 Z1194 22),(R Z5282 u102 102),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2357,Z6623,Z2357,Z2357⟩,⟨Z3327,(R Z7281 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z519 15),Z4692,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5724 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2573 113),(R Z6804 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3615,(R (R Z7551 u88 88) u122 122),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z730 15),(R Z4871 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1925,Z6022,Z1925,Z1925⟩,⟨Z2871,(R Z6950 u88 88),Z2871,Z2871⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4124,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1031 22),Z5145,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R u108 Z2163 108),(R Z6346 u122 122),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u94 Z3219 94),(R (R Z7185 u82 82) u116 116),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z331 79),Z4460,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1356,Z5432,Z1356,Z1356⟩,⟨Z2380,(R Z6714 u82 82),Z2380,Z2380⟩,⟨Z3432,(R (R Z7319 u88 88) u122 122),Z3432,Z3432⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4734,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5799 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2657 36),(R Z6866 u116 116),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3658,(R (R Z7632 u89 89) u122 122),Z3658,Z3658⟩⟩,⟨⟨(R u79 Z754 79),Z4910,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1941,Z6067,Z1941,Z1941⟩,⟨(R (R Z2910 u88 88) u116 116),Z6999,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z3874⟩⟩,⟨⟨⟨Z172,Z4186,Z172,Z172⟩,⟨(R u22 Z1088 22),(R Z5189 u112 112),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u108 Z2272 108),(R Z6394 u88 88),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3252 127),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z380,(R Z4520 u102 102),Z380,Z380⟩,⟨(R u92 (R u90 Z1431 90) 92),Z5491,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2478,(R Z6741 u74 74),Z2478,Z2478⟩,⟨Z3495,Z7459,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z634 15),Z4772,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5849 u112 112),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2744 113),(R Z6895 u74 74),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3710,(R Z7779 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u79 Z790 79),(R Z4987 u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u103 Z2016 103),(R Z6131 u74 74),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z3018,Z7025,Z3018,Z3018⟩,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4016 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z940,Z5049,Z940,Z940⟩,⟨Z2083,(R Z6195 u82 82),Z2083,Z2083⟩,⟨(R u108 (R u92 Z3116 92) 108),(R Z7080 u74 74),(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨(R u65 Z232 65),Z4318,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,Z5256,Z1181,Z1181⟩,⟨(R Z2342 u111 111),(R Z6566 u122 122),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3294 127),(R Z7266 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4620 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1529 94),(R Z5659 u112 112),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2540 113),Z6783,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3572,(R Z7535 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R Z697 u30 30),Z4835,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z5962 u82 82),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R u63 Z2815 63),Z6930,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3765,(R (R Z7831 u116 116) u122 122),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4072,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z980,Z5071,Z980,Z980⟩,⟨Z2136,Z6234,Z2136,Z2136⟩,⟨Z3188,(R Z7154 u74 74),Z3188,Z3188⟩⟩,⟨⟨(R Z295 u102 102),Z4360,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u22 Z1198 22),Z5295,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2361,(R Z6663 u116 116),Z2361,Z2361⟩,⟨Z3378,(R (R Z7289 u82 82) u122 122),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z543 79),Z4704,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5740,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2596 49),(R (R Z6817 u89 89) u122 122),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3619,(R (R Z7556 u88 88) u122 122),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z736 15),(R Z4875 u102 102),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1929,(R Z6030 u74 74),Z1929,Z1929⟩,⟨Z2878,(R Z6955 u88 88),Z2878,Z2878⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4140,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1064,(R Z5160 u102 102),Z1064,Z1064⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z6366 u88 88),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u63 Z3233 63),(R Z7193 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4470,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R u92 Z1376 92),Z5447,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6722,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3437,(R Z7395 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u92 Z608 92),(R Z4747 u112 112),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5807 u102 102) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u36 Z2666 36),Z6872,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3666,(R Z7738 u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u15 Z760 15),Z4919,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1946,Z6085,Z1946,Z1946⟩,⟨(R u49 Z2921 49),Z7010,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3878⟩⟩,⟨⟨⟨Z184,Z4204,Z184,Z184⟩,⟨(R (R u22 Z1097 22) u30 30),Z5209,(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨(R (R u108 Z2291 108) u112 112),(R Z6410 u89 89),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u127 Z3257 127),(R (R Z7220 u82 82) u89 89),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z392,(R Z4540 u112 112),Z392,Z392⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z5504 u112 112),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u49 Z2515 49),(R Z6749 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3501,(R Z7485 u122 122),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z648 79),(R Z4780 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u36 Z1773 36),(R Z5863 u112 112),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u22 Z2762 22),(R (R Z6900 u74 74) u122 122),(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3733,(R Z7802 u122 122),Z3733,Z3733⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5003 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z6139 u74 74),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u127 Z3045 127),(R Z7033 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3984,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5010,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z2043 36),(R Z6155 u74 74),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u127 Z3057 127),(R (R Z7043 u74 74) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z192 u100 100),Z4232,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1130,(R Z5218 u112 112),Z1130,Z1130⟩,⟨Z2300,(R (R Z6446 u89 89) u122 122),Z2300,Z2300⟩,⟨(R u63 Z3266 63),(R Z7249 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4593 u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u92 Z1445 92),(R Z5594 u112 112),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u113 Z2527 113),(R Z6757 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3527,(R (R Z7499 u88 88) u89 89),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z660 79),Z4801,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1815 u100 100),(R Z5871 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u22 Z2773 22),(R Z6908 u82 82),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3745,(R Z7814 u122 122),Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z35,(R Z4034 u112 112),Z35,Z35⟩,⟨Z964,Z5056,Z964,Z964⟩,⟨Z2110,(R Z6206 u82 82),Z2110,Z2110⟩,⟨(R u63 Z3140 63),(R (R Z7091 u74 74) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z247,Z4328,Z247,Z247⟩,⟨Z1187,(R Z5264 u112 112),Z1187,Z1187⟩,⟨Z2348,(R Z6591 u116 116),Z2348,Z2348⟩,⟨Z3318,(R Z7272 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R Z482 u26 26),Z4664,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z5703 u112 112),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u49 Z2545 49),(R (R Z6793 u88 88) u89 89),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3589,(R (R Z7543 u88 88) u116 116),Z3589,Z3589⟩⟩,⟨⟨Z712,Z4854,Z712,Z712⟩,⟨(R Z1892 u39 39),Z5991,(R Z1892 u39 39),(R Z1892 u39 39)⟩,⟨(R u127 Z2841 127),Z6939,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3823,(R Z7842 u122 122),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4108 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z995 u28 28),(R Z5098 u112 112),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2145,(R Z6294 u88 88),Z2145,Z2145⟩,⟨(R Z3202 u30 30),(R (R Z7162 u74 74) u122 122),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z300,Z4422,Z300,Z300⟩,⟨Z1207,Z5306,Z1207,Z1207⟩,⟨Z2366,(R Z6702 u116 116),Z2366,Z2366⟩,⟨Z3395,Z7305,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z555 79),(R Z4712 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1628 u28 28) u30 30),(R Z5748 u112 112),(R (R Z1628 u28 28) u30 30),(R (R Z1628 u28 28) u30 30)⟩,⟨(R u113 Z2633 113),Z6849,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3639,(R (R (R Z7565 u88 88) u116 116) u122 122),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z743 79),Z4897,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1934,Z6042,Z1934,Z1934⟩,⟨Z2884,(R (R Z6968 u89 89) u116 116),Z2884,Z2884⟩,Z3861⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4154 u102 102),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z1075,(R Z5174 u112 112),Z1075,Z1075⟩,⟨(R u108 Z2218 108),(R Z6375 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3241 63),(R (R (R Z7202 u82 82) u88 88) u89 89),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z370,(R Z4498 u112 112),Z370,Z370⟩,⟨(R u92 (R u90 Z1423 90) 92),Z5461,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6728 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3458,(R Z7407 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z619 15),Z4757,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u36 Z1723 36),(R (R Z5813 u102 102) u112 112),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2719 49),(R (R Z6882 u116 116) u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3690,Z7755,Z3690,Z3690⟩⟩,⟨⟨(R u15 Z765 15),(R Z4933 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u103 Z2004 103),(R (R Z6102 u74 74) u82 82),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R (R Z2961 u89 89) u122 122),Z7016,(R (R Z2961 u89 89) u122 122),(R (R Z2961 u89 89) u122 122)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4000,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R (R Z5025 u102 102) u112 112),Z917,Z917⟩,⟨(R u36 Z2047 36),(R (R Z6166 u74 74) u122 122),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3068,(R (R Z7047 u74 74) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z201 1),(R Z4239 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1167,Z5236,Z1167,Z1167⟩,⟨Z2326,Z6543,Z2326,Z2326⟩,⟨(R u63 Z3270 63),(R (R Z7254 u82 82) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z406,(R Z4604 u102 102),Z406,Z406⟩,⟨(R Z1471 u30 30),Z5607,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2531 113),(R Z6762 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3538,(R Z7525 u88 88),Z3538,Z3538⟩⟩,⟨⟨Z682,(R Z4809 u112 112),Z682,Z682⟩,⟨(R u36 Z1824 36),(R Z5887 u82 82),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2800 u102 102),(R Z6913 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3758,(R Z7820 u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4046,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,Z5062,Z969,Z969⟩,⟨Z2119,(R Z6219 u82 82),Z2119,Z2119⟩,⟨(R u127 Z3154 127),(R (R Z7105 u74 74) u89 89),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z262,Z4343,Z262,Z262⟩,⟨Z1191,(R Z5278 u102 102),Z1191,Z1191⟩,⟨Z2352,Z6607,Z2352,Z2352⟩,⟨Z3324,(R (R Z7277 u82 82) u122 122),Z3324,Z3324⟩⟩,⟨⟨Z512,(R Z4680 u112 112),Z512,Z512⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5721 u102 102) u112 112),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2549 49),(R Z6800 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3596,(R Z7548 u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z726 15),Z4858,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1897 u39 39),Z6007,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u127 Z2850 127),(R Z6945 u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3829,(R (R Z7852 u116 116) u122 122),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4118,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1023,(R Z5123 u112 112),Z1023,Z1023⟩,⟨Z2155,Z6314,Z2155,Z2155⟩,⟨(R u94 Z3213 94),(R (R Z7172 u74 74) u122 122),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z314 15),Z4450,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1260 u26 26),Z5310,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2370,(R Z6710 u122 122),Z2370,Z2370⟩,⟨Z3417,(R Z7316 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z565,Z4724,Z565,Z565⟩,⟨(R u94 (R u92 Z1644 92) 94),Z5752,(R u94 (R u92 Z1644 92) 94),(R u94 (R u92 Z1644 92) 94)⟩,⟨(R Z2645 u116 116),(R Z6862 u122 122),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3649,(R (R Z7620 u89 89) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z748 79),Z4901,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1938,(R Z6050 u89 89),Z1938,Z1938⟩,⟨(R Z2906 u116 116),Z6993,(R Z2906 u116 116),(R Z2906 u116 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4176 u112 112),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u22 Z1082 22),Z5186,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u108 Z2225 108),(R Z6387 u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3248 127),(R (R Z7208 u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z377,Z4510,Z377,Z377⟩,⟨(R u92 Z1427 92),(R (R Z5477 u102 102) u112 112),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R Z2475 u44 44),(R Z6733 u74 74),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3488,Z7444,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z630 15),Z4767,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1737,(R Z5839 u112 112),Z1737,Z1737⟩,⟨(R u113 Z2733 113),(R Z6892 u74 74),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3703,(R Z7765 u122 122),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z785 79),Z4955,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u103 Z2010 103),(R (R Z6115 u74 74) u88 88),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2986,(R Z7021 u122 122),Z2986,Z2986⟩,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4007,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,(R Z5038 u112 112),Z926,Z926⟩,⟨(R Z2054 u39 39),(R (R Z6179 u82 82) u88 88),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R (R Z7052 u74 74) u82 82) u122 122),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z225 65),Z4248,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1177 u88 88),(R Z5249 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2331,(R Z6559 u116 116),Z2331,Z2331⟩,⟨(R u63 Z3274 63),(R (R Z7262 u82 82) u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4612 u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1493,(R Z5648 u112 112),Z1493,Z1493⟩,⟨(R u113 Z2535 113),(R Z6776 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3553,(R (R Z7530 u88 88) u122 122),Z3553,Z3553⟩⟩,⟨⟨(R Z694 u30 30),Z4826,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u36 Z1831 36),Z5947,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6917,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3762,Z7828,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4056,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z974,Z5068,Z974,Z974⟩,⟨Z2133,(R Z6227 u82 82),Z2133,Z2133⟩,⟨Z3175,(R Z7139 u74 74),Z3175,Z3175⟩⟩,⟨⟨Z275,(R Z4354 u112 112),Z275,Z275⟩,⟨(R u22 Z1195 22),(R Z5283 u102 102),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2358,Z6639,Z2358,Z2358⟩,⟨Z3335,(R (R Z7282 u82 82) u122 122),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z524 15),(R Z4694 u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5734 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u122 122),(R (R Z6805 u88 88) u122 122),(R (R (R Z2593 u82 82) u116 116) u122 122),(R (R (R Z2593 u82 82) u116 116) u122 122)⟩,⟨Z3616,(R Z7553 u88 88),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4872 u102 102) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1926,Z6023,Z1926,Z1926⟩,⟨Z2872,(R Z6951 u88 88),Z2872,Z2872⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4130,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1032 22),Z5146,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u108 Z2164 108),(R (R Z6350 u88 88) u89 89),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u94 Z3223 94),(R Z7186 u82 82),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z334 79),Z4464,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1364 u28 28),Z5436,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2381,Z6716,Z2381,Z2381⟩,⟨Z3433,(R Z7392 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u92 Z599 92),Z4736,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5800 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u36 Z2661 36),(R Z6868 u122 122),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3660,Z7733,Z3660,Z3660⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4912 u102 102),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1942,Z6071,Z1942,Z1942⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z7006 u116 116),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,Z3875⟩⟩,⟨⟨⟨Z173,Z4188,Z173,Z173⟩,⟨(R u22 Z1089 22),Z5190,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u108 Z2284 108),(R Z6395 u88 88),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3253 127),(R (R Z7213 u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z383,Z4527,Z383,Z383⟩,⟨(R u92 (R u90 Z1432 90) 92),Z5492,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R Z2479 u44 44),(R Z6746 u74 74),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3496,(R Z7471 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z645 79),Z4773,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5853 u112 112),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2745 113),(R Z6897 u74 74),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3718,Z7792,Z3718,Z3718⟩⟩,⟨⟨(R u79 Z792 79),(R Z4993 u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z6134 u74 74),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u63 Z3024 63),(R Z7026 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4024,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z948,(R Z5051 u112 112),Z948,Z948⟩,⟨Z2084,(R Z6198 u82 82),Z2084,Z2084⟩,⟨Z3124,(R (R Z7085 u74 74) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z233 65),Z4320,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1183 22),(R Z5259 u102 102),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R Z2343 u111 111),(R Z6567 u122 122),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3295 127),(R Z7268 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4656,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u94 Z1530 94),Z5660,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2541,Z6784,Z2541,Z2541⟩,⟨Z3574,(R (R Z7536 u88 88) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u94 Z705 94),Z4838,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z5963 u82 82),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u63 Z2821 63),(R Z6932 u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3771,(R Z7832 u122 122),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4074,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z982,Z5072,Z982,Z982⟩,⟨Z2141,(R Z6238 u88 88),Z2141,Z2141⟩,⟨Z3194,(R (R Z7155 u74 74) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4362,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1199,Z5297,Z1199,Z1199⟩,⟨Z2362,Z6667,Z2362,Z2362⟩,⟨Z3380,(R (R Z7290 u82 82) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z544 79),Z4706,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5743 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),Z6839,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3620,(R (R Z7561 u88 88) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z737 15),(R Z4885 u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1930,(R Z6031 u74 74),Z1930,Z1930⟩,⟨Z2880,(R (R Z6956 u88 88) u116 116),Z2880,Z2880⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4142,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1070 u86 86),(R (R Z5161 u102 102) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2189,(R Z6367 u88 88),Z2189,Z2189⟩,⟨(R u63 Z3234 63),(R Z7195 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4472,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u92 Z1377 92),Z5451,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6723,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3451,(R (R Z7398 u88 88) u89 89),Z3451,Z3451⟩⟩,⟨⟨(R u108 Z609 108),Z4748,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5808 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u36 Z2667 36),(R Z6878 u116 116),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3668,Z7739,Z3668,Z3668⟩⟩,⟨⟨(R u15 Z761 15),Z4920,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1947,Z6087,Z1947,Z1947⟩,⟨(R u49 Z2926 49),Z7012,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3879⟩⟩,⟨⟨⟨Z188,Z4206,Z188,Z188⟩,⟨(R (R u22 Z1100 22) u30 30),Z5210,(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z6411 u89 89),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u127 Z3261 127),(R (R Z7223 u82 82) u89 89),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z394,Z4542,Z394,Z394⟩,⟨(R u92 (R u90 Z1436 90) 92),Z5506,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R u49 Z2518 49),(R (R Z6750 u82 82) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3505,(R Z7486 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z656 79),Z4781,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u36 Z1774 36),(R Z5864 u112 112),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2767,(R Z6901 u82 82),Z2767,Z2767⟩,⟨Z3735,Z7804,Z3735,Z3735⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5005,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z6143 u74 74),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u127 Z3049 127),(R Z7034 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3990,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z876 22),Z5011,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z2044,(R (R Z6158 u74 74) u116 116),Z2044,Z2044⟩,⟨(R u127 Z3061 127),(R (R Z7044 u74 74) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z193 u100 100),Z4234,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1148,Z5219,Z1148,Z1148⟩,⟨Z2312,Z6534,Z2312,Z2312⟩,⟨(R u63 Z3267 63),(R Z7250 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4596 u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1447,(R Z5599 u102 102),Z1447,Z1447⟩,⟨(R u113 Z2528 113),(R Z6758 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3528,(R Z7522 u88 88),Z3528,Z3528⟩⟩,⟨⟨Z669,Z4802,Z669,Z669⟩,⟨(R u36 Z1819 36),Z5872,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2774,(R Z6909 u82 82),Z2774,Z2774⟩,⟨Z3746,(R Z7815 u116 116),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4036 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z965,Z5058,Z965,Z965⟩,⟨Z2112,(R Z6207 u82 82),Z2112,Z2112⟩,⟨(R u127 Z3151 127),(R (R (R Z7092 u74 74) u88 88) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z256,(R Z4334 u102 102),Z256,Z256⟩,⟨Z1188,Z5265,Z1188,Z1188⟩,⟨Z2349,Z6594,Z2349,Z2349⟩,⟨Z3319,(R Z7274 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R Z483 u26 26),Z4668,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5706,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2546 49),(R Z6796 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3591,(R Z7544 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u94 Z713 94),(R Z4855 u112 112),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1893 u39 39),Z5994,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u127 (R u103 Z2846 103) 127),Z6942,(R u127 (R u103 Z2846 103) 127),(R u127 (R u103 Z2846 103) 127)⟩,⟨Z3826,(R Z7849 u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4112,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z996 u28 28),Z5099,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2146,(R Z6295 u88 88),Z2146,Z2146⟩,⟨(R Z3203 u30 30),(R Z7168 u74 74),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z302 15),Z4426,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1247,(R Z5307 u112 112),Z1247,Z1247⟩,⟨Z2367,(R Z6703 u116 116),Z2367,Z2367⟩,⟨Z3397,(R (R Z7307 u88 88) u89 89),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z556 79),(R Z4716 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z5749 u112 112),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u113 Z2634 113),(R Z6853 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3641,(R (R Z7566 u88 88) u122 122),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z744 79),(R Z4898 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1935,Z6043,Z1935,Z1935⟩,⟨Z2885,(R Z6969 u89 89),Z2885,Z2885⟩,Z3862⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4164,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R u22 Z1077 22),Z5177,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u108 Z2219 108),(R Z6378 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3242 63),(R (R Z7205 u82 82) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z374,(R Z4500 u112 112),Z374,Z374⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5462,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6729,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3460,(R (R Z7408 u88 88) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z620 15),(R Z4759 u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u36 Z1725 36),(R Z5814 u102 102),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u113 Z2727 113),(R Z6883 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3697,(R Z7758 u122 122),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z766 15),Z4934,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u103 Z2006 103),(R (R Z6103 u74 74) u82 82),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2966,Z7018,Z2966,Z2966⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4002,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,(R Z5026 u102 102),Z922,Z922⟩,⟨(R u36 Z2048 36),(R Z6170 u82 82),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3071,(R (R Z7049 u74 74) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z206 1),(R Z4240 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1168,Z5241,Z1168,Z1168⟩,⟨Z2328,Z6547,Z2328,Z2328⟩,⟨(R u63 Z3271 63),(R Z7255 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4606 u102 102) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1481 94),(R (R Z5621 u102 102) u112 112),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2532 113),(R (R Z6763 u82 82) u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3539,(R Z7527 u88 88),Z3539,Z3539⟩⟩,⟨⟨Z689,Z4810,Z689,Z689⟩,⟨(R u36 Z1825 36),Z5915,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2801 u86 86),(R (R Z6914 u82 82) u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3759,Z7821,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4048,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z970,(R Z5064 u102 102),Z970,Z970⟩,⟨Z2121,(R (R Z6222 u82 82) u116 116),Z2121,Z2121⟩,⟨(R u127 Z3162 127),(R Z7131 u74 74),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u22 Z263 22),Z4348,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1192,(R Z5280 u102 102),Z1192,Z1192⟩,⟨Z2353,Z6615,Z2353,Z2353⟩,⟨Z3325,(R Z7279 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z513 15),Z4684,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1553,(R Z5722 u102 102),Z1553,Z1553⟩,⟨(R u49 Z2550 49),(R Z6802 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3613,(R (R Z7549 u88 88) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z727 15),(R Z4869 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u103 Z1911 103),Z6015,(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨(R u127 (R u103 Z2852 103) 127),(R (R Z6946 u88 88) u89 89),(R u127 (R u103 Z2852 103) 127),(R u127 (R u103 Z2852 103) 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4120,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1025 22),(R Z5139 u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2156,Z6323,Z2156,Z2156⟩,⟨Z3217,(R (R Z7174 u82 82) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z317 15),Z4452,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1341,Z5311,Z1341,Z1341⟩,⟨Z2371,(R Z6711 u122 122),Z2371,Z2371⟩,⟨Z3418,(R (R Z7317 u88 88) u116 116),Z3418,Z3418⟩⟩,⟨⟨Z567,Z4728,Z567,Z567⟩,⟨(R u94 (R u92 Z1645 92) 94),(R Z5797 u102 102),(R u94 (R u92 Z1645 92) 94),(R u94 (R u92 Z1645 92) 94)⟩,⟨(R u36 Z2655 36),Z6863,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3654,(R Z7621 u89 89),Z3654,Z3654⟩⟩,⟨⟨(R u79 Z749 79),Z4902,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1939,Z6062,Z1939,Z1939⟩,⟨(R (R Z2907 u88 88) u116 116),Z6997,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3868⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4180,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u22 Z1083 22),(R Z5187 u112 112),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2241 u111 111),(R (R Z6390 u88 88) u116 116),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3249 127),(R (R Z7209 u82 82) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z378,Z4512,Z378,Z378⟩,⟨(R u92 Z1428 92),(R Z5478 u102 102),(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨(R Z2476 u44 44),(R (R Z6734 u74 74) u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3491,(R Z7450 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z632 15),Z4769,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1758,(R Z5843 u112 112),Z1758,Z1758⟩,⟨(R u113 Z2739 113),(R Z6893 u74 74),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3704,(R Z7766 u116 116),Z3704,Z3704⟩⟩,⟨⟨(R u79 Z786 79),Z4963,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u103 Z2013 103),(R (R Z6118 u74 74) u89 89),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2989 u26 26),Z7023,(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4008,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z934,Z5040,Z934,Z934⟩,⟨(R u103 Z2066 103),(R (R Z6182 u82 82) u89 89),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z7054 u74 74) u88 88),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z226 65),Z4250,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1179 u88 88),(R Z5254 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2338,Z6562,Z2338,Z2338⟩,⟨(R u127 Z3291 127),(R Z7263 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4616 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1499 u89 89),(R Z5649 u112 112),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u113 Z2536 113),Z6777,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3560,(R Z7532 u88 88),Z3560,Z3560⟩⟩,⟨⟨(R Z695 u30 30),Z4827,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u36 Z1834 36),Z5955,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6918 u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3763,(R Z7829 u122 122),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4062,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,(R Z5069 u112 112),Z976,Z976⟩,⟨Z2134,(R (R Z6230 u82 82) u122 122),Z2134,Z2134⟩,⟨Z3177,(R Z7143 u74 74),Z3177,Z3177⟩⟩,⟨⟨Z284,(R Z4356 u112 112),Z284,Z284⟩,⟨(R u22 Z1196 22),(R Z5284 u102 102),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2359,(R Z6650 u122 122),Z2359,Z2359⟩,⟨Z3341,(R (R Z7287 u82 82) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z531 15),(R Z4696 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5735,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,(R Z6814 u89 89),Z2594,Z2594⟩,⟨Z3617,(R (R Z7554 u88 88) u116 116),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z732 15),(R Z4873 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1927,(R Z6026 u122 122),Z1927,Z1927⟩,⟨Z2875,(R Z6952 u88 88),Z2875,Z2875⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4132,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1038,Z5147,Z1038,Z1038⟩,⟨Z2167,(R Z6362 u88 88),Z2167,Z2167⟩,⟨(R Z3224 u122 122),(R (R Z7188 u82 82) u88 88),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z4466,(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨(R Z1366 u28 28),(R Z5439 u112 112),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2384,(R Z6717 u88 88),Z2384,Z2384⟩,⟨Z3434,Z7393,Z3434,Z3434⟩⟩,⟨⟨(R u108 Z600 108),Z4740,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5801 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u36 Z2664 36),Z6870,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3661,Z7734,Z3661,Z3661⟩⟩,⟨⟨Z758,(R Z4917 u112 112),Z758,Z758⟩,⟨Z1943,Z6075,Z1943,Z1943⟩,⟨Z2912,Z7007,Z2912,Z2912⟩,Z3876⟩⟩,⟨⟨⟨Z178,Z4194,Z178,Z178⟩,⟨(R u22 Z1092 22),Z5191,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R Z6398 u88 88) u122 122),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u127 Z3254 127),(R (R (R Z7214 u82 82) u88 88) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z386,Z4528,Z386,Z386⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5500,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u49 Z2509 49),(R (R Z6747 u74 74) u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3498,Z7472,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z646 79),(R Z4775 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1762 u100 100),(R Z5857 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2753,(R (R Z6898 u74 74) u116 116),Z2753,Z2753⟩,⟨Z3719,(R Z7793 u122 122),Z3719,Z3719⟩⟩,⟨⟨(R Z810 u112 112),(R Z4998 u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z6135 u74 74),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u63 Z3025 63),(R Z7031 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4028,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z949,(R Z5052 u112 112),Z949,Z949⟩,⟨Z2104,(R Z6199 u82 82),Z2104,Z2104⟩,⟨(R u63 Z3126 63),(R (R Z7087 u74 74) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4322,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1184 22),Z5261,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R Z2344 u111 111),Z6571,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3299 127),(R (R Z7269 u82 82) u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z460,(R Z4657 u112 112),Z460,Z460⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5661,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u49 Z2542 49),Z6789,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3575,(R Z7537 u88 88),Z3575,Z3575⟩⟩,⟨⟨Z706,Z4846,Z706,Z706⟩,⟨(R (R u36 Z1844 36) u44 44),Z5970,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u127 Z2834 127),(R Z6933 u89 89),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3773,Z7838,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4086 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z983,Z5089,Z983,Z983⟩,⟨Z2142,Z6255,Z2142,Z2142⟩,⟨Z3198,(R Z7156 u74 74),Z3198,Z3198⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4364,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1200,(R Z5299 u112 112),Z1200,Z1200⟩,⟨Z2363,(R Z6691 u116 116),Z2363,Z2363⟩,⟨Z3392,(R (R (R Z7291 u82 82) u116 116) u122 122),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z545 79),Z4708,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5744,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),Z6841,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3632,(R Z7562 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z738 15),Z4886,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1931,(R Z6034 u82 82),Z1931,Z1931⟩,⟨Z2881,(R Z6957 u88 88),Z2881,Z2881⟩,Z3858⟩⟩,⟨⟨⟨Z139,Z4144,Z139,Z139⟩,⟨(R Z1071 u86 86),(R Z5162 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2212 u44 44),(R Z6371 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3235 63),(R Z7196 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R Z4478 u102 102),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R Z1393 u89 89),(R Z5455 u102 102),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6724,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3452,(R Z7401 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u108 (R u92 Z610 92) 108),Z4749,(R u108 (R u92 Z610 92) 108),(R u108 (R u92 Z610 92) 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5810 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,Z6879,Z2700,Z2700⟩,⟨Z3670,Z7744,Z3670,Z3670⟩⟩,⟨⟨(R u15 Z762 15),Z4922,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1948,(R Z6091 u116 116),Z1948,Z1948⟩,⟨(R u49 Z2932 49),(R Z7013 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3880⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4209,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R u22 Z1101 22) u30 30),Z5211,(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),(R Z6414 u89 89),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R (R Z7224 u82 82) u89 89) u116 116),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z397,Z4544,Z397,Z397⟩,⟨(R u92 Z1437 92),Z5507,(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨(R u49 Z2524 49),(R Z6754 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3510,(R (R Z7491 u88 88) u89 89),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z657 79),Z4782,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1791 u39 39),(R Z5865 u112 112),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u22 Z2768 22),(R Z6902 u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3739,Z7806,Z3739,Z3739⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5007,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2030,(R Z6146 u74 74),Z2030,Z2030⟩,⟨(R u127 Z3050 127),(R (R Z7035 u116 116) u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3978⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27426 ok27426)
