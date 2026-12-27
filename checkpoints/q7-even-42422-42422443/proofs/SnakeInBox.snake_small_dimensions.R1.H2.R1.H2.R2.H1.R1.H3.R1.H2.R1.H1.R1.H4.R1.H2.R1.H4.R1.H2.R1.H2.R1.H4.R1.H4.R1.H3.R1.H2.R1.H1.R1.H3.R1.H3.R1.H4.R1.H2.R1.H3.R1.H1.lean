import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s39317 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326221) (lf 8559955859918876213260) (lf 57349)) (node (lf 88859811120685952419553314) (lf 113262785462350) (lf 9002857882564526833714) (lf 88859811120685952419553314)) (node (lf 1630279) (lf 117653516156972) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 909832139095752740) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11342651529) (lf 3244349) (lf 8707908114877520871436) (lf 11342651529)) (node (lf 1053937981793255562) (lf 783709901133545496) (lf 945866977925742660) (lf 1053937981793255562)) (node (lf 61028197556295) (lf 981890284097585206) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 909832140437930040) (lf 16040714415) (lf 16040714415))) (node (node (lf 10268876947) (lf 3309923) (lf 8117513229723985657876) (lf 10268876947)) (node (lf 12013838485) (lf 837755296490553372) (lf 12013838485) (lf 12013838485)) (node (lf 14430134423) (lf 1135024762163740748) (lf 14430134423) (lf 14430134423)) (node (lf 16712130791) (lf 129755190755408) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537050976269) (lf 954870333855924252) (lf 828753595465138214) (lf 33537050976269)) (node (lf 1531963) (lf 8855274917277769089064) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 990866691188293640) (lf 942183) (lf 942183)) (node (lf 139105067245805) (lf 8560036922513145774088) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1204363) (lf 3522845) (lf 6936741460621285212172) (lf 1204363)) (node (lf 2751782949) (lf 138551552901244) (lf 9003056040948131495986) (lf 2751782949)) (node (lf 7047012361) (lf 1117012562409111596) (lf 7047012361) (lf 7047012361)) (node (lf 7181262891) (lf 860290894061338662) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 3244363) (lf 6789167512429386874900) (lf 11476885643)) (node (lf 4094009357) (lf 7600842268271616311320) (lf 1098999263142838340) (lf 4094009357)) (node (lf 1513271052884099148) (lf 963872580610654266) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 140753663541484) (lf 1062954528037240892) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10268893331) (lf 3482023) (lf 6936741473815424745508) (lf 10268893331)) (node (lf 1098979476094877844) (lf 927847086824210460) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1794139) (lf 9298140911126400680014) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164280) (lf 1098999268176199772) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 121508719730837) (lf 13087801388) (lf 1098969576328691750) (lf 121508719730837)) (node (lf 9224227824150620029098) (lf 1134999473396219944) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 76972189843468) (lf 1990819) (lf 1990819)) (node (lf 9445872513900345000124) (lf 9002812823478508863496) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630814725) (lf 3260711) (lf 846753700323491852) (lf 4630814725)) (node (lf 7046766601) (lf 1117005970372755534) (lf 7748542339243313807416) (lf 7046766601)) (node (lf 99740291233317385788735498) (lf 927847088032170030) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930605) (lf 93464864260138) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171595) (lf 3342673) (lf 9002812830075578630164) (lf 1171595)) (node (lf 1071961176664260774) (lf 1080969473886650392) (lf 8707854103567829532742) (lf 1071961176664260774)) (node (lf 8929206034056095482002) (lf 981897981350068302) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16309182643) (lf 129749620613188) (lf 16309182643) (lf 16309182643))) (node (node (lf 10330320810210796666888) (lf 3375485) (lf 7453331372673524531236) (lf 10330320810210796666888)) (node (lf 9076653869361651925158) (lf 8855401011470265925660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398294605) (lf 105013293342740) (lf 51133398294605) (lf 51133398294605)) (node (lf 16712016057) (lf 7305541231908302716936) (lf 16712016057) (lf 16712016057))) (node (node (lf 1269903) (lf 107215270035502) (lf 8560118005998136262698) (lf 1269903)) (node (lf 16980091067) (lf 105564793585708) (lf 16980091067) (lf 16980091067)) (node (lf 16443613413) (lf 860277698713649172) (lf 16443613413) (lf 16443613413)) (node (lf 2023663) (lf 945830694041976840) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208351879) (lf 3277107) (lf 1098955282677530636) (lf 11208351879)) (node (lf 1044936279962452104) (lf 1135043458626453624) (lf 909830484191166524) (lf 1044936279962452104)) (node (lf 51132458688525) (lf 9298086850338686091310) (lf 51132458688525) (lf 51132458688525)) (node (lf 138554573168868) (lf 891817741525762098) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 5570453523) (lf 3391835) (lf 1098959680724041748) (lf 5570453523)) (node (lf 11289920815357025861650) (lf 8855392002071987912728) (lf 1062970465587003472) (lf 11289920815357025861650)) (node (lf 16443416787) (lf 1135039060378615920) (lf 16443416787) (lf 16443416787)) (node (lf 139104933028069) (lf 1098987168514957382) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 6107144219) (lf 105564056256536) (lf 8707755005684329529380) (lf 6107144219)) (node (lf 16711622839) (lf 864786797241417768) (lf 16711622839) (lf 16711622839)) (node (lf 139103053766813) (lf 738665112055087112) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846119099) (lf 7748299118475156291592) (lf 16846119099) (lf 16846119099))) (node (node (lf 10773096719422698307588) (lf 954863187500105782) (lf 8560181056392919564330) (lf 10773096719422698307588)) (node (lf 1153027620231151800) (lf 1116992771199516716) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 945837291984273428) (lf 16040911015) (lf 16040911015)) (node (lf 2105537) (lf 1098953083654373384) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 155655) (lf 3293461) (lf 6272631652368769122316) (lf 155655)) (node (lf 96218610196615) (lf 117660629778499) (lf 1062947375842623538) (lf 96218610196615)) (node (lf 98531217821735768159698950) (lf 954876376337989676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835899561) (lf 945860936114782244) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2885787659) (lf 3178821) (lf 738671707312914452) (lf 2885787659)) (node (lf 4094009387) (lf 83567984345112) (lf 1098989367538040900) (lf 4094009387)) (node (lf 113813078204559) (lf 1080963973643862070) (lf 113813078204559) (lf 113813078204559)) (node (lf 70926084186217) (lf 990896933730746424) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10268876933) (lf 3260777) (lf 8707854076080038838292) (lf 10268876933)) (node (lf 12685090965) (lf 1080949679992438812) (lf 12685090965) (lf 12685090965)) (node (lf 1108003719927611542) (lf 1117024657037197388) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577880247) (lf 134148203995216) (lf 16577880247) (lf 16577880247))) (node (node (lf 85835946946058649289785356) (lf 1116999920441557020) (lf 8707691956389057855526) (lf 85835946946058649289785356)) (node (lf 67624059232299) (lf 927847087629516840) (lf 67624059232299) (lf 67624059232299)) (node (lf 1925349) (lf 1098983321566609416) (lf 1925349) (lf 1925349)) (node (lf 139105067049149) (lf 765686708007419912) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1597587) (lf 3473695) (lf 8117333081340843999244) (lf 1597587)) (node (lf 3825541159) (lf 117658683621452) (lf 8707709980683172020280) (lf 3825541159)) (node (lf 7047094281) (lf 1135043453861691436) (lf 7047094281) (lf 7047094281)) (node (lf 15906726059) (lf 105014501179430) (lf 15906726059) (lf 15906726059))) (node (node (lf 42334217805837) (lf 3457357) (lf 7748398204264028389396) (lf 42334217805837)) (node (lf 59927477723173) (lf 8855220865286147522584) (lf 909835981749305414) (lf 59927477723173)) (node (lf 102157552558725185994768402) (lf 8043708259921224646714) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8255348851) (lf 111063492804676) (lf 8255348851) (lf 8255348851))) (node (node (lf 12282159251) (lf 3277173) (lf 8560054952304818077732) (lf 12282159251)) (node (lf 31339772796967) (lf 1080969474155085852) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439179) (lf 8855401042256591503444) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130805) (lf 1062977062656868447) (lf 16712130805) (lf 16712130805))) (node (node (lf 990895282651873428) (lf 116559171977260) (lf 1044926379995037734) (lf 990895282651873428)) (node (lf 1548349) (lf 9150512894450206359592) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 909804096918732812) (lf 7852597349) (lf 7852597349)) (node (lf 1056887) (lf 8707691939896383438856) (lf 1056887) (lf 1056887)))) (node (node (node (lf 10000375941) (lf 3244331) (lf 7748479264659274694668) (lf 10000375941)) (node (lf 101716168335497) (lf 1117009266760155220) (lf 1062950674377605176) (lf 101716168335497)) (node (lf 981897982089117834) (lf 1080969475363045422) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 110016824881924623630630956) (lf 93464864358442) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11745222795) (lf 3277139) (lf 9002839851673342902292) (lf 11745222795)) (node (lf 7583686701) (lf 954846689524023320) (lf 945866977925791818) (lf 7583686701)) (node (lf 51132995624981) (lf 981901279884951636) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867093) (lf 909835982755938374) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10330428900450345582600) (lf 3506557) (lf 9002857874867945439268) (lf 10330428900450345582600)) (node (lf 1515577) (lf 819747494782402600) (lf 1515577) (lf 1515577)) (node (lf 51133398229021) (lf 105015306608690) (lf 51133398229021) (lf 51133398229021)) (node (lf 8389615707) (lf 8117197971152999383048) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564815) (lf 954858784151855150) (lf 846770193803214890) (lf 1564815)) (node (lf 139101174472861) (lf 981880382318559276) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892455) (lf 860285395295158292) (lf 1892455) (lf 1892455)) (node (lf 8658067577) (lf 1098953083654275080) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 909804095912099852) (lf 13356032135)) (node (lf 58827831877675) (lf 756688303235072024) (lf 1062952873400860732) (lf 58827831877675)) (node (lf 44535388872717) (lf 9298122879135705120814) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211023) (lf 945860937054306354) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161191059) (lf 3539291) (lf 8560181044298291658772) (lf 14161191059)) (node (lf 12550824083) (lf 756690502258327580) (lf 1099008059235991632) (lf 12550824083)) (node (lf 134704470319253) (lf 981897974504865868) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664461525) (lf 945866978798223434) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12550643867) (lf 107212584878104) (lf 990882084149657636) (lf 12550643867)) (node (lf 101717107875993) (lf 7895990182247599030312) (lf 101717107875993) (lf 101717107875993)) (node (lf 139103053717661) (lf 860288693024784392) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727732084797) (lf 9002677715489687502856) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10773348923200854310916) (lf 105565599850554) (lf 8707773023381373927466) (lf 10773348923200854310916)) (node (lf 565315) (lf 954865381221548076) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 1062954525352886292) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260675) (lf 8707854069482969071624) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 7305649320498383061004) (lf 1138821)) (node (lf 100617059360903) (lf 131954281152547) (lf 9002902918560800620594) (lf 100617059360903)) (node (lf 1035941177349128326) (lf 1135020364117164076) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1080992019110461608) (lf 1062939679261188132) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5033517067) (lf 3293509) (lf 8560027921910960783380) (lf 5033517067)) (node (lf 24741897609229) (lf 981868287690637336) (lf 129749620490308) (lf 24741897609229)) (node (lf 113813011087502) (lf 105565599137850) (lf 113813011087502) (lf 113813011087502)) (node (lf 8657969257) (lf 1098979471933562936) (lf 8657969257) (lf 8657969257))) (node (node (lf 14295408773) (lf 3244397) (lf 6789149506826970382372) (lf 14295408773)) (node (lf 16443187349) (lf 783712102170083356) (lf 16443187349) (lf 16443187349)) (node (lf 2040023) (lf 8043735292514105196622) (lf 2040023) (lf 2040023)) (node (lf 9150697582724241866934) (lf 1062964973599031378) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663780156267462668) (lf 105564391890984) (lf 8560136018197622521894) (lf 85837127663780156267462668)) (node (lf 94905178124558541550600218) (lf 1080969474960392232) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 738667311078342668) (lf 1925351) (lf 1925351)) (node (lf 141304224653501) (lf 8560054936911655288840) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 8707664920497642422284) (lf 1409359877)) (node (lf 57728185999399) (lf 131954482479180) (lf 990893079265837112) (lf 57728185999399)) (node (lf 50033081294923) (lf 9150404811357684154414) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250155) (lf 1044940128051331110) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887797121271134789636) (lf 3440975) (lf 9002776801278559600660) (lf 9887797121271134789636)) (node (lf 3154468903) (lf 8043600154838469885976) (lf 945864778902536262) (lf 3154468903)) (node (lf 133605361361107) (lf 116561118134348) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577896691) (lf 6375997508) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429905047) (lf 3375481) (lf 6936804524210208047140) (lf 14429905047)) (node (lf 93696104730989123407855638) (lf 963856087936237596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139035) (lf 8855419057754612645974) (lf 138003542139035) (lf 138003542139035)) (node (lf 141303956283625) (lf 1099008059235991647) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 270359) (lf 131954482479148) (lf 9003001991155533185062) (lf 270359)) (node (lf 68723570745373) (lf 9298122875837170237480) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693637) (lf 945832893937762316) (lf 7315693637) (lf 7315693637)) (node (lf 115457138689183988937637950) (lf 846751502105542664) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2617319431) (lf 3178801) (lf 9002857861673805905932) (lf 2617319431)) (node (lf 128105521160357) (lf 1117010368419266646) (lf 891816085010546748) (lf 128105521160357)) (node (lf 44535388921925) (lf 954858784151928878) (lf 44535388921925) (lf 44535388921925)) (node (lf 110016824881924623227781164) (lf 1044928579018416170) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 9530605704) (lf 3424597) (lf 9002857866071852417044) (lf 9530605704)) (node (lf 1369155862459154472) (lf 1116976278525280280) (lf 1098989367538090058) (lf 1369155862459154472)) (node (lf 64327672045637) (lf 981902379396579414) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724918087124272316500) (lf 945864779774967878) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12416393367) (lf 3408255) (lf 945846087204765732) (lf 12416393367)) (node (lf 66524279021593) (lf 927833887449907240) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718556701) (lf 115461539487826) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599027) (lf 6051198663690790535176) (lf 16980599027) (lf 16980599027))) (node (node (lf 319523) (lf 1080959579020197934) (lf 909820588183814186) (lf 319523)) (node (lf 516155) (lf 837769590141796396) (lf 516155) (lf 516155)) (node (lf 7449927719) (lf 81370236354580) (lf 7449927719) (lf 7449927719)) (node (lf 17249050865) (lf 8707754990291166740488) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1677795333) (lf 3277113) (lf 9002920912068589207564) (lf 1677795333)) (node (lf 90068884532267570048622626) (lf 756688305382555672) (lf 909835981346619460) (lf 90068884532267570048622626)) (node (lf 59929625468997) (lf 9298276001523035996206) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194347) (lf 1062954527366152242) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161240211) (lf 3293533) (lf 8560199058696801173524) (lf 14161240211)) (node (lf 8929061901273685835922) (lf 864783497901178908) (lf 9003056058540317540434) (lf 8929061901273685835922)) (node (lf 134705007206549) (lf 963886874261880908) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298276040563618513108) (lf 1062960569982378058) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12550627467) (lf 107212853051420) (lf 8707809048879858073636) (lf 12550627467)) (node (lf 12953526425) (lf 819747496258879528) (lf 12953526425) (lf 12953526425)) (node (lf 778319) (lf 105012487815176) (lf 778319) (lf 778319)) (node (lf 68727329366077) (lf 6936714436824497684488) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1026913085091496068) (lf 954870335869190202) (lf 1098971775352045610) (lf 1026913085091496068)) (node (lf 1630403) (lf 116561118134316) (lf 1630403) (lf 1630403)) (node (lf 8121032807) (lf 860280998322323492) (lf 8121032807) (lf 8121032807)) (node (lf 3326211) (lf 9003074032256896827400) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 9002749775282748817420) (lf 1138823)) (node (lf 8486285992611741450374) (lf 136352328081528) (lf 1098976173398556722) (lf 8486285992611741450374)) (node (lf 7047012421) (lf 1135023662652096556) (lf 7047012421) (lf 7047012421)) (node (lf 1925227) (lf 1098968476817285156) (lf 1925227) (lf 1925227))) (node (node (lf 11476770955) (lf 3424585) (lf 747678906567671828) (lf 11476770955)) (node (lf 59926403964941) (lf 6715398552731947221016) (lf 1062964968028782660) (lf 59926403964941)) (node (lf 5436465229) (lf 981890284366020666) (lf 5436465229) (lf 5436465229)) (node (lf 141303419347177) (lf 103360469008444) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1677910023) (lf 3285391) (lf 8560036937906308562980) (lf 1677910023)) (node (lf 16443023509) (lf 9297942725255005323292) (lf 16443023509) (lf 16443023509)) (node (lf 1745049) (lf 8855401038958056620110) (lf 1745049) (lf 1745049)) (node (lf 66528306077753) (lf 1044956072647655516) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 103914386186381) (lf 95662008287276) (lf 91264834371622) (lf 103914386186381)) (node (lf 102816351084699) (lf 954855485617045544) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 860288693293219852) (lf 1990891) (lf 1990891)) (node (lf 139104664395965) (lf 801715505026449416) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2483134469) (lf 3326245) (lf 7305739392490930634764) (lf 2483134469)) (node (lf 7046766629) (lf 954876383787122766) (lf 891813886658396216) (lf 7046766629)) (node (lf 99740291233317385855918146) (lf 7822257252446690033710) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 62129722712141) (lf 860285396771553322) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1171471) (lf 3178833) (lf 801722102901522452) (lf 1171471)) (node (lf 131403384971431) (lf 927847086555775000) (lf 8117513257211776352326) (lf 131403384971431)) (node (lf 8929206034056162730178) (lf 136352327729228) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880275) (lf 120952655151172) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759301641) (lf 3473785) (lf 8560118002699601379364) (lf 31337759301641)) (node (lf 135802102669479) (lf 7822347314543632957468) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126020867820241050) (lf 9150666044325327929434) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16712114361) (lf 6567671468958578475016) (lf 16712114361) (lf 16712114361))) (node (node (lf 778267) (lf 819750800632234030) (lf 6936804527508742930474) (lf 778267)) (node (lf 12953559227) (lf 9298239969427482083368) (lf 12953559227) (lf 12953559227)) (node (lf 6778560549) (lf 1062954524816015372) (lf 6778560549) (lf 6778560549)) (node (lf 2105535) (lf 9002857859474782650376) (lf 2105535) (lf 2105535)))) (node (node (node (lf 9597689991) (lf 3326257) (lf 945832893065232396) (lf 9597689991)) (node (lf 1044936279962468516) (lf 1117012567442522202) (lf 1062952873400762428) (lf 1044936279962468516)) (node (lf 51132458688581) (lf 1135002771931103278) (lf 51132458688581) (lf 51132458688581)) (node (lf 1135039063399416036) (lf 860288695843356722) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1147016) (lf 3473751) (lf 945837291111743508) (lf 1147016)) (node (lf 32439284424723) (lf 8043708241229526974488) (lf 8707908148962381332554) (lf 32439284424723)) (node (lf 12544200348022960848916) (lf 1080983770222166106) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712114419) (lf 1062958370958917695) (lf 16712114419) (lf 16712114419))) (node (node (lf 12416393353) (lf 3539327) (lf 1098968476817063972) (lf 12416393353)) (node (lf 1405189058262794264) (lf 1116985074618040360) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 14832853205) (lf 860264503768612872) (lf 14832853205) (lf 14832853205)) (node (lf 16846315739) (lf 666607516205088776) (lf 16846315739) (lf 16846315739))) (node (node (lf 1368227) (lf 878304194132918326) (lf 1044928579018194986) (lf 1368227)) (node (lf 1564859) (lf 954863182198259756) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 909808494965243924) (lf 16577798375) (lf 16577798375)) (node (lf 2105593) (lf 8707773004689676255240) (lf 2105593) (lf 2105593)))) (node (node (node (lf 11342520455) (lf 3391803) (lf 1062926485121794060) (lf 11342520455)) (node (lf 129205167055019) (lf 8043537104443686584344) (lf 1044943972181000260) (lf 129205167055019)) (node (lf 100344827939109294114897932) (lf 9297996782744185028662) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943823) (lf 860290895269298232) (lf 16040943823) (lf 16040943823))) (node (node (lf 46731190542357) (lf 3162467) (lf 990873288056635412) (lf 46731190542357)) (node (lf 16443187379) (lf 8855193845887406506012) (lf 9003074085033454960744) (lf 16443187379)) (node (lf 12618104422856248672278) (lf 1135023662652096588) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147447) (lf 115455096930384) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286173) (lf 105564056289308) (lf 6936741474914936373286) (lf 1286173)) (node (lf 16711622809) (lf 9297978760649094119464) (lf 16711622809) (lf 16711622809)) (node (lf 876645) (lf 105012487913480) (lf 876645) (lf 876645)) (node (lf 114852675792889672658419772) (lf 8560027915313891016712) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 56628540153895) (lf 1135014320964337722) (lf 9003074050948594499626) (lf 56628540153895)) (node (lf 5167947781) (lf 136352327729196) (lf 5167947781) (lf 5167947781)) (node (lf 7584161833) (lf 105014366863396) (lf 7584161833) (lf 7584161833)) (node (lf 3457291) (lf 666609715228344332) (lf 3457291) (lf 3457291)))))) (node (node (node (node (node (lf 90117) (lf 3178773) (lf 8707529812508821061644) (lf 90117)) (node (lf 88859811084653856798556166) (lf 116561118134339) (lf 891810587452407858) (lf 88859811084653856798556166)) (node (lf 5839118407) (lf 131948912148524) (lf 5839118407) (lf 5839118407)) (node (lf 136904835915945) (lf 909817291058266148) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 756688309476966532) (lf 3277117) (lf 9003056020057410568204) (lf 756688309476966532)) (node (lf 1053944578863022218) (lf 819738698689380376) (lf 990902974870536260) (lf 1053944578863022218)) (node (lf 100949364644900102929465358) (lf 1080969475899916342) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855513644349823500462) (lf 105015709139000) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537312403) (lf 3342691) (lf 8560235087493820203028) (lf 10537312403)) (node (lf 16443138213) (lf 105563585609756) (lf 16443138213) (lf 16443138213)) (node (lf 16577650887) (lf 1080983764853276748) (lf 16577650887) (lf 16577650887)) (node (lf 16712130775) (lf 129749620613200) (lf 16712130775) (lf 16712130775))) (node (node (lf 51129237020685) (lf 963877533110681628) (lf 7305739406784581795878) (lf 51129237020685)) (node (lf 33539064487979) (lf 9150422822457658785832) (lf 33539064487979) (lf 33539064487979)) (node (lf 942187) (lf 1044940126038065160) (lf 942187) (lf 942187)) (node (lf 139105067245789) (lf 8707610875103090622472) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1335435) (lf 3359007) (lf 765688907030675468) (lf 1335435)) (node (lf 31338833174565) (lf 113262784528460) (lf 9003074055346641010738) (lf 31338833174565)) (node (lf 7047094341) (lf 1135026961187029036) (lf 7047094341) (lf 7047094341)) (node (lf 16040960235) (lf 105014501081126) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624369291) (lf 3260747) (lf 765693305077186580) (lf 13624369291)) (node (lf 7315365933) (lf 7822203197156533583896) (lf 1062977062656868420) (lf 7315365933)) (node (lf 1728595) (lf 1080966172667117626) (lf 1728595) (lf 1728595)) (node (lf 140753663541480) (lf 1098983325056270396) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10268893319) (lf 3506545) (lf 765702101170208804) (lf 10268893319)) (node (lf 1098981675118133396) (lf 954868684588482588) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 51133398278219) (lf 9150666037728258162766) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259417144) (lf 1098999263142862940) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 121508719730829) (lf 13086851116) (lf 891803991053746214) (lf 121508719730829)) (node (lf 9224227824150620029082) (lf 7822347321140702724136) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 891817738975625228) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445872513899808129212) (lf 828737102790721544) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 9463472261) (lf 3326247) (lf 7305757406889440149516) (lf 9463472261)) (node (lf 101716168335525) (lf 1135020368882270286) (lf 8117477220718175928376) (lf 101716168335525)) (node (lf 129207314800843) (lf 954868685796442158) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722466349) (lf 891817740988891178) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1171591) (lf 3162451) (lf 6936804515414115024916) (lf 1171591)) (node (lf 1071961176664260750) (lf 1116998270905679896) (lf 9003002008747719229510) (lf 1071961176664260750)) (node (lf 1744981) (lf 1080977173152399438) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 134153237332036) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330428900450345598996) (lf 3391869) (lf 846766895268331556) (lf 10330428900450345598996)) (node (lf 9076653869361651925142) (lf 8855419025868775440412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605909) (lf 105014367084580) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445854497302812360888) (lf 7453115184498247565320) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1564827) (lf 95668450983982) (lf 8707691958588081111082) (lf 1564827)) (node (lf 139100906021021) (lf 95662612267052) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906676901) (lf 738671709124853780) (lf 15906676901) (lf 15906676901)) (node (lf 2023615) (lf 990866690986770440) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355835527) (lf 3309875) (lf 8560181039900245147660) (lf 13355835527)) (node (lf 1400875) (lf 702645107706527768) (lf 8560199080687033729084) (lf 1400875)) (node (lf 59928551710733) (lf 8855392014166615818286) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 909832140035276850) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 3440987) (lf 891794095449096212) (lf 10134659219)) (node (lf 12550856883) (lf 8855401009271242670104) (lf 1098999263142838352) (lf 12550856883)) (node (lf 14295916693) (lf 1135043458425127032) (lf 14295916693) (lf 14295916693)) (node (lf 16980582645) (lf 111063492853834) (lf 16980582645) (lf 16980582645))) (node (node (lf 6107389979) (lf 105563317362712) (lf 9002902910864219226148) (lf 6107389979)) (node (lf 106115288719529) (lf 783718699239850024) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980353237) (lf 860278797419986952) (lf 16980353237) (lf 16980353237)) (node (lf 9298289549712696230074) (lf 8117233999950018412552) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10773348923201055662114) (lf 954870335600754742) (lf 8707755008982864412714) (lf 10773348923201055662114)) (node (lf 140750441922748) (lf 1135007169977434156) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781959) (lf 990896931314827284) (lf 16577781959) (lf 16577781959)) (node (lf 3162371) (lf 8117513223126915891208) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155659) (lf 3326229) (lf 6789140486433576091660) (lf 155659)) (node (lf 127005338443943) (lf 117660831973462) (lf 1098976173398458418) (lf 127005338443943)) (node (lf 127008023109831) (lf 963883575726948396) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803241) (lf 945846088077295652) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5033271307) (lf 3195205) (lf 7305649324896429572116) (lf 5033271307)) (node (lf 3020251149) (lf 927825091356885016) (lf 115454224498756) (lf 3020251149)) (node (lf 131405532717199) (lf 1116992771199696950) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722695761) (lf 1044940129259290680) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295441557) (lf 3309929) (lf 9003001981259928535060) (lf 14295441557)) (node (lf 16443220153) (lf 1116978477548273692) (lf 16443220153) (lf 16443220153)) (node (lf 1761493) (lf 1135039055815114828) (lf 1761493) (lf 1761493)) (node (lf 16577781975) (lf 990907379560972370) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127537679366701088780) (lf 1135014318951071772) (lf 846767993974652966) (lf 85837127537679366701088780)) (node (lf 32439015923739) (lf 954868685393788968) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990885) (lf 1098953083654496264) (lf 1990885) (lf 1990885)) (node (lf 141304224719085) (lf 7305676339897124077576) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 8560054939110678544396) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 117660831105100) (lf 891813885987291192) (lf 2751782921)) (node (lf 1477237857751449608) (lf 864791195690647598) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16040943819) (lf 91265841102886) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887652997285959254020) (lf 3490125) (lf 8117333085738890510356) (lf 9887652997285959254020)) (node (lf 59926403915789) (lf 9150368770466037219352) (lf 8117477228414757322822) (lf 59926403915789)) (node (lf 102158438002440724053245970) (lf 8855364999165921312826) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 111057050353732) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429642899) (lf 3309941) (lf 8707628904894762926116) (lf 14429642899)) (node (lf 65424767508531) (lf 1116998271174115356) (lf 65424767508531) (lf 65424767508531)) (node (lf 138003542139091) (lf 8855419056655101018196) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130793) (lf 1099005865245966440) (lf 16712130793) (lf 16712130793))) (node (node (lf 990895282651873420) (lf 116561319460908) (lf 1062940778772955174) (lf 990895282651873420)) (node (lf 33539064438813) (lf 9298086847040151207976) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047258181) (lf 105012756348940) (lf 7047258181) (lf 7047258181)) (node (lf 1056863) (lf 846751501300236296) (lf 1056863) (lf 1056863)))) (node (node (node (lf 11074117765) (lf 3260715) (lf 8117414146134136815628) (lf 11074117765)) (node (lf 128105521160359) (lf 1117009268907638868) (lf 8707854095871248138296) (lf 128105521160359)) (node (lf 1053955576127045770) (lf 1116998272382074926) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 110016382146554406048989228) (lf 945860936517435434) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745222791) (lf 3293523) (lf 846758098370002964) (lf 11745222791)) (node (lf 7583686697) (lf 963853888912982040) (lf 990902974870585418) (lf 7583686697)) (node (lf 64327135158341) (lf 1080980471687282772) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582389332) (lf 108864469598278) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10268893333) (lf 3539325) (lf 891802890871013412) (lf 10268893333)) (node (lf 31339772715033) (lf 837761893560320040) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605853) (lf 105015709261880) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615675) (lf 8559919828922833928200) (lf 8389615675) (lf 8389615675))) (node (node (lf 104463940632718) (lf 963865988708352046) (lf 8560136020396645777450) (lf 104463940632718)) (node (lf 16980091037) (lf 1080959575597105196) (lf 16980091037) (lf 16980091037)) (node (lf 7986815079) (lf 860288693830090772) (lf 7986815079) (lf 7986815079)) (node (lf 8658067569) (lf 891787498379329544) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 7305658333200028598407) (lf 3506487) (lf 7748542315054057996300) (lf 7305658333200028598407)) (node (lf 32438747488267) (lf 6420223625954293252120) (lf 8707908141265799938108) (lf 32438747488267)) (node (lf 59929625501773) (lf 9298140893534214635566) (lf 59929625501773) (lf 59929625501773)) (node (lf 7584210991) (lf 990896933328093234) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013723795) (lf 3178845) (lf 909808493958610964) (lf 12013723795)) (node (lf 16308986035) (lf 6420223628153316507676) (lf 8560280157574954451026) (lf 16308986035)) (node (lf 16443482325) (lf 1080977167783411788) (lf 16443482325) (lf 16443482325)) (node (lf 16980549861) (lf 990902975072010314) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698127515) (lf 954852741401444376) (lf 1044925280483409956) (lf 14698127515)) (node (lf 136901614297257) (lf 9150368779262130241576) (lf 136901614297257) (lf 136901614297257)) (node (lf 1135028616763703452) (lf 846751500964691976) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889558125) (lf 6125057697579801018376) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 11342749829) (lf 107215270133818) (lf 990885382684540970) (lf 11342749829)) (node (lf 581699) (lf 1116994970222805036) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 1098983322371915796) (lf 1908841) (lf 1908841)) (node (lf 3285391) (lf 9003001974662858768392) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 738667310071709708) (lf 1204357)) (node (lf 127005875364007) (lf 131954281570416) (lf 9002920932959310135346) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 963886874261880876) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117020816129425576) (lf 1062954526426628132) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 80396297311661228071944203) (lf 3342661) (lf 8707601874500905631764) (lf 80396297311661228071944203)) (node (lf 59926403964965) (lf 1080947480969183256) (lf 134148203872324) (lf 59926403964965)) (node (lf 130855776895118) (lf 927847088837476410) (lf 130855776895118) (lf 130855776895118)) (node (lf 7584161873) (lf 105015977476156) (lf 7584161873) (lf 7584161873))) (node (node (lf 7822122132367603810436) (lf 3260781) (lf 6936723459416915230756) (lf 7822122132367603810436)) (node (lf 12684927125) (lf 7600842270470639566876) (lf 12684927125) (lf 12684927125)) (node (lf 1761433) (lf 8855392031758801862734) (lf 1761433) (lf 1761433)) (node (lf 2039929) (lf 1062964968028889170) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736230924) (lf 105564391104552) (lf 8707709970787567370278) (lf 85837127663781805736230924)) (node (lf 103916399648939) (lf 1116998271979421736) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 860278797688422412) (lf 1990887) (lf 1990887)) (node (lf 141304224522429) (lf 8707628889501600137224) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2483101701) (lf 3227941) (lf 9002812825677532119052) (lf 2483101701)) (node (lf 57727112241161) (lf 136350381572172) (lf 1044936275599589432) (lf 57727112241161)) (node (lf 58829174317131) (lf 864793394713935918) (lf 58829174317131) (lf 58829174317131)) (node (lf 15772246187) (lf 1062954526560845862) (lf 15772246187) (lf 15772246187))) (node (node (lf 10537246859) (lf 3457359) (lf 801722102096216084) (lf 10537246859)) (node (lf 3154468879) (lf 864793393237540888) (lf 1044943972181082182) (lf 3154468879)) (node (lf 133605361377491) (lf 117660629778508) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846332147) (lf 115461539381316) (lf 16846332147) (lf 16846332147))) (node (node (lf 7896026202252887867526) (lf 3408249) (lf 828752495953510436) (lf 7896026202252887867526)) (node (lf 93696104730989123407757334) (lf 1080949679992700956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120410684874907) (lf 9150566962934502342742) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018101) (lf 5460866824533992112136) (lf 17249018101) (lf 17249018101))) (node (node (lf 270351) (lf 138549404860460) (lf 8707908129171172032550) (lf 270351)) (node (lf 1423205656064114732) (lf 8855419032465845207080) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 7315693605) (lf 990896930777956364) (lf 7315693605) (lf 7315693605)) (node (lf 2105595) (lf 8117414143935113560072) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4764803079) (lf 3211569) (lf 891789696731480076) (lf 4764803079)) (node (lf 128104447385737) (lf 1135024766928781398) (lf 909830483788464188) (lf 128104447385737)) (node (lf 51132727140427) (lf 963865983540887598) (lf 51132727140427) (lf 51132727140427)) (node (lf 139104396091627) (lf 1062954526829281322) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9530605704) (lf 3359063) (lf 891794094777991188) (lf 9530605704)) (node (lf 167133283991592) (lf 1134990677303197720) (lf 9002956974950468698186) (lf 167133283991592)) (node (lf 51132995510293) (lf 1080981571198910550) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936101522781798484) (lf 990900776048754758) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 101715094446217) (lf 3441023) (lf 990882084149559332) (lf 101715094446217)) (node (lf 1405154423445192728) (lf 954855485616783400) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 68725718491165) (lf 127556167467103) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980599019) (lf 6272559592575707807752) (lf 16980599019) (lf 16980599019))) (node (node (lf 352291) (lf 1116988376039227438) (lf 93463857627178) (lf 352291)) (node (lf 516151) (lf 105565330522156) (lf 516151) (lf 516151)) (node (lf 7986798631) (lf 891817739512496148) (lf 7986798631) (lf 7986798631)) (node (lf 2105597) (lf 9002902895471056437256) (lf 2105597) (lf 2105597)))) (node (node (node (lf 2751668233) (lf 3309881) (lf 945832893065330700) (lf 2751668233)) (node (lf 90068884478223274941366282) (lf 7600815246673852039192) (lf 108857020432452) (lf 90068884478223274941366282)) (node (lf 51132458639373) (lf 864793395250806838) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194343) (lf 1098976173398417458) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161436819) (lf 3342685) (lf 8707773011286746021908) (lf 14161436819)) (node (lf 12685090995) (lf 756690504405811228) (lf 8707908158857985982556) (lf 12685090995)) (node (lf 1098999269653364884) (lf 981901273039798348) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 1098989372571549770) (lf 2023543) (lf 2023543))) (node (node (lf 14698111115) (lf 783715955829489692) (lf 8707854084876131860516) (lf 14698111115)) (node (lf 16711688377) (lf 7600878305864728363048) (lf 16711688377) (lf 16711688377)) (node (lf 2105565) (lf 74773166587912) (lf 2105565) (lf 2105565)) (node (lf 68727329235005) (lf 738665110243147784) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1368103) (lf 963877535123947578) (lf 9003001993354556440618) (lf 1368103)) (node (lf 1663171) (lf 117660629778476) (lf 1663171) (lf 1663171)) (node (lf 8121032805) (lf 860285396368900132) (lf 8121032805) (lf 8121032805)) (node (lf 3350935) (lf 6272559594774731063308) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3440925) (lf 747674508521160716) (lf 1204359)) (node (lf 8486322021408760414342) (lf 136352529645688) (lf 9002956961756329164850) (lf 8486322021408760414342)) (node (lf 4765294601) (lf 981902372551442476) (lf 4765294601) (lf 4765294601)) (node (lf 7449976939) (lf 860280998456541222) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 3539273) (lf 7748380189865518874644) (lf 13624254603)) (node (lf 4094009381) (lf 6862972505321892069400) (lf 1098993765584617540) (lf 4094009381)) (node (lf 62127843434573) (lf 1080969476168351802) (lf 62127843434573) (lf 62127843434573)) (node (lf 1153054011731837160) (lf 945860937725395004) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3691192343) (lf 3375473) (lf 8707610890496253411364) (lf 3691192343)) (node (lf 846777896962130068) (lf 864791194482688028) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 16711852185) (lf 9150548944137946316878) (lf 16711852185) (lf 16711852185)) (node (lf 13872528070710259515496) (lf 1044956066809110620) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 121506572230797) (lf 107214866432044) (lf 945847186716393510) (lf 121506572230797)) (node (lf 138001260109995) (lf 963862685006004264) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 860290892316508172) (lf 1925315) (lf 1925315)) (node (lf 139104127525053) (lf 801715505831755784) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630618117) (lf 3162407) (lf 7453313345080875483148) (lf 4630618117)) (node (lf 57728185999397) (lf 963883583041880142) (lf 8560181064089500958776) (lf 57728185999397)) (node (lf 99739700883462732043010058) (lf 8855274920576303972398) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68726792478797) (lf 860288695306485802) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3154239499) (lf 3211601) (lf 7748434233061047418900) (lf 3154239499)) (node (lf 131403384971407) (lf 954868684320047128) (lf 8560235114981610897478) (lf 131403384971407)) (node (lf 8043744303020015894674) (lf 138551351017548) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880243) (lf 127556167467076) (lf 16577880243) (lf 16577880243))) (node (node (lf 31338296188949) (lf 3506553) (lf 8707691955289546227748) (lf 31338296188949)) (node (lf 100617327796375) (lf 7896134290838605381660) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126020867820175514) (lf 9298239996915272777818) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 17249018089) (lf 6789032397843495747592) (lf 17249018089) (lf 17249018089))) (node (node (lf 778263) (lf 837765199141748782) (lf 828755794488393770) (lf 778263)) (node (lf 106115557187741) (lf 9298275998224501112872) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906709733) (lf 1062926485121916940) (lf 15906709733) (lf 15906709733)) (node (lf 2056439) (lf 891787497708224520) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10134560903) (lf 3162419) (lf 990868890010025996) (lf 10134560903)) (node (lf 1044928033423917192) (lf 1135026965952036954) (lf 891816085681651772) (lf 1044928033423917192)) (node (lf 59928551710789) (lf 7822347324439237607470) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957302051044) (lf 860290894866645042) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1204243) (lf 3490135) (lf 990873288056537108) (lf 1204243)) (node (lf 63225878470707) (lf 8855364980474223640600) (lf 9003074068540780544074) (lf 63225878470707)) (node (lf 12544308438262509879316) (lf 1117012567241195610) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104664576213) (lf 1062958376529264710) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 828746454143238280) (lf 756688304778575896) (lf 891802891542118436) (lf 828746454143238280)) (node (lf 12953526455) (lf 1134999473395957800) (lf 12953526455) (lf 12953526455)) (node (lf 16980353243) (lf 860268901815189512) (lf 16980353243) (lf 16980353243)) (node (lf 16846315707) (lf 7305577260705321746440) (lf 16846315707) (lf 16846315707))) (node (node (lf 1400995) (lf 107215270101046) (lf 1062942977796112426) (lf 1400995)) (node (lf 1564855) (lf 963870381587218476) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 105013293219860) (lf 15638257863) (lf 15638257863)) (node (lf 17249018049) (lf 9002920909869565952008) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 92919001325703) (lf 3440955) (lf 1098955282677628940) (lf 92919001325703)) (node (lf 129204361715851) (lf 8855193843688383250456) (lf 1062958370958917700) (lf 129204361715851)) (node (lf 1695823) (lf 105565330702390) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 105015709040696) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182728842672787832836) (lf 3195235) (lf 1044916484390387732) (lf 10182728842672787832836)) (node (lf 12685041829) (lf 9150341751067296202780) (lf 12685041829) (lf 12685041829)) (node (lf 12618104422856248573974) (lf 981902372551442508) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986798647) (lf 120952655151184) (lf 7986798647) (lf 7986798647))) (node (node (lf 15944730714125) (lf 107215269888028) (lf 8707628905994274553894) (lf 15944730714125)) (node (lf 136902151184553) (lf 864793394311282728) (lf 136902151184553) (lf 136902151184553)) (node (lf 942181) (lf 74773166686216) (lf 942181) (lf 942181)) (node (lf 114852675792889672658288700) (lf 8707601867903835865096) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 30239724199943) (lf 12886237260) (lf 9002839868166017318962) (lf 30239724199943)) (node (lf 55531042086981) (lf 138551351017516) (lf 55531042086981) (lf 55531042086981)) (node (lf 8121032745) (lf 90166329376804) (lf 8121032745) (lf 8121032745)) (node (lf 3178765) (lf 7453151215494289850380) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155653) (lf 3227925) (lf 9002677717688710758412) (lf 155653)) (node (lf 88859811120682653817520134) (lf 116561320345684) (lf 97861904138290) (lf 88859811120682653817520134)) (node (lf 6912860231) (lf 136347495530540) (lf 6912860231) (lf 6912860231)) (node (lf 136905372803301) (lf 105014366961700) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1138699) (lf 3350935) (lf 9003074034455920082956) (lf 1138699)) (node (lf 8633913991695749628042) (lf 837753097467297816) (lf 1044946171204288580) (lf 8633913991695749628042)) (node (lf 100949364644900102929432590) (lf 1116998272918945846) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 101161445752888) (lf 1974385) (lf 1974385))) (node (node (lf 14295408787) (lf 3178857) (lf 9002956945263654748180) (lf 14295408787)) (node (lf 16443138197) (lf 85767007600668) (lf 16443138197) (lf 16443138197)) (node (lf 14430036119) (lf 1117012562409111628) (lf 14430036119) (lf 14430036119)) (node (lf 16712130743) (lf 134148203872319) (lf 16712130743) (lf 16712130743))) (node (node (lf 51131384569877) (lf 981891931620196380) (lf 828753596270444582) (lf 51131384569877)) (node (lf 67624059232307) (lf 9297996775047603634216) (lf 67624059232307) (lf 67624059232307)) (node (lf 106994141370981130044981282) (lf 1044909887320743944) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067180253) (lf 6789167505832317108232) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1597579) (lf 3408159) (lf 7305676342096147333132) (lf 1597579)) (node (lf 22542605918217) (lf 116559171977292) (lf 846777890384609336) (lf 22542605918217)) (node (lf 5436383241) (lf 1117024657037197356) (lf 5436383241) (lf 5436383241)) (node (lf 16846266603) (lf 91265841004582) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624500363) (lf 3293515) (lf 7453250299084138692628) (lf 13624500363)) (node (lf 7315234829) (lf 7895990173451506008088) (lf 1099005860212703300) (lf 7315234829)) (node (lf 50033618231379) (lf 1116994970222952506) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663525096) (lf 108864469516356) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 12282175639) (lf 3178869) (lf 7305676355290286866468) (lf 12282175639)) (node (lf 1098981675520786580) (lf 963875883843239964) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 104576584825608357357961242) (lf 9298239990318203011150) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710125199416) (lf 1062977062656868415) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 846763051944411276) (lf 113260637044780) (lf 909818389563260966) (lf 846763051944411276)) (node (lf 9224227824150619963546) (lf 8043708250025619996712) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 891789698409218060) (lf 1876069) (lf 1876069)) (node (lf 9335178535360133824700) (lf 828737103596027912) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000343173) (lf 3162411) (lf 7453331359479384997900) (lf 10000343173)) (node (lf 92919941079177) (lf 963886881576763476) (lf 8707773031077955321912) (lf 92919941079177)) (node (lf 120410416439435) (lf 963875885051199534) (lf 120410416439435) (lf 120410416439435)) (node (lf 68726792233005) (lf 909832139498405930) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1433743) (lf 3195219) (lf 828743699860488212) (lf 1433743)) (node (lf 1071961176664227982) (lf 1135012669415194648) (lf 8707908146763358076998) (lf 1071961176664227982)) (node (lf 51132995625029) (lf 1117005970171428942) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007157) (lf 134148203995204) (lf 2007157) (lf 2007157))) (node (node (lf 10330428896601853558792) (lf 3416479) (lf 8560136017098110894116) (lf 10330428896601853558792)) (node (lf 9076653869361651826838) (lf 9150666010240467468316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398294557) (lf 105014501302310) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056315) (lf 630578719991365640) (lf 2056315) (lf 2056315))) (node (node (lf 1237135) (lf 107214061273134) (lf 846770192997908522) (lf 1237135)) (node (lf 12953559197) (lf 927837185984806956) (lf 12953559197) (lf 12953559197)) (node (lf 16443547813) (lf 860278798225293332) (lf 16443547813) (lf 16443547813)) (node (lf 1958079) (lf 1044909887320522760) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208417415) (lf 3326259) (lf 8707754992490189996044) (lf 11208417415)) (node (lf 32438747504683) (lf 864776900562878488) (lf 8707773033276978577468) (lf 32438747504683)) (node (lf 51132727140421) (lf 9150539919346505515054) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211051) (lf 105015306485810) (lf 7584211051) (lf 7584211051))) (node (node (lf 10403094675) (lf 3473755) (lf 7748524305053594992660) (lf 10403094675)) (node (lf 12282388627) (lf 8855419023669752184856) (lf 1062977062656868432) (lf 12282388627)) (node (lf 134705007206611) (lf 954876376337989708) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712114405) (lf 111057050402890) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537361555) (lf 107215269855256) (lf 8117477209723059650596) (lf 10537361555)) (node (lf 106115288719513) (lf 7600842277067709333544) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832803997) (lf 860280996443275272) (lf 14832803997) (lf 14832803997)) (node (lf 2072701) (lf 8559955857719852957704) (lf 2072701) (lf 2072701))) (node (node (lf 88255274378863047984037892) (lf 981891933365026870) (lf 9002902914162754109482) (lf 88255274378863047984037892)) (node (lf 140750441922744) (lf 105565598990380) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577781927) (lf 1044940126843371540) (lf 16577781927) (lf 16577781927)) (node (lf 3187075) (lf 8707809033486695284744) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375385) (lf 6936714439023520940044) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 119859653664858) (lf 891810588123512882) (lf 100616656707719)) (node (lf 1035945575865442498) (lf 1080977167783411756) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117024664621465828) (lf 990896932388569124) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 2885804043) (lf 3227973) (lf 738671708118220820) (lf 2885804043)) (node (lf 7315234859) (lf 954846689523761176) (lf 120952453726276) (lf 7315234859)) (node (lf 131405532684431) (lf 1135007169977614390) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194665) (lf 1062954527768805432) (lf 7584194665) (lf 7584194665))) (node (node (lf 10537312389) (lf 3342697) (lf 8707908119275567382548) (lf 10537312389)) (node (lf 12416491669) (lf 6862972507520915324956) (lf 12416491669) (lf 12416491669)) (node (lf 16711868629) (lf 1135043453861691468) (lf 16711868629) (lf 16711868629)) (node (lf 16577781943) (lf 1044950575089516626) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736280084) (lf 92369915838504) (lf 7305757421183091310630) (lf 85837127663781805736280084)) (node (lf 67623924949035) (lf 963875884648546344) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876163) (lf 860268902083624972) (lf 1876163) (lf 1876163)) (node (lf 141304224719069) (lf 7453250292487068925960) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1089541) (lf 3522847) (lf 8707628891700623392780) (lf 1089541)) (node (lf 7046766631) (lf 119857706909772) (lf 909828284765208632) (lf 7046766631)) (node (lf 1477237857751433224) (lf 819750794793762862) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 16040943787) (lf 945860936248999974) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887797121270128132100) (lf 3359055) (lf 8560054943508725055508) (lf 9887797121270128132100)) (node (lf 59927477723149) (lf 9297942723055982067736) (lf 8707773038774536716358) (lf 59927477723149)) (node (lf 102158438020455122562727954) (lf 9298239979323086733370) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 5369266239) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159239) (lf 3342709) (lf 9002776810074652622884) (lf 12282159239)) (node (lf 30239992635415) (lf 1135012669683630108) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003542139083) (lf 9150566961834990714964) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775456441) (lf 1099005860212703327) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 990895282651824268) (lf 117660831105068) (lf 1098969576328790054) (lf 990895282651824268)) (node (lf 68723570860077) (lf 8043735271623384268840) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047258149) (lf 76972189941772) (lf 7047258149) (lf 7047258149)) (node (lf 1007711) (lf 7305757404690416893960) (lf 1007711) (lf 1007711)))) (node (node (node (lf 11074183301) (lf 3309867) (lf 8560136003903971360780) (lf 11074183301)) (node (lf 128104447402121) (lf 1135023667417153620) (lf 9003002001051137835064) (lf 128104447402121)) (node (lf 1053962173196812426) (lf 1135012670891589678) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 110016824881924623630434348) (lf 990896932791222314) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 13892968591) (lf 3342675) (lf 7305757411287486660628) (lf 13892968591)) (node (lf 7583670313) (lf 981868287690899480) (lf 1044946171204337738) (lf 7583670313)) (node (lf 46734814781461) (lf 1117009268706312276) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172250681444) (lf 108858027147334) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 101715094462601) (lf 3359103) (lf 909817289648930852) (lf 101715094462601)) (node (lf 66524279136297) (lf 105564390916136) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718556749) (lf 105015977697340) (lf 68725718556749) (lf 68725718556749)) (node (lf 8255266875) (lf 8707493781512778776584) (lf 8255266875) (lf 8255266875))) (node (node (lf 2214830105) (lf 963877534318641198) (lf 8707709972986590625834) (lf 2214830105)) (node (lf 1135012671898730652) (lf 1116988373152940076) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047274567) (lf 860290892853379092) (lf 7047274567) (lf 7047274567)) (node (lf 8658034801) (lf 7748524298456525225992) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1122313) (lf 3522871) (lf 8117477196528920117260) (lf 1122313)) (node (lf 58827831894059) (lf 6715371531134182948888) (lf 9003056046445689634876) (lf 58827831894059)) (node (lf 51132727140365) (lf 9150666020136072118318) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449927727) (lf 1044940128856637490) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161207443) (lf 3244381) (lf 7748542319452104507412) (lf 14161207443)) (node (lf 102816619585683) (lf 6715371533333206204444) (lf 8707854110164899299410) (lf 102816619585683)) (node (lf 14832803989) (lf 1117005965339246668) (lf 14832803989) (lf 14832803989)) (node (lf 16980549845) (lf 1044946171204460618) (lf 16980549845) (lf 16980549845))) (node (node (lf 12550627475) (lf 1135014318682636312) (lf 1062939679261327396) (lf 12550627475)) (node (lf 136901614297241) (lf 9297942731852075089960) (lf 136901614297241) (lf 136901614297241)) (node (lf 778331) (lf 860290892048072712) (lf 778331) (lf 778331)) (node (lf 70926889558077) (lf 6272631650169745866760) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 15369314469) (lf 107214866579514) (lf 1044928579018293290) (lf 15369314469)) (node (lf 614467) (lf 12885524524) (lf 614467) (lf 614467)) (node (lf 66528037642343) (lf 1098959680724262932) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293443) (lf 8707908112678497615880) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335429) (lf 3522841) (lf 8560027917512914272268) (lf 1335429)) (node (lf 6715398561535624495238) (lf 131954281152579) (lf 1044932977064804402) (lf 6715398561535624495238)) (node (lf 8486466157489704943750) (lf 1080980466318344236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621465768) (lf 1062939679261450276) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 9597722763) (lf 3162439) (lf 9002749779680795328532) (lf 9597722763)) (node (lf 33538124898317) (lf 1116976278525018136) (lf 990907372917112900) (lf 33538124898317)) (node (lf 130855776862350) (lf 954868686601748538) (lf 130855776862350) (lf 130855776862350)) (node (lf 111225898279995991999184976) (lf 103360468910140) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1237015) (lf 3309933) (lf 747687702660694052) (lf 1237015)) (node (lf 16443220133) (lf 8855220867485170778140) (lf 16443220133) (lf 16443220133)) (node (lf 16711868569) (lf 9150539936938691559502) (lf 16711868569) (lf 16711868569)) (node (lf 66528440393785) (lf 1098993770618060882) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 86322065875085) (lf 107215269986344) (lf 891803990382641190) (lf 86322065875085)) (node (lf 103916399583387) (lf 1135012670488936488) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892547) (lf 860280996711710732) (lf 1892547) (lf 1892547)) (node (lf 139104664527069) (lf 9002776794681489833992) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630585349) (lf 3260709) (lf 6936804511016068513804) (lf 4630585349)) (node (lf 3825541157) (lf 136352529055820) (lf 1062950674377506872) (lf 3825541157)) (node (lf 58829979623499) (lf 837765193303277614) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224444023324234301610) (lf 1098983323579875366) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537246853) (lf 3490127) (lf 7305712375291212873748) (lf 10537246853)) (node (lf 7449468971) (lf 837753098675372056) (lf 1062958370958999622) (lf 7449468971)) (node (lf 133605092909203) (lf 119859653066828) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662547) (lf 115455096930372) (lf 16443662547) (lf 16443662547))) (node (node (lf 1253401) (lf 3424633) (lf 7305739405685070168100) (lf 1253401)) (node (lf 101717107957927) (lf 1116978477548535836) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126020867820241098) (lf 9150666042126304673878) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16712114409) (lf 6051162634893771505672) (lf 16712114409) (lf 16712114409))) (node (node (lf 778273) (lf 138546787147820) (lf 8707664936990316838954) (lf 778273)) (node (lf 11658900734477227884572) (lf 9298140890235679752232) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7852564549) (lf 1044940126306500620) (lf 7852564549) (lf 7852564549)) (node (lf 2105591) (lf 8560136001704948105224) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2617368583) (lf 3244337) (lf 909804095509397516) (lf 2617368583)) (node (lf 128105521160329) (lf 1080983768276009050) (lf 103359462277180) (lf 128105521160329)) (node (lf 59928820162635) (lf 1080959575597350958) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091621) (lf 1098983323848310826) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1163404) (lf 3408215) (lf 909808493555908628) (lf 1163404)) (node (lf 167133283975208) (lf 7822347312344609701912) (lf 8707854105766852788298) (lf 167133283975208)) (node (lf 64327672045589) (lf 1117010368217940054) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250566740) (lf 1044943978019749958) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10268876937) (lf 3473791) (lf 1044925280483311652) (lf 10268876937)) (node (lf 1405189058262908968) (lf 963862685005742120) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 12839492372788973043788) (lf 129755190755423) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 16980599003) (lf 6567707497755597504520) (lf 16980599003) (lf 16980599003))) (node (node (lf 417827) (lf 1135002774548742190) (lf 945849385739649066) (lf 417827)) (node (lf 516143) (lf 100060658843692) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 891794096455729172) (lf 6912794663) (lf 6912794663)) (node (lf 17249050817) (lf 909801896888844296) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9740061028098481635332) (lf 3326265) (lf 990868890010124300) (lf 9740061028098481635332)) (node (lf 90068884532266470469812234) (lf 7822176175558769311768) (lf 945864778902454340) (lf 90068884532266470469812234)) (node (lf 59928551661581) (lf 7822257256844736544822) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194319) (lf 1098983324385181746) (lf 16175194319) (lf 16175194319))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 9002920916466635718676) (lf 7748434236364146507923)) (node (lf 12416606373) (lf 7600815248872875294748) (lf 9003056064037875679324) (lf 12416606373)) (node (lf 1761367) (lf 1080980466318344268) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 1098989367538212938) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698373275) (lf 878301993364799516) (lf 8707908128071660404772) (lf 14698373275)) (node (lf 12416524441) (lf 8043600163634562908200) (lf 12416524441) (lf 12416524441)) (node (lf 2097372) (lf 891817738707189768) (lf 2097372) (lf 2097372)) (node (lf 68726792364093) (lf 7305649318299359805448) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 30239724216359) (lf 981891933633462330) (lf 8707908131370195288106) (lf 30239724216359)) (node (lf 1728707) (lf 119859653066796) (lf 1728707) (lf 1728707)) (node (lf 8121098345) (lf 860288694903832612) (lf 8121098345) (lf 8121098345)) (node (lf 3260681) (lf 6567707499954620760076) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335431) (lf 3473693) (lf 8560036924712169029644) (lf 1335431)) (node (lf 8486322024707295297670) (lf 138551351337084) (lf 9003001997752602951730) (lf 8486322024707295297670)) (node (lf 7047094343) (lf 1117010363385823276) (lf 7047094343) (lf 7047094343)) (node (lf 7315742795) (lf 860285396503117862) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476787339) (lf 3162443) (lf 9002758786880050085908) (lf 11476787339)) (node (lf 3020201997) (lf 864786796167675928) (lf 1044956066809086020) (lf 3020201997)) (node (lf 7583965263) (lf 1116998273187381306) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011731837160) (lf 990896933999181884) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5838675991) (lf 3441009) (lf 9002758795676143108132) (lf 5838675991)) (node (lf 1098981675520901284) (lf 864793393505976348) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 2039961) (lf 9298122896727891165262) (lf 2039961) (lf 2039961)) (node (lf 113643749955258445950943288) (lf 1062970471157170268) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103914386137229) (lf 12886237228) (lf 1044926379994939430) (lf 103914386137229)) (node (lf 138001260109979) (lf 1080956277062467624) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925283) (lf 76970377863180) (lf 1925283) (lf 1925283)) (node (lf 9445872513900345131228) (lf 8560090965708674318344) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2483200005) (lf 3211559) (lf 8560117989505461846028) (lf 2483200005)) (node (lf 3825541129) (lf 981897981551394894) (lf 8707755016679445807160) (lf 3825541129)) (node (lf 99740291179273090748661770) (lf 9150422825756193669166) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 59930564993069) (lf 860290894329774122) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 3154239495) (lf 3260753) (lf 8117369114535909539860) (lf 3154239495)) (node (lf 131403384938639) (lf 963875883574804504) (lf 9002956972751445442630) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 954876383585796174) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315731) (lf 127550328922180) (lf 16846315731) (lf 16846315731))) (node (node (lf 31337759285257) (lf 3187075) (lf 846766894463025188) (lf 31337759285257)) (node (lf 135801968320663) (lf 8043708243428550230044) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126020317460381850) (lf 105012488036360) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141303956185273) (lf 6936606350433440595976) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86441664369572614215221262) (lf 878304193596047406) (lf 7305739408983605051434) (lf 86441664369572614215221262)) (node (lf 139101174472891) (lf 819750793317302316) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443580645) (lf 1098983321835044876) (lf 16443580645) (lf 16443580645)) (node (lf 2056431) (lf 909801896486141960) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208302727) (lf 3195187) (lf 1044912086343778316) (lf 11208302727)) (node (lf 8560118005452542083208) (lf 1117024662070427760) (lf 8560181066288524214332) (lf 8560118005452542083208)) (node (lf 42336231399437) (lf 8855364992568851546158) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554573168874) (lf 105015306387506) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 3422724115) (lf 3539287) (lf 1044916484390289428) (lf 3422724115)) (node (lf 11289668611578869858322) (lf 9298086838244058185752) (lf 1062964968028782672) (lf 11289668611578869858322)) (node (lf 12544308438262509764628) (lf 1135026965750710362) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16980549875) (lf 1062958370959122502) (lf 16980549875) (lf 16980549875))) (node (node (lf 1269787) (lf 107212584615960) (lf 7748524313849688014884) (lf 1269787)) (node (lf 12416639145) (lf 6715398561528040243240) (lf 12416639145) (lf 12416639145)) (node (lf 14832853149) (lf 666607518017028104) (lf 14832853149) (lf 14832853149)) (node (lf 16846250203) (lf 7453151213295266594824) (lf 16846250203) (lf 16846250203))) (node (node (lf 1466531) (lf 107214598144054) (lf 1098971775351947306) (lf 1466531)) (node (lf 1564847) (lf 981884780365135916) (lf 1564847) (lf 1564847)) (node (lf 15638257831) (lf 81370236452884) (lf 15638257831) (lf 15638257831)) (node (lf 2105585) (lf 1044909887320621064) (lf 2105585) (lf 2105585)))) (node (node (node (lf 10268778629) (lf 3506491) (lf 9002956940865608237068) (lf 10268778629)) (node (lf 837765199679471754) (lf 9150341748868272947224) (lf 1098987168514752580) (lf 837765199679471754)) (node (lf 44535523139655) (lf 927847088569040950) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 101161445654584) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182981044251920580612) (lf 3228003) (lf 1062930883168305172) (lf 10182981044251920580612)) (node (lf 12685041813) (lf 9297915703657241051164) (lf 12685041813) (lf 12685041813)) (node (lf 14430134471) (lf 1080981565829988428) (lf 14430134471) (lf 14430134471)) (node (lf 7986667575) (lf 127556167467088) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537051025429) (lf 107212853313564) (lf 9002812839971183280166) (lf 33537051025429)) (node (lf 136902151184537) (lf 837761894768394280) (lf 136902151184537) (lf 136902151184537)) (node (lf 827459) (lf 945860934235734024) (lf 827459) (lf 827459)) (node (lf 114852675792889672121417788) (lf 6789149491433807593480) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 56628540203047) (lf 13087801420) (lf 846774591044419634) (lf 56628540203047)) (node (lf 46734412128261) (lf 113254932774956) (lf 46734412128261) (lf 46734412128261)) (node (lf 108807751488355205487820840) (lf 891817740586237988) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3244301) (lf 666609716033650700) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90119) (lf 3277077) (lf 6125057699778824273932) (lf 90119)) (node (lf 100617059377319) (lf 117660630409302) (lf 1044932977064706098) (lf 100617059377319)) (node (lf 5302181895) (lf 138546787221548) (lf 5302181895) (lf 5302181895)) (node (lf 132506789388457) (lf 90166329475108) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1006739467) (lf 3547567) (lf 6272631656766815633428) (lf 1006739467)) (node (lf 3020251173) (lf 105563317174296) (lf 1062960569982206020) (lf 3020251173)) (node (lf 131405532717255) (lf 1135012671428460598) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211053) (lf 945860937456959544) (lf 7584211053) (lf 7584211053))) (node (node (lf 10537345173) (lf 3211625) (lf 8560280123490093989908) (lf 10537345173)) (node (lf 12685090981) (lf 927827290380140572) (lf 12685090981) (lf 12685090981)) (node (lf 16577650839) (lf 1135026961187029068) (lf 16577650839) (lf 16577650839)) (node (lf 16577880279) (lf 134153237332048) (lf 16577880279) (lf 16577880279))) (node (node (lf 51131384569869) (lf 1080971123422527516) (lf 8560118003799113007142) (lf 51131384569869)) (node (lf 33539064422427) (lf 105564391178280) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892581) (lf 1062924286098661384) (lf 1892581) (lf 1892581)) (node (lf 139105067180221) (lf 6936741458422261956616) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1335443) (lf 3440927) (lf 765688907835981836) (lf 1335443)) (node (lf 57727112241189) (lf 116561319460940) (lf 8560136028093227171896) (lf 57727112241189)) (node (lf 7046995977) (lf 1135039055815114796) (lf 7046995977) (lf 7046995977)) (node (lf 15906726091) (lf 909832139229970470) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 3342667) (lf 765693305882492948) (lf 1155085)) (node (lf 33538124849165) (lf 8043564126041450856472) (lf 1099008059235991620) (lf 33538124849165)) (node (lf 102158438020456222141603906) (lf 1135009369000869946) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1990771) (lf 108858027065412) (lf 1990771) (lf 1990771))) (node (node (lf 14429659287) (lf 3228021) (lf 765702101975515172) (lf 14429659287)) (node (lf 1499191) (lf 981890282352754716) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 8043744303011894837332) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554793) (lf 1062977068226936936) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 990878240020267148) (lf 113262784528428) (lf 8707773021182350671910) (lf 990878240020267148)) (node (lf 9224227823600260169882) (lf 8855364989270316662824) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 909832137485139980) (lf 7315726437) (lf 7315726437)) (node (lf 9445872510601273245884) (lf 8560117987306438590472) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 11074084997) (lf 3195179) (lf 846753701128798220) (lf 11074084997)) (node (lf 128104447402149) (lf 981901280086278228) (lf 1044936275599687736) (lf 128104447402149)) (node (lf 1053962173398212802) (lf 981890283560714286) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 110016824881924623630630988) (lf 105014769614890) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1695887) (lf 3227987) (lf 8117396136133673811988) (lf 1695887)) (node (lf 3154485289) (lf 927825091357147160) (lf 9003056051943247773766) (lf 3154485289)) (node (lf 64327672045651) (lf 1135020368680943694) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867123) (lf 909835989198389318) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10330428900450345598984) (lf 3441021) (lf 8707709969688055742500) (lf 10330428900450345598984)) (node (lf 9076653868811560468630) (lf 783718697226567720) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605901) (lf 105014769737770) (lf 68725718605901) (lf 68725718605901)) (node (lf 8389615723) (lf 7748263089678137262088) (lf 8389615723) (lf 8389615723))) (node (node (lf 1564823) (lf 954858789453594670) (lf 7305757423382114566186) (lf 1564823)) (node (lf 16980123837) (lf 954858784151683116) (lf 16980123837) (lf 16980123837)) (node (lf 1099008067021611172) (lf 860280997248581652) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 1153058960071049406) (lf 1062924286098440200) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 13355901063) (lf 3359031) (lf 9002902897670079692812) (lf 13355901063)) (node (lf 32438613270539) (lf 702645109854011416) (lf 1044938474622943292) (lf 32438613270539)) (node (lf 59928820162629) (lf 9298113871936450363438) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584211047) (lf 97862910869554) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013707411) (lf 3490139) (lf 8117459186528457113620) (lf 12013707411)) (node (lf 16308953267) (lf 9298239960631389061144) (lf 1099005860212703312) (lf 16308953267)) (node (lf 121510330785941) (lf 963883575726948428) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114389) (lf 945866985240674378) (lf 16712114389) (lf 16712114389))) (node (node (lf 10537361547) (lf 89620398833688) (lf 8707773020082839044132) (lf 10537361547)) (node (lf 136902151184567) (lf 7822203205952626606120) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353181) (lf 860285394489851912) (lf 16980353181) (lf 16980353181)) (node (lf 68727732084845) (lf 8707529810309797806088) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10773348921001831055364) (lf 1135014320695902262) (lf 909820588586516522) (lf 10773348921001831055364)) (node (lf 1597507) (lf 102259682132012) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 1044916484390510612) (lf 15503777959) (lf 15503777959)) (node (lf 3219847) (lf 9002956938666584981512) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 3408153) (lf 738667309266403340) (lf 1106053)) (node (lf 127005875314855) (lf 119859855229018) (lf 8707755013380910923826) (lf 127005875314855)) (node (lf 963883583311200390) (lf 1117005965339246636) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9150666052579048063144) (lf 1044940127917113380) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5033287691) (lf 3260741) (lf 7748371182666264117268) (lf 5033287691)) (node (lf 33538124898341) (lf 963853888912719896) (lf 127550328799300) (lf 33538124898341)) (node (lf 130855776895174) (lf 8855419040162426601526) (lf 130855776895174) (lf 130855776895174)) (node (lf 7584194641) (lf 1098983324787834936) (lf 7584194641) (lf 7584194641))) (node (node (lf 14295474325) (lf 3178861) (lf 9003056024455457079316) (lf 14295474325)) (node (lf 16443187365) (lf 864786796436111388) (lf 16443187365) (lf 16443187365)) (node (lf 14430150809) (lf 7896161339924160348238) (lf 14430150809) (lf 14430150809)) (node (lf 16577650871) (lf 1044950569250971730) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280076) (lf 783718705078321192) (lf 846767994779959334) (lf 85837127663781805736280076)) (node (lf 94905178124558541550665754) (lf 981890283158061096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 860277698176778252) (lf 1876131) (lf 1876131)) (node (lf 141304224653533) (lf 765686708812726280) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 872488965) (lf 3178789) (lf 801717704049704972) (lf 872488965)) (node (lf 31338833174537) (lf 119859854393420) (lf 101160439021624) (lf 31338833174537)) (node (lf 1663051) (lf 7822239238048180518958) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 990896932522786854) (lf 16846250187) (lf 16846250187))) (node (node (lf 81000834017453136196747268) (lf 3408207) (lf 8707628896098669903892) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 864791194214252568) (lf 9002920943954426413126) (lf 1433647)) (node (lf 102158438020456222074355730) (lf 113262583201868) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7718199347) (lf 12818448452) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429642887) (lf 3252619) (lf 8707664933691781955620) (lf 14429642887)) (node (lf 65424633258023) (lf 927827290380402716) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733373595) (lf 9150666041026793046100) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130745) (lf 1099008064269221996) (lf 16712130745) (lf 16712130745))) (node (node (lf 270363) (lf 119859854393388) (lf 9002956955159259398182) (lf 270363)) (node (lf 68723570860061) (lf 9298113868637915480104) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852630117) (lf 945860934504169484) (lf 7852630117) (lf 7852630117)) (node (lf 974943) (lf 7453331357280361742344) (lf 974943) (lf 974943)))) (node (node (node (lf 1105927) (lf 3326251) (lf 8707709956493916209164) (lf 1105927)) (node (lf 101716168319113) (lf 981902379597906006) (lf 8707908139066776682552) (lf 101716168319113)) (node (lf 8634058124478159274122) (lf 927837185985052718) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016824868412175078228012) (lf 1044940128319766570) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 9597722761) (lf 3391829) (lf 8560136008302017871892) (lf 9597722761)) (node (lf 167128854790184) (lf 1080947480969445400) (lf 1062960569982255178) (lf 167128854790184)) (node (lf 64327135158293) (lf 1135023667215827028) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936103172250681428) (lf 945864786217418822) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10268893321) (lf 3383707) (lf 90165322743844) (lf 10268893321)) (node (lf 66524279136281) (lf 92364077367336) (lf 66524279136281) (lf 66524279136281)) (node (lf 51132995575837) (lf 12818571332) (lf 51132995575837) (lf 51132995575837)) (node (lf 8255135803) (lf 9002641686692668473352) (lf 8255135803) (lf 8255135803))) (node (node (lf 303139) (lf 981891932828155950) (lf 891806189405896746) (lf 303139)) (node (lf 1564735) (lf 1135002771930857516) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 105013293121556) (lf 7047274535) (lf 7047274535)) (node (lf 17249050873) (lf 8560181037701221892104) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1677795335) (lf 3211577) (lf 8707773006888699510796) (lf 1677795335)) (node (lf 90067113590792198824411146) (lf 864783497632743448) (lf 9003074060844199149628) (lf 90067113590792198824411146)) (node (lf 59928820162573) (lf 9298239972726016966702) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449731119) (lf 1044932977064927282) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013756563) (lf 3277149) (lf 8117477200926966628372) (lf 12013756563)) (node (lf 133602945163411) (lf 6862945485923151052828) (lf 9003002015344788996178) (lf 133602945163411)) (node (lf 16443416725) (lf 1135020364117164108) (lf 16443416725) (lf 16443416725)) (node (lf 16443547861) (lf 1062960575552520266) (lf 16443547861) (lf 16443547861))) (node (node (lf 14698111123) (lf 89620667007004) (lf 1098968476817162276) (lf 14698111123)) (node (lf 12953526441) (lf 864791195287994408) (lf 12953526441) (lf 12953526441)) (node (lf 778327) (lf 846751503112175624) (lf 778327) (lf 778327)) (node (lf 68727329366109) (lf 6789140484234552836104) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15369281669) (lf 927848738104918074) (lf 1062942977796210730) (lf 15369281669)) (node (lf 680003) (lf 113262583201836) (lf 680003) (lf 680003)) (node (lf 62129454243881) (lf 860278799299035172) (lf 62129454243881) (lf 62129454243881)) (node (lf 3318163) (lf 9003056017858387312648) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 8707601870102859120652) (lf 1597573)) (node (lf 8486322024707362447522) (lf 131954483134576) (lf 1062947375842721842) (lf 8486322024707362447522)) (node (lf 5436399685) (lf 1117009263874179116) (lf 5436399685) (lf 5436399685)) (node (lf 1117024664621449384) (lf 1098983323445657636) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 10403029131) (lf 3375433) (lf 6567788569145960087572) (lf 10403029131)) (node (lf 59927477723179) (lf 1134990677302935576) (lf 1044950569250865220) (lf 59927477723179)) (node (lf 1071970524325265550) (lf 963875885856505914) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507192107241) (lf 105015977574460) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1677910035) (lf 3342701) (lf 747687703466000420) (lf 1677910035)) (node (lf 16443220117) (lf 9150368772665060474908) (lf 16443220117) (lf 16443220117)) (node (lf 2040021) (lf 8043744299713359953998) (lf 2040021) (lf 2040021)) (node (lf 70926621122617) (lf 1098993765584724050) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 121506572230805) (lf 95668450738220) (lf 909818389160558630) (lf 121506572230805)) (node (lf 138001394393259) (lf 927833887450169384) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892515) (lf 860285394758287372) (lf 1892515) (lf 1892515)) (node (lf 139104664527037) (lf 6936777487219280986120) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 828739301813977100) (lf 1409392645)) (node (lf 2751766537) (lf 138551552344140) (lf 1098979471933341752) (lf 2751766537)) (node (lf 58829040082955) (lf 7600896323561772761134) (lf 58829040082955) (lf 58829040082955)) (node (lf 1941613) (lf 1098969576328912934) (lf 1941613) (lf 1941613))) (node (node (lf 85771370446980) (lf 3539279) (lf 7453286327881157722132) (lf 85771370446980)) (node (lf 96218744414351) (lf 105563317436440) (lf 1098987168514834502) (lf 96218744414351)) (node (lf 133605361344659) (lf 131954281152588) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443662515) (lf 120959097602116) (lf 16443662515) (lf 16443662515))) (node (node (lf 13745439023113) (lf 3449251) (lf 828752496758816804) (lf 13745439023113)) (node (lf 101717107859607) (lf 1134992876326453276) (lf 101717107859607) (lf 101717107859607)) (node (lf 990912328639266970) (lf 9298239994716249522262) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 136905641238713) (lf 6272523563778688778248) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 221199) (lf 138551552344108) (lf 9002812842170206535722) (lf 221199)) (node (lf 1423205656064000028) (lf 9150666016837537234984) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 7852564517) (lf 1044912086343999500) (lf 7852564517) (lf 7852564517)) (node (lf 2105583) (lf 8707709954294892953608) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4765048839) (lf 3309873) (lf 76971183210508) (lf 4765048839)) (node (lf 828755251310133384) (lf 1080983770423492698) (lf 1044938474622844988) (lf 828755251310133384)) (node (lf 44535388921869) (lf 1116988373153185838) (lf 44535388921869) (lf 44535388921869)) (node (lf 1135039063399416036) (lf 1098971775352168490) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1163400) (lf 3424599) (lf 81369229721620) (lf 1163400)) (node (lf 1466419) (lf 7896134288639582126104) (lf 9003002010946742485066) (lf 1466419)) (node (lf 64327135043605) (lf 1135024766727454806) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028083) (lf 1044943972181205062) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12416393365) (lf 3506559) (lf 1062939679261229092) (lf 12416393365)) (node (lf 11511308765289750265880) (lf 1080956277062205480) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12839352759550854397980) (lf 134153237332063) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 16980598971) (lf 6936642379230459625480) (lf 16980598971) (lf 16980598971))) (node (node (lf 1351843) (lf 1135014320159031342) (lf 990885382684442666) (lf 1351843)) (node (lf 1581247) (lf 927841584031383596) (lf 1581247) (lf 1581247)) (node (lf 16040927463) (lf 909832138022010900) (lf 16040927463) (lf 16040927463)) (node (lf 17249018097) (lf 8560199052099731406856) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10268778631) (lf 3359035) (lf 1044912086343876620) (lf 10268778631)) (node (lf 102816082649227) (lf 7895963151853741735960) (lf 990900775847247940) (lf 102816082649227)) (node (lf 59929625468941) (lf 9150422830154240180278) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194287) (lf 1098976173398679602) (lf 16175194287) (lf 16175194287))) (node (node (lf 1220629) (lf 3514795) (lf 945837291111841812) (lf 1220629)) (node (lf 12416606357) (lf 7822176177757792567324) (lf 9003074078436385194076) (lf 12416606357)) (node (lf 12617996332616565440534) (lf 1117009263874179148) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8121147479) (lf 115461539381328) (lf 8121147479) (lf 8121147479))) (node (node (lf 8043618171440365453450) (lf 837759151358033948) (lf 9003074047650059616292) (lf 8043618171440365453450)) (node (lf 16711622825) (lf 9150404808059149271080) (lf 16711622825) (lf 16711622825)) (node (lf 843877) (lf 891787499385962504) (lf 843877) (lf 843877)) (node (lf 114852675792889672658419804) (lf 738665111048454152) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 30239321546759) (lf 1080971125435793466) (lf 9003056036550084984874) (lf 30239321546759)) (node (lf 5704884293) (lf 131954281152556) (lf 5704884293) (lf 5704884293)) (node (lf 66528037642281) (lf 860290893927120932) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293449) (lf 6936642381429482881036) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3490077) (lf 8707610877302113878028) (lf 1597575)) (node (lf 1384489) (lf 138551351017539) (lf 8707908135768241799218) (lf 1384489)) (node (lf 5436399625) (lf 1135024762163740716) (lf 5436399625) (lf 5436399625)) (node (lf 7315742763) (lf 860288695038050342) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624270987) (lf 3195211) (lf 6567806583544469602324) (lf 13624270987)) (node (lf 7315234853) (lf 783709903146827800) (lf 1062970465587003460) (lf 7315234853)) (node (lf 7583965261) (lf 1135012671696896058) (lf 7583965261) (lf 7583965261)) (node (lf 132507124990184) (lf 1044940129527726140) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5838921751) (lf 3457393) (lf 6789167521225479897124) (lf 5838921751)) (node (lf 1098981675520901268) (lf 105563585871900) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 136353804877976) (lf 9150566958536455831630) (lf 136353804877976) (lf 136353804877976)) (node (lf 13872528070710259515448) (lf 1062970465587028060) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121506572181645) (lf 12885450796) (lf 1062940778772856870) (lf 121506572181645)) (node (lf 7010609527555859234970) (lf 1116985074618302504) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 105012756250636) (lf 1990851) (lf 1990851)) (node (lf 9445872513900345131196) (lf 8707664918298619166728) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630683653) (lf 3227943) (lf 8707691942095406694412) (lf 4630683653)) (node (lf 7046897705) (lf 1080977173353726030) (lf 909828285167910968) (lf 7046897705)) (node (lf 99740291233316286277107722) (lf 105564793831470) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727060930637) (lf 105014769516586) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5301985295) (lf 3293521) (lf 8560090972305744085012) (lf 5301985295)) (node (lf 855780147877691534) (lf 981890282084319256) (lf 8560280150977884684358) (lf 855780147877691534)) (node (lf 8929206032956583854226) (lf 963883582840553550) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315699) (lf 129755190755396) (lf 16846315699) (lf 16846315699))) (node (node (lf 31338296188937) (lf 3219847) (lf 7305757420083579682852) (lf 31338296188937)) (node (lf 7010591510958326464662) (lf 8855364982673246896156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 105012756471820) (lf 1810525) (lf 1810525)) (node (lf 17249018041) (lf 630578719186059272) (lf 17249018041) (lf 17249018041))) (node (node (lf 1269911) (lf 105564794544174) (lf 828755795293700138) (lf 1269911)) (node (lf 12685107357) (lf 837765192095219756) (lf 12685107357) (lf 12685107357)) (node (lf 15638241445) (lf 1098955282677751820) (lf 15638241445) (lf 15638241445)) (node (lf 2056383) (lf 74772159954952) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13355786375) (lf 3227955) (lf 1062926485121695756) (lf 13355786375)) (node (lf 1044936279962468488) (lf 1135039060579942512) (lf 8707755018878469062716) (lf 1044936279962468488)) (node (lf 59929625469003) (lf 9150512897748741242926) (lf 59929625469003) (lf 59929625469003)) (node (lf 138554371817700) (lf 97862910771250) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5570207763) (lf 3359067) (lf 1062930883168206868) (lf 5570207763)) (node (lf 11289920813158002606098) (lf 8043735262827291246616) (lf 1098993765584617552) (lf 11289920813158002606098)) (node (lf 14832804051) (lf 1117024661869101168) (lf 14832804051) (lf 14832804051)) (node (lf 16443662549) (lf 1098987173548294214) (lf 16443662549) (lf 16443662549))) (node (node (lf 3959660571) (lf 783715955561054232) (lf 8560181053094384680996) (lf 3959660571)) (node (lf 12416639129) (lf 6862972514117985091624) (lf 12416639129) (lf 12416639129)) (node (lf 121510733455517) (lf 860277697908342792) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846250171) (lf 666607517010395144) (lf 16846250171) (lf 16846250171))) (node (node (lf 1351717) (lf 927848737836482614) (lf 891806190077001770) (lf 1351717)) (node (lf 141300197728441) (lf 1080963973643681836) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911047) (lf 945860935041040404) (lf 16040911047) (lf 16040911047)) (node (lf 17248952513) (lf 1062924286098538504) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11342520453) (lf 3178813) (lf 8707854071681992327180) (lf 11342520453)) (node (lf 1053944579064422562) (lf 9297915701458217795608) (lf 111056043720772) (lf 1053944579064422562)) (node (lf 61028331806795) (lf 954868686333313078) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040911023) (lf 891817741928415288) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981046450943836164) (lf 3260771) (lf 1098959680724140052) (lf 10182981046450943836164)) (node (lf 16443220147) (lf 783712100156801052) (lf 16443220147) (lf 16443220147)) (node (lf 16577650899) (lf 1117010363385823308) (lf 16577650899) (lf 16577650899)) (node (lf 16712130803) (lf 127550328922192) (lf 16712130803) (lf 16712130803))) (node (node (lf 33537319477269) (lf 927848736091652124) (lf 6936804525309719674918) (lf 33537319477269)) (node (lf 9150449853405433495704) (lf 7822257249148155150376) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 876647) (lf 945830694914506760) (lf 876647) (lf 876647)) (node (lf 114852675792886373586534460) (lf 6936723444023752441864) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 56628540137479) (lf 113262583898190) (lf 8560136024794692288562) (lf 56628540137479)) (node (lf 97926681115943859833552900) (lf 116553870311468) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136905372803303) (lf 891802892548751396) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293453) (lf 7748299120674179547148) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p39317 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ed407f544b81ae01860308218902324dc40842c3842a086c2f082c2904b20940de544990d6236e47b88da90d324dc434544780c2072aa22c6770d39510e448892aa13b426c84e5441901224aaa1fc5e50bba1d0aa1ec6530caa168a15ec7c7057a072aa1dc0690bce1052a1cc1dd0eae1d441785437819603240155435802e16340f8519b87b61c140928342897b0fd425e509ba86a426c26b919aa86b133c2659098a8670f740629332a863075c023940f0b0e07c2a17c1d70bba4e9c007821aa85b133c94a529789ae133c94b542b82e650a606081caa84f16ec3094821910e2082a12c1630e9e129429254238eae0e82a10c5dd0c25507e33986710b4550761ed8125067d24d649b8934955f2abc537834f16dd2abe1a8834d155d3ece5c58b8d094a2e3a7b1cccb19a6129466c4f499f663d240c281871e653d267b181811e91505e2ee860e9f673d5c79e81831f6546be88592a1099a4bba25ec6c109794686a0b8ac2a13b42748d784cd234112f607984bca8370fcc31985a2a817502c5fc43a387b20e8aa0cc1bf02b5213e442884ea82f2e4c1a58c84a82b03a425f5413a81a503aa08c7b70c461e8aa07c05d043550362f285e10f8d0b7e0ea82dea8170eac64e540987ea03a425e54078eae0e8a9bfc7d126fd50163ea83e0a8070fd425e47f791ea1fdaa00c5a30c461e7a9ffc04502aa020a9fec12d01054fee1f885db08214fe6833907108fa41ea9fbd27d251211f494953f583b2177410b53f387ae0f1c1f043a587b20e929f8c3d90eae0e929f7c633014a0a0a162c3dd05894fb69f59021051a413a9f5c2a3051240b2984c2a126114fa616093e78cfe19ec2d153e583a6022413a53e18fc20f929efd3df27c2416c22d907ea7c34f7c9f0845920bd4f8e0eb8243068608729f0c45f27bf41bc836847120a94f76236846908ae4a0a9edc7cb0ef51fbe1f686210fde4f529ecc46108ba4a7a9ebc03b27a54f560e9809104e94f4e2d883fe912323d444853d181be00f42679341267a03f2404c8f510114f3e1a886d0a79b224c405c88510153f8e7f18feb09963f0a988c5e726214f2e2dd85dd27394f260638492a78f0f5c3f083e0a78b1f841f153c3818a03521e4c3c927831f541f153738b5e00cc9b953bf8b5e1dc432753bda64e20ba9ddc5bf0b76455a9dcc68f1f7d4ede347914ea76b216c40153b3a73a1f3c3e353b18e5a1cf43e353af812209ca42dc93d10b54eb606380d2a7574eac2db85b3254d4eae8ab85af22b14ea62d785b125250cc61e98330a74f16fc0f853a587e2018c066841485df00ac98d82ef06854e8e2df93a1809607c2224c09b08914e7e097802b02ca072a40cc94510314e763a987510b454e6e06280d6a73318ac34141f183ae07c210cc1d904314e5e04d844aa6230764988538fa72e4a449c7927ea72f4e5c22e845b20f14e5e967847520d14e56317844b088e008c3ac85a29fab3efc7ef845b1fa94e4e1eb83e4a7230584293538f88c6116c82b532b819a4caa9c6c09b08994e2e3ac84b10a714e269c4929108e641e29c4c47108ee415a9c3d07525c211d4946538580924e0e071802aa7031d3c0b1838ea6ff19c43e3537d87b21d843e3537b818a03429b1c58526c6193a9bcc4d701ba03fa9bbc5ad03cd4dd633b86a0a6e7073c15481e8a6e3073c41781e6a6df1d5c3e3536d834602da9b5c91110654da6469894f101900be017846f01594d9e3cd865ca6cb1e6c1e65363921e24f447c53618ede1354369535f839e00e415581e8a6bb1874325535b82f203fa9acc1cf051e07a29abc61f0532192a9aac0cf01c54d4e02d805926a30e540e5534f911a24464978910a69b1dc4369534b82f2044a3f5c7eb12521b4a9a4c70f02620d0a44ec89d127a22229a3c5b5007e135c1ff53458d321a5c3e35343899e037c07f53418b6e07a299fc0ff267b20d4403c919100d1c9e39387310f8d4cee08e86f72673051c3919337902623dc49d53358cea1a82999c67705894cc61e9811b0df20ccc3918867129e24c279acf35053e0a747a64f359e6a0a947bd532f8c1a4346395873b0f8d432604d8627089612543db87bd0d2e1e8432b46a587e64322328c5dd04960cdc032821a8c9b19442bc864c8d3f1a7c3db86a4a19318cc052844aa1874324868830f2185432618a830721914cb618a82fb2181038e07280e303954cae3408492a63f0f7434082c48f4f0f7416147a58f4a1ecc3d34843824a0d7c0ad47f38fe6210a422d31f1089225649e889c8fcb1f9444a5329824a072a454c92111514c9e49e8844a64b049c0e548758fe621d2483c61f0c3a4742464c7eb11911f9e3f3890690c31fac430483d907a24fc42e47ef887a1fbc42653238c9e4c8644e931f927a243a98ec93f107922962df85c325450afe1ee82be8fdf1fbc452483b927a20ea424c85f0cc324bc424412f825604bc015465d8cc2162432e531b825a04a401553198246048401543e387ae0f8a98bc755262b05ac29c53138d4216ec351531180d2086a1ddc3bb07c54c3e43b894f12814c3603c807f00554c2e14f829d050e40b280cd177054a4062984c2a505164732983c6930d1e493a982c16702d61132981d303248a11d4916530388c6117491a41e5839e0792980ca2f094a28aa97fc7b90f6605a41d152fd8f724bee03080650395) (ReplayFast.packedGroup 6 0x15742ba550382d20e92a80c7b30eb61d7c98985a2a99f0a0433c94cea9ff1a040668494a9fb0264a7dc629050153e6140809d0c2f026406a46158c2a161c30b54f780a20812a74c68129d153d63188282a9e71d243be54f1828e204c435547fa8fe064aa6dd4db031953be094833e90db21b44a644c1898213caa76d437058953ae1fa83f30a6d53a606682c4a8af05a40d44189a8ae0622a4dd49b11614de69bc881aa9cf208c45b54e582de072aa71c7e10ae953863d987b70a76537e0e08492a9bb20840c754db903e21f24a5c15f0e96252c0c754d990221fe2a6bc8210ef514960b08524a7d303349f454b587b252d2a6ac04529a74f4401554d18382035aa67c633092553360ba83a2a8e71f4ca3954cb84220bb401554c982ca059c98654c7816a4e7aa62c0f7028552960af94a4a98705940b3802aa98305b40e554a5875e5292a5fc11b028d22be47088aea97b200448b54bb8e0e1f1aa5cc431296f19bc24154b58eb60e8c35dc6bb0f8d52ce3ef83e2a9631f9c41854af807602baa56c75f074952ae44c842aa9531ef41d254a782be52963a58390a9471f742ba54a18c5209faa4fc3f724fd527614e9026a937235c27d5499857e0b1433d8282a92f01b406b54959072224aa49c3f7292310c493f548f838a056aa46c74f0862149aa45d31b0689522605f8484a90f1d8429e5485824a0d0aa41c0c301ad520606a80c108964e3aa33c63f0f96154c0b0874908621df4a338526a8ff206c408814292971df4410c821129551f606380d6a8f704540e55479824a0d12a3bc05d043151d62ee8218a8e7159c2ba547182d614eaa37c4cf251551b62f38412a8d7070406954698e92149aa33c885129151969b5864ea8c703e40c648e9902a23a2a30c0c50f4d4fae06293eaa8bf010ca2ec09b016d516e40f818ea8b319a42018484a8af206440754558932514e218840325515096201842aa82705843a484a50a494fae33b87a6a7d31a043d353e38bb6184a9ecc8c9111d4f5e4948902a7a70f5c9f0484f909e20aa9e8c05900b6072a9e5c7ed10514ebe2dd860ea72b06f448053918cea12529c4c749126d4e1e33a86a2a6ff19dc16053799022051a864c5bb21910af61ee82bca6ef4f8c10c42ef87b60bba161c1d905854d861ee93e8a6b30764a09534185424faa998c5af26c14cb62db934ca3430d3c9984959a7124e1a4abc56d2849255623193d892a711d49eb49518ea64dfa3f7c0910fdd253e55791a0928b07649e54943839e4f4249fc3e927a524f631093ae926f15b49c843e58fba0f92497c03d268124862db935891ef073c9bb48f587e64e52473c03f26f1221e189932c85bb075416e41e1839e0782138c1d304e109d60e9827484e7074c139444187da1102199c3d3066508160e8820484030744100420383a2080a21ec3ed0879079e0e781e683c7073c0f1426f83a609ba0f4c1cf03d10b860ea82e087ff0fa41ff44ab87de12aa204c3eb0811129e1f784a6895f0fbc25744a987de12a2293c56d0a4d120e2b884829047221c411486d910e21b240ac887102906f647b81bc903f23dc40f48ab91ee22aa45ac8f71169221647b88e6902723dc409400d910a003242cc88510b120e64428838900322144004865910a21923f6c8f50fd923c647a88f0917f23d445f47ff91ea1ffa465c8f51195024e4908092923f248448f48b3924222ca468c93711a1235e49b88d6913324dc44c4929928a250a470c94511c1233e4a288ce90f3251443c48fd929e23f23f8c94f0fe1237e4a788de91a7253c46948ad929e22b243bc94f10ed219e4a788669233246449448ef923223ba441c919110521c648c887091db24bc47648a1925e2282440c92f1101215649788548ffb24bc3fe48bb927e22ea437c93f10dd214e49f8852905b24f441647e3927a1f8a461c93d11851ec64aa87b0929b25643d8490392a21ec2480c9570f6123fe4a987b091fb25343d8458591fe161247dc8fd0b0923e647d8584905b23e42c2482b92061612414c9010b0906f641581bc904f20a40de4823905a06f23fcc82703791fc641181bc81271fe4049400d8fe200323f6c7ed00191fa63f4800c8fc71f8c006438f87a20e3a1c8c3d1072114962b6852489f315bc27c44f78ade13da27dc56f09f512162b8848488770fb421d443f87da10fa21cc3ed087112b61f784aca8630914a18542f848e50baa11c3d9284550161eb9404a8231ef4a08540f83b2503aa0dc1db2835501e1ec9406a82b0fd4a0a53f386e24fca9eac62127a911261f98448a71b0fcc9c6534787d24d1a9afc5b326bd4e061e89380a72f0fcc9cb533387ba4cca98bc561262d0b061ee82c084fb076c13e428183b60a0213fc1db04fd113e1f9844e888f0fcc223434187b60d021a2c3db06890d1e1ed834689730fd425c43a787b20e9a1d0c3d907410e7e1ec839e8437076410d421783b2085a10ec1d904390a0e0ed828289830fd426044bb87ea12ea10ac1d90429104e1f88412867f0f6c19f434387b60d0a1ddc3d907750bc60ee82f0850b076c142441587e21052208c3f1082110361f8840c881f0fc4207444b87e6112a226c3f3089912fe1fa84be87c30f5c1f0530587e64c12a1dc3f12875466e1b6919aa8a3170c9d053ef83b64fba9a4c3db269119460ec8650a89f19dc351544d85be)) (q (ReplayFast.packedGroup 6 0x2f4c581838d07160cac0c888170cda1b3449688392b2607a2336c5b7039e1c5c1a688fd03c619b4aa05571852a37bcab8958b2b0f0a1c70d5571ab2a02c417e8e1d062e38d435682951bde16dc0f48835123255c436886cd0eca02c418b8e3507b20f5c1e681a12b0d55c6aca80b1062e38d41eb95710d922fec3cd95879c5e13447115571862e38d41848e1f052a37bc2db81e9106a246417e8e1d0d5a0f641eb86d30eca55c408783ccaae30f6c1eb8c7f069a0d3c5c59571157502c614a8def07b20f6c71095890162387417b830501ce387c71a82f10b6e1a9cac3959503d220d448c958d2b221b42acac2951bde564e0208e22ab0f0f641ed80e705e21b0471683052b0e38d2ac8c7731c5e0f641ed83d70d9213b464a8c7f075e0d3c5918107157556361ec83db01ce0bc43608e2d0d4e0a546f783051c6a16dc36995878996388aab2ce27052a37bc9af958728c9389e30f8e271c3502c6ab28e331c4256243df87b907ae02c41888e350f3e1dc45fd4d6392221922058c2951bde559471985b31c42562470f823503c620bc9938d632aca38cc7109589052a37bc1ec83d71b2600e4abd8be50162386aab2d5651c411ff63fe80acaacb56241ec83d717ca562cab25589852a37bc154828f2b1902c614a8def0b664d7c713883710661ffc488958701620ebc327558788ea388aac0ccdf069e320a6b1c3d907ae2f94ac79564852b0f641eb82950096563c70d9581274e094c6b18dc506020c4c70e8e2107060a245f25581852a563c70d95891c3e0f643dc87c307ae38c4ac08dc506320c041898e350e863874710871907063272ac0c295009656246b1958103e21714ac355819c620a54ac78e1b2b12387c3e287b90f860f5c0408ab32b020a2471083151c521a8c71a87430d261c6466f5581852a563c70d95891c3e0f643dc83db0f860f5c5f28bd3069e2fe43a18303062a560470e4ab387b20f741eb8ab29ac703dc14a958f1c36562470f81c707b20f741eb8d6302b604f4559cab3153a0994543558f87b20f74aba4295ab12387c1ec87b90f860f741eb8d93052a0c5471a95932b1e38c43a18719193a312c1328e1b2b160a94719558f9b260a541898dc5006e0c5471a82fb1c3a562470f81c707ae563cac893a71c46011c2da8d6302b64f3c09e8a6eab230724ac85593852a564c18a8e350626562470f81c707b60f5c5fc8bd3069e1c641a68a871c622d34129815aab27364c14a83131b8a00dc17d8e1d01ba0c5471a86ad2b12387c3dc87c307ae1c4c3a1958f2b261b449e7892b169a202412980fd027a358aac9c3151c6a16d4711558f862a38d4189957f1b890a566c981c307ae388414a958f0632564aac7cd931c420a540e183d72b1e564e6e281a503022c0aac7ce351b260a54ac48e1f0f721f0c02695931c621d0c38c958eab2707249d3959184a6034214ac2ad052a5632ac7c3d717f15626183830f05ea0c347108e351c3a3714ac48d931c46060435680dd07d2135c4738803100e216c44782e112a60e0cac6ce332b16386aac4c1c92b12093c06b558b87b20f74a50558980960c3c71a83071c421efc3e287b9274e5144718869d1c661e7c34687710546309a9e7c6ad01ba562416f886310b6202449293cf01f956261a5834d01fa510436855879c3e38d43dc87c307ae38c43a1823f0e322e4aac2c5a72b071a34325558187063882abfc4d71c4555f604480ae9c4f0f641ee86190c3a0a140528e26aaf70e0c30f93e4aaf30e0c17047fd8ffa20caabbc00700e95126a249546aaeb026413e533d81fa4cf447b5573a67a079aab8c15504ad55be27e9408aadb176c209556b8d5e03842555569923220d2ab3ce330556364aab2c3831c35558e35686d0aac31ad4a0a555f87b60f74aaec05d0429556e1e8874b11f912d62c98411096955660ed81d9058112d625a8508aaaf1f5c305869c8d771afc35d55558e961df20f0c03d03c11b6e36d86e927cd554e3148656a96f02fca5b55518f6a1f0434e554f82ea1d8429c554d8182030c015416782ce0594aa5c07d00ee00aaaa4c15f0e960e3aaa3c6fd023e0ccaa87c37b2a794f861d88265294d0b0e1eb80c52a1e4f843d382bf0f6e0f8c9c983c506de0b0aaa2c11d0dee13e2a9ad507016d54c61e293c4a7c30314a8780992a6a54b41eb93c527c20f141dc835b2a61550e1dc93c4aa8320e4415553f86e654f63ed939292970ebc4a5553b847e08d48ba5539aa72090411b9138aa733e9c11c8f6eaa6f4c6c01582e5068554d616287b707c60ee4a4c553385d20e8aa98c2830b22086c00780b6a70b02640ed9384aa5f026405b471d8df20d3c38e552d86de4f4aa87c3d72a1e0dbc9f0552b869e046c37c8332aa1f1f84a875529854a0a7c80a5527854a0a7c8055525a07e0a7489d5523a2ea0a748404ca98e961d24654552182621422a8fc6f70e3d2f6e08d811d17b554769ef8955250611d496a551b81e203b40e55519952e18fc5494ae7aa32190c57355198c8a19045675517808a044aa8acba116fa529c579550f818a4deca8783e327260ee41b8835b2a2a0b1402e940f0b220a0c0088082aa2b031415c94992a270044a88c0190105543e3d382bf0f6e19fc9c9836f06b6503aa86c3c727810b0e1ad82c32a17003c00c80b6aa1305a41df81a4aa0f0f640b481caaa0b) (q (ReplayFast.packedGroup 6 0xbc2addc1e326d6192aadccd952b1a369aadbc68d0bf956d635a9402ab67037c07e4e438d4218326bace8f060a3962058c0b11aea390aad6c041006a357aad4c19d016d550639a86f09dab1cd43064ecb81be0f641ed8e1f05e21adc78a4e1d86360c842de87991c393a9606e80df1be6387c7044d7587b60f749fa824d2a8235d47528d71083e3aba6bac3db07ba4fd412695411aea106c2128eca9af307240684d759aea105c6bc4e4381623b547214edb89c2500a427c621109e4f5276aced52b52550475295ad1db556a6ad695a8ab630d3c5e955af801e07c2719c3d907b60f7413f8e3304f93b5675d95411daa56bcad6c2452abd390e72195a3ab4616b42d58df8ab473aec2dc8e0e9c8702c472195a31d76550476a95ad2b5f106c6c155ad87b60f7402e821d0b0e164432d87c50f721a8aad5c5910cad56a6aa08419084e35d2ad3c8b311b1569619295990639568e05895412b463a9420e8eaeab47550420c84231d95568671f828f1d25567e2e086f10b32195aacec5872b37164432d559987b20f6c07382f0ab2f0474a8f9595a66e050aac9c1552ae3067c08954b1899a135c2698e091c2e383435a933d8b821e543784efd8b22197a76fc52909713b3e6c487191ad1390e76f95411c863a9475d8df91d7e3b3c76dc4211ae13b3eaa08ea50b9a557c124821f1cf60a7c346871903c63b1ea5885fc9c873b7caa08ecf0d5a4cf477e8dfd084e550476d95952b3a3b1c30f958d1c853bf620c933c9d9f3b7caa08efd07d2550420c8dfd1cc23b6c0e780411c3e55c4767821f0d56132c0f3882f106e20d44488919084e24fc36995970c7620b2ab8c3d907b60f7410a8217003655c276fd5411dbe564cacc95412b3610646fe829f1db5566e7618df91d7e397415482ff1d2556663e287b907ae566cacc8ebeab3755043e287b907ae106476d95998d3a1a345fb55939dfa3aea76fcedf267a3aeaac8c09905094cf6aa08efd9daa105c77e4edf87b60f74ac895932b2e3b7c7618d711d7e557c124805d043e39ec10e829f0d1a161c2c8859303c620bc419883110b624443f385fd0e26566426184e109de3acc6e786af01c200f499e834f05bd566675f86f10eca5664324861f1c7d3b7eaa08edf08323b6aaccc3d907ba09fa76fd5412b2a3b1cac68edf0c3e10647214edfab3a1a9c3578ede9d8f550420c8ec69dbf3b7c10f959a9dbf5504acc80412b2e55041ed83dd00ba08742c3829f03ca20cc41889110fce1a342fe864908321c4c3b28edf1d9e1384378559d80820fa4acb81d5105620e4acd821f11ed566eaa0955f2b3310646ba5595853e5652acbd54107b60f742e485cd043a01746ba55958c3a116c02081e910662444ac15593aa8237e420c8dfcab23550421084271d4956361ec83dd2b1318cc0528284aaff202407f4c8baafe322aac3c7e326e155fe1a78cb8aae3164c17855678ae202fc0de533d81ba4cf2ab2c8cb106d55061ed83dd1c6b179c034821c9c67164400c821c9c63189c9c64e2f833e5172716c19f016d38a6294938c9c4f13f4711c05f082538860488621087d00be045802e9bdf1a9c1704d938f3635160d183cc943f068c1ec83d7133f1e641e640b1816238c471184231c51250e0bc866c86570ebc5f2429587b60f741eb8c2b069e2a72058c2951bde02c4ac382951bde563cac5956681630a546f780b10b72388a058c2951bde02c401e83d703d220dc41a8883065638d44a1899f1b26287c1db8e2107962c0a50fc2951bde00f40f488331222287c71081851c5e1e547198e231c4e193c2338e28943f1e5c3cc8e331c5e389c2a7864e933f20244cf82951bde00f40e78d4507b20f3c1ed83dd07ae03f407f81cd143e333c64a8c4318fe280c371815f02363334716952a943f202414a8def007a267c07f80fd039a073c6a283d9079e0f6c1ee83d70dce1bb46718a1f193e321c626952b02be046c716c86b037a02f405d87ec92871d944a18d9381620cac6c98e349c3b1cd470dc6b50de1364e26185bd0e6a1bc435a8e2d099a388a4a1c32b1c6a0a546f780b1007a07a441b88911012267c07f894309d60f5c5f8494381620a546f7803d1c5e154c1ff8e2286570a546f780b1007a07a441a8919106e20244cf83db07ae0cac4a18e2f09aa1b4c6c98bd292870cac14a8def016200f40f48835123220dc40489432afe386c369432b8d5a0cac70e4e1b8162267c1ed83d71b2631ea4cfc0df01ba38b470f8e1c92870a546f780b1007a07a441a8919106e2024417885b133e250c70e80dd0d5a0b7cabf86d31b270a546f7803d0bd61b4407e87c92341250e14a8def016200f40f48835123220dc40485eb07b20f6c1eb82f30656387c7108e2d2686133c4a186d30da21db41d791a118e5267e70d899f1b25387e1ec83db01e61b041784e1b9c4611a47144dc58c4e195a4cfc2950d8a02c407b832106560c946f7803d03d220d448c83d907ae068cabf86d30cdb1d941e6432b87b20f6c35386ab05e203cc71640b19b8a55c471982951bde02c418b8e350b6e19b41958d9305565592336c3171c6a0f641eb87650ede0f340d08e2e86573714ab88e331c4e02c417e8e1d062e38d435682951bde16dc1848e1f075235143df83d90f720f3c1ed83dd07ae029c0ce958f079a386c3b2879d052614fc5e0899f17ca) (ReplayFast.packedGroup 6 0xf3405887bf03860f740d1958f0a72378c6e3854705620a1c5e44ecb86920c921c7ce1f1bbe02c411180410d6e0bfc0f38dcd106e20cc4488855071e0ffc14d932d1b8e5634ae18dd708b637a21c7c5bd098613146f187350de21e546f480b1044657446ed413b8162356c11187170082097421a81df1c3e079c41b8835106620243fb8891123221549a68e8f02760e3c26184cd09a63c3478a8f0b0b7a1adc39a8ef70de20bfc3ca8e9b2ba23c421c7cd7d0162010411181e7106e1fdc9a6883310aa224440483ff071e03f26bec0db1d950e3e05882230082077c1ec83db071e3b9c1788d7d01b64d6a773c0b10b321adcac88f071caa127cae54d7d80860f641ed82f10cdb008405b438f826a0d2405881f307b60f5c6c18d890e6a568209dce1f07b20f6c1eb84d7268e19b46be80df0d564d0c07e86d10da604ec1a7838f075e31ca336c4d71c3e19b435386d10e263b9caea81352b663c32336c4d70d8a0d241ec83db05e2569406d95cf0cda03f2aeac4d707b21f143dc83db1dce04d404080fd0c2a036c98982f10b26184a773c04309ae1b141a48e1f03ba0f641ed83d7129e01e419295cf0cda03f406d80df05e23bdc2cf84510056026c773466d89ae04ec33655cf89ae387c1ec83db268603fc77b80db08ce11941788f111e1616642c58ecf8f36197a336c3a907b20f5c0bc838f0cda1b521c7c6c51c3e0b5c1ec83db07ae0d3c6398c7f02be13cc29f818f102e21dc1c795490d521b4a747c1c901a9356e38b825d086a3abc0208e1f1ab657547478ecf09ae573c6be84251ded573e0f3882f1186037ca4b86ab0ade12aa767c2f92b9d3a3e02081df016207cc7458d4b1d0e35a4a4b8e8f083616f473f87350bb63b3aaeacd5b0082387caea8e8b1a963a1c74180df099a525c74785bd0d6e0bfc0f38e79106e202444880ff07fe06142338e891d1a575e3ca873509d61bc2aeac0411c3e0be4ae98d531e1a3caca4bc08f03cd356e6f28dcb292e356cae9c25507b60f5c0ac95938e820dfaa4bc1c9292d3abe11080b08e2f097421a8e1f0162353c6cf8eb31b9e00f4ae9871706b2023e35584cf01be0fbc05881d1079e20bc41b88351186202448c84ab095a4d0c07e86d10da61bdc08e87490a9605840e687c90e464cec49d8051110a06f43f1808f0a4d1c5e35584cf007a037c05883d907b60f5c11181e7105e20dc41a88331186202448c8855095a4d0c07e86d10da6152c09d834f0e2e31cc757894b053e564aae9c03d01623b0c17c82ff1cf63a4c11181e71066215475795d105363afc99695c31c7d574615495938d1e0b529a6c051027a01d26bac4cf0d564d3212ec4352b32166417e825d1b3e3a4cac88e3f051e35d2996c2b1059d35d6ac88e3f01620f741eb8d5985622f0212ec0b100820974496883906b308840f3425d85fa56642c585990d4e0c1470f825d1b5e36f46cd84cb0da64cb43b2865f1b71097617e82f72b32162c2cc86a70b26039c1828e1f05ae0774024825d06b2356438995911aea1b4cae88e3d0ee6564c72655d18e2601042c585930162574474f8e790446079c41988550c1a1a14ae555d18e2601042cf858b0b2602c40e88921051e20bc99382b12b9224f47458e810c26573604d930cab9302c41ee83d705620a540858c429aeb01040588f2b1aea3a8c72a8223051e079c41988550c1a1a14ae4559187b20f74ac84d599c3e0c140738359008256642cc86a701621efc0e18d590446079c41b889107fe1b44ae685391e424e3422c8ef2ab9b0124ac9c19f09da055408943598092130c1ac8f15098a564c79043598986012426584d12b263c2a12ec04900820bdcacc86a701ce0c1470f95cd03ce097441a88711ab2574426195d3099613441ac8f0aaba7574426180412b9a079c41a887100923c542628f2106b3067c089813506b1574636895cf9b1210947834d5985ee566435382d71aea356436855cd8162088c1128d6884bb1c4c17b95990b16164c18281df1c3e573412e55a184ae253a12ec0b103e63c347958e8b04ba132cad055cd816207cc0ef8eceab430f6c1eb8aaf02162e2a767c2570c25356617b8e1f05ae35d42658e86886b077c70f80b1044e56840208435060a566435382f711ee20d448c8d59084e35f46c48ecf09961b426acc4230bd61ee43e18743016207cc12c8d58ab831c643684d5987b60f5c7418155129d10d6ad0843511d124de2138d5a91d3108c6ed4435ab4201041f480b10b9e089c70f81d111ee20bc41b88351012224448c8d5909ae4d1c21384231dee230c06f86ab268603f441684ab095a1b4436981cd023a10d43a48549126e1c6447481469ab30104058822711ee20dc40485eb03be387c0f983d907b657046d78dbd01be133435b842701fa0bc46ac81350026006c17c825901055706ae0958f2b8f108c72355c18162089c0ef85eb08463c1c17c80b103e60f741eb825905622d82ad0cd9f0162089cae088f703c600f46e7958f05fa5682ae0cd9f106a20cc418891910aa1f9cae38ebf0d1a3afc05885cf044e17ac0ef81f30f8a1ee41eb85fd2b823b0c17c869d04b22e42ae3d5c31c7e571c05882272b970a1cae4c2b105a1571e3498eaeab8b0ac471f55c387b20f743149590ab83387c75987190d5639ec17982f71d26373c267932cab7f0aac0f255bd8042)))) (q (q (ReplayFast.packedGroup 6 0x4d40aa8357045e357a3bac4cb098a385c3cc8e0c852b37cc05883290eea04d414a83db07ae0f64639958f17a609946f847758e2635140248c77098637cc05883290eea385c26584d11c123834074819f022605546af95ad00a208bc03a80b106521fd443883528eeb384c26187751c121abc07084c505be383442f89111c3e0c5c6fb8e4707063a966f895910b1216643784e4787b20f6c1eb8c729c3f16c43b287991bee563c6f8861f052e31e61fb864e8eeb384c26187bf0f72070c07486b5097e387c706853b2b1a37c43ba83170f451dd61ec83db062e37dc3ba838318f1387e35a80e9097e384c2948e0108b60f6c1eb8c7a9a8b130c1a48dc1099a135c2698e091c2e38346a28799063536aeac88df09a8b1ad46f980b106520d240f983db07ba1bc470e85891c1e56441188df104b20ac45ae4c778e26130c63b94b11b8131de1a48df307b20f5c63b8e1709a238340cf9365063931deae18df101620ca41ec83db07ae0c5c6fb8ab3870631ca291cdf301620ca46c787bf03862acc2bd85b10b6a384c70b8c771c3e391c6e08d451b56382427880e11c1a14e416f8e3110c6380446585230959391e06e803f01fa4ed416f4e1fab8637c4058832907b20f6c1eb8135052a31cc1328bd298ef570c6f883d907ae31dc1c18df70f2e0f3418b81791b82037401f944c98ef0f641ed8c770dce31d2559cdf301620ca41ed83d718fe37cc5598dc109de385c70f84e31c11387e35680b106520f6c1eb80e105be218c42d88cb124a12b4369810f09da2c6c2a58e0c9b570f6c1eb8c7e9a8b0f6c1eb84e918fd2ace6c78df3007e0374058832904522acc0bc80ff2b1e200c6f8883b10b60ac4644c2010b020b7a559ce051be602c419487c50f720f6c5598e130d42119c3478c88956737cc07b80b106520d241ec83db07ba0f5cae18df1056230bc18d832109571bb41e6413b9c3e04ec5598df91b1e38242558e17060a0bfc6e08df7099a563c6f88d4501620f641ee83d7056230cc6218b0f075e1bb46264d45ab1e37c40e181a901620f741eb82b109d6310a365c03f07b20f5c1ff8893111a202c48880ff0c9e06141d78e0d09d632522bed58f1be113d64489346895704ec70f8ab31c121aac2be8d8f1bf2132c36595991b820f641ed82f10026036c010801b007e12ac27a8e131c62148425688cd101636aa27ac13b1c3e2acc70486ab0afa363c6fc84cb0d9656646e083d907b60bc400980db0042391c369876507ae35d49988d448957382426586ab1c0212ac447934708a23812255c7c5119212ac27a93c91c0a103c751c4171bf9391e01f84cb125620246d5c0ff1afb05e405b46cb9c3e382426586ab0b32162cac88df10d96384c6d58e470da6249446184ad0a424e3470080910c42148c6be8e0d0cbe1e6c1448df69c8f16642c587650cbd36ae70f8ea51b820bdc17e8df51bee1664ac88df11c12132c35582891b5657243684dab925a2164ac88df1016208a49964d7da64e56446f88d7d01611b2e2cc95911be2387c70484cb0d5602c430f86cb00163a946e082fd1bee1dc414b86d3124a4c9c6bec2b104e51b2e2cc95911be2187c2c585931c3e382426586ab1b56370417e8df70ee20a5c36986cb124e232c48884ad1afa4efa6d5c5991c3e382426586ab1b5624ac36987651c8d36ae3558daa9c8f0f641eb87710ede35166fb88299a8a3832365c3e90162074448a892b1052192436585cf0d0a1c4c3068e0e9b5713344658891095a4d1c6bec52108b64e347004ab39afa0bec5598303060215f470f8dab1b3e3a4cac787171c7d36ae6d58d8d1b9a563c38b8dc69b571ee431b87bf0f3e391c7518d9b1aea24ac448934708ce36aa751c3d72b1e3a8c71e877105462fea751c0b107ba0f5c1468d589c8f36bc74d958f0e2e392a6bec2fb060636f4751958f0e2e3952559c303027635f47598ab31b720bec750958f0e2e394a559cab305f6366cac587171b292aceac586c51c3e0f643dc87c307ae514418082fb05ea2acc6e38e4b1c7638f401f84d701be391c9a180fd027a359412987431c9e1c64a054e4781be1aac26b8803100e230c44784ad268e14847188e4508a2391a559c0b107ba0f5c5598d5b1cf12acea2887171b9a02c40e382b11d96056c6b6813d15653b2e36287b90f860f741eb82530e863a7c38c8c4a9d673afcac58e3f05f63a4c38bc0b107ba0f5c6ad457d827602c41ee83d70afa16d42d78df91d7e0becac58e931ab638fa2bec13b1c3e0f641ed87170b6235f435b82f106060c1406d8e090afa37026bec0b107ba0f5c70b8f2f05f6562c7518e551ab70a246ac457d899a00fc2d585b10b4a15ec2be80b103a20f641ed86b705e2006c17f83031bee383c6c78e132b8637c46ad8803118612ac25684f50a4238c470080910fc6015cab68dfc9ab703fc0c295d71c191c5e6fc83031d8504ee70f80b103be04ec2bd85a52b4616e42db85b31b3e3acc7618ebf05f20bfc18286b72b8639ec7498dcf1c7e088c01e8d7d051e078441788371186202438b84c309923adc3ca95408e2f12ac07e80ff09ea04d40c28eb70e6a13ac28f443580820e3e75781e684bb133439a8f1482771c5c020825d086a077c70f80b107b20f5c6ad8223027637946ef8d8d071e37ac26586ab03ce20dc41a889112320ffc36987651d96) (q (ReplayFast.packedGroup 6 0x3a323f7c0ff044655ca196c79706591cde2dc804105261cdc6e487e7105e20dc461889107fe11c46f181a30f3215ac29085291bbe03ee07080fa8fcf16e402081e88e6f0a4c2dc8041061607a44178837118622441ff846708e21cdc05883db07ba39ac7448329056230ba39bc1a30f3215ac29085291dee037c73280fb8d5e12b2049c13b012603ec749457daace240207dc0fb1ada0c6cae98e9f08463a5a07dc4251d2d024e006813b0386024c6cf8d971b1a069402085b901ba02ec0f4882f106a20cc41c885b1106244418d83230afa0b8435380fb1b721ce42e0933d0de236cc3b28185076903ee42d80dd05c21a9c2c182dd264e0fa405881d107b20f7407d8d952b72116c137864b0eca1ce437885890b7a0a146da80850bea1f8c0fd8c3c8afb03741f483db07ba0f5c1c18d950d962c3c2be8b1a8d970e0cadc8d9501ba0fa41ed83dd07ae06141d78db304de36e43ca8c87189a15f616d81fc84df116c30e864e83fb02c40e883d907ba07f40fd882b0fc61864042828481770a3c1548d952b1636e2049c00d0276024c05d417fab1e38fa05dcdcf007a3974058831b064602ec0bf8ebf0b660aa41c7882f10624c9c3f380fb1c7e56442c485990de2088438987371d76173cadb40fb81620e0c30f80fa82ff570c2e08e3f051e0e0c06e80b107b20f7411082b103c22d7c417837710b637bc37840bb9b9e02c41ec81c307ba1d9437586e301763afcae187951c7e3adc0d48383030a0ac458640bb807a16cc154838f106a20cc4418911017638fcac886190b22192434686850c1a3aea05dc3830765024e02085b906360c8c1c788331222024c6e4817f017609bc26684d31cd239ac35a87390afa1bc43b287951ce2187c63c457d8b7a39b4291c4231cc909be05883dd05622f1a05dc0410b720e3c41b88911c7202ecac695c307fe398c22d8e7082ff0a3cac78e38812701042dc838f10662444417885b264e024c0bf826f051e563c6e3426f84de371cac695c32b22375c6f486190b12166422d864f2b061d946f287370de109be1c1837904e209bc2c1843780160b821bcc2b101610d562328de2865b170414ac6270cbd05fe02085b9071e20bc42d93270162037405d828f07060b842c180fb856209c205dc4d3099a01042dc838f1066244405d958f01f505f62118f0081f7134c26685b91c96393435a873901f61bc43b287951ca631e430c861d1c52391207dc5bd2b8e393a05dc2a92b1e394c7258e4d0b821ad43ca87390de1024e2dc804101620a5407d835901ba0fa405881d1079e0f6c1ee83d7105e20dc404889101fe0ffc0bf817d06aa31fc621832d05b607f40fd882d0fc6186421b80bb2b22024c6a3882686ab0f641eb8c9481f702c41ec83dd01f50a5605883d907ba563c6e380fb87060a52046c1e908b601ee41b889107fd003609d8df91b1e01ec0068df3011a370407d857c82af246448940fb9bea0c4470b81570b6a37dc07d80e11c1237dc1c184e301620f641ee8295856230e207dc3830d5a0b84431885f10b6232c330892501f5055e02484c3099613447048e0d01d2055cab840fb8da61d943b887731c2638340cf829527aa380471885210a5212b4704408d9bee37d46f981c301ee037401f8323011a05e40d48355026a0de407d8803100a216c365852309ca563c7048df10d5e55e2365c8810eca1e54709958f1be20e0c14b83b48a471b2c2918e13052e15f21aac73909d60d54ac78df1052e384c3ca86ca86ab13ac1aa87650a473a943658e130b6200fc06e83e9016207441c1861f0a461bc42c385890b7a383c2e787750d5e38247148e0108b602449ea87ef109a11ec3f6804f00ae10446fe477585c221944154523807e037429146cb807e0374ae185c11be21bc41c185238d4e1ad41708e0910c61334abf435589d603741aa8e132b8617043ca8df10de20e0c35383b505c20d5e42d887e86ab03741ab83550c32187c6d5435788ce38121aac5b109d61b2c26683571c1102366fb8df5011a134c1aa8e0c86af147c27e8ea31c090d5605883d907b60f74ac78df107060d545e88b01177e03e40fa8a8506ea2d2a1aac297052a1e54709408d9bee0f641eb958f1be20e0c04682950dda325214ac3d907ae2c741ec83d70762327a046c3d907ae2f92006c13b1bf201ec6fa800d1be50156238893e801b363c14a83d907ae0c241858dc11c2e037401f86ad00aa24ac40480ff02f200341e640558b6a00fc1ec83d70da61d941e68179034603fc7068807111e01541ff400d9c2e1ab42da803f01ba0ea41f48d8f1a8602c41e787650da6563c492892b125a37c442d880911220b7c17080ff01fa0ffc08d838b039a00343f88817031e01562328e04801b0744046805500190a56184830b1b82135c70b407b9b1e148c03d835707b20f5c14a8dc109a620a214ac3d907ae06741e6407b852a130c6f980b106520d241ec83db07ae37dc18d831d06aa38241fa80e90d6a12fc03d8ab31be101ee0248349016207cc3df81c307b60f5c0ed958d013214ec015819f0452044c5b7807b04ad0d5605883290d5e038416f885d10de08a41aa4357852a37cc058832906920f6c1eb8357063a1b8c64243578eca1dd470483cb06ae0c5c3718d4486af0a542618df301620ca41a48e17064216d435686cd009203a4496811310ea) (ReplayFast.packedGroup 6 0x3992100c30b2b1e02c41ee83d703c239541438d5883c303740f080b083f70f641eb8d92811b563c2dc80411b8e23a46f2808d050e07a2046c83711220ffc0468dd708a2376a047d58f069216e402083e9098602c40e883cf0616023c6e48d411b8e37a46f582930c3e1ab40f488e9105e20d441689190ba6174436986d10ece1dac0fbc8fd02fb24c4391408f8616563c1a485b90082130c047817d1caa3cbc14981e9106e22441ff84671e0d05f6ac783a90b72010405881f71ca607ec0f4817d05b107eeac782871ca507de1d485b9008202c40fb829f03d107de35680dd07d207444178837106a216c40488911232239c1ff86d30c7620b42e782d903f5023e2dc8041098602c40e88d491c7239c473a8523052624bc04788371cd222441ff847109be39aa049cde308e237a203dc04f0986003409d80b11cba367c6e7807b065239ec04980dd01620c2c76181e18d5a088412e40939cba02c46e7807b01ba00f47498093071e15e42bd85b31d7e570c71f828f0706078417081f510be198413840939d2639746e780dd007a130c41b880901fe061475b84eb064501ee0588221007a037405881f703f1013e006813b0162024c0278e5d1b3e373cac7803d01ba38fc03d8eaf056207e60fc882f03ce15ec2bb82df107a08020fcc83b10b6322203dc00d00f6367c09d8e5d01620ca473d826703f20c2c76141f981620ca473d958f1c7e1ab426a8eb70346135475b85b7016207441ec83dd07ae0f343cd8ebf0526187c57f892f133203e44178a81105a0dd40fc8b4684cf02c46cf81f7ab1e571203dcd9f06aa04ec72e80b11b3e01ec1948e7b2b1e38fc06e83d907ba30e418582db1d8616dc1ee89c907b230e401e80b1178e0974134826703ed0d56ac7826d86f238fa12ec03d0b6e1cdc0f3407bab1e1fd471f404f8126003409d80b1008216e403d8d971b1a037412e8d9504da3664194822303ce20bc41d885b05be160435386af040a36bc02780571b460f641ee84fd0826500c2c88021050909b613684d7065d09b6136832f861636f2136c13b1b2e03742dc804106b202c20fbc1d103ee07e49e5425d81ba16e402083e9075202c40e883dd07ae09741978d99061636f43568355044e173c0f3882f10b620b4170826d18850cbe05883290fe9097606e85b90082133426984d71b5e36cc6de86b504ba0c2c6cc425d81620ca411181e7105e20ec42d889505be0b742c1858104020814135804f00ae368c27e840f097211ec29085290882369a03dc3d907ae01ec12e8dc909a6135c735832f1ce9097603d85b9008202c4402882704ba134c26884c51bca37ac6ef85bd0d6a1cd4378830b0eca1e5c6e58de904460a4c30f847128ca079a12ec07b100a209c05883db07ba15fc26684d704ba3c8478c8f0b0b7a1ad439a86f106161e5c7448f1d06520a4c1588bbc84bb135c26680dd100a16e402083e9016207443e281c91d5e079c417885b04ba3cac78a83212ba6362402887e301223bcc2948e290892166425c84fd0929097605881f307b60f743cc830b05620974745825906522d7212ec4d7099a037405885bd1c3a097474386f106521a9c16f457f8162378c50f8deb0442132c6ef85b9008202c40f3884d105e15fc2e485d5112a374c27e840d082611ec00d84bb0a4214a46eb80910881209e05882270b9e20ac4148de30346209c6e5884d061637aa426c5b900820fa405881d10d5a132c0f38ddf105e20b430c86211c52375a413c0b10b9e089c2dc80410652079c417883b10b6081400482df0d5a209a414c0b10b9e089c2dc804109a237ac1858dcb0652079c417883b105120ae05882270b72010426984d703ce20bc41d882703463c8418580b10b9e3a24194882985620802413c0b1044e16e402081e7106624441ec83d7079a1d9441487990f2e209c78e482987ae0f641e687651e421e6c79788278526187c3468648900b563c1ec83d71b8e134c26b8e4d1caa0cbe0d1899e80f7563c03d8dc72b1e38e406e85b9008202c41978e3b061639541acc6ad06b21cde1ec83d7106e20d4404891901fe250c369432f81620f6c1eb832918fd07ee35682df05c21b4c3688329065e529c3b58723126a21ea03dc1fb016201ec2918e6d0e6e359c1128dc91cea35242dc804107ba106c73082b116ce0c841a4837706ea525c28f84fd1cd11cde05883dd04420ac45b3825506410d5606e85b900820fa405881d107b20f7435682d9125e079c3fa81f703f207d461c826704d24f2a16cc6ad01ba20bc41b883510b62024448891905be0b8447380fd07fe1b4c3688329065e0e2c0e685530f92063c3918935103507ee14387f501620f641ee8be9178e0b6413581fa811b189c2dd865f0f360d546ed407b8e6e01ec6e480b10fea0ca41858dca80f716e402080b107b20f5c046807b01ba1fd4194830b1d1a1e5c1e68179034603fc744880708b2223c1ff41fb8b7201041f481d103ea07ecac347f587b20f6c1ee8c75185e09945ec407b8b72010405883d907ae39c43cb83cd0616068c72c8e6b0446116403d81e6811b16e4020829301191fbe1ff8893107207a239bc7370b7201047318dd701ba1fbc777829303d220dc44883ff08ce3b8a3f7c5b9008202c41ec83d70f2e0f3418581790fde3a0239bc737065a39c405883db07ba0ac4617830b0652))) (q (ReplayFast.packedGroup 6 0x2ca2897d0af23f2476c8da93470d5a0374444889310b6202c17083ab11cd3f2e35680dd05c13eee2c482f51df93cbe1b78bf69e431edc6f44f1d9e3a0a8c15090169e3b403415291469e0316242c38f009e2b0f8c788cb9507622bc2786c2f5074509a62c485870f6e3dec02e947704d20ae477e912f22560f8c1c18be49e1703746444f0791fa24c438f4de987c62fda0fec7bd03fa0e841d1828102ea1a046f44f018572086400c82809dfb1ef41d083a3057202841404ef7866a3aca779c58b0b0e0cd4134801b05e13bbe77782a3051247ba777d269051a47225b7c3ef16dd3b9e2d995ba8b0311542c0484f87da213a771c7bd2a013b6e0ee94ca85df167c1774ecb8b52570227bc11f09ed0b6e2d782da9d6f54a4a914eb3aabe4d626f1c5d71bc536be2128dae8fdf16e43f74ea5807256fa751c03d03cd21d601d88748da30f6436845ed839e17b242ec03b10b909be2d8826e9d3b0f54ab34e9b852e55ea74bc0bf29713a360b1948c9d131274a2c4e878a8a504a70ec2991c39375e0968dd69d030ebcaa44e7189c655ba4a9c3e912a50f961eb83e4925f073c4974da7808e369a274c4e92ac139ae06393909cd31f549f94e6586de0f32731d1ed056246a2730c1c101a927fe4ff849913f5396614d82872391394e20e8423229526464c882c71339393600a8017283d392e0cf81a30649391e3468b569c8b54e411a823f1ef1387e2c7858d0b0e010c02f80b7082a033c9cf4e1d8112187c1394e178a52113202cc09900b201749a98e0da93209f2704c05f27fd38162eb85d90f8d380637c83309bfb095c2df825e9be7026404a87a69bdf1f043de86c3283d37ae2ca858d0c1912d6033840e8257006c09584b49bd318ac2274de38c4616ec2d14ddf8bbe10426edc0630395375e10683449ba708f4a9c4dcd8186072a6e3c4d109ae441a6d5cdcd1b5636cc2108dc69b5737346d58fbf083a3f126e6cdd31b6637346e34dd39b563eea6e6cdb3085249ca6e3cdaf251d36ce2128db29b831064211915a9b7b36f420c841725cd36f69638423256d36e62e782029b67109c20d92b29b5f10a420f92789b5736ac7ee84191f9536ae21184171f9d369e12993a69b47503410d8123288d366e06381ca9b3323b44634d978d46096c339821c9b2b0a7c14390fd29fa429a6c9c6790b45363e35b86f08fdf01043f74d8d81320a0a6a3c7b70f7a1e726a2d42b29ca552a1bec7db06f9350e98c815a99d7115423e8cea99131ab416f4c85926a1c7a63cc03d267e079a63bc24f010524f60e7892f277a24f227bd44909ed31d60ac808298e755a40f34005839e1dd4416800526e12fa6124940e97bb16642c5865e97a302641404b6f81c21abc3ba4b5d856202ea586c0390b5a0a7411c81e49603038417045ef8bde20b2559c6af06520b7a50fc62905052726a73848282a701140a98249133f017404149998b5a00e40f44943847623da474c71b126a23fa001c45b0c3a231c46488a1111e10fc001893e8fd71fac44748cb8b0e3bf243ac45d07fd097612e889290e30294319844e90df0f2c3cf485d88e60ffa426c0fd107f5104369483d86860d14173882b841e168a414c05f081d209e3b0817507490df61be9392900b07640eb82588feb01a4a3647378782501a368c7d126dd1b2e9da82e08cc3546c76d463b80ae080a2f6c2ab125d0b66170884905b1174e417935e8b03022c3fe457f9186200a2bcc2a703d115de3aa85348a4718a432f44ab87820a0a21ec6290cb510d638585a2879f189c225438f8c6611321bcc08b08c602b21acc15103950d560b5853c865f21b4199432d8bda1b32133c08b0c3a099a16ec8f70bf61b4216dcd75030224ac404934285b3187c14c93e484e310848b04269866a086a037c06f01f9099e231843c84bb202c07e42018dd61e7a0fec0a3014a0e920fcc70f2a410786045861d08c64c8c21e40bb84060b4442a883e812708840f2408da63a20c203dc5292829013e006813b009e130c03d80410b72023419180931b2e36346cd80bb01ba07a44178837106620e442d8809122203fc0c286cb1b660b8427286af1b5d024e0f085b90082130c0498dcd071e037441788371186202444880ff07fe130c27084eb1d3607e474e4093808216e4261838f106e22441ff8809105e4c9c41c81e103fa563c6e3828f07064f546eb87bf0386138427585391c62024a0fec6ed10b60fa426183dd07ae037407f818509d6138478586af05c20b7c1c183af1c9a07f462641e18b7201046e48e5b071e20dc404825d030a099a047c2e111ce0ebc369408d80f6013c006813b011a0c842dc8041011e16e402084c3040220dc44883ff03c2287c6f1809308b20cb46eb41e18082080441b88092b1e0f641eb81e104ba05e4255426789d639aa12ec4c301fe037c2708e68840316e421a41e181ba16e402084c3016220bc41b885b1186202444880ff07fe0804194822303c20b7a100c4c309c213ac7438e8903f3152407d41e18d5e037405881f905ba1efc0e183db09c213ac29c8f0b1c9615241328bdc811f02c46cb8d8d1b320374194822303ce20bc42d82df0d5e13846d7408d801a013c261813b011a365c6c681e1065d0236006807b0b72010402784c3027602c4047808d03f6080473585231cda574c6b3822503ce20dc44883ff08ca) (q (ReplayFast.packedGroup 6 0x13d40f68b9089eb0a8c347926686771edc02d826903fa0f845fb87b703fa0f843de833b04022fea19dc7b707c20cea0fec7b703fa16f42e29145054637a427a81fca3ff11d45f651658b12161c3e2946b01a2366c062868289eb17142de868f22d507f63de87b70f3e13d40fe51538df21c8a8a6d16522a6117c8a6516588b611c48b244f585461edc6f487b707c61edc151833b0ed107f60fe87bd0f6e1e7c2c49145227a13d41468f1d2242363404c82810d020aec8ff82551ee2106c89f93fb001e019ca9a526d82ea14f28ffc7b707c61edc8ff8ce10f6e47fc3228cb6a4c7017c9fd51ff8c820b341f18b9489eb44f427a825523f33dc4792c42522853bce347914289eb1edc27a876987c62fea27ac4f523f2300a27ac63f17da0dcc30a41fd8f7a1edc3cf85bf0b120c343b482a505460a34826926d24ae433c8e58d8d05ea0e048ff81fd0d5a037493182e108b613d23b4d3c50ed133ae0b483a28edb2d6c31f8b4e8ed32fdc1cccbfb067718fc5f6426980b616342c487bd0f6e09a4937879f07320f843b49175067618243b682891e3a44ac04c828105721ec66fe8325063a039c986476da2ee2fec5fc8773064a1b248b984ed17e10cee02d826924de0e643b4913b22ee1edc1f087bd0f3e16342c4833b05123c7489580991b1a3c04140911b0d020aec1148ef317210cee89d91770f6e0f843de879f0f822fdc5fd8b4d0ee60c9418e823d059608a48b98f7b1782446c75982e306762f941d78b03032e0af23b4c5bf03da493c3e087b70e864be47928f2907c21ef43cf85890cc64cb41508289210247d404c8f01050246cc340822917122e545c98b910eda1da438a8b870f62126c675532da49e1f043db874325f22fec5fc8b4d0d920d445f88519150d49be2de85c522e946d637c81f68733016c1cc81ed22ea09548bfcf7b22ae4526212916c9f771be478ac6950e463c3649a891c9c3f100c8b04aaf818a0afa1ccc7bd0f6e1e7c02d82690b1a162455782891c3e3c748bb912b01323634780828122361a0415d8ef3236a0e6417482c30f8a2e441158f7b0086534a779c28922563c7404c87c50f7a1edc1668f1507c605a45c386a5172a2e241d19167016a1dcc21881cb22e62e3c097853d0abe12f270fc289054216242df8f0d210247d4166933f1b192abe02d8269155e2dec8ba4ceb923e1a525bdc7410c292abe3db85bf25f237a42df830d221a4cb445285890f6e0b2c55782f5243e0f8c5e08681018a2fbc15f8b7b21022fb4352845d25b12dee06e86ad1b1a0e0497282e1093613d627a8862955f16fc3db8f011f7647d477983e317ca0e0c90f4269a4d616fc8a3405b8b1217ac134805b0d1a2abc151828d16f6171478e91312242026411f8281057209649a04b7b80b609a4557828d05461a342f585890f7a1edc3e0879f0e862dec78e91492262448404c8719047e0a045db82b904b12dee0f687b70d1a0f845bd823f17212dee14682a30d1a46e4780917f045a4d92557c68d0f6e0f845fb405b8f6e09a41f085eb0b1233ac02d85c5228e3c7489d8289047e44ac04c8281057209648c78b9080b733ac3db826907c217ac3e0874300b6451c89d9177051208fc38c912b1726337c12c82b9225d016e0f6926f05121edc1f0805b172208fc70f8f012385016e2f587c10f6e1d0c3de879f07c216343e282c9059a2dec78a8b61172605a4a8180c5074609dc0e580eb03de0b8c015931900b62abc91a84271f5149be2f587c10f6e1d0c1f0926f24521c6411f81ed17254d3666f912f8592312a675c7b704d20f84675918f17ed33ae0f685eb0f821edc2e2874307c233aa790cb570bea2d6270fc22d047e4622675cde9169a17dc5fc42698bd616243e28269225e1a3479082a3051a4d3478e912101320a0434082b90d4a096c8a08e1f228633ac89f534d83da09a2822d04508b64102790c68d1e4144be13485eb0b121f149a6912f0b8a451c78e82892256026414086810572096c70f93599ca645b29a9c45d209d4d3613481ed1e42463e349916ca25f09a40f6918e9dfb0e94a818171016d09a689782690d1a4d041168f2105460a348898f0122413bde77b8efca6832d5c5ce82a323f344f4233914284d344bc2c4914704d24d0434991f9173a3c74144912b01320a048ab868108a21a948b34269a28e08b4120911b1e0244ac1448268a68344bc8b6518f8bd6171a897c7bd0f6e17143cf918f0d2644bc998822d04824d4c9a69340a6a70f8c65b53418b12161c233846f08aa3eac8c5904126b2494a998d36516ad44be8c786930f7a1edc2e2879f061a1624998935b045a090479082a105120bd48da9353051216242c38f0126823e4c8ed912f28ee1144340939723d14d6e7868b56a663108c92c518f8f6e4cc4346918f269b0a8c6f4518fa6621a343de87b70b8a1e7c9ad9365045a4d348c75365973a19145dc535b8d1a2d5c1168241231e300c92a845b08ea16242c38fb1208e49849acd4770d024e5a998c7bd0f6e17143cf8589266249a415082891e1a0b3411682f5236a4d349a9d01f1b1a45ea9a6cf011ddd3c363db8f0d16f54cfe17a91b49e1b1ef43db8f1502d23c325bdc3e3172a0eb45bd53318f6e37a42fc932d8f6e0f8c5a6532380be10428fcd14716ae08b41208269223546d63de87b7074605a41f18ce10762) (ReplayFast.packedGroup 6 0x3d8c92080970132072c557956f290a55c41668b890f622e1a920c7c50f8249049de834103964c644a752418f7a1edc3e08eb300ba54da3d8c64309361ec49724f63819e1f043db85c50e864edca2482fb008601b42c685890f8a4c1c7b18aaf277a0d046c6809903960f041df8115263204bc5608b9119a62ca46418ce1039a1f240a3933b101a08b443395469ec74c1ca2486810f821edc2e282fb008616342c587bd1e023acc02e8343269254dc0df80b301360e9c1e687bd0f6e1e746618cb70ab63bcc66c84b91ec610c492053bb89ea1edc9c984f503de559c6fe95730b7e1624a4693bb057252acabbc42529cd55ce0f68260a60f4c1c924868d248d55c65c88351158155be032821aaadb55b47d3822d1ef955b6120822b230d55a620b9548aacf07bc9cd9448a7cb45d49f28f7aaac3363404c9497877e02da9dbcb93059a337a80bd497202d13d6a0993b709e9489e2c485872786489c06a54e7a9ce455aaa4d125051a4582aa0d52922ad54e616482cd0bea2daaa91d5231d6e10648ae9529854a403aa91d011054a4582a90c0832117146c9e84e11818a38448455501a2da0a948095441859251029ddc58901b22f44a55947f27761094a73c28d22454eee8a493baa893512416482cd16c145ce0ba83a6a29b45348b3915708b245caa5cd4b922e95126a248b90a9a701a410c4f6b9ed608b47bc491b80ca246a9f2c42722ad13d627a93e500b5532e320864317410816a558205051a44a42109124a02f44ac1459016a9730a3489454b1a2da51fc1528d8d20254d960649364a9573deca53c28d1ed9525e152828d201152368b6947f054a0ae45e89012a8ff45b414691268e9b3ddc3a6914e9de71ef43db8ef2a77b07049de82bea8db3f4c7f784191f91516603385050825513620192c0a8930b1c62451638d021f1420a93a50032458aa04c68d252143f6a0490fca883190c61f543ba1ba371c88754098d261a3c88650fda1fa1a3487d53f3897e14220f7c1ef27e64f3e9e98bf6a6b31be408d9394a2bb4d648ba4da38f8a1ef43db8da322ba086a9dbc25516f54ed654082cb14d14cb62b8931daab624c28c7ca8b152e2a0c548857107a61be43a481f6a2c7019ca4c9351057d4576007851aa1171f145578271010605349de81ca84e31f1400c827127a138463de87b71d6601741b2808284e309c4557491b866e086a44bd15d231e45d242bc0690821146e04b8199016d09c61ca9498840b45d41388f7a83df4fcc9e993f303de146c102889710ad23e637b86a8916352ac458489781022a1a42bc1ef27e6146c84582050b12161c8bf932d04ae0abc34082b904124fec42b8a8717de100c2898bf290af087c892914b0c3e3dd401a82cf10a2215c99387f7279d1d3620d915a840b422c2f58e1f0b12458c102868f282601b412687c117f20d3c5e98341068a0b8c08a813117e61bdc3548bef0d022f0413f91270562445a354c403284a13ec4698896840b387c2de85eb043e16942c391571c2238548bb9149049a446c10293b522c108160e883e90cc61f0420b85d500ae2fe43e6834f0e2a1a541028bd312364c741a082e311fa2f943a686a911f14ed63e0805f082614141a2926fab622fe28a4d1491ef5458e89d868f226d422e2e3908b22bb1a3c346916aa117463c9374e1f8f6e1f0437286090e85146e90f868121162fbc02d81ef27e6146c5fc85f70c2a387a845d21f0d022d440f793f300b6146c5fc86150bea387e24e916a8a37487c340858b0b0e1b9470f8a870a361454206935b22c6452c5f884d70996422ca04915ca6b72fbc2018bf2a3ff47fc5a84e1f8f6e1b9490f85890f8a1ef409a8e1f05fa4d6c5e994191bd23dbc75993ff276a2aba9adc7bd0f6e1f041a083431e0208440df8129074e4ffc8b28049033a0f349ad81129c3f1b9490f86811c3e1a3c84686e522de145c5f884d7276d387e8ab913b22ee424c26b813d1ef651041148bef17e2446c286943b1c3e2fcaa20cb5316a214344148e1f16a950661a58b4ca7e7016c0f793e527e60954a09c5890b0e4e6c99653f380b607bc5bd93e58616171a9e7d57704e54ef61ca80a129314ed600c93d126df0e5414151ff88062d526f4c073169907be02d81ef114b0c1c9e941ef97ee13d49e984f5114a37a402d85bf0b8a1f043db87430d1e07b40f7831305f62fe49b791ff27222a1ca428bd3069a2d328ffd23323fe40f29b7d21f0f821edc3a18bf90b1a1ef49da8a87290a2f4c9b78eb3248e46a41949214a6df1f143de87b702b650646d1936ea76b491c9c8c35116994dbe0e2931926cb026415f521f969a0b2c5e048a580b637a42df83070b8a4be445285a503da487a9adc4ed0f39487e92787b727260c4c17d910d243e00fc26b93cf169937a66f484f503da1edc2df85c50f821d0c61293418bf62d5a8b2d165267f0714068532d81ae489e0638682a3231084213927a9de7158c3ce4de98b7e17143db87c109ea1d0c9c985f517f11ec6924871925d113d6183805a86770734a3f426997de2fd45f6854703fb10c496a405b8b1a162402d826903fa0cec151828d09ea3c748a29131224216f404c8281057237a43d882a3051a44842c48f1d01320a0415c911304524d026f4c2a31de513d614682a3054a1edc1f085890b7e489c82691cb01320a0415c91910452))))) (q (q (q (ReplayFast.packedGroup 6 0x77ca6c824d155e16f403c80c50b1e16342c487c526ca36349c2930d02da072c0758320a9b3095c15c9188a89b16248c4930397a203628c4cf93289a47ba832c0e3026540ee37c834f0e45023680f90652af60232797c2c90bea312a40ac54d0efd1bbe37785c6880f057c1bdd4d902850486090858f02923cbc09087b727262fda167c0ef0395080e063903a8243504c2c781490242092412a8079043e016440a837b040646243499302840716342d28587055e1a040628aaf059e4c8c5f7885110a620ec41881e5007a00e4ac682030d1a101aac6c7c5270a43f2981c58917824624346922723562f4415891ee902b163ca098121102a0dbc0a448158b1e0524124825506920204036821f00b216945438bf90bea46241578681059e2fbc429849d10620794020803d085a20540a251898b122f049138bd11cc61a3c8d982b123e904862c781491c3e0484983858f029201640ef812104b21edc9c9941300fe020403c858d0b12161c3e287c1150e2fe41a78bd3040e54dc34180c1244e40ee04b809b1b3651642484f018d4a4c0c81f903708b640ea419cc1f0c7e3002090c58f0292504c3db9393049a162409088330d1e1274913918917de1a045e08bd10562470a419c58f0292504c126821f0b0e20cc1578681059e4c8c428883b1e0120ce3db93930b122f04913918517a20ac48df41218f6e163c9c98bf90292504c0408a8700fe01e410f80590b1a16242d285870f820d3c5e981e3068a20cca9b81c50262215420982cf055e1a0c0909226ab0f20c40f155839fda3f5c2318f4a88131754204489b88b624fa40ac815113555fe0ba816d097d4cde0a393370e3d55ee020803920bd55e615891aa811b18ec04681e6aad304c41a2551188364192a73c7cd2341537602081e6840740741019062880f407c8328203880e101410154aba3ea476c20c91e2a77742049dd905ea89b10948ed4fbb8bea3eea8c9cfed2546106c9625163a3ea3e4c21391da9f074a4420d92b49e03461491c863b8baa18ea6a2d22f1f4a106c91c4bb3a3a6477c20d8f8e8293052491347b18f6e1da61b993928a1f214c41881e4857b142c5f841af8ace1e8a093c58d0b161f143e081271a8a1424287951b097d05260d781488363100c2fa92c4829301640a48287053e0a6c2c485870f6e51240d88235044208dc3b480430aea1ec4ab081a3057a470a3d8d1cd1e02464a0d8c1b1172109a60b094dd29e506c60a4805905360a7c14387b128921a042c48b89272e2e1c24d81b12736010c05b809923dd06c63408b89018a16342c387c50f7a02cc05a81b104d206640d18b95039614ecab7812f171e458c5c6854728991ec6a2480c50d0216243e287bd239a36343d88ba7272e2e749328431176605d429d853d0746072c2ac850109791ec6a2486810f6249a23b4cf931e023e0a1cccf9323b6106c8f14149829206be1cc87b7035e4e4a15ec0b70a36026415e8aae87331edc1f181a329c505265fb814900b2539c11a8589243e1a045f7849d07322fb49cb8ef70ab62fd4218923e87330164a7382350292487c3408bef093a0e649244269818a16342c387c5016602d40cc83c3039606c4a88414997ee0164a738221243e1a045f7849d029252ac3b482689def1edc2ba47698b12161c37583c11a8e36342ad8aaf057a025c28d801302ed09a658183a9243e1a045f7858717f60f345f6863f28ce2fd40ba82bd235505263db826902921da2134c05929ce08e490f868117de1274110823504d22c0cabc83af17ca1624a098ef7235646a43b89568aaf32dec93342698f96487c3408bef018a16342c487c50cc602cc05a81b117da4e5c5e9863f09361a5448e88692a8e2fcc09781cb033605ac13454ab8b0e52aaab4c5bd23593bde3de87b71ded539e3db94e727262d32a88d56f293106bea098043016e0564a884191832206bc0c954e7969a52e405394e715d155264a494f2a9cf1edc1f183a906920dc41ad83b914d22d245a581cd0236057ca09806d0aea14fc9bcd379031d52e63db9354a95703140598199077e0af4a4c42018bea49aa0d8c7c52636541c0e5949902ca084401541498f7a1edc1004145829206c40a2548d86164f4a9ddc41920c92d562858b54a6ab0f141f1491b82be1d2c9ac42bd8f7a1edc3e0891b057913d626b87ee83df104406582be80b30164913405b818e035202cc059277613d40f7805b0b1a16242c387c503da01e4067948d0b7a0934a558bd128fe539c20b954928b2072c04b930d26aa03bc19054ab8b1a16243e28aaf1b1a4e14138548da776033c02c807903de13d40f680430b1a16242c387c50f820964a4694ab17a20874a5c841d2a9251640e580972a6d52ae12c868105721044a5594b8aacf0a3488f54ab883a55227b1c16d2619048604d849080b313d40f787b700b24e4c090427187260c82090d3c3289101669dd84f503de016c2c687c50f6e010c9c9944900b2033c7b18aaf277a09c404c81209ec716fca2486810b123c04a4694e724c655a23d8c2cd093a2e2202cc05b03de13d49dd87b12892033c44b80591ec62e44920c23f045244627b1c5891e025234a5c842329cd0166021858d0f8a44ec146911f1e02026402c93bd024300ac0e5812101051ec63db939305f61f043db85c50e86010c2c685870f8a51249db80cf0d02) (q (ReplayFast.packedGroup 6 0x16343e0835d1bae04c413093491bbe216403f82e52a992f669239239083248ba583c5c11b7a5772499c2bd0a1d1dfe6de92a5083a49f2287c0590cea19dc34285a50b0e198c88e869f0b7a16fc3bf944b150e2fbc6f49547272206cc287850b17e5143e5f886c90a1d20c636483f725251dfe02c911d0d3e16fc2de85eb0f9219d433b86850b1216942c387b70cc652cc9c983a9069215d4a25853f10622c1c2878725126624a43bf877b0e962f641dc8be697b311bc22a846725124e5c8304b078f6e15d41a487c90eca198c5ec85590aca142c2238bfd00e62c1c5824bfd86922ff2582c7c500e62c149c78fd500865482418d33b05aa143c42986c9106257ac5a981e300da142c206874c97b31f243648a8d178e0d6cae18bd8a23b16ec02c86750cee161c2e1911d289656848c795e52a8f2fbc24c8beca31f19d43318a69169e4cec9c895eb0d920fdcaee511d80b2170c2e086370f9219d433b85870f6e52cc9c983a9069215d4a25853f231e551c3bf8947126a1c9488e933b96a212645a7518f80b21edcad085870cee512c2ba9393069252cc2e187c90eca19d433186c92bd657a42ac85650a1657942fd8b0717fb0d6c8c74b07960a12645838c0b039a4cea582cbfd18022c140a3c1cd028d5796af295e6abd3016433a95e918132ffc24c8c08abd729a45a88b4f16a612640d98b54a23b08e488e55e98b86016433b85892a8e1b245a98bc70772579413f8e628a1f4a4c8b791ad0082088428782d4abcf45ac11091a8a89751dca2555a180b216ec33a806d01ae030cad055478b8616ec2e086850b4a551caee916f05aa0104287491b817e073448d55e5847208b488b5119848208ac11b9118abc70a1c7c948579b56215c12d48158f921b2440a55d781520ec407c95d6abc34c2c80b55df8e321c5435455dd8b824a4a374c6e91de5387e1bb8e1ea8e30d74ae945618ac251c2aedd5a30efd5766aca871e990b1dfc6428946abaf19142a9819110421dfaaeac0f90d924252ae9c2e32691573e8f6842723a557260988346ab8707d48d04f538c0a3d4a7bbc5bb0b863dda7a9c6e51ea555c61e294b2a23b08b488e51f1a3e20ac48d65547a5ce08e48b74aa995520b1c53d53b586e24e4a535d3b5059a0b2453544f9823e13e2a4dd365293150ae7fe829d21193d4e3db87c106e61d0a45bc8b702c2208a7a8cf51050e3d4aa12c203016d3d16145900e9e1b3d1483b842720ad049e34a8f0d0e49016602c8127123b543432e486d882e455215ec7b7029105161e986fd10da551a093c58728260af490f868126462474062814500b2170c2dd858f17222b04661812719a6100c65b851909325094665491d8b0e504c15e921f0d024c8c0a280590b8616ec5fb8b911986247428b85111996334c65b8403093250961fb928f0472452a48ecb91026a01b433193b70bf655c465b8499251e06cc1fb8cd30a16332a242d49b09090af6a098145057a020456048d98a8210c494148998ac6197242cc58f0b1a162c3e287c10a12546c986942b097d0af60a2821f282601642dd85c10b1216942c387b70f8201fcae186832646330c15782d310b232dc4868499057a1c4c3a185170a2209246658cd307ee100c94791950b9e17f215ec14500b232dc24c941300da170c2dd866319be22640d982bd19a506ce20195a5028e23640d988b309090af60a28059196e1974a09807f057a170c2dd850b2b92332a44cc349069e09641038c82885b37048b542bd828a2fda0a3c11d2b4a4da40a34145ab9e487c0628681282601640a282cd171216ec2c39323093a0b3415e93b70a2e14445c38b8b171a0fdc215c40324e50af624e82cd00da18dc33187cd0bea1a54947891d113250945c38b8d07ee142c5c54145969a16ec31b8587264617e40a285170a222fb45f8935b2b6d05165f7849d169a17e42c3932300da163c3318bf90f9a1a5448e8899028a2a1c093935b085505162fc849d0f9a1a5448e893511ae226440883512b4a1c940a2842d17e6135c15e55cfa82601642c4858700fe570c34195cf0cb9574624e849f17f9573e3db807f0102170c2e08575278651ccae585630f3602dc124802102260c92ae4c3f72b920924ae5d3c328e64d9405b55c984b244cc15c82872375571e1fb928eab8b158c28f55c38f8a031c06a8203016e5706a39865cab7f081c1ae8258ab77370414391dfa3be10648e955b99b7a4a4a6e0cdc1229d569608e95a4ab670b8c39b4f77ab66090411c8f76ab6f0fdc93c55b3a2d608dc7ee55ad87ee153c23c55a588061bdc27d55a3925224ca0c4c1cd0312050a84ad0b1050e425278ac7cd1e293eee3e68fbaab43377c6d554e78bea539a90fd449243e2fdaaccc4270842452aac8cf77229e109c8b5558d8a36066c3d0557b88064ad2a26c12102930dbc9c9412195820b2454e408d80820ffa02cc587289a1a042c780590292048414f829d011a504c991825527760924557807f018a163c2c685890f8a1ef404c8d8d261a05b40e580eb07461624ab04f839f063f7aa6cc42323b502362c7805902420a74143829f03be05242c3808d289b1edc2c7805902420a1c14f829b029216242c387c50d06031ca26857500fe03545e8820326da4732046c68129b24c8c0468259057252aa046c5870d02077ca6c9323055e087c2d2824d011a) (ReplayFast.packedGroup 6 0x19dc2c4858706de0b1ca258a7314e229d453e86c909322baa435c00500b2528c16a86750cee16242c38aa113261bf4303869f0b862a7c42b84992646051c1fb8aa30a1615644354993800a016433a8677154215c43db866329664e4c1a489930bd6181455587c906b60ee454c911d1535246e48d88aa9327016400286750cee2a84a5182d50b12161c34f85c3153e12640a383f71546142c2ac840d10d72a942239453154d051e8a78287053a21ac8e9400580b2528c16a86750cee16242c38147000a16f434b86050c0e16fc4998993058e2e245898b8b0a162e1c2068b8d0c8a1264abd4b138d923ddc504c499170d2086410818c932724cc4c98b971885264e36484051eed246e14f8b92880b310424c8c3e800b051c02c82d50cea161c20282c7000a145c70f851117162e1c5c4840d171a21661fb84990855001602c869f0cea161c00288590a1610342e0912c90b3001402c86750d3e170c16a8147080a264c2e086770b12161c3db851f10b2365c03c9323043a1dfc575400580b219d416a8147080a264c1ea94a30a7e198c002850b0ab2159448d8cc51972335466d8b2b0ae202fc24c8fd49237161c33a840d07aa1a7c2e186370cc61f2442b806d1406246c65f8b21198215bc37b83b116f9246e331849912360474aef81b29237126423c829b0f920b1c34f86371412246c6684a038f920f546578b1f196a32cc0e6856d0e92058408e86f70af9001602c86750d3e170c16a8147080a264ca51853f0cee16242c387b70a3e21646cb80792646087412c8349000a331465c8ccd09320fdc23c928f053a56ec435cbd120ad001616383d50d3e18dc33a85a50cc61f2436386c9196232f45018c7f09320fe42b8811b0df211e4435893b1292240414d8e01066600143914993858e016434f85c30b8218dca51853f0eca19d433b85890b0e512c5c389331712264c3e4849915d61b245c5850b0ab215942068b8f1e22246a202c059028e19dc2028e1f1625101602c869f0b86051ca5186750cee16242c387b7162e2e5c28f8b5f10b2365c99186750cee31042028c3e972f142c2ac840d088e2dc66208c3f188a51546234b5f8cee312c3648c42962f19dc589cc3f0cea19dc5b08c41162312646de414780b23d4c0a34a9d817e046c2424433893212120a3c0590f6e4e4ca5194b30a7e0b5433a86770b12198c21985eb0d2e181c2df814706920ea4ab8835b077209fcaf080a7153a0f541638ba915f62ddc5c18571017e2d7a54ecb6b18622c5c61e8073023607340af9378828f0d241858b11058e2c4c14f828d0c8a2a743648b992ae20ee4285827f296255dc0a34b13858e1f241a483a90eca55c41ad83b904fe57849cb8b7316e2454c8d08931056221dc8ed91e908a25452588c349061614fc589829f051a191454e8b630d9201cc62895710a162c42589c3492ae20d6c1dc827f16262dce8f7828722d92a7654e901891571f24aed872488671edc9c9836f115601643db93932966528c16a86750cee161c2198b07058e2ea424c8b9e960f315c24c8c5e88671a7c31b8349075214fc33a86770cc61f24ab8835b07722c4c1ea82c716e21be4583843319092c1e3e4853f0a1615642068daf028e12645d28ca90ada2c1a0a3cb971736051c5794b7196e212645b94b138f922d942fd8b13185a313c61a86f9265a454a589c499186e07345894b1198a6313c0a38b1096cb2d9424c8b6288671b242198b9891571edc9c9836f11553b1e6ca942a96fb1d24583d3d729e5246e1fc9548800b55543a385cf000922ae02c869f0b861edc9c994a329660c2c29f82d50cea19dc2c48587289636f445583d512362bac5838ba90ae202fcab8835b07722bec5bb8b8316bf07340af811b27c221e44124b078d3e18dcab883b904fe10cc731850b081a56ea575d16f23e20a745e8907a92370f5433a8663173e2e5c3e485712ae20d6c1dc8af316e2246c5be44338f921b2457b843316fd22ae6de869f0c6e19dc5b58b630f9255c41dc8aeb16be10ce0e68ec6880b126458343f98932198c45a88ab291252dc21984050c8a169434f8479160e1b1c1fc531dab76398a896c77f160d11e634f85c308590fe60e7829d105a11e441783f903cd447637c931d22a5365e06b80c31b2d3dde974829f22dd30de322957107722c4c61b8ec78152252a5c9d019051a2a765e8912c94df10c48f446fd94de0b1c54e448588061bf4242493397260b1c62542d580b20b547bb89332946387c303869f0b86087c33a86770d0a16942c38663179a303c60283d5017e215c24c9323183a10b460b83f7251e49cc0f185cd1d8d3dde02c82d50cea44747bb8bf90c0a145c2889547267701642c38675081a36f45a78b5323fe463e1fb9272a23b016433a8a69152a18145fe8dbc9eef01647a980592946161c33b944b05aa19d43318b59179a303c1ea80bf1eee16fc6028499183a305c610c3f7229e08848cc4c1d8ae2142c2ac8565183a30845858fd5823a10c40b081cd13913dde02c8675181e2d646de8499180936f634f85c30cee161caf294771eed24ce70f8a948a1f08e41108f8085ab016433a85870a1e087c30389330d3e170c42b932305a92a465458a89151a142c2ac8a8f088e514c5484bfd9516126454442d580b21a7c2e186750d0a169416a954710a6561c21648598b1e))) (q (ReplayFast.packedGroup 6 0x19ec32d85110d02304c4d68c0b18024f9c1fb86d71a8e156c223949118352a7e00281b3106619fc3408511081a543c33b867b0cb22fcc5fd8bef17e22fb420183f70c7e49ea4aec7c501c6044a419c2c30cee19fc00281b30c1a1c8433d8681153e196c5fc88330bea14644ae8a8b15121b6c54b850b0c7e10343748a8e94e312c498a48338cee19fc3068721018a29c44194aa78aca3bda419c6770cf6196c340866317da142c553883294e31f041a495b1040e29c41a04aa78f6e29fe2b18574906757442fa87cd10661bdc0be8a7f1e2920ce41992e4954b2fbc0be8bf2953f2a7c3408c0f093a305c002867f0cf619dc306865b180a0fdca0495c69543159c1e587a2953f001433b82c30cfe183434085f52ba22fc4ae38bec953b15649c546db8db63bca53fc63f182129f60b4873682fb05f4ad24a7386ba081c5394a778092044a539c2e70681215e3db87c106ee215a538c2e705c64f9c012949894db07741fa86c10b4526964d289a70b4526a64d489ab0b4506ce33b81b314130b0c5fb41b38cee0b0c0d980050cfe18443408513081a28249ad85f917da1464adb8bf0941319fc3408677058606cc289840d000a184428e91ff17f21c9428c8b532b6e2fb24c9c00f0032258e0cd80b692b70b9c1a1491b86be52120d9c677058606cc5fb42118086020a0d9c677000a19fc30882c30d02256c2fc8bef093a06cc288840d26b64aca0d9c6810586256c5f7849d000a19dc39089a127ce2a1c03985f90cfe184406286630f822fe49c881b317e6142c5f8891b06fe04c4173821092b70b0c5a6491b97da0fdc9194211868e08449cd88d38106010c06a48578db21d0a3d4d15f083645520bec6f711a605f2392c5f526810d666d193bd06b11c860ed81d9155d0d9e39287a90e410d8e33b867b0313001432d40599ba63912002c059000a0d8c02c867710ae062433a8367115f10141638a09171121ae62182c717150d8e30383630d3d215e1b3818900b219d4aa343678312001402c86750cee16242c383670d2e181c2df94f92896215c1fcc3f928fd215e5f78b4d0a2610345f9840322b608848d1436790ae0d9c002485790ae016433a8005031219dc2c485870a261a7ca7c8dbd289610342e195bb1cc62d8242bc059000a144c28c869f06c64cea374c40325890d9e04083752ae50d8e30380810cee1edc2e18d9706d209820c4c005023f1edc9da4005800a01641b18189023e19dc34f86072a1a1bf2002c0590312047c00286770f6e2ab41638ac5029229fa1b1c189023e001402c86750cee16242c387b70b76170c32a8ad3155a2b741638ac514fe4e4c1b194f91b2e4c8c12484992639062608f8005152e5434543411f80b20d9c32a811f0c0e1a7a0a3c09d0501047e02c83670caa062433a86770b12051c42b82c717121ba434f8b87171616fc08f485780b20d9c32a81890cea1624a5186e90ab6111caa38bef17da2fc4a498bf4828f01641b38655031219d433b858910ae1ba434f8c3f188616fc1fb81470932310242bc6550cea19dc2c48bc529461ba42ad8bc3178e111c5e486a98932524a1b3c189000a016433b82d50c0e1a7c02c8677000a062416a86070cea16242c385c306ce53e46638cbb10ae12649918485ab7610b414391ec86cf00140c48bfa85ab2fec62682c71729062600280590cea1edc331939305aa0624302950f06ce144434f86550d5212144578499058e2eaa0c4d50d0f6e016433b8675000a0b549c994b329460d242c4858710d61a7c30385bf2896062428585590aca1aa4206844712360b1c5d58bb128aa2ed248dcc2918222d6c24c8b0483130d241d4891b058e2ebcab8835b07722bf45bc827f170a03e408d95e102be062248dcc1116b630643548499184121ae3db939306de170c2dd80590f6e19dc33a800505aa4e4ca59830b069216242c386630d5222bc1638bbb1756126443581470a1610345d88db3036522be02c867518222c445ad486b8b0e016433b944b000a16246de8b5b175e051c57584d706123b1c8464485890a0b1c5d88bab153a2de2242cc1117b62f8c60f80bf09091aa65d082c7180d11e674688af1d2d10ce29e81bf0a110b5600280590cea19dc16a85eb0b7a1a5c30286070866142c7798c5918d231846388b6d023a1bdc24c80730d5110ce02c867705aa16fc34b85bd0f6e4e4ca5980050cea1624a868c610866126462c4189814e0622219cbcf18ce3ddc0a384d707720c24a158d9529610fe614f8b7285ab001402c86750cee16242c382d50d3e195462c8c612946142c2ac840d18d2111ca2a8c6a85ab001402c86750cee162434f85c30caa2f3c62c8c6718c2047e24c83f7028d001602c86750cee16243db866305aa528c29f800510d60b1c1fc85eb0b7a1a5c30286070b7e1bf45398a7d29664e4c05f83a90692246c3648a750a160d6c5388a77023e29b21fcc2d510d60b1c0028059294614fc33a86770b12161c34f86370b8610cc37e896315722adc42b84992646051c23c83f705362aec28b855915860fe455f443380b221ac00294a30a7e0b5433a85870f6e52cc9c983a91326145c2858559081a0dbc4ad411f823e10ca54dc0bf023e12124adc69f0c6e0b1c33a895b14e629c453e8a7907f30fe43e49548932701647a98059000a0b5443587b727261a7c2e185c10cea) (q (ReplayFast.packedGroup 6 0x2a746088c19180e1aa46114a9d83662fc43648367127622d45e08bef16be551ca5b4a8f8fe255c446e49b38ae21d2c37c93d70ef5237605c953117ed1fe62c985990d051fc605c81b3000a1f045ef87f113660d2441995b1176a2f044d08b030cea0f54a0f81cd17de23744ad8571017e045409887f917e6235cad249b3800a30f433886752946158c285865f0d3e17ac5fd87c9154923760ae8161153a2fd23f8cbdf036600143de87c1187a19d44d987f1069256c45da8bc113422c0c5f7941f07aa02fc0e685710dba0b9c4ad93490d8604540df8bf309461cdcaa28be5151e23723f8c9b317be30f40d98b7d0fe22c0a609c3c118012bae2b88e8d0e9e2baa3f8c67517e203e43f84b7d97be30f44d98b0317e21f040d98c132946156c00281cd01f219cc3de87c113422df4a0f835d0dba0b9ca2586c3068e04c46144b9386ba31423f8c1cd17822fbc5e983d5017e15c408d8143101a219c3f88e0102ba057c16b873717c92df63de87c11342507c36e895b05ce045409886c302862fcc2518c2c96bf2fbc5f6843117e926ce5ef8c3d0cea06cc00287bd0cc61f044d983492b622f044ce89a116062fc45fd83d5283e03e42a886c90f92256c17381bf02622fcc37b8b5f17262df45fa84a3079a14f435283a693672f7c5818c4f17be30f462286730ce206cc00287c11826306c4d98c5192b604c428f4c1b98a22fc43e481cd0f821b24acb89a117e6306ca0f4c4f97be2c0c5ef8c3d189e31166228c5181f22fc2622cbfb17e21f240e68c44989f06cc0e68673000a1f04609835d05aa512c3e48bf10d922684a0f82e7068e03e4acb813117e531163648c3517a5300633887bd05d6300261ec0b917ed2f7e9e283c727a602e40d9800506de0d6c5ef86710ce630da5efcbcb184e2d5c5ef87c903ea1c948d04c378cbe184c34f44078236101a61ac11b0df25762616d3692a890d5e1ab83b4985304a425d4c2185d6533260fd3a103e2011c06c4c1b8262256a609c997176a0d744c84c0b82d20efc2154c0188560e845f1c17105012f6e0e280d6936f071406a49b3936626dc2d14bcf82361be42be4bc78f6e0ee41f1442b8ce21ef41d183a503ba0bac1408025283d02e605c842b150e147421580b9150e1464002868508562c145fc85f517e22fb45cfc3f7093e4a3a2d0c21d04bd10ae0d980b90f6e4e4c1b7837114d502e605c85170f6e1a1400287bd178e2b7455081b30b421a1490f8b9f0366168405c8685243e04d45f88bed093e2c0c5e4851117e60fdc5f78b9b0186377c2154bc981f20fdc86b4bc78b422fc4342800517f628245f6863f07ee127c9484b9f8f8a19f406380d701aa01fca124b9b92ba012403f80d09557166c34145a18f6202e609a868503661f143db80b90b2616642cf85a10d06031c555921f0aea035c06a807900fe080c05b8565273e147a555d4b9036602e42c986850b321a0c06387c501ae0354021942481731a1400287bd0f6e2e6c56e8aa115562fe405c926f17a62fb43318bc717f52e6e5558bf9017249bc5e986f902361a140028b0317362fec56e842f000a1a1456e8bed039a1f343de87b717e2153c07c81432bb2203c36288190f3e351c1d4855b031a05845fa4b9b8cc62f1c5f64aad81f25762555c1b30f6e4e4c555950d0f6e4e4c1a480b90366198c1b78b9b155a2e7c5e3c63f093e3eea555c36f15552ab65de82cb16912826311865881731edc50480b9129b15942ba4823817e5694ad38e8889f705a41df82e3074502e63428aad141200145818add0a1602e45fd842f8dda3bca05cc1b317f22fcc08e86f70ade1edc5f681cd0f9a198c2a98bc107aa15d42ac8bf50e9205844a689031202208c47088db1d3a02e429384fb17de10bc2008490976b07640ee834097630e9c5d5c62d17a12e7e5a782cb17852e6e5ad82cb179d21be3de87b710dd2e4eaa284db119e23525bec56f0f7a198c2a88b5f17ea2dcc5f282e329992dceaad874b075e2d864a0877a96bf15bc743874915d723844814a0995d62822588c5d70c1d2bae34281b3000a1f04556921f17f22fc41ae956916222baca3986f095d72fb43428aeb0eca1b2431f865d093e4ba258bd54d03952bae57583cb17f52c460d98685155a487c1ae934905ca0b8c16b87b70f8a1ef43e09569281a07646eb8bf1000a2c4437882ff1342168c33c94110ab612fc20881f896232f9458181cd01f22c5c3db87c50f7a50340ec8b1115d52c5e2a88b139d020ebc0af94da96232c0c07c81cd000a0ea41e68bed0a9e1ef43db89a117ca168c0af8623031a1e7440b855b10ee4e045fa4b058bae1832556c7b715592bae3db87c50f7a50340ec8005134250045fd4add8c46196a556c35b27252aae5e682cb16b12a7e33e8d92951f057c4114a09826a147a0d9c677036628224d6c2eb074526a63e486c90e3d20ce1a493ce836720cc28b81b292e349949a99258836720cc0d98970934b005c01280b692e319fc340851d0a222a2c546840d151e1274201918f151106ce0d98721106619dc33d8681000a1ef43db8a9f0cb657444d68aa10cee19ec32d867f0d02144420681350e4203143e287bd0f6e25c436b879f2736035403c807f0a3602dcae581cb0042081c0994971826a19ec33f8681134a26a42d18403002e25c44d1895d01f20fdc86949ad8cee) (ReplayFast.packedGroup 6 0x3c5437b850b16d107f69e283a927260d242a686c92a7222aa0d8c677058606c456081b1058619dc33f8681017200144b2896115862ae458285f5093a0b4c56e86db03f90b4e55c849d0bea2824562864103fa142c2588abc83fb2adcae38aba83630b0c33b800503621ba43908add03fa285c36d41fd800a19dc3748add0e4206c4161867b0d0202e40fe8a1b276e342469793e707ee0b4c2b38d470d6a4c5c6848d231a72111c46c42d38d0219dc69184991a5e03145a28b9b179107f633b81b1000a2c143748add058602e439080c50cee19ec34082af142a330c5088a17199632dc9f384990d4e571c2fd85f10be62e441698851105a18f40fe8b9b17922ca20feccb71986159c6a386b5262e336422381fc8dd3001405c82c3036219dc50487210cee19fc34082af0cc6337c50a8cc31422285c670857127ce1f243538b050dd2142c65b8cd3081a191437b95a50806235c9628ed911fe17ec2f885f30e8e0b4c42a88fa8dd319dc3408cc3199632dc32283f709324a420d8c677000a06c456e842f000a19dc56e80b905861a043748cc5199a32e424d83f70c864a42374c0050cee0b0c0d88add160a1ef43db8aa101721a0433d8677000a2b743748721018a2e6c3918a7101720a8c14f82a5051a1a343218b1f01f2433c8489001215a012cab04a7194e230442fa95c7093a2c82538cb1f01f217d488647239962190c60746e9859a2c2c5c341fd8a8207f22afc00515b90806aca8722836302e416186770cfe1a040028a0904021c84374850b160a10342af8ce3198e32ec66b86430361157e33f86810a16103433b8b050aca1ef43208a711436331465c8cd527ce100c2af92c10a8e336a538c67f0d02142c20685650f7a2a945388a010bea4f9c979855f0a8e3302538c6810a1619fc2068aa50aca1ef42fa92c525e6100c2a38a0b19a229c49f34aa5995e06c465946e9800a0b0c33b86810dd2338c6638ccf1976126c5828aa48dd3001405c82c30cee282434086410dd233146668cb909362e2e1fb92908dd3001405c82c30d0219dc5048641160a1ba45858b8b197a17d45cf4b8b8cee28243908b050dd2126c2fa95c7181d2c2e1668b8917be2e2a374c68117d632ba2a5c49b08624b3a100c0b9058619dc34080050e422e545828201143633146718b2b19724f9c32087cb039a0ec4054855328ce252c66d8b0b193908060028677141202e433f86810402331c65d85f50c86142c66b84b1881a1ba2100c721000a19dc50480b90cf619fc34087bd0f8219045f093e70a1610341008b2503622c82100c641076208041e686df05d61b0c25885f509be4bcc2a9854b19692f8650089a513fa1274a404b95818a001433b8a0901720b0c5ca93b716562ff46664b95800a02e416182cd018a19dc5048be1172a2cb46678bfd81f22c145cd90fc97c3001405c82c3059a1c84062867714121f043208be117fa2c145cd8c0f0d9230444bd85f527ce4be4539830b16360d3c9274c1181f243f2607c6810cc61f045028cbd27ce12745398c7f069e3eea5fec7cd15e22e2c36495d7170d2f8616180050cee282405c86410d022f841d88b21160a2fae2fa849d25c92f8633b8b0504012f7e2fa849d2b8d2f1ea91829d27752df63e481cd01f21b2461a4b0b8ab212c4aa74aa58bea571a54ec6c92bad2a5e1469120952b4c249f64a91aa4e5492547c29f050e42ba541c3bf15052a1617982fb04c12a0e1758cea8abf157c538499585d61b0a0d9ca17059a265208fc7c10262047c0fc83f127ce07640ee8346823f19ec33f87c107ea29b49f381d9068d02e6002811f017206cc30587b70f820ddc3a1867129462a1434f44f78f82375c9a481311bbe29b428441b3823e147408f8517023e1edc54880b90ce619d408f81b30f6e1f0427b93930a22512c5f9840d15062d34547941917a52a3e5e08bef17a6100c0fa918295070d140e2812d01aa084406b44f7817219cc33a811f03660d245478bf10a221d0439c944b17e610343bf8a83169a2f045f78bd3080607d427b84cb23292a463b48a86951f0dcc08f4a8386c2047a3d8c161139102e605c8bf70f62047a203c5d70c21047e08f8519080d0da60928369290a056c180826094c7100c88c85fb1f9d047e531811f17f1298e5318407023e2a0ca51808101b2035c0e280c106ea056c0cf8a8b821202da541c40714c619cc33a8671036600145f886132946144c34f840d1b5601f40aa815903e22a0c3bf8a858f2a197a541c6c50d920c943cd82d48eff1dfcadc4a63880e06cc002811f243e020458283750a26097c4a6c7f51b5523761b893d2820304040ad46a983b2075c12b411f823e101e05c8407152619c433a86730d52130c285840d29462ff454846a9880e2a1c20380b9152655c49e293d3080e2a3405c8a930cea2a2c2b88a950cc6298ca51853f06b60f1c5e38a83152e2a1437c87c90d922dca203c0b90366198c3548bcd184a0f5433a8c0f017e101ca518c0509323072419c5652945101e354840717f11fc624c949e880f1aa405c8c252ae202e43548c2527a60d2460b81b3179a19d460780bf0ae20f5458581cd01f20d6c5e38be1080e2faa354c7b70fe2253405c80050f821aa41a4834f10664f4c5e9899d13423144a0f46a98fe2001446e86710cea2a3ca5185670aba197c223869f0bd6)))) (q (q (ReplayFast.packedGroup 6 0x507c1b38c130856327413294a30ab632e42238cdb09321ba21b3c0b903221edc0a480051432286ca0f8675198a19c40d887bd294653e432f856b1972283424c83cd1ddd0b5666284991971064616a88ff05aa23641b382d50cea02e442a82c7036206444358af1171203e40e682c72946156c29f8b87171e02a40b084310316205c4568499296d10ae338827f05020f04050842a89b3012405b833b8042044a0c8c2d506ce06440f581d7036219c4a7c86750172215400287c50f82147c19d89a5016e507c0108097012a1b745c981cb01ae50c42808da7049e37bc17d871f0226136238fce6323e21c649128289237d136631e8995213a0ac485690b10e32428219dc6730cea1f0406a8e6101b2071406093230f6106460d8867129f2528c05c80051406064433a87c10a3e27fc19d89a50092507c09581128677035473080d9018201fc38f80290225064605c94a3036219c4a7c8a030a7e19cc33a8855000a1ef43db87c10a3e259405389a513fe18f44558995283e073436e8b9306761e7c1d4819110362044468894b01ae3d440e280c31bbe1424251842509b1252e3e2806d019e010c0a0851b28f50cee33894f9017242543e080050cea19cc4b280a7294614fc3e287bd0f6e4d143cd8d9706460c949918be914da0d24284909b022a0ac44a5833a940726cc3cd83f8936739648a18289224d265631e80f911552596a5180d501b257840e293230f361e542848a6d0645252e14d908691572c7c24c8b208f6314241fa871e8c7b32f424c8cb086cf543416ac2d506ce22ac31e8833165918f6455836705aa02e400288330c791c7e33a87c50f82507c097812b162d1c7627584df1bdd18f633886751642528c2ac865f163e2c9c223864508621264967436785aa02e442a82c707aa1edc1b393932ae218f41b78afc8c7b1edc9c994b3294614fc33a86630f920ea41dc836f06b62bdc5778af515da1b244d9436785aa19c433a80b9036200141b38cc7165a528ca7c865f197613de34f849909ee3bba1b3c2d50172215416381b1000a0d9a27bc1a3261603646d3901686cf528c29f867129f219d41ea87b70e3e302ca82865f088e1ec413284f7075a0d9a27bcb89171e18f45c343678ce2197c34f85eb0cea147c1b386c9197a32c4322849923dd0d9e3a587c90ce219cc33a877b128e250449a887706ce1c741c8834902c613dc64047b1888e197c6488c9519263264322843107ee4a1a38fc7c90cea1ef433187c116462c84578897912f61b242b8941f17262c6c1a786f90e3e24c447e955b0e922c745068b2685ab19c43398855036200143db94a30a7e0b5461b855909d6142c26f8149039a19d405c83d5000a198c4a58965198e32ec66b8cdd0ae202fc24c8431023a1ec24b2c005039a05e433a80b90cc61f24501881d0152191413487bd12ca265464c8def05d6507a16ad4a30a7e06c433894f9017221543db82d5272652cc1848a1107520d2416383b906de0d6c1838baf170a2de407c82650236421c14e833a9423528c3db939329660c2c1d4853f039a02e416387c9103a0ee41b783072baa2dfa16ad4a30a7e02e40d880050f82252c5088a21143a0b54667941f01f22e4c643834f02360cec0548cba9423001405c81b110aa252ca51853f0ce253e40e681790f7a1f2440e856b0a4225944ca941f141a32444b08c94941b0bac8b9481da7c2057c40e887d054a516a4cac3f507e6283c93689ea92cb076c0ee8a0d22e627a24a5c6710ce60ea41d583b11442287464f8c010b4521560d8885502ba252c58a87b726aa31224a5c85502ba06c44a58c6f2a1a31224a5c1cd02ba06c442a8c6d01721f2462a86450aa602a44a58c3b2a8631224b0c7c91539215642a950d10aa22ae33880050cbe1a7c3db93930ce600141b7861290ab21540d888ab161e23fe2b394a291b3158ca5148ab839a19d405c8005137e27046208c3f283e02a4a51853f0ac6156c6218c4701f205840c5881711be3a346098c3290ab06c405c800510aa31c433886730cea197c62b864529462e5c5838b8b18c921563388675036202e400288550cbe22ac62c8c6116321264a5194f92902068c77748ab8ce2001432f88550cea06c405c87b7188230fc58794a30c8a5414a7c8447188e10c48f48289051649940d1906e90ab19c43398675036202e462694a3172e215462148a98f7a1f04259899490ab1f2436495d7187d20761d893e10e8f4c3caaa4723815203e42a78ff320520c4c3cd95e08dd310c48f3463d8c8a29ba258d35502922be20fed087051a424a0aec1b1017200143de87b70d0a0b240fe863d2892312c56e8c3f09620d3c2178c2b0dd205745508b0e82bb02e416480050d0a2b742178c43069e30ac61f9441039a03e4054854f02ba062c40e88a92b591ba64e089bf0f82126c5c98a9f188112c631e80b9036207f4002868515ba12c41648c3f2882312c3e686631de63cbc362849f024d12c631e80b9059206c461f9441000a1a1456e84b082bb05740af95b318651b6e146902a8c7b54340fec1b101720b2416687b703fa2dac0a4912e83fb07f405c82c9036230fc6268641000a1a145048b051e5e127c97244b198862c1479783f7254507f63db81b1272602e41b781fc85a718b413f41fd8f6e4e4c1a482c9059a198c5b68b63299607f45b39539093e) (q (ReplayFast.packedGroup 6 0x18b4a7c40d38f7a1edc1b182d50dc61e7c1e082d30f3a21bc1bb82bd0292145c288855b01a6234406c8bdb0ff24e6426c82ef097202dc0f580b914062cb4550cadb05922dc216ac36315420b523d8d26f150d0b565ed94d10f8a366c06c82ef0f6202dc0f582d495b72c8c24c8cab1a262b6c62e826507ee03e48514b2d965a127c24e8b2e965b2ccc24c8b3e82ef075c0f5802a81a7031c2ad817701a52c9e1a78c7c964733d46818ca3159e315467e80f904ca12948544b1d87820e9258ccbd9084610749154b17997232c458f8ab7196e31ec3e680f9039a0d3c61a4291a09e47341489146962b005401180b695431ef43db8aa082ef1f1433c867d271a080c24880b728b2004c0bb4b11a202132c86d4b0b860e097a374c1ed0cb50d8e1b186e90d2e2c040d847238b76196a374c6231616196c1e586e90f8a1ef43db858f03da1c8c3759227018e1e84059819b033e035c0e5930d01d60c8a585c6230cb607b42dd82d500fe1c8c2c38b078f8a509402d42d584b6098406c835d2a160b52580c7b70f820ddc4ad4afd8836418a57dc42523b12be68e28af79f0e10948e44af58f6e1f044adc6e30e8520f61ae8bb5107920ae1ae8bb5026255a44ad882a95e3508c5f1940695532aa4545c15b05de2a2a577c74b02be2086410877c92ab1ef43db882511fe1e7a05dc5d5017511de9ef951d12aa11dc239928695db1544a314ac58c7e55523a3c74729492b0e36e832282a304940a7815094df29bc01549618f8a2584a23821c957b03cc25f4aaba5264adc20d8fe0955304944b04aa7820e056a204c05708112a963568b00953b20cc28f44338f7a1f0421940bb80ae02ea538c5c10cad29be3e28a6381d60b3a50cc1711ec528560ee80ef26191ba61f886e8942303a408941278bea1f3409344158bbe1052506c45d21bd27fe4ff86930d1a3f7a4ffcfdd0d1e3fb2374c3f30dd22596063849080d7030c0354963856218ea4b0c06505a9252e6eb953691ff16f458248d18bbe1032391c5870e4522be96c8459254505de0bb8d9a915b290424c8a349157280424c89fc904b16ec58247b18f8a1ef43db8e05160a1c8e2c4868286b314f42b54151824605441ac46e98b2a2aaa16ac7c50f7a1edc16a45a18c56112a27bd2a125ea10649614359857a1682177c7c5040b025c04a81ca80c7018c20841b182ba06c405c80050f8a1ef43db87c1040a01f403b81f106b21a0433b80c50e42144c3d88ddf16224edc0d993e709ee05640a781cb012e00ac177816d1d66526227bc0b9000a2b7475b88250bf62e42242c09712c50d660d8815d040a1edc39181b1000a0574102807d03e201dc05c86750ce619c46ef861329f205649e988af090908163db815d036200143e286e90cee19fc33d80c50a2613dc068865b06b21a0433f840d000a06c433b8b1101724edc41282051722330c66982b914c51ba60ae81b10172001406c93a111562c442898add0dd216442ef9303040922ae0ae81b1000a19d433986130a2610346d5435986b24e4a42ad5e31ef520961668b89171a17d4201915f053e4b121acc3e306ca0d6240ec62d05011ec63db93931c220f8a391d21f0e3b05649c946e9817251f4341840d0c5a188c102c205050e0a7c8fa91e308423e4a27bd3a1276a12c60688391818a487a1b3c0a103950b56a06821c82034c64080802a857b175c2f0825e84d31bdc5b941b182ba02040d7c0d70182071406c837502b6064e0848107016d06460ca80b682bb02e40d8815d0322064c5358aa8832702e40d8815d03221edca264191817205740d881910dfa19c433980052a1a30da0c8c6710cea05740d880b9000a0af4a5194f90326062c0c891d3051a0a249488ecf24a9064e33894f9294619d405c800511b220cc32f869f03163bbc1fc82fb03ae369c38e89a501b1064655b83f71575062e55c8499156d05760d880b90f6e057442a82c70322062c90f8bb707c612c41dc950d075207345c08bb90f9220742a98b9c8317064400287bd0f6e062c0c983cb15ba06ba0c9c18b032202e442a815d07aa001455387b70292282466f8ce119961b243e487bd0cc632dc322854d04d233642b687490eee25040c988fd075a1be464d84fb190509a62ae93151c364bda0c9c8770f921ef4331856d0e9223f437b86f919a6320c27d835d2692326c16b93808317064442a815d0f6e052466f81b101721edc0a48b29039a00140c58add196e10bc0548ce10f920ec42a9864504d233642ac8574831702e43db81491652073450b8a1307aa00143de8ccb01f20b546708add196e02a42a781930f461e7c2ad86dd19b22a7c2b681611986062c05f88171032209446f811d02363a346698c8328e2326a0c9c0b91652332c65b854f015203e40e683a90782064c1698c9b102e09940af88770e460e4426c874f2156156c66c42d592c232da0c8c2d5032219c433a80b903620014ab88c0b05a651cc66294a31972197c27b42d5832219d405c885503621edc374836711b202e43db81490322001450c8a1b283e19d41b3867103620b54a51871d0cbe0bac1e694f91ddd0d9e0c88675017221540d887b706ce1ba238fc6710cbd1ba6163893315f62ea49c994b32a1a0ee40e6835b17762e0c5bb93e102be046c74e887c86cf06443388675017221540d880050f6e052450d8cc51432) (ReplayFast.packedGroup 6 0x1422626d0df253e132494c4c49872e53d2623c0c9050531162ee821a98831f243a594a5261e1dea61ec74127c530ee35986b10f8d30de3a485430eed30d63eb9374985b16ec3064c298e021bfc2d14c238fae50f437f86d70e8530861b69478983b1f743514c19818e306406a4c1b8046113260cd47d018e39ac33a84930fa21a843518e310bb6389c98b44b7896e4c5a60bc7df182719d406393130d420a542494c118b6a239c356883e91a310344688c0f8bc61f1a605ce050c192f7e5ef861498031fd4162868111a12ff6aac802b286e01741624beb844208d48c34be38a8612949774be1824a056a59fcb3f21f52f7e12b85dd0c192e5e5cb92a497b3164c0314b958b0e56aa5c6c5430d9246ba5c2c6250cb12e0e30285ff27392db630086072739248e30585278fae1a8a0dbc4310cd21f2c31f85470e921a544918885116a149c0db848296d3175c76a4b3fa1ae10648714b239642324c1d78cc6963b041c0b381a496332f6458c9233082e48ea580c5af1ae90b6e01b82da95eb16e45b64ac3833e2cfa53fc7d314fd0af631b82bc957b1d5c58e48258d2e2092539c70914e52a0e3b08c20939319bca44412b8e0e04aa4cac5b31d49264e3ad8a828ac31d542b047758e1e55a2376c5e729a51bae1f990c885ab15c44e442d383aa1dd208fcb8719720d3463d40d385a6034c08f85d71b4e1bac16a851d03610b56376899301aa031416a8a028857010c21546eb8dd62da2435c043136d1bb6069811f0dbb1a5c591411f823e2bd40d8442f8f361e54192442ba8e602da1a3d38f063b2f7c233846f08aa4152173cb8719720d4455b414d88aa48b208fc11f05a6034c33b8b63171a1f040a686eb05cd053618e814d023e1d0434f40138026006c041431d85a61ef43db814d0f3e056408f8677029a034c1698b63068d053608f82d301a619dc5b18b8d0f8219545dc814d05cf1b743718e4d02b22e149fe837e829b0b4c0ac87bd0f6e10bc3d0811f0cee1954215814d1cc226dc16986970ce619d40698b63171a19c43e282e7063a02e44d986fd11b2156c28893d110d6020c9ff80131c9a12ec561879d13290c763e281a51b9a4ffa173c7bd0f6e10bc3d0811f029a26dc33b867305a619d499180d316c62e343e0837f063a0b9c46c855b157910be08f82ef8f36528a0a6c2d30f8a1ef43db8043019e264c0a682ef0396563405b429185520a421a3c3c70f822c04217851e823f0b4c0ac8b8305a61bb4371855f01a6147ca8686e30dba1bac1bf8131023e2d8c1a34b839706157c3de87b70f3e0f1c069921e970703143de87b70abe1e7c16980d30f8a2e0c0a6835f03963acc9de4b8381a60b4c3de87b70abe1e7c1e080c51706544ca4c80d305a601745ca4b838f7a1edc021949b1d6601741af808285530aa45c14bdf97be115c234928697bf417c228906e85530ab414b82a920112e0e5c1900d052640825c1c2ab1705007600a801d01052eee02f8dde9773011c5c84b9383ea539a3ced09d0f3a108c5c98b9692bb01144ae4bb7882e108c92e4baf8bbe121c9914b6380ba2d8a5d4c555173f23b44464b9d88b241a25cdc4cf20b12e5e97884cd221d2e569e18b629727132c26b8b95044e440a3ced09d0f3a2e4c113929725492e5626584d7211d2e4e8449099044e43725c8c5c303e1264e16987c501a6010c04193d10f7a1edc5c889930f412e4616980d30086020c3e2908a971f13b44ae4b8d878e52ca169c2d301b10d1e1b087bd0f6e1f045c2834705e61e7a55ec37f0a3e0c7455e81f8970b2e141bf45e18bc2085a5c5c2a720592e1617c8346859b0b3465b4b8385320ab48904b8189fa03d25bfcf4108323d2a5bcc42708364b1a561cac314da42725bbd51b28052dce1e394048a1f44642878f6a96e30d345e94335864a0cd41914b6d8b6216ac8ba4b6b8b5a16cc2dc92a296cb11448d34b638bc2086202bc05703a202449e54b45968a3d647b084cb1ed12d165a284d7099a3f9a5a2cfc9099e3f0259fc04909ce2842336c0130cd921be35586d28f3b454484484cf22b10b4e06987bd0f6e543459f8b450bae2d8c33886750cee2eac0d880b9000a1b8c9d0886f0f3a0fe446c874110d6542c10c93a10dc6156c28e851109b21bf41698a6d213a2654110807304523dba4cacb6505623ecc4ca90a896d31b8c3094b63968a034c2eb94130c212d163e28dab0bbe2c1a59fc7c50abe19cc34b8b071b552c8e2eb85bb0c210c7618e834706fd2c1e5ed94d101ae366c0314b0186fe0bccae44afb8cf24e344b24adba45e3e94213924695532aa47c48f9108463e3a554d5cf08522bea553caa71f6a3eac2118fb0954f2a9c214842724a92a9e92b842524cd2a2e15c881c94df07745374961827a04824aac6c115790da62d981e685a70c6c3cc8320857b16c49d5415d9f6e0546935842724b1034e06981b10c162c02069c0d30a3a034c040939b01a60dd40408151160a25548b28dfd07962aa20a8c08106ea0af43e0825f02a20da45538a8b28d62582069c0d305a601fc0ae8b01049a572a550d501053e41e414e950086c71bac2e342d3a736034e3db814906c61ef4069807900fe06c43718b0110de1e7c2eb8da707820b4a501d5e101710b4e16987bd0f6e1e7428b85110ab62c1c20987f9273212e405c8a032bc22cb426c8aa085ab))) (q (ReplayFast.packedGroup 6 0x130c02f86ab01ca230c4928a1105ba37ec7658e7d049e31d216ec0e51186249446688390d56017c1f88d4f0b520b746e88e09043e2c346d080cf270a390414381e2942303944618925119a20e435585a9008a011c6e882dd1bf524be27e8ed68c8f187421c93210c8d0b7601e82dc918b006c089480b90724d7a006c00d19091fbe6b993731d29169630f94648aff012464a44e79186039221dc5710ada10ea03dc4e700f5129e1948c88824715b466d40e58ada15bc35584a6801b163c2c685890b4a161c2b6856f001a03942128423082e36146a98ed72646516402f8e2309fa3c3c26586ab094e232444780c702460ffc9a3802d0076379c66a8db68247354c234846508a236dc78d8eed1b3614bc9c640e5801a3af420e8ea7085235cc0728da10b0e388c27e8eb50a261aac991805f28b215c406381230d2615fc46688c5107222ec58684a11bf611bc2e18ec08aff15b42b784af094e036c06f84c32a2e3742091c6ab1a9e163c2c6856d0ade05e40e594c3005a01146e884cf094e15fc9a140e58086161c71184fd1d6a1aac991805f28b2353c2c7858d0b1215c42b6856f01ca3ae426384a7118a22ec6cd82050d2600ac250816f08a64e3475540e58086161c71184fd1d6a4c8c02f94591a9e163c2c685890ada02b40638d9b0926081433a8693005603940b78dd1099e142c69540ada71a122429781ca801b16ec0068ec1015a11bc23584551b423ae40918eaa832b067c0d18dd116023a52091c09b0b124e5c7148eb5271a14bc09188cd107216ec76085bf1bf6169414f892f1ba21fbc6b9803303d1048e3558d4f0b1e16342b6856f095e129c06d80df09863744024819f0056044c0918d9a815b16ec0068ec1015a3a9c20f8d73032a20dc45f8caa832b16ec76085bf1bf606549af8da0832b16ec76085bf1bf6353c2c7858d0b161694021829f125e37440aa87ef1d72079c75a84e301d22844a0181950a020814a6a41e78ada15bc35584c703ce366425347ef82aa010c276819f0226004c10f81e283cf15b43b784c70aa902b62dd800d1d8216fc6fd85a50fde3ad40568dd1099e037c254803d119a231c405883911424d0c07e85ed03ce10e40bc8da100e63aac149d45f1ae502b600687ef1d6a16ec76085bf1bf6169464e8d73006602b46d0829300d23894112937100921aac2b6856f112a230c21c84a71d56131c7178eb8815b00cc355856d0ade0aac9af882f106e230c3ff84af001602b2149c0330d56163c2c685a5009232644178ca900560264720829303d132a6355856d0ade036c07384af1cbe23344638865114207a4170843905260e0475593ef1c81327635585bb1d8216fc6fd8d4f0b1e16342b6856f24c6017c022888b1b42327401580db095e231c45084391d5612240714c9d9a9e161ca2c82049933163c2c6856d0ade22544618439095e3aac06d88f1813600aa445c0450d5615b42b782ab00724d7c417883711861ffc25384af0986002c06d80af02aa4d2a3f7c5bb001a3b042df8dfb0b1616942c3856d1ce213f46e88e2308261fd401e8d7300363894a0182250986137c0f38eb9106e1dbc4788554801b16ec2128417193232a42df858b0b0e15b40068d611aee01042c08d7f1ce213f46ae841309ae4d1c00d888f280623bc26f8cdb1b0116062b6856f0fdd00362df856d0ade00346ff80410b023b443f7c4cb0d56327449f45818082162c2c4888b1b4a0aac3f387ef0b02130c26884d71d923b4c03d8dd4911715b4445893f1112223c44a88ef08723b247148ed319b71dbc2aa488b89a2135c7698dd502aa2b0a006c5bf0b1e16342c392631c46516402f84fd001a3544705888b09ae378402280c700b6335610293829117010449f888b117632ae2b8868f0941003602f858f0b1a16942b6856f09961aac25388c90006223c1ff934712a600b40208dc31b220034701809b09124e0a654c5bf0b7616942c3856d0ade3b7470a8d871c46010427e8f1309961aac1ff8c9da7b2129a64cc58f0b1a16242c3846908ce11446dd8d551dba361c77893970912010c02f9459271a026ca72802a990b321464c8ec50846119c79685bb1e6132667628c851aae1094211841708d2119423384511b163cb47708dbf1e463cc477a85db24c6121c71186271c62140c29687c7268a1e3c32b4095812a026c24944398ae215b430e8438847708ec751443b811610ea642cc851bda3b1401f84250846105c6c58f2d1dc2176c02f8e2309fa3c5c26684a91192223c1ff85a50b72386412980470c2614540414c878306155a254c56d0ade037c2544c859d8a321c6428d8a992b0674a2e4c87990e108c20b8f2d1dc2016c9314c879aae108c79684171dc238241f8805f24c6176ca2c8e23049a095406387751c6e4c7c7488203270a038c0e58e57261a285415889b9065239da642c4251d89024e2dc809298fb20eca7b4c718ee216bc3244c6f87b61c143e34c6d8fba4fac9e1937526264e6c6f9842b0a450e3e052838e98b301a462c4c6b8c0a17fc2d14c698e061d0a630c575018e1edc24a4c5f800a4c4a62ed2fb0439315e8e791d908423e223d4cc572b321ea262cc5e70821315e7bc8f7308323dd2623c6772666311c1604c558b2216243094c53a212437c22c90f298a30064064821b26651ae635e86b90f8d313e38387c70d7a) (q (ReplayFast.packedGroup 6 0xd442f640ad815a15c42b6856f05ba10d467d8d17093e39ac69844358a5e14b429482dd015a14fc0068c850ae215bc2ac85730ab6157421a87f30916343c68e849f07ee1b2468c8d4f1d4e3ad468d841f099e182c6b98dd127a24ffa245c0ad05ba14a42ac800d0fe6321429f852d0ae6156c2ae84350ade110c445867509162c1432b851d113e22e624f8d28913f227c233846f1d6a36842678dd100922e3a44fcec109963c4a445c0c709291fce00586479dae105c75e443587e615c42b78ce7145233c46808b3108861b2467f8c290a3a2b2c07c8435153e12540e487c6886b06d42b786c305ae0bac5898ca085bb02b42b6856f05ba10d467d42dd85ba10d6297852d015a002c2b984350912121c32394591c46072c3f98d4e8c8f176c2f18d530f8d10d620688d10bb6354a16ec0ad0ae215b42b78d17090e15cc24f8d3105ba189c35042dd8ade15b42b88d1709124e3406a40ad8016003416e80ad086a191c223844d013e3af46a7888b09421252445c7b70f7a19d42888c0a8c8f02b416e80a28bfb176c24a4435815a0b7421a80a3814611322f6c7af036a06ec3d59338886b02b416e8447086a13f42f681c90f8a12522f6c4350a020b740e5809f1c2d10d605682dd190a15b421a84ed271a111c2f684cb19e611a469f8417094236922f6cd510c8e12862828489039510d664280ad05ba10d2222c5710ada142c68844358ada4e34226809f086a37846d884d708d2142c67944358b6a132c07288c9111e10d4234803b07fd10d669f81cb0a0a105c6d240ad85ba002c64285290a5a14bc25085fd088a142c2b9855b0a2614442ae85ed1aa63c3c26580e51192223c056800b1aa60fcc0068015111604bc0e584890916142462784349117002c02287ef884a36122f6c3f3001a1fbc00a84e70bda01143f98c0b0cea1f1a3f9c4251a7917b600a84e7025e044c28480e70bb617b23f7c00d0fde119c3f9865f1aa91fce60586750f8e141c6cd47ef87e6003464287ef09ae4d1c5128889082e139c46180e51aa23b4424387c68fdf37846a084cb1816289433a84e70f8d02b66f3934708d2105c6db8ed70a0a02b2323c4171da117f6642800d00160b74250852d07e6112c9cb84e30046119c2348dbb1b6e34fc27393450ab6195a2f6c6c30b451286296852905ba0fcc005800d190a12842618ebd1a9e3ad42678dd10ae6144c288855d18160cec22586750f8e139c00ac015004e044a19dc0110675139e2ec87070b451286296852905ba0fcc005800d190a142c2b985130a223af46a78eb5181638140728613119a087c3f984e70942138c51286752976168a273cd4f1d7a0fcc3d593450e0e1c3c28185a3283627847538a4912d639044b191a089433b042378da1266a4e5a16ec00b001a32142c886270c560b7422184a109c6119c2b985111c863af2271c5710a16156c2888ce5094f33bc3648cec8943002c7948ec1082e109476e92631b0d0b76315862705ba00340058f290b22128216ec62b0c5e164425382dc897b347c3648d20894f1a14005800d190a15b428585730a2218346a98ebd0f8e119c27f8cf309963c3a16ec2dd0c56189c2c8800d094315cc2888e4285bb18ac313862f001632142b68d530a1615cc34d87c71a5613fc78784cb1d7906562338ebc801732140058423088212f416e845508de3aac6d0809b0526065475a429389fa137c2948e170b3212e20cac4230526067c0ca8dd1124a133c273429388520a4a16ec4bd08820fc4642800b084615b42b784a71b42138c755809b094222e446088bd118620e448c82dd1d6a1aac07284af032a130c26780db01c2374472f804903ba0c0417e81132a961fbc6fd42dd89fa0b72250c68b0ae21282271c68b0ae210e444f88bb0941129e25e8441190a002c211868b0b5215c42148d7300be129c6fd84e311e639f438c823f0bfa191c48544a7884610a46b985ed1ba213b444584a71d6917b634585710bda20dc323c8bf094112f62208c850016108c34586370b5217ac2b78eb908d6079c3b78eb50c8e13f475584291ae62ebc6808cfd0fa61a6a220c423083a3a9a16ec56d0ade14a467d423191de155a113c5710ada02443108440815719d49e4400b990a15b42b78423083a10a47608ea71ae6089c1188dfb094e3ad435582dd098e133c75c8dd102aa011425e811302f2067c0d08da11d2a00e458682a7105e20dc46187ff095e002c05544bd808a1aac2b6856f01b6008425788cd10722c347168da0894f353c71384fd0b2620a425c940302de03b46cd423180be16a434984e31cfa1c6411f823111e617f4482885b118623dc75a8e2709fa164c2f384bd2806389472f80db094d23de2b6856f0d56133c2578dd101c20c0472f48f3808e017c2e485cf082638941228513010508c602f84e31cfa17ac1188eb50d8f1aac07288c3124a3b2a271c15918e908c62b78e2709fa177c60e8d28844f108c20e84291d4e35cc02f83f1190a16a42618a111d6a137c2718e271d7237442e485e70bbe38941138e7d0e3208c434985fd1212246436a87651195089e2cb800d190a15b40ac8c751bf600f411388f7107223cc486892d18ee1ab472f80f30d8e155423684531b423aacae682108d8f17242c885a90eca1b1c32b86850bf931de2c885a90bd61b4c3b28c1d0cad31d60238c769423) (ReplayFast.packedGroup 6 0x3e4aec8349069e1bac6468cbb08824d22375c64707520ebc9e38c908c8f1544a6b8aec8bdb0b9c1a6400d869a12cc006853f0ae9121e232846b1d81102e281848726f900361a69505001a002c2618511073a125428184fd0816138e2e086f1187635446a784cd0dd5102e261840b097f002c61d86f10f8e16f42968f1b08463ae2205c3d71a9e35542338cb8801b002c26185110a26124c24882e70cea13f4acf819500e214fc2718ad1166a34340068ca4869b102c2b685ed069a124c24886790cea0fc427e85110e0e002c28888ff0a2615b425f8537093e29542d144bf8ada12fc2fa8d02897f002c36287af0ada06d40dd87ab1d7a1c6c787842512761334409814115990d361f985ed0986002c1a684bf09fa009c24a8a9f0b7a0da22fec5bd0de1110617f83e0881719f42058494869b14441ce849508160d321cec00b0cea121c47f83698882191a1a6c34d092a140c1ed87c70c5e028c250434d8a220da424a85030846353c3e3862f0bd6141428985ed0986002c2b6857509424cf43c1869b1d821d8c3459507073a2b9469c8b43191e34ec1a68b7c86d3125428185ed001617f46a78ebd06d21f1a2fec4950a06144c26185ed0a22002c21285fd0f8e0da47878d85099a13146f38f1b008a1284071819702250da631783f30b7a0da22fecd530aea16f4306933d266917b62fe85ec8e0f34e424f8d04869b0d341a8834f190205245ba46eb8d6a1adc353856d0ade02c46a88d491a8203842578311119a352c4328ab28bfb16649c6805a869b0d249a48ab1069a2afc0a48a788bdb124c28881b08aff002c35a86b70d4e127c349856d0ade3bb47378f0f01c212bc46388a10872089c21d8f291ca253f46db453780161704271c4a7097b3bc42288ec0894f11542338eaa82df05bc01544898382122429e43699836168a100c48f09221f040e28508832b14d429b87bd29bd02b62a8800d81f20032038c175290d00360dc81b503761eac1d78aef00e20632005c0ad0ae215bc00581950a2e08041b4800d1a1e33c424f80ab1a510da617385710ade3474680849f015634da006c1950a3a002c05685710ade00345658ad7093e02ac571400d815a002c0ca87d9040254142ba84350a7e00341b4837307520f8221ac5710ade2cc459d849f01562d02006c00d040214fc00580ad0ae215bc1b483a9075e325c5038cbf14162a0c54f93c886d303e43d681b9036a06ec3d58aed104201c640d88110282109403880731d56374474a845508720c4c4538dfb10720da2100c00b015a0802173c7d30965065600580ad190a15c42b781950ae608042ad855905ce10d42fe8d0e886b129c64286c90869129e2b8856f0bfa346a21ac5710ade17f468e42e799fe34043648cf0840315b42b78cfb0ade15b42b88d17093e02ac6984195801615b42b7819519f6127ca518d30832b02b40ca94e10ae9065645e800b832a144428980ad001a321410094730fa60b9c0058435094e12ce2ad8574894f15c42b68a2f19d228b424784930a06102c0e4939d0f8d002e0ca800b190a3af42658f0f082e24ba21ac5710ada2c1441286751a8e138c67442e7815a002c64284351d7a3aac173882508aa3b0221ac465099611a422884d71dd636a46ec8ac31dd10b9e056800b001a3af46a78eab08aa115c2298ec11b423ae43c28e050f8e302c58a89a50e0e50f2100c00d032a1444056800b190a15c410087b70ae61f7421a860d0bb6123c253849f07ee34942a68eb8840306542888513015a002c0068c850ae215b40da82e7097a54141008ced15a228cc51a8b351a1a03e42a8857f0f821ef454f88a909661b0c65282d7162515fe247849309fa102c0e087590a7908062b886c9146e2b4c6778b3705ba03e45d08201069e32341ed81310e1e20f43ae86790f8d12f668286c91a0d0b9e006850b032a1444056800b190a15c42b683f71d7a3aac22a845708a63b046d08eb9104a0b9c2b5819f1ba2133c75a84fd091e12f2173c50b1a9e144ca82865f09b21d746e887c7099e13fc75a41958bda0b9c2b985110a26142c056800b0ae215fc0ca8ac905ba05245cc41958a16144c17385730bda15c405685110afe1bac2b6849f279219d40ca855b1a551d663ac875d0b451bae005857115aa0b740a48ba28bdb142c2b88cb1197a02b428882e70bda156c2b985fda7920656005800d0f7a1f1433a8a0918160654794457f9a2a33dc24f80ab1a5d0b9e285851129c632c4005800d0ae2127c37585fd121102b600680ad120a142ca7185130a22242c173857f0ae2127c2fe86eba946344a2fec5750f6e1f7430680c70bf915fe64280ad120a142c44f85130a220b9ca71890b07ee3ae46e884c708d611b475a8ec11b4213f4313857f0dd6031c9cb42e7a9c6242c642890d113e0b9c56886c915a61fce3e9857485cf538c005800d19720fcc2b8856d04020d3c1738caf196a31ec22187f2921b00342b88ce518c2102ca51860c9217002c642890b086a32c2485c00b12133c6c2328ebc920b02b447bd4e311e6127c2ba856f0fba334a479c56f1965230628e85750fba127c69a48bf9a02127c69b48bd8ae215bc673856f0ae2127ca518d1891771f642ba489f89ae135475c47f38e1e20aa100c7af036a06ec3d582008bdb142c245c56d19910b7603982dc886b3c6c2688ebc85bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12b46b88e932b1609b471f80b1038e0f6c1ee84bf05160a1c09d8df91cba0c4c1838dcf02b639ec09e8329153112fe1ee958b04da12f61eb8bc0895b562c1368e3f07ba0f5c2568da71bf20a1c5e044ad895a3a4cac5826d097a562c13683dd07ae38fc1458bc0897b02c40f984bd009e0c2412c44bd8276397475d80b10f720f6c3e183dd060e0c5473d87431d860ca438c8c30895b02c475d822d2b1609b471f83dd095a367ca288df9050e2d1a256c0b11d7608b4ac5826d1c7e0f741458b46894f055402744a392b211a4232907e894319bc54d448b8c3e193a244c04d274d02260e980890fc5121e2db8c7310dd111602495a888871e543cb904a81bf037c26784418d5612b221ac4352182132c85d443589ae133490d436982d615740d442dd8a86255a0dcc5450a4905ce47088d4801b507c351400b8ade1eac0dd81b5037215b42b887ad0f5e002c362800d02e6345c22285130a222b6468f82dd167a2ab41a48cc129c6128c9e387991a410b762b88173001a15b42b78d170a22347c2898ad905ba2e9466083c5069b0dbc9e342df85fe4d220b9c17305be142c47b42df85ce05cc45d94e3001a002c2b882df069a32ba16fd4a32b3d05ce006800b02e6144439a83691052121a0b9c00b0ab215c4006855d0ab615cc16f8b2f16720fdc0b98d4f0de206c461d42df8ab2156c21a85130ae200342208ab90016156c2ac87ab036a06e42b887ad0d8a00342ae844105be1bc4663863d0c8e0ea45418b22888310d4289800b0f5606ec0da81b90ae21eb43d786c5001a15cc1eb844302e61bc42208c3a88872b1c6728cef094633b2220c2c30ff25234a5944358ade15c400685730a3e4ed465f42df801a15c46578173801617042c4800d0a6e4e5c16f84bd1d8105be0b9816e873b010c47842df88de119c6d04195973e155a006c2df001a002c3ee87d30ae653842218a71069a00343f081950a1623ca0cac2df001a15cc3f087d30fba1f640ca87b90f66002c37885bd073a0da427e8cb9196e17d46588ebd1e361314787439d8de216f42b78cff19fa33c41ce8435262a031c330439d8ade34042a885f51e350b7e00687e1073a0b7a205c24d0c290e7628580ac85bf00343f087d305be1c4c0ca800b0ada1bc42e08573069a32d216fc00d0fb215b43ee8706832b00340ca87e10fba15b466c849f1969065600687b30f6e002c35a82df032a4c541ce858b0fb21f743e987e11b8a0d3447985130b26162c306800b11e61adc2059349069232e455b800b0d8a1ebc0da81bb0f564cdc03684868817002c3628b16873b1b7c00542df891e122424941958ae60036005857509d60654006856f19e222e40ca80c71cd64e1c2ed8e2301ad06562ba800b09d600342b685130a22065456f8d2d05ba2eb40a4848a832b1444289800d032a2b2467b8cb102922e6416ec5fb05b9065600585750ab614440ca839d097e1bc416f840b18750e76005855b0a22567c06393c90816125429784a0832b0e74063819485bf002c37885990cbd02b62b6856f19a100362ba80ad001a002c2b6856f0ab61e5467d9335093e34c2056c0ad0e260034261800b0ade110437886b30d620b7c25387c707ae335a253c56f05be003433a88be85bf002c26180ad0e26110437886b10d6600342b784a72a0a0b7c21a84db0cea127c5a044dbaa0a15bc3e383d7164912ce4a3893513510b7e00584c3015a1c4c22086f10d621ad435986a71b1e15b42b784b30f8e02c46a88d4901c212bc466886505be0b8419483af1a960c2c6a644b38cea110450485510016130c0568713001a1b143d681b9036a1eac2b784b30a3e136c1b893c707521dec4a4881f031e11bc2348ec089b7127c66944b38cea00342b78cfd0d021f1400584c3015a1c4c22086f10d66302c1ce857e894f15b4006856f19f6002c26180ad0e26110437886b10d66166425386750f8e07242058d4f032a38c42348d3e894f15b42b78cfb001634c4acf863f1d8211a42288dbb271a3bc2251c0f90c8e57641d48349278d1106006800b0b7a161c2438e2306d110d62b78b3082eb12fc378414182ea1d841d140ad801a130c005856f09c602b40a0851f19fe23041fb849f1a9e34d433a9387187616f42ad86f082830034005856f0a3a1cd4565849f270e2b8a056c00d0016130ca82856f026a147c394873506d2121c71185870cfa12cc0568435166211049c38dc4815b002c39484b326fa1cd4243806d0d8a06d40dd856f01f2050440788cf0aea14fc26d84dd09460fdc2538d01015a32822f6c5db1c45138e006856d0ade34cc2b6800d0ade002c39a93871a62127c67d400d818e003225fc5c10b7a1a6a243c4870fde3af225ec4691b75129e2118f0f1aa613143e3852d1e35121e21184291ae50d36243834c8883121c20587c70a5a0d3675c84671e3d00361a684c3001614442f6800d032a0e7424a84fd0a06138c24384bf0817353c2338d54832b124c25385370cea282425e400d801617b40068513069a541436287af0f5a06e40da81bb0f56102c24984910cea13f40ca80710a7e1d743758441166617d416e814915e51bae5698ab514ce2b3c1d785f527b6568c38d440b8a2217b4006834d0a2654141ce84950a06102c375875d956e002c3d787ad037206d40dd87ab08822c7a375c3d729c614b43e344418d8a) (ReplayFast.packedGroup 6 0x268432083f107e60fd455a83ad13d601c450789fd086206dc9568419250d2ad61618ab1140200942cd83f307ea499455a828328c21ef41aa8aba956b2ac41618a010052007c012801707e60fd40388ab5141d2aee55d8a0e9567031400f80250b2a2acc10d8aed877e5262559c0250b362acc572c3bf05052ace16189a1018a4fac15f8ab30b1a166c0d180d1048a57843cd865895670b0c1f983f528c21ef41aa8a0f0f6e1f049f58a1713422ac4500858d0b36034c51086590c822acc0d8837715ca1d0a559c029003e009400b85eb15652b961f883f50dce0c5c5028543189a1cd4571d2c108324bca570c33904352b660fc89dc95af0fcc1a34ad587e20fd495f9279098a4aea568c45b259525d64ba81f913052b361f983f529d614d40e087bd0f4d2b2e3d983e28aef0fcc1fa8576959316342cd865e958f4a0c95583f7080628142858a0a958b100c50549db87e20fd437c86f713b607e45054abf899a4bb22aec55d02d52aee014801f004a005c55ac4310eb92ace0db875c95631a041f883f3019a125a556c3f5155a4a5426790da955b0fc41fa8aad08324ae426690e6955b4bac2669106954719d4247416b82d653aa2a0c54d0a82296a54dc3f1253a3f0c2109276948b4f1450249e393c607e45224a838b0e164c2ff84ac91631d2474387c90d92237c5b0416582ca040c0d445fb878a06a2138c271064903be3ee944481071fd4a748828801b003404180c500be22c42fd8c588107003402f83f1150653a406693e903b21fd4988808301dd2a0e006805f18b2031445840ef87ba01f49928159014203bca4248b1a9d2377c162479d8f1e1e143e345fb8422016a28ac5c114a9100635086a30bb6509a041c5e30e1e388a006c05f1506020c0238045003a544c1088a9b0a2a1bb403683f103622a8c02d88290822161c2c885930bc60a040068a7507ae1f849e287c7080257843c38b94880310045e28bcb093a5792200d3c5125a10041658c0d184a17ec458850b09fa3054185879c9547017c541821100b62a0ca89805f0822164414085930b0e14540418047003a084454d86ed00da10041f8800d14ea543432c95e116ae2d645a38aa316a100363ee800c954717d45514a838a2a1bb4541871d14e90d961b2941c8e3b1f8438e4aa3893a22c645889c895072a0c54d8c1c953f3c9c23a8db49537145430a85db1506184c3ee931295332f0c5a782cb18052a363188280928f178c3818e22925b24b4920894692cf1e0432b48d391a608844b348d3a03a08e4803451580be2a343eb8a830d46176c9318e23018e14544694a8d80be2a34063921f06fa234a546c51110512a0e33a8bba94f3188c31287c694eb29d490f40ef81de00aa53ac1b111fd299e15b94c1143d29569f385a30c521e9a524d4c303960354059931a9467188c3149460945353a42d08a2887bf31241ef87c684f709ec33d9460945b116c91f4a298d4a0b02512cb6b15ea455c2d3915494231b5c37085a2940f281c3499408940f4a3c34792a293f753a435242738c620e8a003c28d0562187c6dc800704e51b7e36f90810dbe27ec83b49ad88ce26b24fdc6df08ce41724f0c9e1045a08e488d49e1a2ea08848d949ad88aa4a124b5c7d700192426314890892d325a488a822d22a925a611c82212339259e116901492c7031c060844a928f24b4888822d227124be34f81b10cbe1f44351492d84722faa486cdf3016d10de1229450858f0b1c55d4275870610dc13a490b85620e0c5df4909943e09fc04e82c4920b189c37448ff818a0b120dbc49b036d23de3148d8c91e70494ab748f187520a6c78e48e18e1e5722429c52912a9211e423885305a114b62e281f0889b18bc296844c91ab164c2c5860c919f11d423792049183081c16248bf8e0a3082422c2970c9e21149ea48bd8562387245dc4d110b9174e74d93270ba507fe42d81d10d5a037441687e303fe322245cc58b0cad22a62e182608af316dc2bc48a181364f243e2867d0405227e30e84550c9d2196058822b1abd20f60df83a2903f1d6c4d64813972a4eba408c7cb15890b1e54682c715c20b241618aa28ff30ee41a642c7858e2a323f7c5e127ea1a8a163c7df0586052455182c714e91ebe13e8367813a0d9a3d6c52b09711d764fe89fb00551c1e4b4896700551bae26e834688d711b4235905e8dbf1b7c234847525c91b7e951846f251d1ade313844c8d67495c92a841d24a11ac630186090b45198683281ca8c8f16742c7865e8c1f165c2c7860c8947119c251457f8b6216ac2da92f88a6f190467a452f8b22162430745258b2e163c30744e38b3a163c32b44dd8b36163432b44db8b22162430642cf87b604a41678705068512fe172833e897b530c0d244ada83e1a72136c309009d02be01b8181015d05fe2568ebf04da0a94146817f1b3d09b625e8e7b01620f641ed83dd07ae2f045e9826d065209fc13e8e5d0b3256f225ec4bf095a3afc25e958f1b3e0a9405881c907b60f5c5e981f5169a136c3468ebb04aa034226dc3d7095a3afc25e958f1b3e0a9405884bf07b62f4c0fa8b4d07b20f7413f93ef1d52118c30c87c50f722fdc773869d04a237e225fc4ad1d7e12f4ac78d9f054a0f649f78ea908c60f745e144bd895a3afc71f826d051a0f7425e44ad87ba0f5c256958b1c7e09b41448bc0895b)) (q (ReplayFast.packedGroup 6 0x6e40128017016e13da298c1790372277a27bc1b70b1a16541f883f50dd603644db86a30a12268428f41c3837216342cd865f07e20fd40df8509038613dc29f85310f8e198c46082698372126c0db8a37144e28ac3e486c90ade09a2460c1b70a3e16340dc85951182534434f89a18102184a460c179118113de0bc859f0b1a06dc0dc86f1294637ac4d08179146e289c2a884f69343528c0dc88c1804a005c05b86ea85df0ea41f18432837313ec3e985750fa606e41778a31086623040d886a085df10cca3983f3134a27020dcc53f05de126c0db83f107e61f340dc89a113c6198c334848f1471268624d81b707e20fd44d049e3944e0f441f883f315d6259451c41b989361f3429f947305de1d3c2b683d107e20fcc1fa81b912fa25d44f1890115d622144bf89570402260a4f1c3f107e6198c334848f12fd06e6a3982ef09360fcc0d98433134a06e44e0c34711831e6c9e2475da0ae230483941b98f9a14fc0b1874f0ada0f44014801f004a005c1f883f307ea152c4e289b1110a255c0dc8a2b0eba07e4100870713ba288c0e68bce93631f341f883f50a9624044d1c6f70df22b6451544438cd22baa177c025002e0fcca398a2f05de02dc1a342ef85de16342cd865a85df06dc52389af0e8e28f41f883f328e626141d58a2f134a153c054834708864fe417783f52082132c82444f9894a13e24d0c6f70df2278a4c4c6f913b9261e1f883f50dee1be44d0497ba1fe132c86b449b893628d2474c3f107e60fd487690f708fa439224dc1b714960fdc24d48ad89ae41ac0cf90ec8937126c3a38a41036e292c2cf80290b1a005c1f883f307ea23a452c84fb0aba1bc49fb88ad251649cc267840321ae294449dc513022523a624d874714820fcc21888ad24fd2306265907a8937230453084fb14b228d452e81b714960fc41f989651482126ca4948c1946a29740db8a4b0b3e16341f883f307ea1d9431f86f109ba2594520849b25d24a4426592dc89ef00a400b83f107ea13dc556811302aa3f8c54d842708362b52457c0d311fd125e1f883f3092d06de53f81b68a930fc41fa86f70a911f2e06288c0836f14640db447b8102056a148d571086506de14883f107e624ec4d18deb0a1611ec4c489870bea1f2c2ac898512fa25940db897e8f97261c1f984dd12fa18fc45792f288f737ac3e5859b07ea1574087856509e627044fe86c514e225ec23d89f511d218fc4d892a3253e17d42a38a5893630fc44d88ae291d328d4515854b0bea1bdc47449b187e6151c22c8a590bea4b6223dc55d07e2295c51885471362191423d92f28f971f2c3e48a5c93fb0efca2b49c187a20f540d98433138226f24fac56f0ada293a4d1c74707e20fcc41994a312fe25f42ac850b09322614a29898292770a441fa896d14c2262c087856509e61b142858a53127620cc52f493b8dee0fc41f987cd0bea1c6c49d88db2b4a2594521429182f20a444ef8a368dd70fcc375429182f2009400b80b713ca16342cd865f0a1600a400f80250b36005c51a87071456268c3e481cd0ade047437b83b1036610cc14089c507aa0a441dc89ed0e96057c9f0857d10f2288c48187470a9628c2148d3c705220dbca1a49eb8fba1a824f2c17913bf16342cd83f30cbe276e4d2834693930fc41fa89df03f228ea2a4c6f90a9125d61f883f50dee1be44ba457d8cde15f24e0c1690bf5268652781f913c9125e063849692f71d2c3a489f49293100c4e448e58502578245ac7470cad22ce014801f004a005c38348aba78a10ca424c5b929b920f6382834085c30e0c170884927a920460b4839e8ebb13ec28993008c97187422d864a8aef0b8c1a0833f0f7620f22b0c5b903c9152e3358669138a2ac4511454993ce07e452944338866288427d8a0f13fa0fc41f9896514fe28042b08a04886710cc4bd855d141e27f42a48565140a152c3a38a010ac310c42b0454b886625ec4fe855d141e1d941f883f3142e137431f854b0aed1526219897b0aba283c4fe85470eca0fc41f9857529461edc50b84dd091e18fc9608a0125c211f496a44338eca2b24219447ba582106494f443387e20fcc1fa8433075e27ac0388577141e27f42a981b3138211ec218938911ca22cc4558e96886727f40bc87650a92285c3ee87471402528c35088ab13fa1d74219856b0a2e06c23aec3f107e64aa4939845b256910ce1f883f307ea10cc562474787e20fcc551454987e20fcc2a4857792ca28022a4c1b3138219ac3e5855307e60fd42b880bf28ce283c03889eb102225244a088b52ab6276c50d8e890a22282a0d9c3f107e60fd455881b30a920b0c500897b14422acc50b87cb0eba15dc4f589fd09ba154c31f94670e8e283c1318acd28c215642198a0514160fdc201927a8aef1d742a481b3058628845598a17156228044bd8029003e009400b83f307ea01c42bb8a0e8ebb06cc2a482c3144225ec1d889a08aef519c3ae4549858606cc4bd8ab114020fc41f984fb13fa283c2188549158e2ac450089fd09f6283c2188563140a15864fe83f31156527a27dc55b0aed06ce5598561018a00940d9820711fe52643de84fa83670b0c0d989a08ac31584559c67718d9158616189a1156228042c6859b142e2acc4fe865b0c860fcc2b08a0f0a9627f2559c2c3142e2acc2c6859b144219641618ab11402) (q (ReplayFast.packedGroup 6 0x144c4ee8a2311660f4c37c834f08fe3c1a18ec3f107ea105c95e417382c6015c1f983f502e6058c24d82dd0b3e16340db86f102c60fc41f983f527ee4a6c18e84a514460804515431d82c628ba177c59f0b1a06dc378816309360fcc17782dd25110bbe2cf858d036e1bc41f982ef07e2105c95742ef82c6126c16ec6c9146d070e0b1805707e60fd40b9c07113d9058e02b83f307ea05cc0e1874702c601c424c89ee82c7058c0b981c30b3e16340db82ef0de2528c3a3849b07e60fd42b5831d06aa11a41dd92d305ba41c21ddc3f307ea132c456435587e64a24364849914850c7617781b702c605cc0e1859f0b1a1bc43a3849b0b36114422a83550d92197c95342ef85de070c0b181b70b3e0fcc1fa83d107c211a41dd831d20d64cf4265907087770eec17743e183860bbc1f983e107760c721f0c3f107e60f4493883f52502070ca3982ef02c606dc2cf8029002e4cf494484cf21aa044c0aa841f1f790f460e1947309f60bbc0b9874702c606dc2cf8029002e0fc41f983f508a2115c1dd831d20a6416499e847d20c228f426784a51ff224ec51d42dd899a067c87a41c3838605cc0b183f305ba0f841e883bd25961e540b543d187e60fd41e843e18386058c0db859f0b1a0fcc1fa86f1077a0f4693f84cb25910ef61f992d08387058c02b849b036e167c2c683f307ea070c03884fb0de220c44fc41c382e61d1c0b1849b036e167c2c681c30de20d543648ac925d2116c949435594b610c452141c382c606dc2cf82ef0ace0eec56b8355267a10c44c281c3135d0eee2b389a486ab05cc3a3856712fe058c0db859f15ae4cf44d381c38152070a177d4a302e50b760b9853f294505ce0b982dd052228fa16ec17307ea0fcc02b89f700e2295c298816285230fcc1f8896483870fd43ae41b98e221e720b9c16300ae126c0db859f0b1a0fcc1fa81b90dee1be40e18071130e05cc37884dd0a921b2431f92db05de4a9a0e1c3f107ea27cc0fc89d8837305cc375843302c6015c24d8025002e1f849e293d307520d240dc89f9077602da0dcc63f096620520b9c05702e606cc4de82c9133505ce3ab81730fa61634012859b002e0fcc32d87a3068e159c05b41738b1a166c1f983c30cb6276a0b5c7d101a61a820b1c1b702c6293402b89f108660ef49e2416382c61d944f24163836e015c4f88981077e291202bc1b702d605cc02b816302e605ac02b81b7038606e44c0855d148e151c16e8355052216342cd865f13560eb492c42918b1a166c1f9829086ab16342cd865f253d0b764c0855d148e151c2c6859b07e60b7432f92d508a24b8216ec9810b1a166c1f988ab0523068c16e41638c8a26aa02bc49b037205ac0b9816313be0e04014859f05e21534364858d036e1bc400f80250b360f9c2ca83f107e60fd40d98433050a087414892d725de4a84961921d23e646c435780e107f60ff42ea862100ad0a463f0858d0b360fcc14882dd8cbe0d1a148c1a307c5058e148816307e20fd40fc817302d6153424d86c90f921d2c0e1859f0b1a06dc0dc86f107a215744c1856f05ba23f433183f107e6123c4bf83f727ed0a460b1849b038615744ba4163864e05cc0b5854d09361b243e4874b0b3e16340db81b90de20fcc14886f7130e058c1aa928908622724949874708aa1374953435587e60bbca3488df12824b44233877685df16342cd843108b611444e488b525d10a460b9816b0a9a126c364859f0b1a06dc0dc86f10b360fcc14892d72542116c32f92f685230fc41fa81f902d6126c0b9859f0b1a06dc0dc86f10ad60a4437581a30ae610cc1ad83e0852327d42a687c90e960f443a38291147a293c16e88fd0cde2acc4e742dd8d921f243a589311282547c3bd834908660ea49e342918a9a1b243e483d1052228ec575866f03662732148c54d0e960fcc1fa84a505ba4a6c96988df08b625043bb4173893605ac3e4874b0b3e16340db81b90de20f441f883f505de15745138a2f0d9215b42a1817303f228ac37b8be305ba238c46f88850ae624d44a089b112021c6c3bb8a310cc617ac31b869a82e706dc513816b05de126c2ae8a2f13ba1be40b98a2b0a2615b43e4874b07a222cc1a789a9126223f42a5829114610bbe0e1897c82e713e40b982dc82d706e451b81b907e20fd427b81f914a615bc0e1898b06aa126c2a481b7149a0f441f9816b0a6a296c4ab84a511c6221446b954512da0bbc52f87cd088624045218663091d14d60dc81c30aba262a0b5c53f02d6150227bc1b90386262c2ae8a5b09360f440db8a4d06aa279c27b8a43146e14c621883f30fe1110e1e887cd088513de2b6854907e20fcc1fa8ab10e8e275c52f84f70f9a240446d84f90402294a27bc66f0cd6290c3a38a5e86ab0fcc1fa87450e9e0d5452d42698ae215f20e1c1790b3e16340db81b90de2126c014801707ea09a40e1856b09ee0ebc2988a2f144e2e3445881130a2628aa27bc1b909ed070e0dc81c30e9613de2988a3685df144c52983f10e8e2164521426984d2154c2a78a4c84d328dc2a88a26838705e4012801707e60fd413481c30f7614f405b8e6084d30fcc1fa87b30ae614d20e1c1b907a2126c0db83f107e60fd40e194eb0a7a14fc3de849705de13dc51b8a2714461f24364857118821dec131892928c227143378269120607e44c444f782f2) (ReplayFast.packedGroup 6 0xe7600b839c8e8f005c3ac44e7802e139a256c017095905be00b816e897b005c25e471b802e2ff2383c017298d1bde00b94c28dd7005c5b646c5802e2e0a34dc017184519ae00b8c288caf005ca454621802e2c722eac01714dd168e00b882a82ef005c0bb459f802e28622cec0172991166e00b894a8203005c0804595802e28522c7c0171bc5163600b954a82cf005c0b3457d802e55322bcc0172a6d158600b93848abb005c9f34553802e3b8a2a8c0171db5153e00b943c8a9b005ca0f454b802e4d822a4c0171289151e00b93b28a8b005c9cf4543802e4e722a0c017263514f600b9318825f005c0974535802e4c32015c017005514c600b85a28a4b1494143949c8a4b449c145901289ef13dc80c44fb8572280a27cc29d053e417a27bc29d053e421226ec46308ea465a25fc1dd03b20d8441e42d381ba1ab416944b38b1e165c309405780f2015a049c041012512962de8b68893701042b044978d7a1eb2240ceaf10c911fe01c857888d316d445d423b8b5a08ea22bc129097d110e4c880f688670264624400b80163772218c00b1d61100e0058d7a87fb002c77f43fb80163bea1fac00b1c550fce0058e6687e3002c74243e7801639221f0c00b1c0d0f460058dac8793002c78143c380163b921dec00b1df10eee0058f08875b002c7664365802e0abc07b943685df0f4c9ac42a995f6222a0a2c56f028909967298dc083a7074c427416982d251cc132836505de25ba132c1dd03b605a4a11836512ee03dc0eb858f0b3a25e4a59896f162a196c154826507590d969e2899d02d22c549e281dd03b6508c1b289e885df2c5417743ad83ae076c5c5912a86cb0eac177416981ee0eb40b4826506ca076c32383bb239905a60b493c513d10eee0ed81d7075a0d9407b8265053e44820b4c3bb03ba076c1cf816916290eee1b282ef07590d961dd83ad278a07740ed83b106ca20444bc43bba78a28721d6d3c513390df60058e9886f7117c7e14365933a28741d689e881ef1c8407b43558e82095a07bc0f7137d0cc60d194a2863b2a5c8a342ef83ae076c0878299a01a0a2c890410f850e0a74810410b8eaa1e8207bc99701ee54b44c740f7aa7e087c08780f7021652cc14c410b81ee043c0ec81db050e08848bc40f781ee0c2c18e40f78216257c08783c7078a275407b8972821707740ec810b06ca26e2085c37d06e20d544b982ef137639a44ea874b13a60f944e887cd021e042c0eb858f0b3a07644cb86590c821de44a088771d020cc488d832922750cc608789d306e20f944e887cd02160bbc4dd8e6913aa1d2c4cb86410ef2250443b833106ab07740eb8107078a0c6a198c99705de26ec4b9828729490c760eb81d9043e0f94292892c8217042c087c2ef1376265c1d683ab13aa0f244b9410b821625cc36281dd03ae54fc1e289d30646043c4e386c907922752085c10b2a1a275214cc98f13a6075c4e885250bee4512085c17902160a6418e8517138d0c7636281dd03ae130c00a837306410a661be810b8d8a07740eb89d30d92271c07b895f02160dc419040f781ee154c4e140f7839a274c3e482ef13761d2c0af81dd03ae0a644c7836f064203dc4cb88210c8a270a14cc1cd13a61f2417789bb03ba075c0ec8351132e0a6418e89b911c20d6c4e58321023a531218ec2ef1376274c3e481cd132e0a641a88073297d0a663a5815f101a203c43b8819125252940c782990ef90bbe0ee81db07722b2c1d042dd93f62aba16bc01728d602d4a614291802e02046a142018bba0934a0741c389fa1fd20dbc3a3073e06ce3188bd0831b1ca439987c682eb014c2ea822b16b905ce3ee947302e9058e00b875b0ebe31aa0b0c5bb0cad050e7bf918d0836462a089c1131f56108492b4113883610647da4057841201aa00bc433002e1f6c3b4801680531f3c4ad4025884e478200fc7050689005e0b18029003e009400b81130a261c1c1f883f5022607e40b9816300ae126c0db89ed144e0c744ee8757038615b41e986f902360d3c4be81cd01f215140b0814306f62034407886710320cc40c682d707520e8c0df85090f82125c51180bf036627120e1c7570fa60f0c2b38a7d02d21e8418281a8822705cc0b1858d0b2a0fc41fa94731456070c1488a230226100c93a92b10846109495d89a11f99044e0b1897d036e289c014801f004a005c383811301f223a20e1c163036e070c513417382c628dc18e82dd0402126c36487c905de15c40b9859f0b1a06dc378816307e20fd43a48c37077a0eec78289410902268c47e42dd85ba08042a1831c85bb0b741aa859f0b1a06dc37881730402126c3648f05077a0bbc1dd84810f9215c40b183f107ea1dec4a088fd0dee1be456c816314550eee1f892b685bb080424d86c905ba0ea400f8595036610cc10e93c70b3e16340db86f102e60ef430e820100ae0fc41fa9293256e4b7c9d491ad099a07442ea90ff05ee2dbc90c42dd87e20fd40fc82dc86ab1d2418ec16300ae0fcc1fa89ed00e228ba177c2010b3e16340db86f102c6126c1f88a3714461b243a38deb0efd0b76100816309360b7410081730b3e16340db86f102c60fd496f81c383864c02100c163036e289a0b9c163036e289c0e1817305de002c2cf858d036e1bc40b1849b07e20fcc1fa8a37145e1f243648749063a129451581f90402)))) (q (q (ReplayFast.packedGroup 6 0xf8ca7e89b3021e18841018289084644a2101c3e329fa26cc08782030c41005e2c385910b26005c49743e3821e14e41f1810f05421cf68098423201d1416282840e85330a6414482a12011188689e8289224514e68a282a120290f8e087828485d31794368410f80020a6c143829f053a0ba408791cd1d42413c5d58bd10b22162431893b10c26095414d829f1f6e14e4934410f85d200042dd810f29664f041f18b950e7a1832087c2e9050e0a6c000810f29fa4714310825515ed188614d82e9021e53f414391c51c7a51244d98425082e18847c3410f853624ec08748f18a0a20a2174c0fd053e0a6c17487f129fa2eac5e8926924d64f242c88429083a3edc991925e85d30a1c14d82e886a70d7471a42e99366472c21191c481fb0a6c14e904d01fa411a0aec8f1208d03f614d829d11e1000600080fd0fe205741748f711282095c89e83530156316420d913e86a705740008353127e03f45e886310b1216445d58df7265d25061a980fd127e2f443188bab02ba00046fb894486a705741a949359ee2109c8a242e981fa1fc4000815d22824f1c49a893f17562f449e4859122864c8c174913e927f03f40ae893b1e39057607e87f100020a7c4a0893f2b1e53f45d58bd11f6e16442c4863102ba252c12b9259265e02ac62c841b24bd252e5e886311756563c4a2d0d118a9057607e893f00020a7c4a094fd02b9250614f93c701fa1fc40008935127e53f45d58bd124ca4f242c892692646497c174c47d05d22e2249fc29d053e03f4000904f127753ec04e80d491e3108c8204873801a410c20c90408a73109492c40fd800203f489e91f901fa0004890828b201a0a348a3913d1bee450c43988f1082e14e489f48f1800203f4890887322860a348a3913d082e44fc2ed85ed0a2230b2439c0fd06a51fde89e820388464512096c417227d03f60008287238a2bdc0008287021e03f40968079040626ca310d1c70a731a6402192630bda141428180ab1b3629e4982945c8407033c02191c51c7a05a420b91c724c6176c2f68505040620442a2866c825b00040969143227a109420b8f71001a44fa1a9c001228a0a1689e8423228504b600082871366471421284171f0e00348e340fd80020a1c8e591c508464722000c16905360a241518001225603f4142812d0fae317c410412d9be204b42dd86030cb6188c312932e850b03f4144829b00020a8480482a3225606c414282ed224e448c03a9123224e37c40b480cf008601e420b912524c617b405580950e0e5172176c5bb2b361832142c28905360004096d129224e108c89140fd85120a6c00091272246109420b8f6d001a449203ac4251ed9000600094fb013a53f406a402d829e072a000c2a3053623c47098bab17a202642c4863101fa23c404c827d17a21644096829b05460a1417482571ef60bb4007802d009208748499157064e04f41a9887310121fdc03a80530002458426681c322e10bb647882ed01860194a9a42ed82d200ac10e816d05da06da174c09904fa05a402180790b3e06dc174802a81fb04b414d82a3050a4f1ca2480fd0fae434434e4285845208f4a9d911b10ca3dea07ec12d278e03f4a248f110fa20a1434e412d8a720a6c14482a30542447c89d94fd201503f69e380fd0c4205a49e3812d0e1a1ed40d8944918be184c35140e781ce00aa310d3c72892512c2c385910bba24ba07ec169129e041c07e815b02ce188405380cf009e072a096c3db068a07140968bdb136e010c3b449358a7208d4114823d047e444c7b88865228914e68988287053e0a748dc922929fa40d20b7c16f0a7124c63c38e049253034c2a34901aa7a0f9430a48e98f6a1f04350459581421652472c0eb0265238eac08ac091c3007c1a285d90c19237e89a82212305236e07581ca91af23943d848c181a60f3245fd1370442461245dc229046a445a45ac7df276922cea3c88bf0bb2184a422c61f10890a163098c551c0a0f64142416387b2058c3e34039811600e2458c0d51cc203d42be48ad83da197a094c12901e922ae1ed93288a5b03140e5417184ee05c4a5487a6811b16e404644c7808e14b2262c8ab098a441426890d8898b131426390e091572c4488545538bba080434c85530a621c243e3459b86ba166a442c5bb0a922e1243bc7c10bc64f24208486780ce1042432c05d049a51d23fed36b26b900e69af80390ff9216640f8530909f17743084849811a525442448478b5600fc1ff425da68e00fc12e483d909216e4a4a808c906316642c5865a85bf0c2c16f4749ab7e081c53981eb03da115c2ae874890571b9436c85309043248c30588570a9920661a483e5129d205635685af0ee2187c3698925264e216c13a48118086081401547eb8b6a1344238876f0fd624fa178c2f105e6209a2d2c8cf0b4a2652407c48b26423882033c0671bb520361dc94b28fe3029431982808f5b542c0684061874e072c15b806081fb06fc0d280b3016a14f2004c6ed26563162000c001001203f23d1c28b108e38723bec04903211dee3db81f30162072c97e81250a7a37cc10e4191812e0642038d39700e11de63e087b70e851cc62ee81d90b7a1cc43938c3b0c6214c22efc5df181d005e00b896a8eef005c52a4769802e292228ac0170a291d6600b8a108eab005c5414749802e53b2358c0170d61) (q (ReplayFast.packedGroup 6 0x5a44b8855e804b315c4bc80251f1525e620c841b1f2125c64108017036225c4497455f800209142af86e90b2225c6313897092ef38d43fa80690aa525c64b88dab2792018a3bdc0010ef605a40f6819111fd255e49f8151054a255c826497392e642024bad0811e9a25ce213905e8ef70004122939a8227044c3bd925092e3124c62c8daa903f05a406282c5000a15740f88011008e5264a35881e92df0a348e5496d820615f24b5ca790f3a197a4b2c1772a6609f24b0d1cb051a49aa4afc7f1087a15e24adcfb7051a3e1a4a2d1c5051a49624a1c4ed09b12506851813d237524fe7db82a51e7923963528346836f02640db827c86ab19fc1aa48598ef2555a3fbc5c32aa517962f28ae082e305c43fb81768b5b16b415182a1207d215e49d86588fef05b40964777898a04f45a242cd859a2e1a2d6d035054a48a22bcc971054a41122a9c70f026208142bc42cf859e238a29cc2a3054240fca24900308f62582100c201059214e2100c201165114e661983ab161d0b3e9a682c9059d14ce0f980b10396150462e44878dc61f3c3cf4065809603140f980b12742161c2c480051be6518405b828300e20194a83440b800a06421b6c5c304050c7634f812111c60b249838c4b059f0d3c615420187620eac67093f1193506460d888570ab904b613c807582d207b442c407184361bdc2a081ca8037006c38d400180020804a74812d0aa60644299831d013201d4062943329360b14002867f1776121c3088071127e4512038c0750a66080400080c5058a0014a19867f03220c7404c949b025a121c308889729d21ef40388bbb0aa60a8c29c916108fa459a100c533063a000415c8191025a010c04c82010d3e30d42ee824d10e631541414201832204b40008533063a026402182b90e360adc2d6824d0402102c4cf836d059d16b6299855300ea16b415187f68b5b45d421191568aa714cc03a9143054645b2096c53300ea45fc151812c8a6700042998299a8660a62299c191000214cc2d6855327d516b629981910002157c2d6473d8f761ecc3a145ad9be6010c38d83dd28c223dc533816d01d6501c32e45338002064429985bb0bba1cf434c85ac8e7b14cc2ee85bb00020f742af8885265d14ce03a844fab22113c7b9842922a9113e21184251ef10f8e0cd81ca80e318cc22780710a6618cc9f7807114da0e8a18ec07507c60c722d6c169018a1ddc33b93eb29a252d447b4299818a0a622a9c6771be6010c38d83dd02d223dc533816d0a8203ac10083a30f661a8a29cc2c319850d563e087b7000a06c43118a090eb21d0a038c0990c664fbc038844e85370c94415863103190a662af82c4832301d414c8f1d00020f740b480d903220a6c33b894328650a6e03a8f1d12820642142c0d30589064603a85390e7a01d429c82a1050906262dd86290b5901d6000829b050e0a7c14e8075209e473404c8189018a0644a1982c51c1a00140d8840706aa121e3de8169008601e42cf85d5074506460c4829f053601d492c81911f6e10949344191849a49a4006841724bd062614f829b00ea49ac92c842324d1043e024856103224bea07ec133039501d60008169021e18a40c4867701fa23dc24385bb0d32154c99981c100e9154e34c85bb11ee19dc31483dd02d217742a9853129a252d23bdd25d084e3eb2243c001031250cc0c480010cee1a8c08780fd11ee0a6c1ee8169056e005c553809902d2010c02e802b016e05b4383876925fe541c3bd88e481fb00040c494330002062433b810f0c520a7414d83dd02d203f42dd86990bba14c461d86b920a2412432f87650a924d1438482011e7a00cc11b8487099641024a1c6990b7618a42ee85310d76080412685530c260a0c8cd951282bb05748264515a976153a0c4c10f0c5200040b480c5031214542dd85ad8b5a196228ac515021e000414d89430cba2a9c04c88f707ba05a42cf853514ce03aca034943857202641ee8169154e010c02e82110e3614f45334873818a0174108940f0e3605b44554515821e18a439185148b5b0f7415c85dd1289145600080c5021e18a40c4829b053a41344ad8001018a21cc10585ad053a0a6c0b48249206a4104020865d0eca20c428a90510e32250c20c88352086246436686d50d56135c8248e711fed21ce14e829b10e6256e79e8957884e4102439c29b053a21ca0c4c1890589253e92d8fb1083649524a2c60d127719ac2a346218f1630ea087c287053600049f491c5021e4dfc62c91c7082e26ca087c10f0001080e519865a821f28cc0c4946080eb52d429885d90da2197a000c203021e000403a8f1d0c420a24151912b1c262eac5e886312762455c2c885890c2609548a44621821e01d478e8203000237dc8a3828d22422eac5e885910b1218c49d8861304aa04b67b88f25227901d6101810f000224eca7e89b30c4204b4144807504aa003420b9124825b043c49d94fd0c4226cc09684251ee104b6087893b29fa188410189b300020954006812c9277043c49d8298928316ec21e8298926b32dc1648c3e8407043c1018941126a0a8c9f24935821e250449a913c9283043c1018f1d12820a24151912b17a216445d587f122ea4f248b69323083a45824a0c10f04063c748a3828d22422f442c88bab0fe245149e49143264624fe20e913e87c70a24151912a8407) (ReplayFast.packedGroup 6 0x14d406d951b0aa205e40d1870701062c644718a07112e43f414f8c7909a62afa2a8c1b128c202649cd84f380fe02da1ccceb71e6a109c27c952927c90d563d4829f0cf105462c48d8c80d3135c26a929e802f005c12c806901020824103865d055e03dc1aa80010f220f743c387c728c206dc06283c102a2072a00bc37700d209240d88001002e13ca0a8c507073101a612d820904c205441ee80010aa201a229cd3e918b214e2034c65d0f0e01a22a8c2b90d02377c29cc7a9050e00920a8c001036251840a8937a89e72424160448791fe1ef43e0807900fe031415780f707ba4d9429a85d52a361b0a1ccc3dd056e06dc50f81cb06cb0084099434da2520a2c80a42a38396147c33081330543546c27942898f8e0e9c35d8710836f0e540508a1e82e307040e2836517024e920a8c01711ed01d63c387910f8d01a6397873f0f8d005e1e0865c8003000400b848700d201d42df93a72742004454a881d050209f43188c5507b2434203ac4870d3e01a42438001002e51249e38075008e07c41b885892a260a041a6407580d2121c000801700ea05440b8895680eb01a42438001002e01d44b7817197a204b62c493a080d3121c000801707ba01a42df8da7274e4e840078a95051219dc0db94e927f60a840968171127d0a86000801700d216fc9d0848707ba2a541448677036e4e9c00794e927f6369c15182a120be54447a641b7a74e01342df8169284250bc2ee83990e621f5c3828c6f036e0c7c0b186310e8e1afc3b14289802e000403485bf274218442ee881e80d3000400b8289096e01a424389570002005c14484b729d201a49d08587000a0b1403181128513000400b828907ba011ca18899f03e2031410988f30a5a162400287a701420a0c0b6871a8513000400b816900ca4dea034c001002e01a414484b7808e07c400288fe851301a4a7482a3090e000400b896f0cf24e842c3800500c60b12034c2a105460a241ee84870002005c03480472862267c00681f1042623cc29693bb29561624002809710e63632034c2a3090e000400b816912de19e402593a1069a01a498887f50b1202646c685512ba600ac186816d038604a2243c017000210162e18c1e873350841b0942e869b21dc14482a312c901d614482a322c5015e1ee853d0a59005e02b80170c1606c403a89ea85d748d4212924882e3106c0b841b782d2150c243405780ea000400b8251048e369c0f6834d00ae06dc2d6933f11c20bac4828a9485d74cfc15182a1203e3d3429c830120620ca464182c9185506de02b80750002005c6d382eb0b22176c5e88399036e256c20d8944873300046d3828905460e620dbc1b7238d0bae202801700ae01d425b8bab05d512de0008da712b63bbc212894485d7000400b8da7031607b4175860c880b0a8c144805700ea000400b8da7080a2eac8c444058002005c0f6860d05460a2403a8001002e369c8c48001002e369c0c582eb80ae2f4414cc63121a1015e0008017048e369c0f6816929d223fc55780c50f821ef40d8867f0cf6157441580571b1a03420b8d25f054a410a096d259054a410202bc0c502e204b417581bf0d86015c27e840c80eb01d400080171b4e03620a1cf3b206e106c81c407580ea000400b82471b4e05a414c834d29fa15e43008bdb29a2062c6e684b70156104457c8143056210144a7477b97b618f610280b6896f07ac0f6809b0c4e38c4a2e81770a6212dc32f45798002005c6d381ed03162b7437485910c4a4344616418b8392035a0b2ca790cb2034c42b40758002005c6d380750c021a6434b860b048e0a64a7e834d051209440f581ed290605a406b947d039203042be8063016e04040818165176625ac0c587bb10662a74a5d863d02e613fc5a28425128108067c291bf084a46ea0aec0d703922c1a03ac001002e369ca68834d048e0a64a7e865d157a51cc100401780ea005c0ae877b069a1a7c2bc490592be24d22bcca950fe215e449a46d1837e167c3d7415d80ea0a8c00b82a1210241e4211905e813b29e432f4075802e01d404e8905125e0574211828b239119ce59483ab1935027600b828900ea0a8481590270846408a03ac96101020004122824f0ef618a413f857729f6028403a809d00420064ac581ed087a19cc0e5865f02661c2c368496f85460a844ba4961802e0362497d04105164712482d04d0516472a2afc7b90f8a1a720dbc28d24bd005e00b81b70ef600044bb855f10ef3bbc4b08423128905464ad894502a2109c4b74821884e3a7a00bc1b7000207b40b489770d6621dc4108017125e4c8c31380aa90ef06dc359897700f2000412781ed120a21dc0d886b32792566c99146b38d662edc933841924b50b3e167812092ef2a9c0dbc97705460a243bd8001036e157c4b2d1f529b23bba2afc07902d202645e8827d0c62167c4b241b792ee157c15182890ef6000412f94d105ea06dc7c991f508523bba41fc83f01fd25f63e987a092ef00040f6816912ee20844bcc1b118390e960b4859f074925de3bd94fd069a00040f586e90cba189477e9473016e025c1004971a3be47b243bc87700522e5450493c92645157e2af8001048a090c151877b03d605a40f980b112ee19e68c991911f8e10647e845a3848607b471a87f518b201a49a4870f0b4619e404a82e502ed157e000824503da))) (q (ReplayFast.packedGroup 6 0x1e1c32a8653281a1f1c29e821d2a16102a28dc0d900020024077950b0d3e0f042c68a8529fa232c10e835d04c2012c456851b0c4a0e9a2c6cb0b04b5069e1e68e6507c903be0778001078e19741dc81a707ae002499f87af114a5782227c44f0db64202227c28b054a47d220ac3f9112e1a3c349828723e90e660338412834f00040d388a501dd069e07783d7034d0d8e5358a7a850b4bec10a41a786aa00242278b07050e16445e88aa881df069c0048285267e51241b181d700022a141ae81ed04be0d0c9a4820d041e14f420980db01de0a2c314802486c7069c00482852892096c130839906c619720d3c009050a51240d3840b8816002400083c1060e097c71a80db01de0a2ca508024834f0024a248285081600040d380ef1c6a2c2a0d3d46b26ce170c3fb8313034e0f3454285948817002412d8e350f520a7406d4285850a105400494491b560d742d1825e850b00041428415001251240258b0b001200040f98e350162102c398809917a209f42c8839518b9102e0f980b10f0e1e4428d840a882b0024a24825b04c20d7420a436386c6000220ac0091c6a0d5600487a906aa0a1ca7e8024850b0024a248001082a2a14183825f050a4d244a64285801251240008415060e097c32e804b03ae002471a80010e6202645e886bf050a15e62c88532882b0024a24826106ba0024a24825b0cba38d41aa43638f0e1e441b1440ba81a317200bc01719950dae59482c9161d0d8e0f980b106720dac0d887c6859b215414f94a6856f1e2415b42859c66051c2c88c5c802f0b246214009802e0a1400482af01ee518455787c10f6e1ef40d8867f0cf604bc7594285859a0024a308aaf000a19ec32d8284859b00249f4937f18b2005c14282cd28a20b76012828b01b50b36004840a850b00249f48c590e6109de29e87c6825f0d8441587428037006400d40ef903e036e3b18b7f084e2bf2064c51100ce103a004c2c3001101965e38057854a0a7c09740098012032407740098192005c00080c5059a002402b80d100fa0d8c06d40578012032415780f70002026402b866d016e542c2c68049009609dc421806484ef03141ee800129d24ef41629325082a0d5202bc2af01ee066405a805680cb005c98882af01ee019406483548013031400480d482670b741a3400981320024062800115da026400b8009016a0abc07b83dd018a00040cc81cb0a8255bc2c88ae4801300249e140dba7de0d1a004c0db2a1604cc42b80db00020f0400b8099016e010c6d58a7527de0022099c0010866026400b80c507ba04cc3e78777050904ce00b800114ea086c2c884aa81b7005c06480db059a016c47240db80020f341cb839504ee09e41c980c501920f7433680b72a16012c02180490266072c2bc870506c20d0410980da8af304c400b8a750fea0d52099c017018a0abc07b83dd039604cc43882c514ea1f04002867f0aba20ac2bc4871802e4c441aa48578e0a0d84014481f854a19e23c9c7cf18dd0cde19b81ca867b19dc15780f707ba1f5c33587c68193005c3c980010782287c0648019036e1e1c3c883dd01a624243e3940d04360cf40e54793956619723bbd40d043504be097900e8ec7414c82e84211e7d1cfe7a291228e17404414591248aa3134c2624539898a135c8d7440b8a724dfa0c8c6250eb614c200dc00f003505c6a5d870b0a6104be80884192029005e5598017025e102c2a882af01ee000418982fb03da07ac0c882c10f4e082c0b88731804a0a3433c440b855e03dc122840b058104bea96812e8523443486f84271ecd04be00b82af01ee07b40c88291025d1cbe26684d720f91c3635c8b768a6f3fe480284cb1ffd0ade3c987c6825f005c09781ed055e03dc000830704be064415b83cb0a6e0342384ca0d21e51aee7fc900308b63fea29bc1eb12190a861a78c7a825f005c15780f703da06440978291848a23fa097c2af01ee000400b830703da064412f82b7025e03440f58df326d904be0008017060e097c15b80d10002005c183825f056e082415780f7062a07b40c881eb062615441ee8df302ee0a4415080010d7e0c1c18a82b706260f741d4812f0fea546c38486bb0cf2333c32285368d771ddc35d4709956e2b9c33c412f855e03dc1ee812f03951b0ea7f88708d7f0e540cc83cc8d771aec35f84d309aa48da35fd23109ae493235dd0c3218a13448634681a06e0a2c8dd4611a3820a2c81e45d58bbe10422d6c5ad21ba3d9420d90e88b5b16b421384191eb516b67ac842121a5154600b85c3055e03dc0c8855128c116561d383c11709154600b85c3087914f638687090a610d8e15780f707ba09dc1ca827b8a7a072a0feca8f03f9020e31787c6802f0b0c9cd80790102031415780f707ba020c2d68259040e005c2ce81cb04f60084288813284f74e6c15780f7010615442d68259057203141ee85950001005e00b939b010615442d682590572082c15780f707ba00042ea827b04ee0f341b1893a8bab031415780f707ba165629a8c4901c60634190859511b513e627c95408b5b0ddc04145798a021b0a2a8c2af01ee102ca3040db855e03dc1c9827910560c82041d39b0102005c0d888ff0416081c5f480831d6e2a4447186931541020e0d888ff040e4e6c1058be928c2005c51280790102031410f82af01ee0f7400080990ac2) (q (ReplayFast.packedGroup 6 0x1cec0b2817f126a0fdc28b80168287019409082ed0011048609093c30242050caf087f100ca0c720a1c065126a048400485bf1b4e091c6bc81430c06016c1a388f5273243420a1c0091b4e4cfc2df8001060e238430682cf0bb6050a090c06501ee00240b3824d024223fc002855d094a121a090c1670012369c03280010242080439d82870a2e15d400b81a306d613640c84287ab1e0a1a100c16700ca24d40048255049a369c0d8820109b61dd45e885ed07f2222c1454167a736059a146c43301322a2c868428788662eac8684167801201940b38935031653445ed8dcd1b364fec143828b8932127c661427b8686069e17183cc82cf019407b80090002091c17d81670e76069c0d1857482cf000400485bf009609ec17d830701ee06c414582cf0002012c13d830702cd0a2e19f83410a821eec29e809b0c6909ee04c94972ae909e615c825683fb0b341cb813d03f9069e0c594d1034e1ef45d888c08403019400481b109b623fc5e882cf072d07ee387859a834f182439586030a8e43441e6875b0ebe1ac20c8c0f903f9059e100828d05d63ea2032c00100ca0cc40b380650012182c0d886070c02000458a828b0d3209e428f94a311b207ec0d381910b3e534213cc6992a1619b458a860704f2528c0fd896b0a0e204213cc6992a162c5430386010316534413c88ff04ae53f4179827b0a350a2e004860b051306c44f542879f060a7c3a6427b8dd614520c8c1910782148c28d82e3051109e634c86070c0209e40d385490a2909e60c8934509ce1c3c10e827927d5059e03280090002369c025818b17b6528c0d1863c80cb019406c414382860a9491a8fa9083648f2032c0090c1606c44f580090c1606c412688ff00f2369c00089b700b606dc9fd8063850e0d5420b852480af033c0218167016609ea004c06300ae0024032828b0e3a5122145c0650fba14740d886a280cb015c03180650012010c000951326da0a2ca7194488517000403280630086015ca89936d294505de9a887ae80cb019402b800902ee512438e806282ef0a2c34f406580c6015c1458177001a01920bbc06300ae544c0048001060e131c02381f10b120014140817727a651220bbc28b089e018c02b800d00120f9434e87d702ee24ca145c28b00ae018c5dc800d001200040a782dd036f53ec0db958b28510a2e02b800900c600345dc951329f60b720bbc29d0e320a2a02bc05712f20ddc0bb420f88a241b20bbc057100a002403180790fae05dc12c820f03e602c439487d70dca1b64371809d095905de02b80630002093c18a87791245015e031808105be015c15b81772a1e018c03f87d90aea26dc28b82a30a2203dc0048001062a0bec189874311621bfc76f831d868e24d216fc0570fb200049b38574859329e432c40f781ee0b2450942b780020adc18a805700c6010c3ec857502ee1d0c3dd81a328be1de4402936703da19aca978634856f0004004806300ae543c0bb88050fb215d49b381a30a2e01e412c8579082a083c18b81fd0242332c07c8b28841f50fc3a18705043905de1bb805780c6020415b93d3056e2014031807f02ee102c0008057048a0bec189805b00c600244db833f11620c7458c84fd1051015e00481770816087c0008a912bc23adc12c82cf0fe2083c66f85f30e3213dc16f851f0fea13e402b8347098621248ae42b782ee102c000830706de0a8e00495e1126a1fc41a3426d8c620d32107c5f5269905de031808104da05dc0318079081606c40048001078e10ac3e9820f012a0f6c3df831d0a6509b60538001060e09b4031800102ee06c4107c42b0fa629fc10285750a3e141c15b417780c6083c12793d302ee0004107831500c6075c0678079008606c41d380b30332068c2ba87b90e0e1da415143a783da0bec12281d7019e0f34a2f93c90c2105de031820f00f20024000809904fa10b40bb420f877e4f4c20583bf0012018c40282590af20e5c0f980b1019e01e40218001063a083c3b483cd0aa60b8c2cf83a70ebe1d6c29886ef0a3d15e60f980b1019e010c3688bd1013215e21dfc36f00c6092406780790086102c000835d06160bcc2d1841514260efc732859d0166068c2ba87b90a8a0a8a1dfc0630816105450980cf036200041df945f2792171c308c3d90b3e072c1d387bb0ebe1d6c29888f10bd117563b091728b470024031800103b6026413e8535085b0efc33642dd85ba0d5420c8286851710b42d1841921060a2c8fb45a3a3ba0a2c830442da0ce0a2c8f2429d8d02184420c9039051646f2143c70b050e0a74812426584ca10b4436915e8b2b1f5432e4533963217547418e8b084605fa205c0010cba1e6c3c88574872f0e5c8e1828722750e5e14f956681d705b40e580eb074d0d9600c836486ab1cfc143829d20450d361cb827e85bb0d34143829d205503be1d383cc80c703bc34f840b00020efc1e5947d00120d5499f8d7901a21ebc465806305b90d56000840b079603bc00480b3016a0664465864706aa0bec1838b9104be07cc29980b1038a030c9bb87b50b290d56000840b0796232c0ce8199014e51f4027886706a916563518c5f0e3d102e077869f01b203bc205858d8fa2034c351440baa16102c465945128fa10441aa451b834e232c0c883a68817000400480ef0b1a07cc0ec851b0162069c3e880d30d3a) (ReplayFast.packedGroup 6 0x4fac06280d10d4a043c10d803c846f0cc405b403d944a1ea42d68679047208dc01e8fc51fae07a422d87fc843719dc9f5821b11960ba447b4235813a087c2f08c1c813b007c10f809d0a1d05b6a28816c8437086c179950a825f4e8c9d3933f025d08861108237046a3df20b6d33f172204be026815a803f002403e8077043e007c097828710ca315462293eb018a05b44554287803e087c1518c1c825f087c00f82a32abe002403e80770fae149c2ff8865188a23cc9f5852d18de18c40b6401f825e0024143807703ea0b5c9fd83e51b4e00041a682fb11be0c7400f434d8012053c10f8287069722cc1a285bb11d10c7620b91330442460216bc21f001a39aa143c12f063907d628e8008825f0564004401f917622fa004c12f01a6087c00f812f0fa200241ed86a30d424c4c2598c550a7a1e74a51412f800202e4097412989be13b4094412f983a087c00f8c5500e227aa05ac0b3016a00aa04ec69f28a2036200fc01f01a6002438283db003e254409785ff0c0a12fc49d401f8fae087c004812f013a17fc9ba944b025e00240fa8bdb0e82007a0fac21f001204bc04e87d70d424dd43829513003a2d8c3a0834510d6195a04ec6050e0a1f5c1ed809c825f002442b8009050e002438287d707b629e44658647025d002610f80010012206416b81b115661f744f58c5f08024fd460f81f507ae0644a5941f5843e2f4c1bf8bc103ea0d3445f42d792f200263eb833700121d049c94009843e0cdc3028c1f001250cc0008a8717822f4c1a581f505ae1d0445f8f7d001a0d3646f84172301058ea898eb30eae287a004c7d703b21fbc9f58677186a28cca27931302c6002219bc7d7045d0c7610f831d0d3d0cc62c3858918a255bca838282863b101449642f3a7d60314a198c512ade541c50f422f800202e4351422381620bcc11782231abd0bf620f914a85f72dc45fc42f3816235a41128df485d72fe41a88a8680531a6c380802885bf02c4a0642dd8bbe0e6216bcde9150d0b3e94693dd20b50b364b594a285931bdc33042bd82d20b5c0d442b78b821bc2152c46d08a6119482a40fda7a203f2151c67716c5058e335816281df067407742a195b60a84214842524650a867d184231f4d03be17e80ee853f4ad4948841925c90a768d58b65233d0a368cc845b23490a2e1e682f30ba90a2614b9022850f0d8425f827f8fae1d54aa8869d0e8619c4415406780ce14140e5427b8e7a31a446842778b0e56ba136c27f04fa162400881f082db0284141828102da19dc38d425d87620eac64f42038fa21e7a100c6530caa150c13b41fd8afa03420dbcab70542322a0b3c5952725059629e948480e316ec32f4063a52651bc86b4061968a10945a2841f24fa434c2679274802f02849b740098506311c2ee8c50800b135c12e40018012000400b8063000a01840388203289101c61eb953d0fb61cb40fe40618b76204ca0b879114ea0f5c0384005800a031403080d4800b018400481671b4e57840b28063002e0004a24826d07ae54f400293b082cf01849bd80611af20594031801700120004a24953d01a20c1c39680c12bc220741ef41658012018c00b861480c72acc03080170012000403182890a3a0a243eb80090c0a018400b816480c716ec06c89b7183e00340db806282cb03643508c1f2a262074501407182ce204a030c16500c20dc4038406180e2002400b8001040251243a083dd036214bc53a94611b1a17743288433072a0e4c030420394661c8a0b2c0010012005c0388165040608043a081b10a5e51846f984aa84070594161820102ca01c4004801700021d0406283dd036229d41bf94610d7e0cda100cab302c907f653c872282cb01c4004874102c906262dd82c882cb005c0b286150011059e49893ae82cb01c40048017000205940b3872d0bfe1a5c34c85bb2746029c1b983090886013c2a3809c82cf0004198816707ae00240b28699002e0644000416782ca01c400083090401059614480710e820022038c00900e2005c480407182ca03141ee801708860024000818902ce02cc0cc80b500e20b14a19800480e3177497d8070831303142dd8a330dba0b14a30942108660cf40c4416782ca03141ee8017001200040b38615000a0b141469460800b00142034167a86619dc2ee890d2a16010c10d937517b61ed43e8827a82cb005ca248165000200240b3851d0d324e8c0538191094e062a0b3c1650a3a005c144944882cb00040b2819d002e512426c84ed294505960b280090b76005ca2486970d32000422193a3014e013c0c885ff02ce24ec32f41678002002400b94490d32064434b862521a1059600b800102ca066437e8009002e4e8c0538001009e059c5e8828718a9059e00493a303fa4f440b3416582ca080600485bb002e512434b869908864e8c0538001009e06442ff82010ca624ea100c5bb0d2e0f3432f875f21a106462dd8c550c2624c432f4165aa16005c37e816502cf00249d1821103f9059600b894b0011052e06780e30a6904267cf920f0836482200bc01706de04220a1c5b50b720af48bb41218b124cba084d3d3002d03de024814b0c79005e00b808101ee0362080c109020103de00b800106ea02045ed818b040a035c222948e80cb29e432d4017824200242dd80650406019409080090b7603dc0a186030e56))))) (q (q (q (ReplayFast.packedGroup 6 0x118493f4071882e43a2022c8291c4619f49e4403d80022a6200ec54700ea05a200dc6e10a8d004e90f80b9003500360048013008e267c00693d305ad004e0068009007a54f490f82cd02a604cc4cf804502a6003401e953d0026544c00e800900e213eca3083dd04260a6c624833682a7031401e800d00120cd451982c528c21c8c32e885702c500f6004800d059a00f40a993d3243d054e16180c500b60cc201ec0b92a2619745b98a75243e267c5199461008a196c1388282801b0034023899f060e00249e282d6801b00240068373243e00341b080132a260f740a980d30dc61f3c38d801b11fe5184022803d0eed0c0626e901a82a700341b081530026544c16680b90e36006c47f9461008a1794a0785910506542402d87d90d4a3acc9be8477007a1b9c2b5400d801218540a980012a260b34006831d07ae0d6caae80b9278a1f8402d8309078a0d1c225862f0b2216643e387110a160c041b18ae906862f245a9431d801a002490f400d82a60034166800905860c720a9c15306e60d84004823901a6487c47f816328c10d0e24f8499174d054e5dc8009123a0024a89815306fd09a6a1d8dc709a64bd20a9c0b9243e29d41a1801b28c228cc0a9801704d10d0e05c921f0cba518451995b305050cde3ec8c6e866b188c36e80d314e21de218ec0b9243e0c74a304331800202e490f816d1e021e9a18ed4ff11c909c62e08270859f28a4167430193c225a423a88d285e705041c742eb91ea1f1a174c0d30f3909a632e83db0bca09a2166c2cd05bf4f4c11a42d3817223fa038c0b9243e1c6c1ee946111fe0114a078591050609c40c68c4900e1069e19281a706410b3616982cc807b18c4624803d05050b5e25b921e85a70dcc11a42d180be31d2167c38f02825622166c00100120a9490f835b17aa30145448bc318062e4c5a742a5858608d20b1d40f172a1f3c0b142a3943e5182143c55d058909de95284d5253909a619a80658b821e2c032423980121972087c53d021d08de2cc88b8846b00045f6422f80120db2115c35d0e91088e0b484bc8443002456e421b89ae3042107c0012b090806390854a83eb000416840938002024a0c9c1f305bd06461ea826882eb00040ba417389c2386a05cc001017105c61c182d282db0bac5a6416ba69e4d5a0abc15708ce28b20abd24508a24922097c019259641d422e928c80330a9400c412582ae192208ec4c90aa24a6a087cbb50cad02ee22d9242815b0de4a5e935c813b05a42be407187360c6a02cc2b10f4500f61cd83228073118c01c402980523d0c22d8f4c805311d422e8fd8803f46bc29c942d0989006616793dd041d002600c810f0012020435480d70182030c080948e801300641f280090002007c014805900e21ec45a6860101a6267401e4071803e05ac02c810f0c0200a400f80190d2e528c46c879b013a04ac28f816900e23a0c0bf84171cfd01c632a87d10a9e150ca5d40598b1a007a014c01f00320f940048001169a182c4028029100a1f442af95510eaa21644a88758803f2acc00f812500320f9400094a30fba304c02c812b00e22a7428f85592a8e2a1c5e08bef16be2fcc5818bf5015a0f5405f866f090604740e688b680e30f6c3ee87750e1e4d2428581f903b21774a2589550d82181c3a3854d0f8d01663ee8c13003e049400c83e50012000434287b1025604bc91c80b913d601c44658629237e02ec8c28059043904be3ee8c1300320f94000954682574fec931948281770ac405d4125866e182c087c001001200641f28b4c815705c43e3405983e602c402e94d125f5006600c8059049609241ae8dab273638d202cc01915661f74a2585dd045d006600c88b500b10276055805b28fa3064a2f4059803200240008375169900f61ed87d104021a8200cc01f003200f412a83770c0e034c3e8818b02d6036432994a311b2159c4b5851f162a139a01ed50d2b260d840008009131a31541ed80d30fa205ac989853d0599006600c835b06ba00240008b4c803350cc00f801906ee0dbc303860104aa0364a688bdb031600f4a5187dd28fa08140d889eb17ba01c41e7896b0e22189427f850b06b100f606c818b17b653443038601286600046e6947d160e528c3ee8a9d2a0a20cc29f819f034605a405a812b0a9a14c40b989eb12d618a431284ff2a0600f45e08bed17de2fd423c8be4807b01846044019801200045a387410031007e00080b918390066004800106fe0064a868c1716a10066000800914d22d2408d83d516b20dfc37c880d2a1a55c45a58b5b15d21d2c3e481cd02be09a2004c21f0012007c01e8059025e088c04e85dd00322f84087877d28d5043e47992fb0a5a086204ec01f00b2087c004803d025e0f940fa8001013a0bec092834a813b08847b7822b2221006601e81f5003e087c62293f5001e006406193eb01a202dc198942080b300241af803d003e087c02c93a301b1016602c8001017227aa02cc01f007a036434b81f5043e1a642408bdb00120814a6894271c0a176462a85bb0322064c038896b0f0206a4191866d287100f600f8009043e027401e805902da043caa8812517c20c041a1403d813a002401e835f021f087c00f810f27d619dc06280d1274237cc0258236821f085c13b8214807b00241af809d03e602c400f947d043e00043429311046a) (q (ReplayFast.packedGroup 6 0xc2417b800104b64cfca35821f275a4dec0688c59028e036c01286790f520dfc08985d30ee2105a07ac169020a04440fe404980c203d40b4804917b6035c4b6863c81eb0c24030c0f50e8203d400482ed01ea050c030933f28d600240e584db12c64f140cc406186de03d4128816128fa050c0b4835d064653445ed812b1b9a08d40dc80b50aca03cc03e8061080106e69cd800909b651f4391812b17a2000446a85eb069219b417582f10ad6142c5fc939b28fa002411a808317ee2fcc14687cd037205f45d982b1178905860a180f529a206a43368bdb29a2002426d88d5005a51f42ba812b272e1ed43d9853b02c20fe49f9416187f2147a0a1c36f02860f2c0418197046a00040048a7f28fa01f41468bc8828703d40a1836f046a00241bb84db02c203444b18346828703d45ed94d100120ddc26d816106de092c128821f000202e411a88ff17a2088c16281a31b3604ac4b1828d0285088e1bb836f0002092c05c88ff0012136c5e8823505164e349e48222851b574424c8c0c8287050c000914d03c620bc41d828c84470dbc1d480090516088a146cf8317660a3415884070c7611c493943698132533a01cc03920ed0cae1ce9204807345ac01c92e481eb4e6c07a825b06a636aa009c0130f5e004ca8342eb8fa650e43cf4273805a0024573802d00120baa111cbfb17ee2fbc581946717e9071e3de843328c106e62fa94e70f9a05f45eb41a192c606661a3823482af2fbc59083ab192503d606c80f5060e534402580090ef606a42b3865c81eb036402581d7060e0bd407a94d117b61dec0d48dcd090602d207ac2f517b653440eb80d9060e0dbc0cc8dcd016a03d40d480b906d236ac2b9815683330024000807d0106065c07c90fd17ed065e0008b0282b714045bb410186562fea041c001005a2a1a040cf39119e3e7a03ec00117e101de0418962805b0404083802d016207cc1eb82cd005a071c1ba847a80af134487c402d8202056c03b80cf00ae05a40cc802c80ef056c0aa800902b6020403b810100fa088c1e2839101a9056e080810702b606e204ec1a1013a065a0dcd48f01ad06be418959d0371051e0a382730f5d053e2ef8412805300a4225403980724b32080c51d02020564040800927a60e44080808102b2002430a800106aa4f4c28981550a3203540a78bf1098e307c1c9858b0cda500a0a7c0d5014e04040aa814f00fa11ba0a9c00902a504060ad810101ae062c5ed948f009218f20adc371035e1192080c10102b64f4c230415b82020dc4230410181a2030c060933f06ea056c35481008287050c9d5401d8d060072241c4df01e912062bf8481254a16bc95144818b4e16a495344798836438a23bc5af0c9e4d3c9a3439d873a3e742118f98873b10a42129206808b388c0228597073911be027863c88db012c05b440d881a554a1aacf210e4a0d52138c7bb0f6609c2235c4a117e50a161eb946b26f60a12232c0092736487a230c00909610a26144905e88a73fc42388fea86f73f1c1bd8fbc889f11c422d90ee88973f1c7de84631e7d110e0c9821c845b2c9c6624007845a001a17ec2fd0e990aae004865a850f1c841434039855600e2115c721045510b614b881485a3056416840a38c5a028a073c1dd01cd105e2d985a4882b0f6c3b4427b850609ea207c6650cce20b2206c62915e25282085c7d30ab6042a15dc9fb0fe1028e15d8146813f028c04f86b688171f3434a4407a59645a48f592e3127a43e2202c255073110061fb806280e34d1c59f842300e10e6e0ac837700190e660ac800c819b033471a41ef87320e6c21184251fdd03369f481ee8197300406580cd081d080686b90fb084e3d7a0f7c20118b2161c0f743f98a1613021efc25116f50efe3c0878b18150b2608682c886a70d4c3764201a7d231641008bd9057d06960e081a4874f07cc058439b9f9210a49524399a5ce4a4c2138fe0832f065c0e543978bb21e720abc4fd02ad0e56413895507420e7c35e957e801f003c46240a38c4e028a1c9cb97252e440c26590dc86ff51b45bc927d08424a921bcc5370e5e2e6c830437388ce115492942fd86e60bf47b94373882e10947ba436d869e31fa1b5c4171eb50d8e92a926108b649a21b0c4171fa50d7e05282ce86b32c6c532834f1655027e04f81ca81770d7c1ac847101750d7e91a924b08b249121acd23108be48b20abc6b9097105360ab9235029a48ba026c04d17210bee17d8b4c86ab17e4612434d8eda2d5a136c3b904d90d0e62c8342866b076c19a882a8697381429843458a7a0d121a1c775081a12d42f18344868314f41a0433787720b0caba42eb85d62b3a19ac62d0c621c9a198c0e314ed0c7636a857b0d9d0bae3208ad285af03140a3412fa9964cc203ac4ed0ae9010e4ac84a308d64a7c237905a80330064097804300e906760ce905b030a3fe20cec1870302436a021c4731739004e0df81a4801b002400683d7002500360ce800d0086538c108848527a106760048013801a004c108401582d2067400a42cd80120b4c90f42c58332072a14dc3db14c653ba08ec67317ed0196032865c803f007c26284d502390a0e3e187b90e8509de35d870908c611d486a42718b8229e44b342698f9e1d0a109d43b04d209da041c62b0105058e2d082ea82a702e4a30921e826714a425d4075a0ae) (ReplayFast.packedGroup 6 0x4882023c0112446011c02c81b9009a47ea023cda70372027402c80112446011481988cf23f6075c023800d04fe554448d811e808f004491192210b4e06e418f8685008e01640229033119e04440f8826d2416161c8db816b032d02760a380598012004491180452066233c0dc8001017201646d3824722fa23fc04e93c717d902760168fa1000201140dc91fb1cea221c09e808315020ee415880db236d0166910801124461a342d380b90002087c0229033119e06e48fd802d152602744438037027a3e84122917d11fe01648db87f1015a484a04ec001027101160089223037247ec004802d008a0274123824524423e84000868d152604f44438139a78e2fda04ec009027d0116004804b0022488c0dc91fb02720274443917d0012004491181b923f639d400080b911fe059409e8fa11b4e033c91092190d1a01145e5841d056248448db945902ed0596000802d01062a0419b81c4813b45f40048011244606e473a816503da4f1c00080b911fe2fdc04e868d236e48840d98bd10b224cba0b2c009009606e409c91fa827f06e48fd80112446012c09cd3a72442013611f816280230024008903328a2013421b82471f42072c910404d8b8608840dc804d22fa23fc20691b7013b48049e38d5a809b482c11c80112066005c90e804b078e0f2ca2e921308b208d200bc79b047100460008017001200448db85c3037247ec1109461009a0c4c443809d1b4e0914910917d05622f2c2fa8bcd2a1e2f0204ec0a71f4251ac09e9367010648742fd81830175013600880090b860884a308017236e029c0dc91fb1cea39dc7399201063e4f1c0418bf717820ac415982b522fa091c12292211f4251ac99f8691027204fc1cf809d17ca02ec1c38389075e061c9ca8bfb243a1bcc3ce4017837247ec5dc804d1f42430409e802d047a29a2008c0090c5206e48fd80010dd218a42e181d717220134008831f29f6287c624801707721cdc32c833d05f605940b641d9884a482a0e5c4272415071615891b68373482c0b78fa1084e106c91081a7242106ae294838e834f16fc1288c3c834309449d14199884e3e820cbd0c1108e10d420c8e27242105be1278398821f09241cc40458bd6097c03c8047000200b40eb85870b22065c0b78775021e0d1429e8021136e011405c85e8832f543c0134189849e003a0b7c00927a6238a0b1c0011c8d02ae055814e829316f439a84eb029217f20b0ce9b0706212c44183b4829b022c13794bd295d05263c6878318760d2a0a3c1550019050e28182dc825f314c22790db08be4352095d0b708b642ca090c25900190456abe94bd091504463ef9444820b1ee43df87a081fb1f442de87810ca61a5c310834a803707cc05881d9003503e635680dd107d03be3c987510ea61ac442b40ebab4e252206bc1c7050902ee0048b0316121f840a48ae905960b0c57f4097801a0362015c02d001a035a013c00917ed009603e808301f2065a011cbef178211ac5e9401d805a003412a93d3049a0094011805b01aa030401386030c121f643958e8f155e00240b1819914f200740c44027804603540608025005a003412a93d3049a01e4129807f0012136c307802b08ae0304557802d0012258c39188d701d5008e016800d049a009412a93d30bd601b400480cf004e228404b809b0166008c26c8a7f0a2e01d432e87b30f72000407781cb01fa08d42bb81150eea0412011c0bb0e6a02ec2de8027012e033c016800d04a62284053804f03960454059809b0046093412a93d30bd601b400484db0e46000407e877506820bfc1718235020b0a340cb83632816055c47c8bf281fb00b408240bb804e025c067802d001a094c053804f0396095419280bb01fa1f4c53f878901a61f1c86885070a3d03f6016800d04aa094c0678027012e026c05980a7009e00849e980090cba069c07e8511000204163d880eb829a08d205dc02d001a0954129824d004a009c450809b0166498c9e9821f001215d43f987d90cba069c00080bb17d9009e016800d04aa094c00480270a6a077430785170e6a00541904027805a003412980eb04aa009c39a8e4b005a13cc0064027805a0034129807901d6009c03f80b7019e029c0168565033e147c027854481d710ac082802d001a095412680cf0536009c01293d300f2094c03f821f001215d43d987b90fb203ac0718a632a36136c0b7831b079a15142f68001271a02ec016800d04aa0b7a05dc02d001202ec8a688e3093e0444089d29124fe117c9464111893620bc41d810d256a47bc14e95790c7504362388ad0820b0024215865c804b00b40068255049a076c082810d019e094c004802507ba23fc0718a63094a0c82012c10d005a00340ed8105004200245e8881d2b1e06cc012410d805a00340ed810500424f0c747810d103a0a64140410d8012185430781050042136c9e18280820b01fc2be86170a69040e016800c813f123c24a81c5013d03d619c821681b74cfc06880c50f5d0186097834c8093030c3d6400f86ee003a012c5910241003e007800905da0124007946b267e0dbc00481cb09b60682007c061061205a4024800f020604340fe400f804a018418682f706ba0124016800901b60cec007865d2b3a034c12d946b043a1cdc15140db80c2012418480f4813b06ac081810d01390096030830d0092))) (q (ReplayFast.packedGroup 6 0x3ef47e289270c3a24441074153806e00c401f8f3e82833ce41568f9e825716bc2da925881b749ec8e780db20a5049682b818124a90416017858308ed023e0c0803701ba1ab41c186cb01fd01b62168199250d00962da80dd0d5a023a008c30702560c3c00780090022170c00f830705ea094412781890cb602c46c4817f1b0635b46b28d670c32173c1f485b502e100460048025003e0c1c17a830f0cba01b4a2893c104a206240bf8105104200442b484d700f90096012806d828201b41878124804b51441b7801f060e0c3c00481890cba04142b18024824b35e40c4401f861a007c092815302de0a420a9c16f02820494187830d031205fc49b8de482830c1c095c00f0012054c32e4125861a10140d3812521ae434c20f8f58824b069c202830d00e1007e00f80a584a200245bd407180e2109423c407186d63d7a00fc30f061a05dc092801f08ea06cc3b88001014a193448a889100e20b440c340a5814a0c3431b90fc814b1a141ef402f8b5e1b4ca218952803f00bc186801f061e05dc00081b305ea3fd40928ffd08ce04bc7f980a50c661a942128f3305a253fc1404125861a049486e90d7083a434c16884291eb10496017830705ea0c3412885bf080a1d040d38f5921a61854342942121320d7c0ba90a280af4fbc3f881410d8500be00f830f061a05dc0d98771000216bc31b82f504ee00bc2c186a70d5a1aac3278ff5216e42cc85d890f122a022c01d8895112210fc44d8521098612e427e816f024900be186802f00ae43ac2128f5d084610148784057805e0fa4186830f02ee06cc3b880010b5e187413789131222246436687130256015c0c3c201084a061a095c30f061a05dc0d98771000209bc48a88910c6e007c13b82d1080a01c2017c30d061e05dc0d98771003e00042d78ff921aa435c0f0889f08fa245486987ff005e0b447ac405785ea0c3412885bf0c2650842e488fb03a2075484b401f8342007c025830f061a05dc0d98771000216bc17a8057032604ac0ea86ad038a0264ac780fb016e00240c4858902f236341c08a7d076a2d6c4da8c2710fe18e42f741c58d5a1dc42d781c521aa428c4838383021e074c4878925065a31c20e2c45b214a187c087890f025b1a34638405780ae007c187830d02ee06cc3b880010b5e0bd40e4812d038a04bc859842702de3d520e2d09f214a071485141c980960bd418780fb090a301c2c487371b1907161f486ad03aa1dc42d7861d04de4d8c48989190be21b32097c7710b5e187c245890f021f4c9c42d810e825b42fc87890ad07062112087c6ad04e9015e183830f003e0c340d9800100ad03eeac781892741015e31b87a502ee1dc40978c06803f0c3c186817703661dc431b830705ea03ec0dc810f025a1e940e4801f072a015c34780090389015e02b90d6838b342c6568383038904b60e5830f025a076e1278110825b04b471441d9809651720e5c2f5060e06e404d844d0742043c07d830f061a05dc0d987710002072c30f842d070618dc0ec90f721b2119c3478ca70406328a0ecc1770b5e25ec552868f1ac6217a0e5c1772146429c854846709962ffa0e4c771085a071467c410f81f60c3c186800105ea42cc04d8177021e10d426890bd1c5214a4149862b11161122087d0b32172119c5ff40fb898606cc000830f061a05dc18382f50372043c21680fb0d1e429a087c30d05ea043c85f830d05ea42cc0d38405024b42d420d8f54821f0bd418381b9061e0c340bb81b300021a3407d909f0c3e31c448793271076001c84b810f1eaa109c85940fb89861dc42d786ad085a1b4c0928925124e18644618911271a193429080fb215214a40e2d0ab08e2428a092c5af024a1b4a0dcc63305e636320d9c16f061a0c1c8658307061a3d5c21390cf0836069c86641a59f560a5c7c44013834a004a075c0eb2b49067e2d988cd118620e449281e90c8a21ba0cbc0dd0d5a21320c9c1970325066606e86ad05c1065e22d8455251d064e4d692cc82b7056c1f1418b84e600b40049518829701d40a540f780ea03da086c5b10c95041e233810c80ef072403b40cd80ea1582007c009001d028608382c8801f1974050802b014222bc050822f03160f743148723001e01fc06295c10572243406a40a18cba52841e0818b014252843ab897c814303343148281014256cca5040cd805a18a4ac58281019a562c314828105d2141c1b3418b8b8210f204bc02d012d061e7b284231eb106163e9879d0ae905de0bb90fe813b16fc04e417782ee43820a9d3c102a505de21284231ed20074887416d848a040a0b5c5bb104a18341cb8b948023563c05883d907ba004472a8001121501d601687b900ea15d40cf84d880eb1ee403a4165851e1ec2090c01d019e0cc41d38120828f0614269813f807e03fc9e683fe81fb170407e83be81ef2b0c0cf80f68057031401540a3891e028c2484139a5324a9c26790de801f003c130411f8b6a1b4a056c5e5015a542c9bd41118316003a07ac1cd150d036e3b88160819b0d941b340ad8f761ed40c980f4813b091c427405984920032026d20b00b20134910405980b200747d0405983b24862026c4232431011e3828268808b1fd49a480cc802300b40238fa100b2004491180452066233c0dc91fb241601349108489218204f40008a88809b0664023c0471b4e) (q (ReplayFast.packedGroup 6 0x13400f80251f96217c440877100020eca012c013005201341c0838301024762008c0130096021c026801f006e009404280111f96218c4048d7d11cd0046009804d0052001400883810706020421391f4804b021c00f8029000a00c402680dd0022106c012805100a6216c7858fcb064e0e0c0348381010101a68f1817522f5014e26b8031100601ba012c3e901ba07543f187e9100624944308024806f004418784810026013404386ad03aa007c18692a301123f2c4318861006e01a409c806d00a6026c0108e1724f618642e683eb0b09014e00f80050062013406e81d500224a1c1f687ed00a2014c8cf81c324f501b6186830f002204e4043801f00d2130c002808508da066c036842124f501b6008830705ea008427e9287092e02441d1806c806f007c043804d002602247e5885b00220c3c2408029006e0012044c029009a00441c0838300db02048ed403780961ab401880dd1006249407f86d302f20ec408291db28ba01b2009c0110026007c02680050052021c1878481006e4a8c2149290806f25cc0c080dd09ae04fc21386de802700a4043877100220c3c2408005009a05bc00f830d002602240c082ad006e0584045821b252e084c8ec81ab2509022682e84251e19004e01480870ee200441878481009a001400f830700260224213902305120e0c30f810f030e243c638868b024902263b88181055a0b6c01b8161043613548ea91d701124744045c46302ed0226010842101b5008627e8020802700a40438771009a007c0448181055a061c1c093ef011200a40438771009a007c0c0821b055a0014009808b04861a34120808f80122d5a009c029010e1dc404482ad011e007c02681810436001402882331b720abc0bf8307061a004c05d408f803e00a40c0884111060eda045c30102ee465a044c029010e00441878481009a1ab400f800503aa0c341a4808909aa135c1bc905b035641541f6861d011623ec48880010259022e2e685cf20a6070c80d40898ee21ab401880dd03aa03e40cb86d3084e067409b8925124e36846ce885b12223c2c7e583850756022482c81ab20aa0fb430e8c71105a1a2420785cb0b9e0cba044c8c30d5a07541f784412ad614841c790550c3a31c44168689081e173c0a24087814a0c3c0b781ee805f0624004816280530294183816f154d001600f804d01ba05bc008830705ea0c3c1a4808f00523ee46b78d6b02563eac26b808904c6001479e81b9020a3ebc0bc845b027d001626b803f07d21ab406e8475005e254c002813f0ed61d9c444888f039a05ec42d89191e163f2cab1811b294a1be443d887d10f221a40de89030666021c30d81fe811305bc18380291f56023c1878fb9003e00fc02686ad0fd6135c1f48011025635ac6b780dd03aa0d247c3861f01164d1c002813f1112223c44681cd264e216c416891912223c2c7e586d32ac6046c1c6838b0ed602bc0c7808926ae387405e840f05dd02be37d881b102e21a447e85d10665022e0478307005205bc7d584671f6100a6047801f009a05bc183830f061a00a40578fc90116119c7f0408b82de0c3c1868307003e01340478029015e3f2400880dd1f2a0bd40458383052e16c409f84c3168a0e545f3408b815e06047a78f95070603740458fc902f20a5c0258108815f1ab42d78771015e00fc26b821b085a00dc08f81791e6e24ac0258891113651747c640af8d5a03747c481a5085a0e0c0cc84d5168a0b647de8fc30a52071479f4029811e007c02680dd02de004418382f5061e0c34014808b0b5e1dc4057821b02823f0c0d68152815f05e40828f4881173f247f584530b62051a014c08f003e013406e816f061e0c340148fc90b62037c7a7818108ea04fc5a281ab1fb611d4156808b015e1fec4008895122e099c086849d1fc1037e0b7830f1b1203ec08281a10b0e162416b83e328b20dfa014c08f009a05bc008801f060e0c3c18686ad0b5e1dc406f89250da6130c26b8b4502fe06ac0148151010203ec4c9858905ae056a014cfbd1e7e00a40bb40df811e01340b78011003e216c4618fcb0702020406f8f3f05b605c47e040df8ee21ab426b811f005e086c49383ab122209bc7a1838f0356148406f8f46811f01340b78011003e0c1c1878ff11f6e3f1c0478f93034e086c47387731006201c7f4885b1186223c7e5934707020204014838f0356148406f8fe4811f0c3c008816f1fe2007c7e384d7009a1ab41838fb70706023c7e58f4d10c6216c0258809124a239c08f817907620664a2e8fd8834f05e40c081051e9905c60d5802902ee3ef20a8c1051f1206940cc81d91f7905063b885af009a05bc008801f060e0bd47e184d5085a3e240d081b906f605c2084c48528ba0e7c7ed845b17cd0416025952e81030c3c0404037806e060407c408182a203ea026c16f05ea04241878011060e3e5c08281b304a2013400f8f9927460202084c1b305ea0424212841f034e480a084c1b305ea481420d81a7241904160d982f502de00440d381088103135c3b881411e72020408241b385ea05bc0d9832a838b51f422441b3873a4854213839d1f35008626f813300420a4a0c3c3571f9505de156861d01164efca5e80ae82c709040b1417584864c42012c4d70049054e26a81530ede03e48fe902f055a02ea0b8c21b01f21ab401886d31f8e) (ReplayFast.packedGroup 6 0x1ee39a800280af163c04340358f161e040848503010100863ca84eb017a0ada00bc625010d000e02b83bb07a201ec0018017077a10c426b80f70015005e2658430800710c403d83bb002e0f242d7805707a215b400183e1008200d41de802107fe222444a812d078614a426f8cf2804300d41de845b078614a42248021055100d602080e5033e1602001c07b00ae0f4400b83c9077615b40258089006a0ef407280910006002c71783c2806b100c01a85af014e0ffc4448895025a0232053c45b011b0f0c29481c48113015c1e8807b0776005c1e4808d001602441de81d7007a116c1e1809b019e040c04485348123012c2b680e51186000c49283c31602026c9b6837c811b015c1e8807b077600b400e810315860ff412783bd0d8e0fc203dc3bb002e0f242d7805707a20fec03d843108e2079c09183bd11d623bc44a888f025a0ffc0469347078600d41f0800b0136100c0eb80e90a6a040a03dc3bb09a210c202bc3bb002e0f2402b83fb0ede04ec21840578776005c1e4811f077a029c26f805707c210c403d800b01d204dc1e1813309fa0eb420c804d07f9015e1dd80170792015c218807b823e0ef426f85af014e15b42b78475268e135c0488889111e14a442987e510b6246469383f309fa144c7859563075a01ec56f40578776005c1e4811f077a137c2d78571001603a4189837d055a1dc40f083c310a604cc21883f309fa11d4097805707cd047e218803b023d01ee1a781b503761eac03d91a12a561084a7841378ae2099c40588a6823f11d42c0407b8ae215bc2044017886201ec09b801707a101ee03d83c28157223c0c1823081230f441e184310b6a135c08f407b802e0eec1e884310c4e04fc1fe81410eca04ec1fd87850f1e1e6c0b4837d0156132c03d83bd106214a40488675088d02ae3138419075a04e441a847f084e0f8420185c3175e017c05541418c4e05041fd865f17ba170c1f0807b08320eb409c8835161901ee26b84cb001601ec1de41399192039409c41418ada11a423984d10276224c4478773107223bc1be85570306002c1898b0d07c104fe31380090e4504ee2b6846908e613445d4413980420ef208fc45d0876227443a403f87a20fec2398430802f002432e801705ce38c200bc3c3086200b41dd801709a2132c26b83fb077a2b0c0054017801e0f9c11388a311de232448c88a710720eec004865d0eca00b407283bd02720fec00b8ac306fa002c01f831d12421c4c1f0811f28a2076c1fe871907e104e62b684590aa904de22e803c821b116c21c9321021904b622d8438825711d401e4037806e04aca9f807c806f00b41638037058654b45b383510012318c2fb87cd005a0034a868c6727a64f14a3e835b0772316c6178c390ae219a488e4037805a0b1c0048c4319961f342fa802b025a31fc81d94e7127207cc48f94e911fe22bc65e8663093a00dc205412d818a081c539835d045623fc15f8287003a16fc13c412b999a0b0c6324125843e185402940fd8f2e05a407e4005800a061207ec00501f9047e002816a81570014055411b800a050a064c0050191043e0028148813f001404f4109800a053a083c005035d028600280a0820b001419a40ff800a298a07dc00504e103e6002892880cb001403240e3800a0b72033c00500cd037e002863c81bb00143bb40db800a177a05ec005031902c60028a78815f00143ce40a5800a366a051c005189d027600282048123001435c408b800a3812044c0052a35021e0028726810b00140714081800a1f1a03ac0050e1901be00290d080db316404e8daa807b0a94004803d2a5a08d2029c21f0206014a034c21f0731014e2878069047e014a034c0690a1e3e04114805280d3143c11e8053802255b2028c107259e1164970404fa9fe1fc40514007a64e20ec003404d803a036201bccb1199e18fc6654031848e4e8a017cccd06da0b1a014c22d1571001674780a700ea013c00880091d1e029c03a804f2b1e000400285eb01620f740148e3b05623a0c3498bca80530f5c1ee802d000202c41ed80370f620a0c5e08303056238e2002c00500523a7c01780a700ea04ec0278e5b002200dc73c4029816207cc1ec87c500622424029805102760134014802e80a70f643e280b103e600c448483dd07ae393c0008d5880630f641ee8031014e01d4aba813b009e013600887171c7200dc71d4031806205fc0178a9e80630f5c11a400580620014026804f00a3029c017404d800a00bc00280110062029cac7813b1b4e01346e580371b9101361eb8083009a04f401b8d66809b0f5c1ee80010162356471d403787ae000405883db06522f4a018c00500ea00be00e8d78800b001418b8005005e0c4c707402f800a000405881f307b60f5c0ef830904b23a2c14182fa800b00bc053800102fe02c46f280051c1e024c41b889100623cac27a8469153e005c78c4031800a02c40f983d7059a0c2c12c40059bca00040bf83db07ae001474583151e560a0c26b87b10a322fc2017c00101620f6c1ee813b1b6a39b403a958f009e393c1588bbd06520014745402980ea013a012c4fd2b69007e00e802d01820034402853480270f4c8da4011814a001600280110026109c0bf830f005d004e0128029010e00443b88013009a05bc00f84d7043610b40bc81051551009601480870022)))) (q (q (ReplayFast.packedGroup 6 0x99403480010066281c24d8837112200f414683f7053e00844a98035032651cca2f80068043000401980510092281c2fa883d0c7e0a3497240038aea002444c8159001a06c4004857500421dfc01780010066003c1a4807d00e651cc3c2879b017600f435983a50006502a039c0510d92012201fc03f007900d6346800100672fdc01793ce80530d8c1b9926508a24962001c3f70d0a127c2fa922f0fa61c4c014879f0e8a17d424f83f70f9a1a14389928f1d5a4a4430a84050496190c10f8251277246648a78687006600d4001882f0dea31f2014d59d00524a3a031c25d0201015e3dd805680a7014c08140578f6a046a02ac2e3067d00863ca823701f60082029c1dd011501460008bfa809f170c029404980022fe200dc7cf0fea014400d8c68804f0b0c9cd802b0172021c47f8027009200043e5926f005a016400e8009260e2fda024c2c3010500de01793d2804f145c01580b911fe082406287cb0e42009c01b8511014100de01580c5004e02e447f820928c200b4390833b010a033429a80d0804f00f4157803707ee00aca8780b911fe082ca308087009204140008a07004d0126157803707ee1f6405c9461018a0024000851100ea032c031804f0519011e3e68bf6805f0dbc01540298b760152009c02b0f2a1e3c3c2805700921e6ca0280d3002600a40f58047005e31a4004865b0c4e021c0169473001e4f24046827b01aa0704a56800928e61acc0ab811d093a0004011402f815e00b400494730f2a238c3d88359020e06dc2b180a909fe141c24f802f01be1d72023c0d3015e1e143c78057005a0024032870f2b8900a62e180138f2a1e6c085856301a602bc3c2878f00ae5014007802d00120124009851f00e6140c387809f0052238a009c0d3010e1e143c780570f2a011c00940738a3e140c38786b312e205941324057801216ec56e807680931e3c3c28057009216ec03940498ac651cc3c7878516320a8406d8e232646144c2818005016219d4246865b12ba012202bc79500ae09a458c89470541015e3cd81690f0a015c34b808880af015c037408d816e0d9406f40658cba1c140328046811714d406780fe802f005c46a86d7046d02062c8858900a9010e0218aaa80ef01bc039c08b00a901862dd88a88053127401440498b8610ba019c5b3006500ae052953f009200ac039802d14d5012605287e126aa01cc34280a500c24f4c09a800d024a1f8405c8049015a02041ad93c501ae0852030c00116b202345ad808f16a61b2403b800d014a4f4c039947d16a219a45ac83490d0a12740308126811f000403b8a69001a01cc5ac87cd014a4f4c1a4868528fa2d441aa817d16a90236a8680a480e701cc000808e80e7029400080732a6202ea03bc8dd014901ce0bc80a52a7e0004004802d001a2a4c3f093d3011a03449bd80c30c2a0d54092803d015a01cc10c80772b3a560a046c009014a4f149e987e102f254fc092950b06b60232052c0090056487a049c63f007902461a3803c811b03740e382148087010c212836081131b140374087801e518202fc11104ad015e3db87c101621c8a028c7bb0e060422021d29324fa107c7e4403f80a2044a01dc0430079004e12c826100ba110a001c003002500d600181f6804b00044ce401584b6004412f4007a0ee1a3483c4003800e0094001800b8b7a176c02b400787fa001c2138430800f001c21880150806000c0058025077a1ce40ac84e109fa147a012c0890759002e04483ad0076000c02f83e102b20844188824900160fd401f9565012500561f8840307fa10c4003808900060eb41f08015001608ec41788c3007e0ef427084fd004a20a407680f10149005601d8103000613bc0aa8015024202cc0a540078862001c21383fc800f0ff4201800702da0fd2003c087007607cc003945104be00ec00185c500a6514404480b9006a16440678079075a124c2084035807602e4a2880030b8a0224001800900f2196401a83ac80a7189c155400783e6000c01d8315000e026418183c900a60b3c1e1405380021a34086400787ce0f2415881f300a6001c346885103e9021e1878002802f005c3cb808702d2163a00bc4e3172a005a043c0fd0f02021a00bc58f0b7a30b400b8530806700cc11281e4811310c40448403083200741fe4089883610c203dc5bd00af1cd402ac0090c1900fe26684a880770f44218803b02560f2201dc03b00f60ef201dc03b007e01540b480030f2a170400584f10d6a13a40468e1b0a56015c1fe407b807601541be800300160c141f9843107a215b42b780e10d5e12bc466883906320f8415387e680ab000c18b800a807f00fc01e403b87a210c401d856d00f60f2423a808907f6134c0558054811302441fe80a7075a000c04483bd09ca009427e80f1092e15cc07140a7883210c2048c00301120ef427283d1086201ec1e484750b621ad401d85bd0e6a386c3b287830f1a1e64045816906fa14c40c082ad022a05341f38633078501ee04883fd0006170404483bd00f603f40b9409181120ef421883d10ada16ac046803f07f6134c0c1819510b9023621880030b821e542728e1b0832109c1d684030e66017c27e8497021102261e884310006133425488c9111e254c1e485c101121e5401e845d052a0f0a044c431099a12a446388ed07a215b401f8c8707f5) (q (ReplayFast.packedGroup 5 0x11409e804b01ce43f2014c02b06a6005200ec037004a00040048033005601fc03c801d019e00a4a39803d047202cc20a8051093e014c31f921725ca17d40248377260e000c71a8bd3065246aa014c01d005602e403f80b7012a037c0df80cf00ce000a00fc21f0055006e00581108027011c5fc4011a6be2664972400f801200ac0078013048a004401792910172013c9e4806c80270004008928f0036002401980130bea012200dc011005600bc948800d04c2003c05c85270006017400680b90bce006c32e4013802200bc948800d07ca059a008c00f00560004004824b00660044948803d0c7e004c00f947300a201340d193c6803f0134014803d00224a44015800f049648bc1268bdb16e6062c9e3801f013a1112014c013001e00ac126824b245e020c016804d1286007a009c7f3002200ec01f809b252200040158009006600f431f800f049648bc126805103164f1c222801e8023004400487f30cb90046015800f04960024009865c801f00ac0078011003a002c02f400fa33202e4000928f001e474c16082b1001200cc2fa8bcd2a7e2f02007c02f001e4a42008c00904a2094c2df8011005210f49484011a45e466405c800123a60b04158802d1502007c1898011178100a601782470c6e00a4129824704a20264169827d151a1fe491780b9000200b45ed805500de1ec2017c637251e1a7c01a402985760242010c00117dd005e0068260802300449e3400b8e6a002c03d80810b26165c2eb810f0012007400b802100ca0c4401782f911160134a689397035200fc59687f30aea1ecc1d1803d00c600a2032c735001601ec2ee85d70b2e02042c9810f0042002430a801d009a2f6c12b804b00d60c6415e80de80431cd41858009062a16f400e8bde803f3efc09e90d68033135c038400d801200642e0865d00560444069800d28e64f24a2f805a801b00ac00c85c1022216ec2c3800c8033006432e87d30f2a15d200ccadd0cb6189c9e4802b2b3a044400e800da646000e0168dab001a0064a87803d0002002405c80270066222c24f80030a22008a001c03d00020024019849f017200b46d5800d0032543c001880500ca03bc14f863f00a100660168dab001a000c4028b19007a01fc0008009003e009c146802101061ec45e0801900ea02745fc8bef026203ac5f9402180064f4a00fc1b11115000e6d5839b000500660108dab00fe00b473080d500b6201400f80c100e600f41e78069003101d6000800901062f0401981fb17f22fbc4118bf280e700ec034c1fb05ca04a428f4021820636aa001c009004236ac32e87d3000500866d58159001a06c4445802f049e) (ReplayFast.packedGroup 3 0x8341ea80bf17f21c540758bf303f24d24a3880f317ca02d413580bb01ea057c014819105aa1d2c3a7845b101d00a608b81190fd9008e00b801d002a00642ee80310002002401980370172222c010849d0056006c0128bdf0e5601bc07c888500a2024c7c140198002002401980370172005c4458021093a0074015801500362f6c012802d1bfa23840058d45001e010c3d880230c061cac037873b0a121434051874717e2505400c4017803a00542ed815c802b007405c802b0006005462c80c7092600a4027801680530074001802b002a316406380b9012a0da471a820d006e020c0008009006627fc014930704c2))) (q (ReplayFast.packedGroup 2 0xb402d80030192104402b83430f624c1c0028b948007002c0268002801f00040048033093a016c010400b802a002c00c80310002002401980370172005c44580210cd2127400e802b003600940168083003e3514007804305fa0fa402085b7039e078c41b80230b1218240308bd1002649bc5e08f831766) (q (ReplayFast.packedGroup 1 0x134016800f000600340b78059000e225c1bb8011009220bc2fa932725ca46a401c88bd0fe247b2001c00b0002002401980b9012e036403c8e61009a) (ReplayFast.packedGroup 0 0x9c01b8001001200cc005809701b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39317 : (runProg 6 (evenMask 217) (s39317,get4 s39317 0) p39317).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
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
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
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
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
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
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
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
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h36 h72 h86 h88 h90 h98 h100 h102 h104 h108 h112
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u72 Z793 72) 79) 112)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s39317 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3380,Z6898,(R u1 Z3 1)⟩,⟨Z939,(R Z4524 u32 32),Z7587,Z939⟩,⟨Z1765,(R (R Z5384 u86 86) u102 102),Z1765,Z1765⟩,⟨Z2680,Z6202,Z2680,Z2680⟩⟩,⟨⟨(R u72 Z184 72),Z3601,Z7034,(R u72 Z184 72)⟩,⟨(R Z1072 u86 86),(R Z4937 u86 86),(R Z7742 u98 98),(R Z1072 u86 86)⟩,⟨Z1989,(R Z5603 u32 32),Z1989,Z1989⟩,⟨(R u127 Z2852 127),Z6462,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u90 Z488 90),Z3773,Z7159,(R u90 Z488 90)⟩,⟨(R u90 Z1322 90),(R Z5076 u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2219 108),(R Z5806 u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3049 127),(R Z6646 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z688,Z4164,(R Z7333 u98 98),Z688⟩,⟨Z1447,Z5255,Z1447,Z1447⟩,⟨(R u49 Z2515 49),Z6015,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3208,Z6776,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3458,Z6935,(R u65 Z28 65)⟩,⟨(R u24 Z971 24),(R Z4552 u32 32),Z7631,(R u24 Z971 24)⟩,⟨(R u36 Z1828 36),(R Z5410 u86 86),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2719 49),Z6250,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3665,Z7070,(R u65 Z237 65)⟩,⟨(R u24 Z1090 24),Z4958,(R Z7765 u98 98),(R u24 Z1090 24)⟩,⟨(R (R Z2054 u8 8) u48 48),(R Z5674 u102 102),(R (R Z2054 u8 8) u48 48),(R (R Z2054 u8 8) u48 48)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6526,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z539 79),Z3830,Z7191,(R u79 Z539 79)⟩,⟨(R u90 Z1338 90),(R Z5140 u32 32),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2295,Z5831,Z2295,Z2295⟩,⟨(R Z3095 u44 44),Z6698,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z716,(R (R Z4272 u32 32) u86 86),(R Z7361 u98 98),Z716⟩,⟨Z1495,(R Z5284 u102 102),Z1495,Z1495⟩,⟨(R u113 Z2538 113),(R Z6063 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3226,Z6817,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3503,(R Z6982 u98 98),(R u1 Z45 1)⟩,⟨(R u24 Z989 24),Z4644,Z7661,(R u24 Z989 24)⟩,⟨Z1897,(R Z5456 u32 32),Z1897,Z1897⟩,⟨Z2768,(R Z6311 u98 98),Z2768,Z2768⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3696,Z7106,(R u79 (R u72 Z328 72) 79)⟩,⟨(R Z1177 u88 88),(R Z5009 u32 32),Z7792,(R Z1177 u88 88)⟩,⟨Z2135,(R Z5727 u32 32),Z2135,Z2135⟩,⟨(R u113 Z2958 113),(R Z6563 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z587 u44 44),Z3873,Z7240,(R Z587 u44 44)⟩,⟨Z1389,Z5180,Z1389,Z1389⟩,⟨Z2353,Z5883,Z2353,Z2353⟩,⟨(R u108 Z3117 108),Z6722,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4328 u32 32),Z7431,(R u79 Z748 79)⟩,⟨(R u90 Z1533 90),(R (R Z5316 u32 32) u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2572 113),Z6102,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3257 127),(R Z6842 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3559,(R Z7000 u98 98),(R u65 Z126 65)⟩,⟨(R Z1022 u88 88),Z4732,(R Z7705 u104 104),(R Z1022 u88 88)⟩,⟨Z1933,Z5487,Z1933,Z1933⟩,⟨(R (R Z2805 u86 86) u102 102),Z6414,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z426 1),Z3735,(R Z7136 u98 98),(R u1 Z426 1)⟩,⟨(R Z1260 u26 26),Z5039,(R Z7828 u104 104),(R Z1260 u26 26)⟩,⟨(R u108 Z2165 108),(R Z5751 u32 32),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3002,Z6599,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z622 15),(R Z4078 u32 32),Z7263,(R u15 Z622 15)⟩,⟨(R u90 Z1424 90),(R Z5211 u32 32),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2384,Z5963,Z2384,Z2384⟩,⟨(R u127 Z3166 127),Z6742,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z885 u26 26),Z4442,Z7458,(R Z885 u26 26)⟩,⟨(R Z1655 u80 80),(R Z5350 u86 86),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2633 113),Z6147,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z6868 u104 104),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3418,Z6902,(R u1 Z9 1)⟩,⟨Z949,(R Z4531 u32 32),(R Z7595 u98 98),Z949⟩,⟨Z1791,(R Z5390 u86 86),Z1791,Z1791⟩,⟨Z2688,Z6210,Z2688,Z2688⟩⟩,⟨⟨(R u1 Z200 1),Z3632,(R Z7043 u98 98),(R u1 Z200 1)⟩,⟨(R u24 Z1078 24),(R (R Z4943 u86 86) u102 102),(R Z7747 u98 98),(R u24 Z1078 24)⟩,⟨Z2016,(R Z5622 u102 102),Z2016,Z2016⟩,⟨Z2870,Z6478,Z2870,Z2870⟩⟩,⟨⟨(R u90 Z499 90),Z3797,Z7168,(R u90 Z499 90)⟩,⟨(R u90 Z1326 90),(R Z5085 u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2241 u111 111),(R Z5814 u102 102),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3057 127),(R Z6651 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z692,Z4184,Z7341,Z692⟩,⟨Z1456,(R Z5260 u32 32),Z1456,Z1456⟩,⟨(R u113 Z2526 113),Z6026,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3213,(R Z6783 u98 98),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3464,Z6942,(R u65 Z32 65)⟩,⟨(R u24 Z975 24),(R Z4598 u102 102),Z7641,(R u24 Z975 24)⟩,⟨(R u36 Z1837 36),(R Z5417 u86 86),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2733 113),(R Z6266 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z267,Z3675,Z7076,Z267⟩,⟨Z1094,Z4963,(R Z7769 u104 104),Z1094⟩,⟨Z2105,Z5682,Z2105,Z2105⟩,⟨(R u49 Z2917 49),(R Z6538 u98 98),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3847,Z7199,(R u79 Z550 79)⟩,⟨Z1343,(R Z5145 u32 32),Z1343,Z1343⟩,⟨Z2326,Z5840,Z2326,Z2326⟩,⟨(R u108 Z3100 108),Z6703,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4286 u86 86),(R Z7380 u104 104),(R Z720 u80 80)⟩,⟨Z1500,Z5290,Z1500,Z1500⟩,⟨(R u49 Z2543 49),Z6071,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3233 63),Z6827,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3521,Z6986,(R u65 Z66 65)⟩,⟨Z1004,Z4666,(R Z7671 u104 104),Z1004⟩,⟨(R Z1919 u102 102),(R Z5461 u32 32),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2775,(R Z6323 u104 104),Z2775,Z2775⟩⟩,⟨⟨(R u79 Z340 79),Z3703,Z7117,(R u79 Z340 79)⟩,⟨(R u24 Z1186 24),(R Z5022 u102 102),(R Z7797 u104 104),(R u24 Z1186 24)⟩,⟨Z2143,(R Z5733 u32 32),Z2143,Z2143⟩,⟨Z2977,Z6571,Z2977,Z2977⟩⟩,⟨⟨(R Z591 u44 44),Z3878,Z7247,(R Z591 u44 44)⟩,⟨Z1394,(R Z5195 u86 86),Z1394,Z1394⟩,⟨Z2357,Z5903,Z2357,Z2357⟩,⟨(R u63 Z3127 63),Z6727,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4343,(R Z7437 u104 104),(R u79 Z754 79)⟩,⟨Z1542,(R Z5322 u86 86),Z1542,Z1542⟩,⟨Z2594,Z6118,Z2594,Z2594⟩,⟨(R u63 Z3265 63),(R Z6847 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R Z7009 u104 104),(R u65 Z130 65)⟩,⟨Z1032,(R Z4921 u86 86),(R Z7716 u104 104),Z1032⟩,⟨Z1937,Z5498,Z1937,Z1937⟩,⟨(R u63 Z2814 63),Z6426,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3741,Z7142,(R u65 Z441 65)⟩,⟨(R u90 Z1267 90),(R Z5057 u86 86),(R Z7832 u104 104),(R u90 Z1267 90)⟩,⟨Z2172,(R Z5791 u102 102),Z2172,Z2172⟩,⟨Z3008,Z6607,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z647 79),(R Z4088 u102 102),(R Z7274 u104 104),(R u79 Z647 79)⟩,⟨Z1428,Z5216,Z1428,Z1428⟩,⟨Z2393,Z5982,Z2393,Z2393⟩,⟨Z3184,Z6747,Z3184,Z3184⟩⟩,⟨⟨(R Z889 u26 26),(R Z4470 u32 32),Z7466,(R Z889 u26 26)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5356 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2645,Z6162,Z2645,Z2645⟩,⟨Z3323,Z6879,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,Z6908,(R u65 Z20 65)⟩,⟨Z960,(R Z4541 u32 32),Z7604,Z960⟩,⟨(R Z1814 u100 100),(R Z5396 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2696 u100 100),Z6225,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3639,Z7050,(R u1 Z213 1)⟩,⟨Z1082,(R Z4947 u86 86),(R (R Z7752 u98 98) u104 104),Z1082⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z5654 u32 32) u102 102),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u24 Z2877 24),Z6491,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u90 Z505 90),Z3813,Z7176,(R u90 Z505 90)⟩,⟨(R u90 Z1330 90),(R Z5093 u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z5818,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3068,Z6666,Z3068,Z3068⟩⟩,⟨⟨Z696,(R Z4210 u32 32),Z7350,Z696⟩,⟨Z1471,(R Z5265 u32 32),Z1471,Z1471⟩,⟨(R u113 Z2530 113),Z6035,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3218,Z6790,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,Z6969,(R u1 Z37 1)⟩,⟨Z979,(R Z4612 u102 102),(R Z7648 u98 98),Z979⟩,⟨Z1873,Z5441,Z1873,Z1873⟩,⟨(R u113 Z2744 113),Z6282,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3683,Z7081,(R Z273 u8 8)⟩,⟨(R u24 Z1130 24),Z4986,(R Z7776 u104 104),(R u24 Z1130 24)⟩,⟨Z2115,(R (R Z5718 u32 32) u102 102),Z2115,Z2115⟩,⟨(R u113 Z2940 113),(R (R Z6543 u98 98) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3858,Z7227,(R u79 Z557 79)⟩,⟨Z1364,(R Z5159 u102 102),Z1364,Z1364⟩,⟨Z2331,Z5854,Z2331,Z2331⟩,⟨Z3108,Z6711,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z727 15),(R Z4304 u86 86),Z7394,(R u15 Z727 15)⟩,⟨Z1520,Z5302,Z1520,Z1520⟩,⟨(R u49 Z2547 49),Z6079,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3247 63),(R Z6832 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3545,Z6991,(R u1 Z91 1)⟩,⟨Z1011,Z4688,(R Z7688 u98 98),Z1011⟩,⟨Z1925,(R Z5474 u102 102),Z1925,Z1925⟩,⟨Z2779,Z6339,Z2779,Z2779⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3710,Z7127,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u24 (R Z1205 u8 8) 24),(R Z5027 u102 102),(R Z7802 u104 104),(R u24 (R Z1205 u8 8) 24)⟩,⟨Z2153,(R Z5738 u32 32),Z2153,Z2153⟩,⟨(R Z2989 u26 26),Z6579,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u108 Z601 108),Z3882,(R Z7251 u98 98),(R u108 Z601 108)⟩,⟨Z1414,(R Z5200 u86 86),Z1414,Z1414⟩,⟨Z2367,Z5931,Z2367,Z2367⟩,⟨(R u127 Z3151 127),Z6731,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4358,(R Z7445 u98 98),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5340 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2607 49),(R Z6131 u98 98),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3292 127),Z6854,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3585,Z7015,(R u36 Z156 36)⟩,⟨Z1045,(R Z4928 u102 102),(R Z7733 u98 98),Z1045⟩,⟨Z1941,Z5508,Z1941,Z1941⟩,⟨(R u127 Z2834 127),Z6442,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3747,Z7149,(R u65 Z450 65)⟩,⟨Z1287,(R Z5062 u32 32),Z7841,Z1287⟩,⟨Z2181,(R Z5796 u102 102),Z2181,Z2181⟩,⟨Z3012,Z6623,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z658 79),(R Z4128 u86 86),Z7281,(R u79 Z658 79)⟩,⟨(R u90 Z1432 90),(R Z5238 u102 102),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5990 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3195,Z6753,Z3195,Z3195⟩⟩,⟨⟨(R Z913 u86 86),Z4488,(R Z7473 u104 104),(R Z913 u86 86)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5366 u32 32) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u36 Z2655 36),Z6174,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3327,Z6883,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,Z6916,(R u65 Z24 65)⟩,⟨Z966,(R Z4546 u32 32),(R Z7617 u104 104),Z966⟩,⟨(R u36 Z1821 36),(R Z5402 u86 86),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2700,Z6231,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z226 65),Z3654,(R Z7058 u98 98),(R u65 Z226 65)⟩,⟨Z1086,Z4953,(R Z7757 u98 98),Z1086⟩,⟨(R u36 Z2031 36),(R Z5658 u32 32),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2896,(R Z6507 u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u15 Z517 15),Z3823,Z7185,(R u15 Z517 15)⟩,⟨(R u90 Z1334 90),Z5101,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u112 (R u108 Z2281 108) 112),Z5825,(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨Z3086,Z6690,Z3086,Z3086⟩⟩,⟨⟨Z705,(R Z4255 u86 86),(R (R Z7355 u98 98) u104 104),Z705⟩,⟨Z1490,(R Z5278 u102 102),Z1490,Z1490⟩,⟨(R u113 Z2534 113),Z6054,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3222,(R Z6808 u98 98),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,Z6973,(R u1 Z41 1)⟩,⟨(R u24 Z983 24),Z4624,(R Z7653 u104 104),(R u24 Z983 24)⟩,⟨Z1892,Z5447,Z1892,Z1892⟩,⟨Z2756,Z6298,Z2756,Z2756⟩⟩,⟨⟨Z300,Z3689,(R Z7100 u104 104),Z300⟩,⟨Z1168,(R Z5004 u32 32),Z7783,Z1168⟩,⟨Z2130,(R (R Z5723 u32 32) u102 102),Z2130,Z2130⟩,⟨(R u113 Z2952 113),(R Z6555 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z573,Z3862,Z7235,Z573⟩,⟨Z1376,Z5165,Z1376,Z1376⟩,⟨(R Z2344 u111 111),Z5866,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u108 Z3113 108),Z6718,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z734 15),Z4318,Z7423,(R u15 Z734 15)⟩,⟨(R u90 Z1527 90),Z5311,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2551 49),Z6094,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3252 127),Z6838,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3551,(R Z6995 u98 98),(R u65 Z115 65)⟩,⟨(R Z1018 u88 88),Z4704,(R Z7695 u98 98),(R Z1018 u88 88)⟩,⟨Z1929,(R Z5480 u102 102),Z1929,Z1929⟩,⟨(R Z2801 u86 86),Z6402,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z3721,(R Z7131 u98 98),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨Z1247,Z5031,Z7815,Z1247⟩,⟨(R Z2158 u44 44),(R Z5744 u32 32),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u90 Z2995 90),Z6593,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u108 Z611 108),Z3886,(R Z7256 u98 98),(R u108 Z611 108)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5206 u86 86),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u112 Z2375 112),Z5954,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u127 Z3162 127),(R Z6738 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4424,(R Z7450 u98 98),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5345 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),Z6139,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z6861,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3591,(R Z7020 u104 104),(R u72 Z173 72)⟩,⟨Z1064,Z4932,(R Z7738 u98 98),Z1064⟩,⟨Z1950,Z5597,Z1950,Z1950⟩,⟨(R u127 Z2846 127),Z6450,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z472,Z3765,(R Z7154 u104 104),Z472⟩,⟨(R u90 Z1318 90),Z5070,Z7852,(R u90 Z1318 90)⟩,⟨(R Z2212 u44 44),(R Z5801 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3025 63),(R Z6631 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z671,(R Z4146 u32 32),Z7296,Z671⟩,⟨(R u90 Z1436 90),Z5246,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2510 49),(R Z6002 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3199,Z6761,Z3199,Z3199⟩⟩,⟨⟨Z926,Z4512,Z7488,Z926⟩,⟨(R u36 Z1725 36),(R (R Z5371 u32 32) u86 86),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u36 Z2666 36),(R Z6194 u98 98),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3366,(R Z6891 u98 98),Z3366,Z3366⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3412,Z6899,(R u1 Z4 1)⟩,⟨Z940,(R Z4527 u32 32),(R Z7588 u98 98),Z940⟩,⟨(R u36 Z1770 36),(R (R Z5387 u86 86) u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2682,Z6203,Z2682,Z2682⟩⟩,⟨⟨(R Z191 u100 100),Z3602,Z7035,(R Z191 u100 100)⟩,⟨(R Z1074 u86 86),(R Z4939 u86 86),(R Z7744 u98 98),(R Z1074 u86 86)⟩,⟨Z2001,(R Z5605 u32 32),Z2001,Z2001⟩,⟨Z2855,(R Z6466 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u90 Z491 90),Z3774,Z7160,(R u90 Z491 90)⟩,⟨(R u90 Z1323 90),(R (R Z5077 u32 32) u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u108 Z2223 108),(R Z5808 u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3050 127),(R Z6647 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z689,Z4168,Z7334,Z689⟩,⟨Z1452,Z5256,Z1452,Z1452⟩,⟨(R u49 Z2518 49),Z6018,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3209,Z6777,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3460,(R Z6936 u98 98),(R u65 Z29 65)⟩,⟨Z972,(R Z4592 u102 102),Z7632,Z972⟩,⟨(R u36 Z1830 36),(R Z5411 u86 86),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2727 113),(R Z6254 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3666,(R Z7072 u98 98),(R u65 Z238 65)⟩,⟨(R u24 Z1091 24),Z4959,(R Z7766 u98 98),(R u24 Z1091 24)⟩,⟨Z2083,(R Z5677 u102 102),Z2083,Z2083⟩,⟨(R (R Z2910 u88 88) u104 104),Z6530,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z543 79),Z3831,(R Z7192 u98 98),(R u79 Z543 79)⟩,⟨(R u90 Z1339 90),(R Z5141 u32 32),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2300,Z5835,Z2300,Z2300⟩,⟨(R Z3096 u44 44),Z6699,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z717,(R (R Z4280 u86 86) u102 102),(R Z7363 u104 104),Z717⟩,⟨Z1496,Z5285,Z1496,Z1496⟩,⟨(R u113 Z2540 113),Z6066,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3227,(R Z6819 u98 98),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,Z6983,(R u65 Z62 65)⟩,⟨Z998,Z4648,Z7663,Z998⟩,⟨Z1911,(R Z5457 u32 32),Z1911,Z1911⟩,⟨Z2769,Z6314,Z2769,Z2769⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3697,Z7107,(R u79 (R u72 Z331 72) 79)⟩,⟨(R Z1179 u88 88),(R Z5010 u32 32),Z7793,(R Z1179 u88 88)⟩,⟨Z2136,(R Z5729 u32 32),Z2136,Z2136⟩,⟨Z2961,(R Z6566 u98 98),Z2961,Z2961⟩⟩,⟨⟨(R Z588 u44 44),Z3874,(R Z7241 u104 104),(R Z588 u44 44)⟩,⟨Z1390,Z5184,Z1390,Z1390⟩,⟨Z2354,Z5887,Z2354,Z2354⟩,⟨Z3119,Z6723,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z749 79),(R Z4334 u102 102),Z7432,(R u79 Z749 79)⟩,⟨Z1536,(R (R Z5318 u86 86) u102 102),Z1536,Z1536⟩,⟨(R u113 Z2574 113),Z6103,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3259 127),(R Z6844 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3560,Z7006,(R u65 Z127 65)⟩,⟨Z1023,(R Z4905 u86 86),Z7709,Z1023⟩,⟨Z1934,Z5491,Z1934,Z1934⟩,⟨Z2806,Z6418,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z434 65),Z3737,(R Z7138 u104 104),(R u65 Z434 65)⟩,⟨(R u90 Z1262 90),Z5044,(R Z7829 u104 104),(R u90 Z1262 90)⟩,⟨(R u108 Z2166 108),(R Z5752 u32 32),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u90 Z3004 90),(R Z6602 u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4079 u32 32),Z7264,(R u15 Z634 15)⟩,⟨Z1425,(R Z5213 u102 102),Z1425,Z1425⟩,⟨(R u112 Z2386 112),Z5966,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3175,Z6744,Z3175,Z3175⟩⟩,⟨⟨(R Z886 u26 26),Z4444,Z7459,(R Z886 u26 26)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5351 u86 86),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2634 113),Z6154,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3317,Z6870,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3420,Z6905,(R u1 Z12 1)⟩,⟨Z950,(R Z4532 u32 32),(R Z7596 u98 98),Z950⟩,⟨Z1808,(R Z5391 u86 86),Z1808,Z1808⟩,⟨Z2691,Z6211,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z201 1),Z3633,Z7044,(R u1 Z201 1)⟩,⟨(R u24 Z1079 24),(R Z4944 u86 86),(R (R Z7748 u98 98) u104 104),(R u24 Z1079 24)⟩,⟨Z2019,(R Z5623 u102 102),Z2019,Z2019⟩,⟨Z2871,Z6482,Z2871,Z2871⟩⟩,⟨⟨(R u90 Z501 90),Z3799,Z7169,(R u90 Z501 90)⟩,⟨(R u90 Z1327 90),(R Z5086 u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z5815 u102 102),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨(R u127 Z3061 127),Z6658,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z693,Z4188,(R Z7343 u98 98),Z693⟩,⟨Z1464,(R Z5261 u32 32),Z1464,Z1464⟩,⟨(R u113 Z2527 113),Z6027,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3214,Z6784,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,Z6943,(R u65 Z34 65)⟩,⟨(R u24 Z976 24),(R Z4600 u102 102),(R Z7643 u98 98),(R u24 Z976 24)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z5432 u32 32),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u113 Z2738 113),(R Z6267 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3677,Z7078,(R Z268 u8 8)⟩,⟨Z1095,Z4964,Z7772,Z1095⟩,⟨Z2107,Z5684,Z2107,Z2107⟩,⟨(R u49 Z2920 49),(R Z6539 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3848,Z7200,(R u79 Z551 79)⟩,⟨Z1345,(R Z5146 u32 32),Z1345,Z1345⟩,⟨Z2327,Z5844,Z2327,Z2327⟩,⟨(R u108 Z3105 108),Z6706,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4288 u86 86),(R Z7381 u104 104),(R Z721 u80 80)⟩,⟨Z1508,Z5291,Z1508,Z1508⟩,⟨(R u49 Z2544 49),(R Z6074 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3235 63),(R Z6829 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3522,Z6988,(R u65 Z67 65)⟩,⟨Z1005,Z4668,Z7683,Z1005⟩,⟨(R Z1920 u102 102),(R Z5462 u32 32),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2776,Z6326,Z2776,Z2776⟩⟩,⟨⟨(R u79 Z343 79),Z3704,(R Z7118 u98 98),(R u79 Z343 79)⟩,⟨(R u24 Z1189 24),(R Z5023 u102 102),(R Z7799 u104 104),(R u24 Z1189 24)⟩,⟨Z2144,(R Z5735 u32 32),Z2144,Z2144⟩,⟨Z2986,(R Z6574 u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u108 Z595 108),Z3879,(R Z7248 u98 98),(R u108 Z595 108)⟩,⟨Z1402,(R Z5196 u86 86),Z1402,Z1402⟩,⟨Z2358,Z5907,Z2358,Z2358⟩,⟨(R u63 Z3128 63),Z6728,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),Z4346,Z7441,(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R u90 Z1545 90),(R Z5324 u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2596 49),Z6122,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3266 63),(R Z6849 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z139,Z3578,Z7010,Z139⟩,⟨Z1037,Z4922,Z7730,Z1037⟩,⟨Z1938,Z5502,Z1938,Z1938⟩,⟨(R u63 Z2815 63),Z6434,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3742,(R Z7145 u104 104),(R u65 Z446 65)⟩,⟨(R u90 Z1268 90),Z5058,Z7837,(R u90 Z1268 90)⟩,⟨(R u108 Z2174 108),(R Z5793 u102 102),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u90 Z3009 90),Z6615,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z648 79),Z4094,(R Z7275 u104 104),(R u79 Z648 79)⟩,⟨Z1429,Z5220,Z1429,Z1429⟩,⟨(R Z2399 u102 102),Z5985,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3188,Z6748,Z3188,Z3188⟩⟩,⟨⟨(R u90 Z904 90),(R Z4472 u32 32),(R Z7470 u104 104),(R u90 Z904 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5361 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,Z6166,Z2647,Z2647⟩,⟨Z3324,Z6880,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,(R Z6910 u104 104),(R u65 Z21 65)⟩,⟨Z961,(R Z4542 u32 32),Z7611,Z961⟩,⟨(R Z1815 u100 100),(R Z5397 u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2697 u100 100),Z6226,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z218,Z3641,Z7051,Z218⟩,⟨Z1083,(R Z4949 u86 86),(R (R Z7753 u98 98) u104 104),Z1083⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5655 u32 32),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u24 Z2878 24),(R Z6494 u98 98),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z507,Z3814,Z7177,Z507⟩,⟨(R u90 Z1331 90),Z5094,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u112 (R u108 Z2275 108) 112),Z5820,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨Z3071,Z6667,Z3071,Z3071⟩⟩,⟨⟨Z697,(R Z4211 u32 32),Z7351,Z697⟩,⟨Z1478,(R Z5266 u32 32),Z1478,Z1478⟩,⟨(R u113 Z2531 113),Z6038,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3219,Z6791,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,Z6970,(R u1 Z38 1)⟩,⟨Z980,(R Z4614 u102 102),(R Z7649 u98 98),Z980⟩,⟨Z1874,(R Z5443 u32 32),Z1874,Z1874⟩,⟨(R u113 Z2745 113),Z6286,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3684,(R Z7097 u98 98),(R u72 Z275 72)⟩,⟨(R u24 Z1132 24),(R Z4991 u32 32),(R Z7779 u104 104),(R u24 Z1132 24)⟩,⟨Z2121,(R (R Z5719 u32 32) u102 102),Z2121,Z2121⟩,⟨(R u113 Z2943 113),(R Z6546 u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z562,Z3859,(R Z7228 u98 98),Z562⟩,⟨Z1366,(R Z5162 u102 102),Z1366,Z1366⟩,⟨Z2339,Z5855,Z2339,Z2339⟩,⟨(R u108 Z3109 108),Z6713,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4310 u86 86),Z7395,(R u15 Z728 15)⟩,⟨(R (R Z1522 u26 26) u32 32),Z5304,(R (R Z1522 u26 26) u32 32),(R (R Z1522 u26 26) u32 32)⟩,⟨(R u49 Z2548 49),Z6086,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3248 127),Z6835,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3546,(R Z6992 u98 98),(R u1 Z92 1)⟩,⟨Z1012,Z4692,(R Z7689 u98 98),Z1012⟩,⟨Z1926,(R Z5475 u102 102),Z1926,Z1926⟩,⟨Z2781,Z6342,Z2781,Z2781⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z3716,(R Z7128 u98 98),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R (R u24 (R Z1207 u8 8) 24) u32 32),(R Z5028 u102 102),Z7807,(R (R u24 (R Z1207 u8 8) 24) u32 32)⟩,⟨Z2154,(R Z5740 u32 32),Z2154,Z2154⟩,⟨(R Z2990 u26 26),Z6587,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z605,Z3883,(R Z7253 u98 98),Z605⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5201 u86 86),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2368,Z5943,Z2368,Z2368⟩,⟨(R u127 Z3152 127),Z6733,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4362,(R (R Z7446 u98 98) u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5341 u32 32) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2609 49),Z6134,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z6855,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3586,(R Z7016 u104 104),(R u36 Z161 36)⟩,⟨Z1046,Z4929,(R (R Z7734 u98 98) u104 104),Z1046⟩,⟨Z1942,(R Z5587 u32 32),Z1942,Z1942⟩,⟨(R u127 Z2837 127),Z6445,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3749,Z7150,(R u65 Z452 65)⟩,⟨(R u90 Z1315 90),(R Z5064 u102 102),Z7849,(R u90 Z1315 90)⟩,⟨(R Z2187 u98 98),(R Z5797 u102 102),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3018,Z6626,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z659 79),Z4130,Z7288,(R u79 Z659 79)⟩,⟨(R u90 Z1433 90),Z5239,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u112 (R u108 Z2492 108) 112),(R Z5991 u98 98),(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨Z3196,(R Z6754 u98 98),Z3196,Z3196⟩⟩,⟨⟨Z917,Z4492,Z7485,Z917⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5367 u32 32) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u36 Z2661 36),Z6182,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3328,Z6886,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3454,(R Z6922 u98 98),(R u65 Z25 65)⟩,⟨Z967,(R Z4548 u32 32),Z7622,Z967⟩,⟨(R u36 Z1822 36),(R Z5403 u86 86),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2701 49),Z6234,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3660,Z7062,(R u65 Z227 65)⟩,⟨(R u24 Z1087 24),Z4954,(R Z7758 u98 98),(R u24 Z1087 24)⟩,⟨Z2033,(R Z5660 u32 32),Z2033,Z2033⟩,⟨(R Z2906 u104 104),Z6510,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u15 Z518 15),Z3826,Z7186,(R u15 Z518 15)⟩,⟨(R u90 Z1335 90),(R Z5116 u32 32),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u108 Z2284 108),Z5826,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R Z3092 u44 44),Z6691,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z706,(R Z4268 u86 86),(R Z7356 u98 98),Z706⟩,⟨Z1491,(R Z5279 u102 102),Z1491,Z1491⟩,⟨(R u113 Z2535 113),Z6058,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3223,(R Z6811 u104 104),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,Z6974,(R u1 Z42 1)⟩,⟨Z985,Z4628,Z7657,Z985⟩,⟨Z1893,Z5451,Z1893,Z1893⟩,⟨Z2761,Z6302,Z2761,Z2761⟩⟩,⟨⟨(R u15 Z314 15),Z3690,Z7101,(R u15 Z314 15)⟩,⟨Z1171,(R Z5005 u32 32),Z7784,Z1171⟩,⟨Z2131,(R (R Z5724 u32 32) u102 102),Z2131,Z2131⟩,⟨(R u113 Z2953 113),(R Z6558 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z577,Z3863,Z7236,Z577⟩,⟨Z1381,Z5166,Z1381,Z1381⟩,⟨(R Z2345 u111 111),Z5867,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u108 Z3114 108),Z6719,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z737 15),Z4322,(R Z7424 u98 98),(R u15 Z737 15)⟩,⟨Z1529,Z5312,Z1529,Z1529⟩,⟨(R u113 Z2568 113),Z6095,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3253 127),(R Z6839 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3553,(R Z6997 u98 98),(R u65 Z116 65)⟩,⟨(R Z1019 u88 88),Z4708,(R Z7698 u104 104),(R Z1019 u88 88)⟩,⟨Z1930,Z5481,Z1930,Z1930⟩,⟨(R (R Z2802 u86 86) u102 102),Z6406,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z406,Z3722,(R Z7133 u98 98),Z406⟩,⟨Z1248,Z5033,Z7817,Z1248⟩,⟨(R Z2159 u44 44),(R Z5745 u32 32),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2997,Z6594,Z2997,Z2997⟩⟩,⟨⟨(R Z612 u80 80),Z4055,(R Z7258 u104 104),(R Z612 u80 80)⟩,⟨(R u90 Z1421 90),(R Z5207 u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u112 Z2377 112),Z5958,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 Z3163 127),Z6739,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4428 u32 32),(R Z7451 u98 98),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5346 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),(R Z6142 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3297 127),Z6862,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z175,Z3593,(R Z7021 u104 104),Z175⟩,⟨Z1065,Z4934,(R Z7739 u98 98),Z1065⟩,⟨Z1977,(R (R Z5599 u32 32) u102 102),Z1977,Z1977⟩,⟨(R u127 Z2847 127),(R Z6454 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z480 u26 26),Z3767,(R Z7155 u104 104),(R Z480 u26 26)⟩,⟨(R u90 Z1319 90),Z5071,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2214 u44 44),(R Z5802 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3036 63),(R Z6639 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z676,(R Z4148 u32 32),Z7305,Z676⟩,⟨Z1438,(R Z5247 u32 32),Z1438,Z1438⟩,⟨(R u49 Z2511 49),(R Z6003 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3200,Z6762,Z3200,Z3200⟩⟩,⟨⟨Z934,(R (R Z4518 u32 32) u102 102),Z7577,Z934⟩,⟨Z1729,(R (R Z5372 u32 32) u86 86),Z1729,Z1729⟩,⟨(R u36 Z2667 36),(R Z6195 u98 98),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3372,Z6893,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3415,Z6900,(R u1 Z5 1)⟩,⟨Z941,(R Z4528 u32 32),(R (R Z7590 u98 98) u104 104),Z941⟩,⟨(R u36 Z1771 36),(R (R Z5388 u86 86) u102 102),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2684,(R Z6206 u104 104),Z2684,Z2684⟩⟩,⟨⟨Z194,Z3613,Z7036,Z194⟩,⟨Z1075,(R Z4940 u86 86),(R Z7745 u98 98),Z1075⟩,⟨Z2002,(R Z5606 u32 32),Z2002,Z2002⟩,⟨Z2859,(R Z6467 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u90 Z495 90),Z3793,Z7162,(R u90 Z495 90)⟩,⟨(R u90 Z1324 90),(R (R Z5079 u86 86) u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2224 108),(R Z5809 u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3051 127),(R Z6649 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z690,Z4172,(R Z7336 u104 104),Z690⟩,⟨Z1454,Z5257,Z1454,Z1454⟩,⟨(R u49 Z2524 49),Z6019,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3211,Z6781,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3462,Z6937,(R u65 Z30 65)⟩,⟨Z973,(R Z4594 u102 102),(R Z7636 u104 104),Z973⟩,⟨(R u36 Z1831 36),(R Z5415 u86 86),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2731 113),(R Z6255 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3668,Z7074,(R u65 Z239 65)⟩,⟨(R u24 Z1092 24),Z4960,(R Z7767 u98 98),(R u24 Z1092 24)⟩,⟨Z2084,(R Z5678 u102 102),Z2084,Z2084⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6534 u98 98),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z544 79),Z3842,Z7193,(R u79 Z544 79)⟩,⟨(R u90 Z1340 90),(R Z5142 u32 32),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2318,Z5836,Z2318,Z2318⟩,⟨(R Z3097 u44 44),Z6701,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4282 u86 86),(R Z7370 u104 104),(R Z718 u80 80)⟩,⟨Z1497,Z5287,Z1497,Z1497⟩,⟨Z2541,Z6067,Z2541,Z2541⟩,⟨Z3228,(R Z6822 u104 104),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,Z6984,(R u65 Z63 65)⟩,⟨Z999,Z4652,Z7665,Z999⟩,⟨Z1912,(R Z5458 u32 32),Z1912,Z1912⟩,⟨Z2773,Z6318,Z2773,Z2773⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3699,(R Z7108 u98 98),(R u79 (R u72 Z334 72) 79)⟩,⟨(R Z1180 u88 88),(R Z5011 u32 32),Z7794,(R Z1180 u88 88)⟩,⟨Z2141,(R Z5730 u32 32),Z2141,Z2141⟩,⟨Z2965,(R Z6567 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R Z589 u44 44),Z3875,Z7245,(R Z589 u44 44)⟩,⟨Z1392,Z5190,Z1392,Z1392⟩,⟨Z2355,Z5891,Z2355,Z2355⟩,⟨Z3124,(R Z6724 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z751 79),(R Z4336 u102 102),(R Z7434 u98 98),(R u79 Z751 79)⟩,⟨(R u90 Z1538 90),(R Z5319 u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2576 113),Z6106,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3261 127),(R Z6845 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3561,Z7007,(R u65 Z128 65)⟩,⟨Z1025,(R Z4910 u32 32),Z7710,Z1025⟩,⟨Z1935,Z5492,Z1935,Z1935⟩,⟨(R u63 Z2808 63),(R Z6422 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3738,Z7139,(R u65 Z437 65)⟩,⟨(R u90 Z1264 90),Z5048,(R Z7830 u104 104),(R u90 Z1264 90)⟩,⟨Z2168,(R Z5789 u102 102),Z2168,Z2168⟩,⟨(R u90 Z3006 90),(R Z6603 u104 104),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4080 u32 32),Z7268,(R u79 Z645 79)⟩,⟨Z1426,Z5214,Z1426,Z1426⟩,⟨(R u112 Z2387 112),Z5970,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3177,Z6745,Z3177,Z3177⟩⟩,⟨⟨Z887,Z4452,Z7460,Z887⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5352 u32 32) u86 86),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2635 113),Z6158,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3318,Z6872,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3432,Z6906,(R u1 Z18 1)⟩,⟨Z951,(R Z4534 u32 32),(R Z7598 u104 104),Z951⟩,⟨(R Z1812 u100 100),(R Z5394 u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2694 u100 100),Z6218,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u1 Z206 1),Z3635,(R Z7046 u104 104),(R u1 Z206 1)⟩,⟨(R u24 Z1080 24),(R Z4945 u86 86),(R (R Z7750 u98 98) u104 104),(R u24 Z1080 24)⟩,⟨Z2022,(R Z5624 u102 102),Z2022,Z2022⟩,⟨(R u24 Z2872 24),Z6486,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u90 Z502 90),Z3800,Z7170,(R u90 Z502 90)⟩,⟨(R u90 Z1328 90),Z5090,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 Z2271 108),(R Z5816 u102 102),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3062 127),Z6662,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z694,(R Z4190 u86 86),Z7344,Z694⟩,⟨Z1465,(R Z5262 u32 32),Z1465,Z1465⟩,⟨(R u113 Z2528 113),Z6030,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3215,Z6785,Z3215,Z3215⟩⟩⟩,⟨⟨⟨Z35,Z3467,Z6944,Z35⟩,⟨(R u24 Z977 24),(R Z4602 u102 102),(R Z7644 u98 98),(R u24 Z977 24)⟩,⟨(R (R u36 Z1844 36) u44 44),(R Z5434 u102 102),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u113 Z2739 113),Z6270,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3680,Z7079,(R Z270 u8 8)⟩,⟨Z1096,Z4965,Z7774,Z1096⟩,⟨Z2108,Z5706,Z2108,Z2108⟩,⟨(R u49 Z2921 49),(R (R Z6541 u98 98) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3849,Z7201,(R u79 Z555 79)⟩,⟨Z1355,(R Z5147 u32 32),Z1355,Z1355⟩,⟨Z2329,Z5845,Z2329,Z2329⟩,⟨Z3106,Z6707,Z3106,Z3106⟩⟩,⟨⟨(R Z723 u80 80),(R Z4292 u86 86),(R Z7382 u104 104),(R Z723 u80 80)⟩,⟨Z1509,Z5293,Z1509,Z1509⟩,⟨(R u49 Z2545 49),(R Z6075 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3239 63),Z6830,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3524,Z6989,(R u65 Z69 65)⟩,⟨Z1006,Z4672,Z7684,Z1006⟩,⟨(R Z1922 u102 102),(R Z5463 u32 32),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2777,Z6334,Z2777,Z2777⟩⟩,⟨⟨(R u79 Z346 79),Z3706,Z7119,(R u79 Z346 79)⟩,⟨(R u24 Z1195 24),(R Z5024 u102 102),(R Z7800 u104 104),(R u24 Z1195 24)⟩,⟨Z2145,(R Z5736 u32 32),Z2145,Z2145⟩,⟨(R Z2987 u26 26),(R Z6575 u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z599,Z3880,(R Z7249 u98 98),Z599⟩,⟨Z1403,(R (R Z5197 u32 32) u86 86),Z1403,Z1403⟩,⟨Z2365,Z5911,Z2365,Z2365⟩,⟨(R u63 Z3139 63),Z6729,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4348,Z7442,(R u15 Z759 15)⟩,⟨(R Z1550 u86 86),(R Z5325 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2597 49),Z6126,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3269 63),Z6850,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z141,Z3579,Z7012,Z141⟩,⟨Z1038,Z4924,Z7731,Z1038⟩,⟨Z1939,Z5506,Z1939,Z1939⟩,⟨(R u63 Z2824 63),Z6438,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3745,Z7146,(R u65 Z447 65)⟩,⟨Z1273,Z5060,Z7838,Z1273⟩,⟨(R u108 Z2175 108),(R Z5794 u102 102),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u90 Z3010 90),Z6619,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z656 79),Z4120,(R Z7276 u104 104),(R u79 Z656 79)⟩,⟨Z1430,Z5221,Z1430,Z1430⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5986,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3190,Z6749,Z3190,Z3190⟩⟩,⟨⟨(R u90 Z905 90),(R Z4480 u102 102),(R Z7471 u104 104),(R u90 Z905 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5364 u32 32) u86 86) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2652,Z6167,Z2652,Z2652⟩,⟨Z3325,Z6881,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3439,Z6914,(R u65 Z22 65)⟩,⟨Z964,(R Z4543 u32 32),(R Z7615 u104 104),Z964⟩,⟨Z1817,(R Z5400 u86 86),Z1817,Z1817⟩,⟨(R Z2698 u100 100),Z6227,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3642,Z7052,(R u65 Z221 65)⟩,⟨Z1084,(R Z4950 u86 86),(R Z7755 u98 98),Z1084⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5656 u32 32),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2880,(R Z6495 u98 98),Z2880,Z2880⟩⟩,⟨⟨Z512,Z3816,(R Z7178 u98 98),Z512⟩,⟨(R u90 Z1332 90),Z5099,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u108 Z2278 108),Z5821,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3075,Z6670,Z3075,Z3075⟩⟩,⟨⟨Z702,(R Z4212 u32 32),(R Z7353 u98 98),Z702⟩,⟨Z1481,(R Z5267 u32 32),Z1481,Z1481⟩,⟨(R u113 Z2532 113),Z6042,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3220,Z6792,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3493,Z6971,(R u1 Z39 1)⟩,⟨(R u24 Z981 24),(R Z4616 u102 102),(R Z7650 u98 98),(R u24 Z981 24)⟩,⟨Z1879,(R Z5445 u102 102),Z1879,Z1879⟩,⟨Z2750,Z6290,Z2750,Z2750⟩⟩,⟨⟨(R u72 Z284 72),Z3686,Z7098,(R u72 Z284 72)⟩,⟨(R u24 Z1133 24),(R Z4993 u102 102),(R Z7780 u104 104),(R u24 Z1133 24)⟩,⟨Z2125,(R (R Z5720 u32 32) u102 102),Z2125,Z2125⟩,⟨(R u113 Z2946 113),(R Z6547 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z565,Z3860,Z7229,Z565⟩,⟨Z1369,(R Z5163 u102 102),Z1369,Z1369⟩,⟨(R Z2342 u111 111),Z5860,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u108 Z3111 108),Z6714,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4311 u86 86),Z7421,(R u15 Z730 15)⟩,⟨(R Z1525 u26 26),Z5306,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2549 49),Z6090,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3249 127),Z6836,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3547,(R Z6993 u98 98),(R u1 Z100 1)⟩,⟨Z1016,Z4698,(R (R Z7690 u98 98) u104 104),Z1016⟩,⟨Z1927,(R Z5478 u102 102),Z1927,Z1927⟩,⟨Z2790,Z6346,Z2790,Z2790⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z3718,(R Z7129 u98 98),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨(R (R u24 (R Z1208 u8 8) 24) u32 32),Z5029,Z7813,(R (R u24 (R Z1208 u8 8) 24) u32 32)⟩,⟨Z2155,(R Z5741 u32 32),Z2155,Z2155⟩,⟨(R Z2991 u26 26),Z6590,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u108 Z606 108),Z3884,(R Z7254 u98 98),(R u108 Z606 108)⟩,⟨(R (R Z1416 u26 26) u32 32),(R Z5202 u86 86),(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨(R Z2369 u48 48),Z5947,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3153 127),Z6735,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4366,(R Z7447 u98 98),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5343 u86 86) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),Z6135,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3294 127),(R Z6856 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3587,(R Z7018 u104 104),(R Z162 u8 8)⟩,⟨Z1048,Z4930,(R Z7735 u98 98),Z1048⟩,⟨Z1943,Z5591,Z1943,Z1943⟩,⟨(R u127 Z2840 127),Z6446,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z455,Z3756,Z7151,Z455⟩,⟨(R u90 Z1316 90),Z5065,Z7850,(R u90 Z1316 90)⟩,⟨Z2189,(R Z5799 u102 102),Z2189,Z2189⟩,⟨(R u63 Z3023 63),Z6627,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4140,Z7290,(R u79 Z660 79)⟩,⟨(R u90 Z1434 90),Z5242,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),Z5994,(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112)⟩,⟨Z3197,Z6755,Z3197,Z3197⟩⟩,⟨⟨Z922,Z4496,Z7486,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5368 u32 32) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u36 Z2664 36),Z6186,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3355,Z6888,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3455,Z6929,(R u65 Z26 65)⟩,⟨Z969,(R Z4550 u32 32),Z7629,Z969⟩,⟨(R u36 Z1824 36),(R Z5406 u86 86),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2706 49),Z6242,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3661,Z7067,(R u65 Z232 65)⟩,⟨(R u24 Z1088 24),(R Z4955 u32 32),(R Z7763 u98 98),(R u24 Z1088 24)⟩,⟨(R u36 Z2036 36),(R Z5661 u32 32),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2907 u88 88),Z6518,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z519 15),Z3828,Z7187,(R u15 Z519 15)⟩,⟨(R u90 Z1336 90),(R Z5127 u32 32),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u112 (R u108 Z2287 108) 112),Z5827,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨Z3093,Z6694,Z3093,Z3093⟩⟩,⟨⟨Z714,(R (R Z4270 u32 32) u86 86),(R Z7359 u98 98),Z714⟩,⟨Z1492,(R Z5282 u102 102),Z1492,Z1492⟩,⟨(R u113 Z2536 113),(R Z6061 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3224,Z6815,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3500,Z6979,(R u1 Z43 1)⟩,⟨(R u24 Z987 24),Z4632,Z7658,(R u24 Z987 24)⟩,⟨Z1894,Z5452,Z1894,Z1894⟩,⟨Z2763,Z6306,Z2763,Z2763⟩⟩,⟨⟨(R u15 Z317 15),Z3692,Z7103,(R u15 Z317 15)⟩,⟨Z1174,(R Z5006 u32 32),Z7786,Z1174⟩,⟨Z2133,(R Z5725 u32 32),Z2133,Z2133⟩,⟨(R u113 Z2955 113),(R Z6559 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z579,Z3866,(R Z7238 u98 98),Z579⟩,⟨Z1387,Z5167,Z1387,Z1387⟩,⟨(R Z2347 u111 111),Z5875,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3115,Z6720,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z741 15),Z4324,Z7425,(R u15 Z741 15)⟩,⟨Z1530,(R Z5314 u86 86),Z1530,Z1530⟩,⟨(R u113 Z2569 113),Z6098,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3254 127),(R Z6840 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3555,(R Z6998 u98 98),(R u65 Z117 65)⟩,⟨Z1020,Z4724,Z7702,Z1020⟩,⟨Z1931,Z5485,Z1931,Z1931⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6410 u98 98),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3724,(R Z7134 u98 98),(R u1 Z414 1)⟩,⟨(R Z1256 u26 26),Z5035,(R Z7821 u104 104),(R Z1256 u26 26)⟩,⟨(R Z2162 u44 44),(R Z5746 u32 32),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u90 Z2998 90),Z6595,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z618,(R Z4060 u86 86),Z7259,Z618⟩,⟨(R u90 Z1422 90),Z5209,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u112 Z2378 112),Z5959,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3164 127),Z6740,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4436 u102 102),(R Z7452 u98 98),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5347 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2624 113),(R Z6143 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z6866 u104 104),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3595,Z7026,(R u72 Z178 72)⟩,⟨(R Z1070 u86 86),Z4935,(R Z7740 u98 98),(R Z1070 u86 86)⟩,⟨Z1978,(R Z5600 u32 32),Z1978,Z1978⟩,⟨(R u127 Z2849 127),(R Z6455 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z483 u26 26),Z3769,(R Z7156 u104 104),(R Z483 u26 26)⟩,⟨(R u90 Z1320 90),Z5072,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u108 Z2217 108),(R Z5804 u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3037 63),(R Z6642 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z677,(R Z4156 u102 102),Z7331,Z677⟩,⟨Z1439,(R Z5249 u102 102),Z1439,Z1439⟩,⟨(R u49 Z2512 49),Z6006,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3201,Z6767,Z3201,Z3201⟩⟩,⟨⟨Z935,(R (R Z4520 u32 32) u102 102),(R Z7578 u98 98),Z935⟩,⟨Z1730,(R (R Z5382 u86 86) u102 102),Z1730,Z1730⟩,⟨Z2669,Z6198,Z2669,Z2669⟩,⟨Z3375,(R Z6894 u104 104),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3417,Z6901,(R u1 Z8 1)⟩,⟨Z948,(R Z4530 u32 32),(R Z7594 u98 98),Z948⟩,⟨(R u36 Z1772 36),(R (R Z5389 u86 86) u102 102),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2686,(R Z6207 u104 104),Z2686,Z2686⟩⟩,⟨⟨(R u1 Z195 1),Z3620,Z7038,(R u1 Z195 1)⟩,⟨(R u24 Z1077 24),(R (R Z4941 u32 32) u86 86),(R Z7746 u98 98),(R u24 Z1077 24)⟩,⟨Z2015,(R Z5607 u32 32),Z2015,Z2015⟩,⟨(R u24 Z2863 24),Z6470,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u90 Z497 90),Z3794,Z7167,(R u90 Z497 90)⟩,⟨(R u90 Z1325 90),(R Z5080 u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u108 Z2225 108),(R Z5810 u102 102),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3056 127),(R Z6650 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z691,Z4180,Z7340,Z691⟩,⟨Z1455,(R (R Z5259 u32 32) u102 102),Z1455,Z1455⟩,⟨(R u113 Z2525 113),Z6023,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3212,Z6782,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3463,(R Z6939 u104 104),(R u65 Z31 65)⟩,⟨Z974,(R Z4596 u102 102),Z7640,Z974⟩,⟨(R u36 Z1834 36),(R Z5416 u86 86),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2732 113),Z6262,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z247,Z3670,(R Z7075 u104 104),Z247⟩,⟨Z1093,Z4961,(R Z7768 u98 98),Z1093⟩,⟨Z2104,(R Z5679 u102 102),Z2104,Z2104⟩,⟨Z2912,(R Z6535 u98 98),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z545 79),Z3845,(R Z7195 u104 104),(R u79 Z545 79)⟩,⟨Z1341,(R Z5143 u32 32),Z1341,Z1341⟩,⟨Z2319,Z5838,Z2319,Z2319⟩,⟨Z3099,Z6702,Z3099,Z3099⟩⟩,⟨⟨(R Z719 u80 80),(R Z4284 u86 86),Z7375,(R Z719 u80 80)⟩,⟨Z1499,Z5289,Z1499,Z1499⟩,⟨(R u49 Z2542 49),Z6070,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3229,Z6826,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3519,(R Z6985 u104 104),(R u65 Z64 65)⟩,⟨Z1000,Z4656,(R Z7670 u104 104),Z1000⟩,⟨(R Z1918 u102 102),(R Z5459 u32 32),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2774,(R Z6322 u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z3701,Z7114,(R u79 (R u72 Z335 72) 79)⟩,⟨(R u24 Z1183 24),(R Z5021 u102 102),Z7795,(R u24 Z1183 24)⟩,⟨Z2142,(R Z5731 u32 32),Z2142,Z2142⟩,⟨Z2966,Z6570,Z2966,Z2966⟩⟩,⟨⟨(R Z590 u44 44),Z3876,Z7246,(R Z590 u44 44)⟩,⟨Z1393,(R Z5193 u86 86),Z1393,Z1393⟩,⟨Z2356,Z5895,Z2356,Z2356⟩,⟨(R u63 Z3126 63),Z6725,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4342,Z7435,(R u79 Z752 79)⟩,⟨(R u90 Z1539 90),(R Z5320 u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2593 u98 98),Z6110,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z6846 u98 98),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3572,Z7008,(R u65 Z129 65)⟩,⟨Z1031,(R Z4912 u102 102),(R Z7715 u104 104),Z1031⟩,⟨Z1936,Z5493,Z1936,Z1936⟩,⟨(R u63 Z2811 63),(R Z6423 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3739,Z7141,(R u65 Z440 65)⟩,⟨(R u90 Z1265 90),Z5055,(R Z7831 u104 104),(R u90 Z1265 90)⟩,⟨Z2169,(R Z5790 u102 102),Z2169,Z2169⟩,⟨(R u90 Z3007 90),Z6606,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4086 u102 102),Z7270,(R u79 Z646 79)⟩,⟨Z1427,Z5215,Z1427,Z1427⟩,⟨(R u112 Z2390 112),Z5978,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3182,Z6746,Z3182,Z3182⟩⟩,⟨⟨(R Z888 u26 26),Z4468,(R Z7461 u104 104),(R Z888 u26 26)⟩,⟨Z1659,(R (R Z5354 u86 86) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2636 113),Z6159,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3320,Z6873,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3433,(R Z6907 u98 98),(R u65 Z19 65)⟩,⟨Z952,(R Z4536 u32 32),Z7603,Z952⟩,⟨(R Z1813 u100 100),(R Z5395 u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2695,Z6222,Z2695,Z2695⟩⟩,⟨⟨(R u1 Z207 1),Z3637,Z7047,(R u1 Z207 1)⟩,⟨Z1081,(R Z4946 u86 86),(R (R Z7751 u98 98) u104 104),Z1081⟩,⟨(R (R Z2024 u104 104) u111 111),Z5644,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u24 Z2875 24),Z6490,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u90 Z504 90),Z3810,Z7171,(R u90 Z504 90)⟩,⟨(R u90 Z1329 90),(R Z5091 u32 32),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u108 Z2272 108),Z5817,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3063 127),Z6663,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z695,Z4194,(R Z7346 u104 104),Z695⟩,⟨Z1470,(R Z5263 u32 32),Z1470,Z1470⟩,⟨(R u113 Z2529 113),Z6034,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3217,(R Z6786 u104 104),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3488,(R Z6961 u98 98),(R u1 Z36 1)⟩,⟨Z978,(R Z4604 u102 102),(R (R Z7645 u98 98) u104 104),Z978⟩,⟨Z1871,Z5436,Z1871,Z1871⟩,⟨(R u113 Z2743 113),Z6278,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z272,Z3682,Z7080,Z272⟩,⟨Z1129,(R Z4980 u32 32),Z7775,Z1129⟩,⟨Z2109,(R (R Z5717 u32 32) u102 102),Z2109,Z2109⟩,⟨(R u49 Z2932 49),(R (R Z6542 u98 98) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3854,Z7225,(R u79 Z556 79)⟩,⟨Z1356,(R Z5157 u102 102),Z1356,Z1356⟩,⟨Z2330,Z5850,Z2330,Z2330⟩,⟨(R u108 Z3107 108),Z6710,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4296 u86 86),Z7387,(R u15 Z726 15)⟩,⟨Z1510,Z5297,Z1510,Z1510⟩,⟨(R u49 Z2546 49),Z6078,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3242 63),Z6831,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z88,Z3525,Z6990,Z88⟩,⟨Z1010,Z4676,Z7685,Z1010⟩,⟨Z1923,(R Z5473 u102 102),Z1923,Z1923⟩,⟨Z2778,Z6338,Z2778,Z2778⟩⟩,⟨⟨(R u72 Z380 72),Z3708,Z7125,(R u72 Z380 72)⟩,⟨(R (R u24 (R Z1203 u8 8) 24) u32 32),(R Z5026 u102 102),(R Z7801 u104 104),(R (R u24 (R Z1203 u8 8) 24) u32 32)⟩,⟨Z2146,(R Z5737 u32 32),Z2146,Z2146⟩,⟨(R Z2988 u26 26),Z6578,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u108 Z600 108),Z3881,(R (R Z7250 u98 98) u104 104),(R u108 Z600 108)⟩,⟨Z1404,(R (R Z5199 u86 86) u102 102),Z1404,Z1404⟩,⟨Z2366,(R Z5915 u98 98),Z2366,Z2366⟩,⟨(R u63 Z3140 63),Z6730,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4352,(R Z7444 u98 98),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1553,(R Z5326 u86 86),Z1553,Z1553⟩,⟨(R u49 Z2598 49),(R Z6130 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3291 127),Z6853,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3582,Z7014,(R u36 Z150 36)⟩,⟨Z1044,(R Z4926 u32 32),Z7732,Z1044⟩,⟨Z1940,Z5507,Z1940,Z1940⟩,⟨(R u63 Z2826 63),Z6439,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3746,Z7148,(R u65 Z449 65)⟩,⟨Z1277,Z5061,Z7839,Z1277⟩,⟨(R u108 Z2178 108),(R Z5795 u102 102),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u90 Z3011 90),Z6622,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4126 u86 86),(R Z7277 u104 104),(R u79 Z657 79)⟩,⟨(R u90 Z1431 90),(R Z5236 u32 32),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5987,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3194,Z6752,Z3194,Z3194⟩⟩,⟨⟨(R u90 Z910 90),Z4484,(R Z7472 u104 104),(R u90 Z910 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5365 u32 32) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2654,Z6170,Z2654,Z2654⟩,⟨Z3326,Z6882,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,Z6915,(R u65 Z23 65)⟩,⟨Z965,(R Z4544 u32 32),(R Z7616 u104 104),Z965⟩,⟨(R u36 Z1819 36),(R Z5401 u86 86),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2699 u100 100),Z6230,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z225 65),Z3652,Z7055,(R u65 Z225 65)⟩,⟨Z1085,(R Z4951 u86 86),(R Z7756 u98 98),Z1085⟩,⟨(R Z2029 u111 111),(R Z5657 u32 32),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2886,(R Z6506 u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z513 15),Z3817,(R Z7181 u104 104),(R u15 Z513 15)⟩,⟨(R u90 Z1333 90),Z5100,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u112 (R u108 Z2280 108) 112),Z5823,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3084,Z6671,Z3084,Z3084⟩⟩,⟨⟨Z704,(R Z4254 u86 86),(R Z7354 u98 98),Z704⟩,⟨Z1482,(R Z5277 u102 102),Z1482,Z1482⟩,⟨(R u113 Z2533 113),Z6050,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3221,Z6807,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,(R Z6972 u98 98),(R u1 Z40 1)⟩,⟨(R u24 Z982 24),(R Z4620 u102 102),(R Z7651 u98 98),(R u24 Z982 24)⟩,⟨Z1881,Z5446,Z1881,Z1881⟩,⟨Z2753,Z6291,Z2753,Z2753⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3688,Z7099,(R (R Z298 u86 86) u102 102)⟩,⟨Z1167,(R (R Z5003 u32 32) u102 102),(R Z7781 u104 104),Z1167⟩,⟨Z2128,(R (R Z5722 u32 32) u102 102),Z2128,Z2128⟩,⟨(R u113 Z2947 113),(R Z6554 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z567,Z3861,(R Z7231 u104 104),Z567⟩,⟨Z1375,(R Z5164 u102 102),Z1375,Z1375⟩,⟨(R Z2343 u111 111),Z5861,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3112,Z6716,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z732 15),(R Z4312 u86 86),Z7422,(R u15 Z732 15)⟩,⟨(R (R Z1526 u26 26) u32 32),Z5310,(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨(R u49 Z2550 49),Z6091,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3250 127),Z6837,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3550,(R (R Z6994 u98 98) u104 104),(R u1 Z104 1)⟩,⟨(R Z1017 u88 88),Z4700,(R Z7694 u98 98),(R Z1017 u88 88)⟩,⟨Z1928,(R Z5479 u102 102),Z1928,Z1928⟩,⟨(R Z2800 u102 102),Z6347,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z3719,(R (R Z7130 u98 98) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1235,Z5030,Z7814,Z1235⟩,⟨Z2156,(R Z5742 u32 32),Z2156,Z2156⟩,⟨Z2992,Z6591,Z2992,Z2992⟩⟩,⟨⟨(R u108 Z607 108),Z3885,(R Z7255 u98 98),(R u108 Z607 108)⟩,⟨(R Z1418 u26 26),(R Z5205 u86 86),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2370 u48 48),Z5951,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3154 127),Z6737,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4368,(R Z7449 u98 98),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5344 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2621 113),Z6138,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3295 127),Z6860,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3589,(R Z7019 u104 104),(R u72 Z172 72)⟩,⟨Z1063,Z4931,(R Z7737 u98 98),Z1063⟩,⟨Z1944,Z5596,Z1944,Z1944⟩,⟨(R u127 Z2841 127),Z6447,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z459,Z3763,(R Z7152 u104 104),Z459⟩,⟨(R u90 Z1317 90),Z5066,Z7851,(R u90 Z1317 90)⟩,⟨(R Z2211 u44 44),(R Z5800 u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3024 63),(R Z6630 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z669,Z4142,Z7292,Z669⟩,⟨(R u90 Z1435 90),Z5245,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2509 49),Z5995,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3198,(R Z6757 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z925,Z4504,Z7487,Z925⟩,⟨(R u36 Z1723 36),(R (R Z5370 u32 32) u86 86),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2665,Z6190,Z2665,Z2665⟩,⟨Z3357,Z6890,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3456,Z6930,(R u65 Z27 65)⟩,⟨Z970,(R Z4551 u32 32),Z7630,Z970⟩,⟨(R u36 Z1825 36),(R Z5407 u86 86),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2707 49),Z6246,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3663,Z7069,(R u65 Z233 65)⟩,⟨(R u24 Z1089 24),(R Z4957 u102 102),(R Z7764 u98 98),(R u24 Z1089 24)⟩,⟨(R u36 Z2042 36),(R Z5662 u32 32),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z2908 u88 88) u104 104),Z6522,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z531 15),Z3829,Z7190,(R u15 Z531 15)⟩,⟨(R u90 Z1337 90),(R (R Z5139 u32 32) u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z5830,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R Z3094 u44 44),Z6695,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z715,(R (R Z4271 u32 32) u86 86),(R Z7360 u98 98),Z715⟩,⟨Z1494,(R Z5283 u102 102),Z1494,Z1494⟩,⟨(R u113 Z2537 113),(R Z6062 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3225,Z6816,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3501,Z6980,(R u1 Z44 1)⟩,⟨(R u24 Z988 24),Z4640,(R Z7660 u104 104),(R u24 Z988 24)⟩,⟨Z1896,(R (R Z5455 u32 32) u102 102),Z1896,Z1896⟩,⟨Z2767,(R Z6310 u98 98),Z2767,Z2767⟩⟩,⟨⟨(R u15 Z320 15),Z3694,Z7104,(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),(R Z5007 u32 32),Z7791,(R Z1176 u88 88)⟩,⟨Z2134,(R Z5726 u32 32),Z2134,Z2134⟩,⟨(R u113 Z2956 113),(R Z6562 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z582,Z3868,Z7239,Z582⟩,⟨Z1388,Z5169,Z1388,Z1388⟩,⟨Z2348,Z5879,Z2348,Z2348⟩,⟨(R u108 Z3116 108),(R Z6721 u98 98),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4326 u32 32),(R Z7427 u104 104),(R u79 Z747 79)⟩,⟨(R u90 Z1532 90),(R Z5315 u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2571 113),Z6099,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3256 127),(R (R Z6841 u98 98) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3557,(R Z6999 u98 98),(R u65 Z118 65)⟩,⟨(R Z1021 u88 88),Z4728,Z7703,(R Z1021 u88 88)⟩,⟨Z1932,Z5486,Z1932,Z1932⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6411 u98 98),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3733,(R Z7135 u98 98),(R u1 Z415 1)⟩,⟨(R Z1259 u26 26),Z5037,(R Z7822 u104 104),(R Z1259 u26 26)⟩,⟨(R u108 Z2163 108),(R Z5750 u32 32),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u90 Z3001 90),Z6598,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z621 15),Z4062,Z7262,(R u15 Z621 15)⟩,⟨(R u90 Z1423 90),Z5210,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2381,Z5962,Z2381,Z2381⟩,⟨(R u127 Z3165 127),(R Z6741 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z864,Z4440,(R Z7454 u104 104),Z864⟩,⟨Z1645,(R Z5349 u86 86),Z1645,Z1645⟩,⟨(R u113 Z2632 113),Z6146,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3299 127),(R Z6867 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3598,Z7032,(R u72 Z179 72)⟩,⟨(R Z1071 u86 86),Z4936,(R (R Z7741 u98 98) u104 104),(R Z1071 u86 86)⟩,⟨Z1980,(R Z5601 u32 32),Z1980,Z1980⟩,⟨(R u127 Z2850 127),Z6458,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z484 u26 26),Z3771,(R Z7157 u104 104),(R Z484 u26 26)⟩,⟨(R u90 Z1321 90),(R Z5073 u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 Z2218 108),(R Z5805 u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3045 127),(R Z6643 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z683,Z4160,Z7332,Z683⟩,⟨Z1445,Z5251,Z1445,Z1445⟩,⟨(R u49 Z2514 49),Z6007,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3203,Z6768,Z3203,Z3203⟩⟩,⟨⟨Z937,(R Z4522 u32 32),Z7585,Z937⟩,⟨Z1737,(R (R Z5383 u86 86) u102 102),Z1737,Z1737⟩,⟨Z2678,Z6199,Z2678,Z2678⟩,⟨Z3378,Z6895,Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39317 ok39317)
