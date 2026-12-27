import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s38765 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440943) (lf 7453313349478921994260) (lf 57349)) (node (lf 1351843) (lf 1117005970372755534) (lf 8707908148962381332554) (lf 1351843)) (node (lf 6107553867) (lf 8265105217603160948794) (lf 6107553867) (lf 6107553867)) (node (lf 16712081641) (lf 891820484734795844) (lf 16712081641) (lf 16712081641))) (node (node (lf 10268844169) (lf 3514795) (lf 8560090981101837107236) (lf 10268844169)) (node (lf 59926403915789) (lf 9150368766067990708240) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438020456222074355730) (lf 129755190755423) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7718199347) (lf 6124949611188743929864) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013756563) (lf 1080971122617221136) (lf 8707908129171172032550) (lf 12013756563)) (node (lf 1387172460663029780) (lf 9150449835259330035736) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 16711950549) (lf 860278798225293332) (lf 16711950549) (lf 16711950549)) (node (lf 136905775456441) (lf 9002839845076273135624) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1532059) (lf 1008901984982138926) (lf 9002839868166017318962) (lf 1532059)) (node (lf 102816351084699) (lf 1117010363385823276) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 860285396503117862) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 8707691942095406694412) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1335443) (lf 3473723) (lf 8117477200926966628372) (lf 1335443)) (node (lf 1035927981531652258) (lf 1080981571400237142) (lf 9003074085033454960744) (lf 1035927981531652258)) (node (lf 7315628107) (lf 8855446067257749012544) (lf 7315628107) (lf 7315628107)) (node (lf 8389501035) (lf 1098986069003329604) (lf 8389501035) (lf 8389501035))) (node (node (lf 7453250302387237781643) (lf 3178869) (lf 8707745998485074772004) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 7896134284241535614992) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 46734814781461) (lf 1004410478170505224) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131093) (lf 8707529810309797806088) (lf 8121131093) (lf 8121131093))) (node (node (lf 1677910035) (lf 963859940656201752) (lf 8707773023381373927466) (lf 1677910035)) (node (lf 135801968320663) (lf 9150666008041444212760) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733373595) (lf 122605479264276) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255135803) (lf 8707908112678497615880) (lf 8255135803) (lf 8255135803))) (node (node (lf 1810581) (lf 1008906383028650038) (lf 8707755016679445807160) (lf 1810581)) (node (lf 1581121) (lf 8855274920576303972398) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 122606955397162) (lf 1990851) (lf 1990851)) (node (lf 8658034753) (lf 1062926485121794060) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 747687701318516772) (lf 10000375941)) (node (lf 7046832165) (lf 1135039058432458864) (lf 7046832165) (lf 7046832165)) (node (lf 44535523139655) (lf 8043744303011894837332) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 1044946171204460618) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222795) (lf 3506557) (lf 9003001990056021557284) (lf 11745222795)) (node (lf 3288702993) (lf 9298167898639304491024) (lf 3288702993) (lf 3288702993)) (node (lf 14832803989) (lf 1099000913752653832) (lf 14832803989) (lf 14832803989)) (node (lf 8121147507) (lf 6567788562548890320904) (lf 8121147507) (lf 8121147507))) (node (node (lf 18143619751945) (lf 107215269134380) (lf 101160438923312) (lf 18143619751945)) (node (lf 66524279136281) (lf 1008906378532012076) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057749) (lf 105014366699556) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020102025498824900700) (lf 6789140486433576091660) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1826977) (lf 1008913531397734458) (lf 7453376426261984362564) (lf 1826977)) (node (lf 1728707) (lf 7896161322331974303790) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 122609640030256) (lf 16443580645) (lf 16443580645)) (node (lf 3219847) (lf 738671708118220820) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3408215) (lf 8707628904894762926116) (lf 11208351879)) (node (lf 102816082649227) (lf 954842291477250064) (lf 102816082649227) (lf 102816082649227)) (node (lf 62128917192783) (lf 9298167937122211463254) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722499121) (lf 1099000918718709842) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 720655664502898824) (lf 819744752043212816) (lf 7231952430489609371686) (lf 720655664502898824)) (node (lf 837769598262853778) (lf 7084333434206809341976) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14430036119) (lf 1004411577950584844) (lf 14430036119) (lf 14430036119)) (node (lf 16577781943) (lf 945830694041813000) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094446217) (lf 136352529055788) (lf 1062960569982206000) (lf 101715094446217)) (node (lf 136352328261814) (lf 1116998268757737516) (lf 136352328261814) (lf 136352328261814)) (node (lf 778331) (lf 945860936114782244) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 828739301008605196) (lf 1056891) (lf 1056891))) (node (node (lf 6509830161) (lf 1080969474624847936) (lf 9003002007648207601732) (lf 6509830161)) (node (lf 15503843527) (lf 7822284278442500816950) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 1004423675128807474) (lf 16577798375) (lf 16577798375)) (node (lf 3375385) (lf 909808493555744788) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1106053) (lf 3277107) (lf 8560117993903508357140) (lf 1106053)) (node (lf 1351717) (lf 963886881576763476) (lf 1098993765584617552) (lf 1351717)) (node (lf 1053962173398212802) (lf 8265069192104676802624) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7181262891) (lf 1004413780731969604) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885787659) (lf 3260771) (lf 7305739405685070168100) (lf 2885787659)) (node (lf 1433647) (lf 8264961079325340647440) (lf 1433647) (lf 1433647)) (node (lf 133605361377491) (lf 738665112055087112) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662515) (lf 630578719991365640) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 1135014318145765392) (lf 882798990016774186) (lf 1220629)) (node (lf 65424633258007) (lf 8855364980474223640600) (lf 65424633258007) (lf 65424633258007)) (node (lf 2040033) (lf 860285395295158292) (lf 2040033) (lf 2040033)) (node (lf 16712114409) (lf 8707745983091911983112) (lf 16712114409) (lf 16712114409))) (node (node (lf 14698111115) (lf 1116988376039227438) (lf 1098976173398556722) (lf 14698111115)) (node (lf 16980123835) (lf 1117012562409111596) (lf 16980123835) (lf 16980123835)) (node (lf 1892581) (lf 882796792805621798) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 8117450174931155845132) (lf 2023615) (lf 2023615)))) (node (node (node (lf 872488965) (lf 3408193) (lf 1044916484390387732) (lf 872488965)) (node (lf 3288653861) (lf 1008926176385433690) (lf 3288653861) (lf 3288653861)) (node (lf 7315529797) (lf 7896161339924160348238) (lf 7315529797) (lf 7315529797)) (node (lf 7584194605) (lf 1004418178912763974) (lf 7584194605) (lf 7584194605))) (node (node (lf 9887652990688889487364) (lf 3375481) (lf 8117477209723059650596) (lf 9887652990688889487364)) (node (lf 8781505959233624260750) (lf 9150512881256066826256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045589) (lf 909832137216704520) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028083) (lf 738665108900970504) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10268893331) (lf 1008913529116033048) (lf 9003001993354556440618) (lf 10268893331)) (node (lf 9076653869361651826838) (lf 864786790262095916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 990873288258060308) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980598971) (lf 6272559594774731063308) (lf 16980598971) (lf 16980598971))) (node (node (lf 270359) (lf 1135007172595253302) (lf 945857082321141816) (lf 270359)) (node (lf 11806492703664705503264) (lf 7896071250339426730030) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1876069) (lf 1062972119015325738) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 8707854071681992327180) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13221666949) (lf 3375437) (lf 7453232293481722200100) (lf 13221666949)) (node (lf 3825606665) (lf 6420151563962208682000) (lf 3825606665) (lf 3825606665)) (node (lf 131405532717255) (lf 8265123246295321624660) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 1098989367538212938) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892968591) (lf 3408255) (lf 765703199339659302) (lf 13892968591)) (node (lf 62125695672337) (lf 783709901133545496) (lf 62125695672337) (lf 62125695672337)) (node (lf 134705007206597) (lf 860277698176778252) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986896983) (lf 747672310303211528) (lf 7986896983) (lf 7986896983))) (node (node (lf 10330428896601853558792) (lf 117658683621420) (lf 1062950674377408560) (lf 10330428896601853558792)) (node (lf 466969) (lf 864793387331960876) (lf 466969) (lf 466969)) (node (lf 139103322218715) (lf 860288694903832612) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599005) (lf 8560027917512914272268) (lf 16980599005) (lf 16980599005))) (node (node (lf 1826971) (lf 1116999922454822970) (lf 8117477227315245695044) (lf 1826971)) (node (lf 11953940565910645915652) (lf 9150539919346505515054) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676933) (lf 127556167467056) (lf 15906676933) (lf 15906676933)) (node (lf 3326211) (lf 8707601874500905631764) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 882795691481890852) (lf 13356032135)) (node (lf 1053937981793255562) (lf 1080943082922672144) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6510223377) (lf 9150593986731289870426) (lf 6510223377) (lf 6510223377)) (node (lf 111225898279995991730552880) (lf 1062970465587028060) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 87970662154376) (lf 864780748316999696) (lf 882796791798988838) (lf 87970662154376)) (node (lf 8929061901273685835922) (lf 8264925054926368129048) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 990896930777956364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621122665) (lf 1098953083654111240) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10805780617) (lf 878301994572759086) (lf 127550328799280) (lf 10805780617)) (node (lf 136352328261784) (lf 1008919572671741996) (lf 136352328261784) (lf 136352328261784)) (node (lf 1827035) (lf 990882084351082532) (lf 1827035) (lf 1827035)) (node (lf 1007735) (lf 945832893065068556) (lf 1007735) (lf 1007735))) (node (node (lf 1581217) (lf 1135012670153392192) (lf 8707854103567829532742) (lf 1581217)) (node (lf 8486466157489704943750) (lf 8265096208204882935862) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 1098983324385181746) (lf 16577781959) (lf 16577781959)) (node (lf 3490073) (lf 1044916484390125588) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 7453367392674450538516) (lf 1597573)) (node (lf 125355399856260) (lf 1080980466318344227) (lf 1062977062656868432) (lf 125355399856260)) (node (lf 8634058124478159274122) (lf 8855392024062220468288) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726059) (lf 1004418178778546244) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403029131) (lf 3285391) (lf 8560118002699601379364) (lf 10403029131)) (node (lf 91276186993368266130636814) (lf 7822284257551779889168) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8929188018558074372242) (lf 105012487651336) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315699) (lf 6051198663690790535176) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981044251920580612) (lf 878297595049787416) (lf 1044928579018031146) (lf 10182981044251920580612)) (node (lf 93696104730989123407757334) (lf 8855392002071987912728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1117015867253227672) (lf 882810540257738772) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 141303956185273) (lf 8560199052099731406856) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14832328845) (lf 837769597188259894) (lf 9003074055346641010738) (lf 14832328845)) (node (lf 532543) (lf 1135030259721961516) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 122606687223846) (lf 1876131) (lf 1876131)) (node (lf 9445859000902036996286) (lf 909804095912099852) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 8560235087493820203028) (lf 2483134469)) (node (lf 3825606695) (lf 1135026965952036954) (lf 3825606695) (lf 3825606695)) (node (lf 7315529741) (lf 8265105228598277226574) (lf 7315529741) (lf 7315529741)) (node (lf 1135039063399416036) (lf 1062972120894373958) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1171471) (lf 3506553) (lf 990882084149657636) (lf 1171471)) (node (lf 62125695688749) (lf 9150539902853831098384) (lf 62125695688749) (lf 62125695688749)) (node (lf 16443416787) (lf 990896930509520904) (lf 16443416787) (lf 16443416787)) (node (lf 139104664461525) (lf 7305649318299359805448) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282159251) (lf 1135014318682636312) (lf 882803388063301680) (lf 12282159251)) (node (lf 466999) (lf 1008901980485435436) (lf 466999) (lf 466999)) (node (lf 1810525) (lf 1062930883168428052) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 8117234002149041668108) (lf 16846250171) (lf 16846250171))) (node (node (lf 221199) (lf 927843788759089210) (lf 1098979471933440056) (lf 221199)) (node (lf 1153027620231119008) (lf 9150449847353957941294) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047258149) (lf 122607894986800) (lf 7047258149) (lf 7047258149)) (node (lf 17249018097) (lf 9003074034455920082956) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1006706695) (lf 3408207) (lf 8707610890496253411364) (lf 1006706695)) (node (lf 10920940896786848202788) (lf 8264825971336519286800) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1071978770998051014) (lf 9298167936022699835476) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911055) (lf 129757338239056) (lf 16040911055) (lf 16040911055))) (node (node (lf 44531361882121) (lf 3539327) (lf 909818389160394790) (lf 44531361882121)) (node (lf 62126769446929) (lf 927825091356885016) (lf 62126769446929) (lf 62126769446929)) (node (lf 1761367) (lf 105012756086796) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 765686706665242632) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094462613) (lf 123156241842220) (lf 945863679390810160) (lf 101715094462613)) (node (lf 8120705081) (lf 1116994970222805036) (lf 8120705081) (lf 8120705081)) (node (lf 16980353243) (lf 1004410480049553444) (lf 16980353243) (lf 16980353243)) (node (lf 141304224653533) (lf 8560036924712169029644) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1564815) (lf 927848738507571264) (lf 990899676335702084) (lf 1564815)) (node (lf 1026937276495052932) (lf 8265123225404600696878) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369543845) (lf 134153237332016) (lf 15369543845) (lf 15369543845)) (node (lf 3211529) (lf 8560036929110215540756) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1677795335) (lf 3490139) (lf 990882084149395492) (lf 1677795335)) (node (lf 26941055131661) (lf 6862972500923845558288) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 105012756471820) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 1062977068226936936) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5570207763) (lf 954870333050617872) (lf 9002893904764476096550) (lf 5570207763)) (node (lf 3422855189) (lf 7084369463003828371480) (lf 3422855189) (lf 3422855189)) (node (lf 14430150809) (lf 1044957718492545036) (lf 14430150809) (lf 14430150809)) (node (lf 13872528070710259515448) (lf 8707664918298619166728) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1269787) (lf 878307492130979886) (lf 1098993765584617520) (lf 1269787)) (node (lf 11585104751532957909018) (lf 963886874261880876) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12987084341976450695248) (lf 1062954526426628132) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 974943) (lf 1098955282677366796) (lf 974943) (lf 974943))) (node (node (lf 12953329809) (lf 954876383787122766) (lf 990902974870585418) (lf 12953329809)) (node (lf 1630345) (lf 8265105215404137693238) (lf 1630345) (lf 1630345)) (node (lf 8121098345) (lf 1004411580903374904) (lf 8121098345) (lf 8121098345)) (node (lf 3522847) (lf 7231925398996240449556) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3522871) (lf 9002893894868871446548) (lf 1597575)) (node (lf 56628540203047) (lf 1135023667417153620) (lf 9003002015344788996178) (lf 56628540203047)) (node (lf 5436432397) (lf 8855401031261475225664) (lf 5436432397) (lf 5436432397)) (node (lf 16846250155) (lf 1044942872669577284) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624270987) (lf 3457393) (lf 882795692287361060) (lf 13624270987)) (node (lf 96218744414351) (lf 8855301925681393827856) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995625029) (lf 860288693024784392) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306159701) (lf 6789068426640514777096) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14295441557) (lf 878307490654584856) (lf 828755795293700138) (lf 14295441557)) (node (lf 101717107859607) (lf 8265105198911463276568) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 1004411578487455764) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 1044909887320621064) (lf 2056315) (lf 2056315))) (node (node (lf 14832377997) (lf 927848737836482614) (lf 8117450199120411656248) (lf 14832377997)) (node (lf 1581247) (lf 7822239238048180518958) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 1062972118746890278) (lf 1892515) (lf 1892515)) (node (lf 8658067553) (lf 9002920912068589207564) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 8707908119275567382548) (lf 9463472261)) (node (lf 7046897703) (lf 1117015865977405536) (lf 7046897703) (lf 7046897703)) (node (lf 7315628045) (lf 8855446074954330406990) (lf 7315628045) (lf 7315628045)) (node (lf 138554371817700) (lf 990902981514461258) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9731956875) (lf 3375485) (lf 8117513238520078680100) (lf 9731956875)) (node (lf 35737416622097) (lf 8265123208911926280208) (lf 35737416622097) (lf 35737416622097)) (node (lf 134704470319301) (lf 1062924286098661384) (lf 134704470319301) (lf 134704470319301)) (node (lf 1117027414004498644) (lf 8560027915313891016712) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14429905047) (lf 107214597963820) (lf 1062947375842476080) (lf 14429905047)) (node (lf 35737953558553) (lf 864791188308672556) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241869909) (lf 1099000914557960212) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672658419804) (lf 6125057699778824273932) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319067) (lf 963877535123947578) (lf 9003002001051137835064) (lf 1319067)) (node (lf 680003) (lf 8265069182209072152622) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 122608834625584) (lf 7852564549) (lf 7852564549)) (node (lf 17248952513) (lf 6789140490831622602772) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9597689991) (lf 3162451) (lf 6789167521225479897124) (lf 9597689991)) (node (lf 58827831877675) (lf 819734300642869264) (lf 58827831877675) (lf 58827831877675)) (node (lf 8781650092016033906830) (lf 9150566962934502342742) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 1044950569250971730) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849072136) (lf 89619861700624) (lf 1098969576328527910) (lf 82209907429036952849072136)) (node (lf 92487031319406406267060242) (lf 1008889885857513496) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 14430134471) (lf 1004403881369075724) (lf 14430134471) (lf 14430134471)) (node (lf 16712130743) (lf 828737101985349640) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416393367) (lf 131954482479148) (lf 1098986069003108400) (lf 12416393367)) (node (lf 136902151184567) (lf 963875879145439276) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353237) (lf 909817291058266148) (lf 16980353237) (lf 16980353237)) (node (lf 16980549869) (lf 765688907835981836) (lf 16980549869) (lf 16980549869))) (node (node (lf 2214797329) (lf 981890282822516800) (lf 8117513256112264724548) (lf 2214797329)) (node (lf 12027664488512300269574) (lf 9298167915131978907694) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274567) (lf 882803389875388466) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 9002776801278559600660) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9731907719) (lf 3408225) (lf 6789203550022498926628) (lf 9731907719)) (node (lf 59926403964941) (lf 7895990169053459496976) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438020456222141603906) (lf 105015709261880) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140753663525096) (lf 1099005860212703327) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 12013707411) (lf 981891930814890000) (lf 1044926379995037734) (lf 12013707411)) (node (lf 7852204069) (lf 7822257240352062128152) (lf 7852204069) (lf 7852204069)) (node (lf 2040023) (lf 1098955282677751820) (lf 2040023) (lf 2040023)) (node (lf 136905775554793) (lf 828737103596027912) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107389979) (lf 963865988708352046) (lf 1099005860212703280) (lf 6107389979)) (node (lf 16845856947) (lf 1117009263874179116) (lf 16845856947) (lf 16845856947)) (node (lf 12987084341976450596896) (lf 1098968476817285156) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105583) (lf 7453313345080875483148) (lf 2105583) (lf 2105583))) (node (node (lf 303139) (lf 1008919579315667022) (lf 8117513259410799607882) (lf 303139)) (node (lf 15637979273) (lf 9150666024534118629430) (lf 15637979273) (lf 15637979273)) (node (lf 16712016103) (lf 990896933730746424) (lf 16712016103) (lf 16712016103)) (node (lf 3391789) (lf 8707664924895688933396) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 155653) (lf 3457327) (lf 828743700665794580) (lf 155653)) (node (lf 1368227) (lf 1135020366734786638) (lf 9003074068540780544074) (lf 1368227)) (node (lf 58829979607051) (lf 8855446063959214129210) (lf 58829979607051) (lf 58829979607051)) (node (lf 1117024664621465828) (lf 1004411581708681284) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 684626317392527492) (lf 3539297) (lf 8707664933691781955620) (lf 684626317392527492)) (node (lf 11068532859376786292772) (lf 9297942718657935556624) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 120410953392339) (lf 666607518017028104) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577896691) (lf 630578717843881992) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161240211) (lf 1116982327450206224) (lf 9003056034351061729318) (lf 14161240211)) (node (lf 1387172460662915092) (lf 7822347312344609701912) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 2040021) (lf 1004393986301149204) (lf 2040021) (lf 2040021)) (node (lf 16712130745) (lf 882780299124572168) (lf 16712130745) (lf 16712130745))) (node (node (lf 1794203) (lf 1008913530592428078) (lf 9002893911361545863218) (lf 1794203)) (node (lf 138001260109995) (lf 1135024762163740716) (lf 138001260109995) (lf 138001260109995)) (node (lf 843843) (lf 1004400584578973734) (lf 843843) (lf 843843)) (node (lf 2056383) (lf 9002839847275296391180) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597587) (lf 3506491) (lf 9002920916466635718676) (lf 1597587)) (node (lf 1035923583015338118) (lf 1117010368419266646) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6241738765) (lf 9298167925027583557696) (lf 6241738765) (lf 6241738765)) (node (lf 68726792478765) (lf 1099000917779185732) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1155085) (lf 3277173) (lf 9002893903664964468772) (lf 1155085)) (node (lf 1071961176664260774) (lf 8043708236831480463376) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158293) (lf 891817738707189768) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389566565) (lf 9002677715489687502856) (lf 8389566565) (lf 8389566565))) (node (node (lf 3691192343) (lf 963877532842246168) (lf 1062942977796210730) (lf 3691192343)) (node (lf 7010591510958326464662) (lf 9298239960631389061144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855819) (lf 945837291984273428) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599027) (lf 9003056017858387312648) (lf 16980599027) (lf 16980599027))) (node (node (lf 1810573) (lf 1008913531129298998) (lf 909828285167910968) (lf 1810573)) (node (lf 11806208975238511067168) (lf 9150422825756193669166) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1990819) (lf 882810541734133802) (lf 1990819) (lf 1990819)) (node (lf 8657969249) (lf 1098955282677628940) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11074117765) (lf 3260743) (lf 6567788577942053109796) (lf 11074117765)) (node (lf 3825508361) (lf 1135039060579942512) (lf 3825508361) (lf 3825508361)) (node (lf 61028197556295) (lf 8265105231896812109908) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449731119) (lf 1044957722653294666) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706443) (lf 3539325) (lf 8707908128071660404772) (lf 13892706443)) (node (lf 7583703085) (lf 9150666003643397701648) (lf 7583703085) (lf 7583703085)) (node (lf 16443416773) (lf 860268902083624972) (lf 16443416773) (lf 16443416773)) (node (lf 8121147495) (lf 6789149491433807593480) (lf 8121147495) (lf 8121147495))) (node (node (lf 31337759285257) (lf 113260637044780) (lf 945857082320945200) (lf 31337759285257)) (node (lf 532537) (lf 1080963973643681836) (lf 532537) (lf 532537)) (node (lf 8389402717) (lf 122606552743972) (lf 8389402717) (lf 8389402717)) (node (lf 16980599029) (lf 7231862344203410636812) (lf 16980599029) (lf 16980599029))) (node (node (lf 1269911) (lf 1080966176089964602) (lf 9002902928456405270596) (lf 1269911)) (node (lf 1613893) (lf 8043735274921919152174) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 120959097602096) (lf 15638241477) (lf 15638241477)) (node (lf 3227907) (lf 7748371182666264117268) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 9002776810074652622884) (lf 13355835527)) (node (lf 129205167055019) (lf 963849490866208784) (lf 129205167055019) (lf 129205167055019)) (node (lf 53331750412305) (lf 9150666042126304673878) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129454063665) (lf 1044956066809110620) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 79724123619464) (lf 878301992559493136) (lf 8117396146029278461990) (lf 79724123619464)) (node (lf 1089973376620322978) (lf 7600842268271616311320) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16577650839) (lf 909804096918732812) (lf 16577650839) (lf 16577650839)) (node (lf 16577650871) (lf 990866690986606600) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268876937) (lf 138549404860460) (lf 1098989367538040880) (lf 10268876937)) (node (lf 1116998273120780440) (lf 1135012667535654956) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 778327) (lf 945846088077295652) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 882782497342357516) (lf 1056887) (lf 1056887))) (node (node (lf 6510092321) (lf 1080971125838446656) (lf 8707908145663846449220) (lf 6510092321)) (node (lf 13893165191) (lf 8855301946572114755638) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 1044940128856637490) (lf 15638257831) (lf 15638257831)) (node (lf 3408153) (lf 81369229557780) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 8707691946493453205524) (lf 1138821)) (node (lf 368677) (lf 981901280086278228) (lf 1044956066809086032) (lf 368677)) (node (lf 981897982089117834) (lf 8855365002464456196160) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040960235) (lf 122608700489796) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033385995) (lf 3309923) (lf 7453313358275015016484) (lf 5033385995)) (node (lf 26941189349415) (lf 9150404794865009737744) (lf 26941189349415) (lf 26941189349415)) (node (lf 120410953375891) (lf 1004392885984198664) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880275) (lf 8559919828922833928200) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677893651) (lf 89620398571544) (lf 909820588183650346) (lf 1677893651)) (node (lf 93694038668630720082395158) (lf 7896161310237346398232) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1843353) (lf 1004400583371014164) (lf 1843353) (lf 1843353)) (node (lf 136905641238713) (lf 9002893888271801679880) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698373275) (lf 1116999921649516590) (lf 9003001997752602951730) (lf 14698373275)) (node (lf 2072763) (lf 1135026961187029036) (lf 2072763) (lf 2072763)) (node (lf 1925349) (lf 1004410480183771174) (lf 1925349) (lf 1925349)) (node (lf 1958111) (lf 8560172032700990390284) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 1062930883168305172) (lf 1409359877)) (node (lf 3825524773) (lf 1080983768276009050) (lf 3825524773) (lf 3825524773)) (node (lf 5436383245) (lf 8043735292514105196622) (lf 5436383245) (lf 5436383245)) (node (lf 8389500973) (lf 990900776048754758) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731940491) (lf 3408249) (lf 8560199067492894195748) (lf 9731940491)) (node (lf 3288719405) (lf 7896161305839299887120) (lf 3288719405) (lf 3288719405)) (node (lf 64327135043605) (lf 1004413776705437704) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576213) (lf 6567779555349635563528) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10268893319) (lf 1080953530968047640) (lf 8707908131370195288106) (lf 10268893319)) (node (lf 9076653868811560468630) (lf 927837185984806956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 1004423673115541524) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315739) (lf 666609713886167052) (lf 16846315739) (lf 16846315739))) (node (node (lf 270351) (lf 1135014320695902262) (lf 990893079265935416) (lf 270351)) (node (lf 96718788228421268019740704) (lf 8043645202929371578414) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315726437) (lf 105015306240048) (lf 7315726437) (lf 7315726437)) (node (lf 17249050865) (lf 9003001976861882023948) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221798021) (lf 3391821) (lf 747687703466000420) (lf 13221798021)) (node (lf 7046897713) (lf 6715299469142098378768) (lf 7046897713) (lf 7046897713)) (node (lf 113813078204559) (lf 8855419056655101018196) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 122610311200848) (lf 16175194287) (lf 16175194287))) (node (node (lf 7600842263877932630150) (lf 3441023) (lf 801731996492890150) (lf 7600842263877932630150)) (node (lf 4362477585) (lf 819738698689380376) (lf 4362477585) (lf 4362477585)) (node (lf 121510330671253) (lf 738667311078342668) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986896951) (lf 8560036922513145774088) (lf 7986896951) (lf 7986896951))) (node (node (lf 10330428900450345598984) (lf 117660831105068) (lf 1098979471933243440) (lf 10330428900450345598984)) (node (lf 991289) (lf 954865381221548076) (lf 991289) (lf 991289)) (node (lf 15101305051) (lf 1004403882979688484) (lf 15101305051) (lf 15101305051)) (node (lf 141304224719085) (lf 8707601870102859120652) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1237135) (lf 1135009371618508858) (lf 8707773037675025088580) (lf 1237135)) (node (lf 15369674949) (lf 9298113871936450363438) (lf 15369674949) (lf 15369674949)) (node (lf 15906676901) (lf 127550328922160) (lf 15906676901) (lf 15906676901)) (node (lf 3482023) (lf 9002749779680795328532) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 891802890870849572) (lf 7305658333200028598407)) (node (lf 1053944578863022218) (lf 1116971880478507024) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7583965201) (lf 9150666047623862812768) (lf 7583965201) (lf 7583965201)) (node (lf 132507192107241) (lf 1062972122370768988) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1204243) (lf 878307490117713936) (lf 7748515307749944885286) (lf 1204243)) (node (lf 3825623077) (lf 8855220865286147522584) (lf 3825623077) (lf 3825623077)) (node (lf 15101255893) (lf 990868890211549196) (lf 15101255893) (lf 15101255893)) (node (lf 66528306077753) (lf 6789203534629336137736) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12416458905) (lf 837765199141748782) (lf 129749620490288) (lf 12416458905)) (node (lf 1531963) (lf 1080977167783411756) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 1004423674189283364) (lf 1827031) (lf 1827031)) (node (lf 1007727) (lf 990868890009862156) (lf 1007727) (lf 1007727))) (node (node (lf 1843361) (lf 1135014321366990912) (lf 9003002008747719229510) (lf 1843361)) (node (lf 1630405) (lf 8855392018564662329398) (lf 1630405) (lf 1630405)) (node (lf 16577781927) (lf 1099000916571226162) (lf 16577781927) (lf 16577781927)) (node (lf 3244315) (lf 1062930883168043028) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 882786896194338836) (lf 1138823)) (node (lf 125355399856260) (lf 1080980466318344259) (lf 1099005860212703312) (lf 125355399856260)) (node (lf 5436432453) (lf 9150539929242110165056) (lf 5436432453) (lf 5436432453)) (node (lf 16040943819) (lf 990899676537126980) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 3375473) (lf 8707691955289546227748) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 7896071233846752313360) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8929206032956583854226) (lf 122604673695752) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16309182643) (lf 6124985639985762959368) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268876947) (lf 819744752580083736) (lf 1062942977795948586) (lf 10268876947)) (node (lf 101717107957927) (lf 9150539907251877609496) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 882786897200971796) (lf 1794139) (lf 1794139)) (node (lf 17249018041) (lf 8707773004689676255240) (lf 17249018041) (lf 17249018041))) (node (node (lf 1810587) (lf 878304194132918326) (lf 7453367412465659838520) (lf 1810587)) (node (lf 516155) (lf 1117024657037197356) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 1004418176765280294) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 7748542315054057996300) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 9002956945263654748180) (lf 4630618117)) (node (lf 3288653833) (lf 1080987066810892384) (lf 3288653833) (lf 3288653833)) (node (lf 7315628101) (lf 9150548944137946316878) (lf 7315628101) (lf 7315628101)) (node (lf 1135039063399416036) (lf 1098987168514957382) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3154255887) (lf 3539321) (lf 1044925280483409956) (lf 3154255887)) (node (lf 4362477615) (lf 9298113855443775946768) (lf 4362477615) (lf 4362477615)) (node (lf 14295916693) (lf 1004423672310235144) (lf 14295916693) (lf 14295916693)) (node (lf 9298276040563618513108) (lf 7453223270889304653832) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14429642899) (lf 95668450738220) (lf 97861903990832) (lf 14429642899)) (node (lf 3825655833) (lf 1080959575597105196) (lf 3825655833) (lf 3825655833)) (node (lf 53332555817045) (lf 1062972117538930708) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846119099) (lf 8559955859918876213260) (lf 16846119099) (lf 16846119099))) (node (node (lf 188431) (lf 927848738104918074) (lf 9002956965054864048184) (lf 188431)) (node (lf 1597507) (lf 9298023799943902789678) (lf 1597507) (lf 1597507)) (node (lf 7852630117) (lf 107764957872176) (lf 7852630117) (lf 7852630117)) (node (lf 17249018081) (lf 6125057704176870785044) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2617319431) (lf 3457359) (lf 9002758795676143108132) (lf 2617319431)) (node (lf 1400875) (lf 8855121781696298680336) (lf 1400875) (lf 1400875)) (node (lf 999912930287337614) (lf 9150666041026793046100) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911023) (lf 134155384815696) (lf 16040911023) (lf 16040911023))) (node (node (lf 44533509398541) (lf 123156241842243) (lf 91264834207782) (lf 44533509398541)) (node (lf 1466419) (lf 954846689523761176) (lf 1466419) (lf 1466419)) (node (lf 12617996332616565440534) (lf 122604942131212) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130803) (lf 8707628889501600137224) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893333) (lf 123158389325868) (lf 990899676335603760) (lf 10268893333)) (node (lf 66524816023577) (lf 1135009369000722476) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103322218709) (lf 891802892548751396) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249050861) (lf 8707610877302113878028) (lf 17249050861) (lf 17249050861))) (node (node (lf 1826959) (lf 954870336271843392) (lf 1044942872669454404) (lf 1826959)) (node (lf 1630279) (lf 9298140893534214635566) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 134155384815664) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326217) (lf 9002758786880050085908) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1677795333) (lf 3539291) (lf 1044925280483147812) (lf 1677795333)) (node (lf 59926672416811) (lf 7084333429808762830864) (lf 59926672416811) (lf 59926672416811)) (node (lf 50033618231379) (lf 105013293342740) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507124990184) (lf 1062977062656868447) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5570453523) (lf 963859940119330832) (lf 909818389563260966) (lf 5570453523)) (node (lf 7852154917) (lf 7822239225953552613400) (lf 7852154917) (lf 7852154917)) (node (lf 1843415) (lf 1062926485121916940) (lf 1843415) (lf 1843415)) (node (lf 13872496543863466164280) (lf 9002812823478508863496) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3959644179) (lf 927837191689322542) (lf 1062970465587003440) (lf 3959644179)) (node (lf 11585104751532957843482) (lf 981901273039798316) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12986944728738600452128) (lf 1062939679261450276) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 115457138689183988937637950) (lf 8560090967907697573900) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15100813457) (lf 963883583041880142) (lf 1044946171204337738) (lf 15100813457)) (node (lf 15637995657) (lf 8855401025763917086774) (lf 15637995657) (lf 15637995657)) (node (lf 13282196226605860044900) (lf 1004413779926663224) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522857) (lf 7305712375291212873748) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 7748524305053594992660) (lf 1204363)) (node (lf 100617059360903) (lf 981902379597906006) (lf 9003056058540317540434) (lf 100617059360903)) (node (lf 6241738821) (lf 9298122889031309770816) (lf 6241738821) (lf 6241738821)) (node (lf 15772246187) (lf 1062957277017636932) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 3482023) (lf 7748515306650433257508) (lf 11476885643)) (node (lf 131403384971431) (lf 9150449830861283524624) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045651) (lf 1004403881100640264) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867093) (lf 7231790284410349322248) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295408773) (lf 927848735823216664) (lf 8707691958588081111082) (lf 14295408773)) (node (lf 135802102669479) (lf 9298122867041077215256) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825607806998102042) (lf 909832138022010900) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389615707) (lf 1062924286098538504) (lf 8389615707) (lf 8389615707))) (node (node (lf 1810593) (lf 954870335600754742) (lf 8560172056890246201400) (lf 1810593)) (node (lf 1564859) (lf 8264961095818015064110) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 1098983323579875366) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 945832893065330700) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 9003056024455457079316) (lf 10000343173)) (node (lf 7046750217) (lf 1135030262339436640) (lf 7046750217) (lf 7046750217)) (node (lf 12249124504285802479684) (lf 9150593980134220103758) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 138554573168868) (lf 990902975072010314) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 9731956871) (lf 3391869) (lf 9002956954059747770404) (lf 9731956871)) (node (lf 62126769446959) (lf 9298140877041540218896) (lf 62126769446959) (lf 62126769446959)) (node (lf 134704470319253) (lf 1062972116733624328) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135041812513980628) (lf 8707601867903835865096) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7896026202252887867526) (lf 102265520603180) (lf 1098976173398310960) (lf 7896026202252887867526)) (node (lf 66524816023607) (lf 927841584031383596) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605909) (lf 860278799299035172) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020102025499227619436) (lf 6272631652368769122316) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1319063) (lf 981886984287633466) (lf 8707908139066776682552) (lf 1319063)) (node (lf 1614019) (lf 8855364992568851546158) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 111063492804656) (lf 7852564517) (lf 7852564517)) (node (lf 17248821441) (lf 7231862348601457147924) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10134560903) (lf 3195219) (lf 765702101975515172) (lf 10134560903)) (node (lf 58827831894059) (lf 837748699420786704) (lf 58827831894059) (lf 58827831894059)) (node (lf 6510223439) (lf 9298140915524447191126) (lf 6510223439) (lf 6510223439)) (node (lf 62129856913457) (lf 1062964968028889170) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 79724190736521) (lf 107212047745040) (lf 6789203551122010554406) (lf 79724190736521)) (node (lf 102816619585683) (lf 1080947480969183256) (lf 102816619585683) (lf 102816619585683)) (node (lf 16577650899) (lf 882810539720867852) (lf 16577650899) (lf 16577650899)) (node (lf 16577880279) (lf 882780298319101960) (lf 16577880279) (lf 16577880279))) (node (node (lf 88520954912905) (lf 136347495268387) (lf 111056043720752) (lf 88520954912905)) (node (lf 136901614297241) (lf 981890277923356716) (lf 136901614297241) (lf 136901614297241)) (node (lf 1135030266232520916) (lf 1004413778584485924) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980549853) (lf 8707628891700623392780) (lf 16980549853) (lf 16980549853))) (node (node (lf 4362346521) (lf 981891934036115520) (lf 8707809066472044118084) (lf 4362346521)) (node (lf 12027736546106338197510) (lf 9150666020136072118318) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274535) (lf 1004411580500721714) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 801722100888240148) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10268778631) (lf 3440993) (lf 7231925407792333471780) (lf 10268778631)) (node (lf 26941055082509) (lf 8043564121643404345360) (lf 26941055082509) (lf 26941055082509)) (node (lf 102157552558725185994768402) (lf 107764958093380) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1990771) (lf 1099008059235991647) (lf 1990771) (lf 1990771))) (node (node (lf 14161191059) (lf 1008895936393117712) (lf 1062940778772955174) (lf 14161191059)) (node (lf 7852204053) (lf 7822284261949826400280) (lf 7852204053) (lf 7852204053)) (node (lf 1761433) (lf 860277698713649172) (lf 1761433) (lf 1761433)) (node (lf 16712130805) (lf 8117396129536604045320) (lf 16712130805) (lf 16712130805))) (node (node (lf 10404369013426299748362) (lf 963877534318641198) (lf 1099008059235991600) (lf 10404369013426299748362)) (node (lf 12550758555) (lf 1135023662652096556) (lf 12550758555) (lf 12550758555)) (node (lf 17248821469) (lf 1099000915631702052) (lf 17248821469) (lf 17248821469)) (node (lf 2105567) (lf 828739302619283468) (lf 2105567) (lf 2105567))) (node (node (lf 319523) (lf 1080977171206242382) (lf 9002956974950468698186) (lf 319523)) (node (lf 1908873) (lf 8855301948771138011194) (lf 1908873) (lf 1908873)) (node (lf 136905372803301) (lf 1062972119954849848) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457325) (lf 9002812830075578630164) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155655) (lf 3506479) (lf 7748461254658811691028) (lf 155655)) (node (lf 1400995) (lf 1135020368882270286) (lf 990907372917112912) (lf 1400995)) (node (lf 129207314800843) (lf 7822347334334842257472) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 909834889686761540) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 3162467) (lf 9002812838871671652388) (lf 1138699)) (node (lf 11068532859376786292748) (lf 7084369458605781860368) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 133605092925651) (lf 1004384089891045384) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846332147) (lf 6789032397843495747592) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161436819) (lf 1116999919636250640) (lf 9003074048749571244070) (lf 14161436819)) (node (lf 1499191) (lf 7896134288639582126104) (lf 1499191) (lf 1499191)) (node (lf 1745049) (lf 105013292957716) (lf 1745049) (lf 1745049)) (node (lf 141303956283625) (lf 7748515291257270468616) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550627475) (lf 1080959579020197934) (lf 9002902918560800620594) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 1008926169741606956) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843811) (lf 860288695038050342) (lf 843811) (lf 843811)) (node (lf 2023663) (lf 7453367388276404027404) (lf 2023663) (lf 2023663)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 945837291111841812) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 1135024766928781398) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7315480589) (lf 9150666030031676768320) (lf 7315480589) (lf 7315480589)) (node (lf 8389533805) (lf 1004413780866187334) (lf 8389533805) (lf 8389533805))) (node (node (lf 24740152582149) (lf 3309941) (lf 9002902910864219226148) (lf 24740152582149)) (node (lf 1071961176664260750) (lf 8265069165716397735952) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045637) (lf 891787499385962504) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389566549) (lf 6125057697579801018376) (lf 8389566549) (lf 8389566549))) (node (node (lf 5838675991) (lf 981891931351760920) (lf 8707809052178392956970) (lf 5838675991)) (node (lf 9076653869361651925158) (lf 819750793317302316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407790235) (lf 1004418175557320724) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599019) (lf 9003074032256896827400) (lf 16980599019) (lf 16980599019))) (node (node (lf 990879889287708812) (lf 1080963977066709046) (lf 8117477220718175928376) (lf 990879889287708812)) (node (lf 11806492703664705568816) (lf 7600923345159537033262) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1597603) (lf 882798991828877354) (lf 1597603) (lf 1597603)) (node (lf 8657969217) (lf 8117513225325939146764) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 6789149506826970382372) (lf 13221601413)) (node (lf 7046897701) (lf 1135043458626453624) (lf 7046897701) (lf 7046897701)) (node (lf 100949364644900102929465358) (lf 8855401042256591503444) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 1062960569982378058) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222791) (lf 3359103) (lf 9003056033251550101540) (lf 11745222791)) (node (lf 35737416605713) (lf 9298239956233342550032) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295802005) (lf 666609717040283660) (lf 14295802005) (lf 14295802005)) (node (lf 8121147479) (lf 7231871349203642138632) (lf 8121147479) (lf 8121147479))) (node (node (lf 84626873552489231146975240) (lf 113262784528428) (lf 990893079265738800) (lf 84626873552489231146975240)) (node (lf 4362543129) (lf 1116992771199516716) (lf 4362543129) (lf 4362543129)) (node (lf 8389369941) (lf 860285396368900132) (lf 8389369941) (lf 8389369941)) (node (lf 139105067180253) (lf 7453223273088327909388) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1269903) (lf 1080971125435793466) (lf 909834882237677636) (lf 1269903)) (node (lf 6778691653) (lf 8265096203806836424750) (lf 6778691653) (lf 6778691653)) (node (lf 15638241445) (lf 120952655151152) (lf 15638241445) (lf 15638241445)) (node (lf 3285391) (lf 8117306064141126238228) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 801730896981262372) (lf 11208417415)) (node (lf 837765199679471754) (lf 981863889644126224) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62127843434513) (lf 9298276023513268551766) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279995991999184976) (lf 1044957723861254236) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 87970662170764) (lf 837759150552727568) (lf 8560118003799113007142) (lf 87970662170764)) (node (lf 1089971177395601554) (lf 7822203197156533583896) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135804116164807) (lf 122604942393356) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 1044909887320358920) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416393365) (lf 138551552344108) (lf 115454224498736) (lf 12416393365)) (node (lf 136351858475160) (lf 954876376337989676) (lf 136351858475160) (lf 136351858475160)) (node (lf 778319) (lf 1004418176631062564) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 909804095509233676) (lf 1056879) (lf 1056879))) (node (node (lf 1319065) (lf 1116998271643877440) (lf 9003056050843736145988) (lf 1319065)) (node (lf 14430036103) (lf 9150449851752004452406) (lf 14430036103) (lf 14430036103)) (node (lf 16040911047) (lf 1062954527366152242) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 945837291111579668) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 9002839851673342902292) (lf 1204357)) (node (lf 11074289796) (lf 1008922875703066708) (lf 1062970465587003472) (lf 11074289796)) (node (lf 1053955576127045770) (lf 7896161332227578953792) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846266603) (lf 945863686705791044) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033517067) (lf 3342691) (lf 828752496758816804) (lf 5033517067)) (node (lf 61026184060971) (lf 7822257235954015617040) (lf 61026184060971) (lf 61026184060971)) (node (lf 8929206034056162730178) (lf 1004393985495842824) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880243) (lf 8707493781512778776584) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677893637) (lf 107212584615960) (lf 93463857463338) (lf 1677893637)) (node (lf 93696104730989123407855654) (lf 8043735262827291246616) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711950489) (lf 828743701672427540) (lf 16711950489) (lf 16711950489)) (node (lf 16712114361) (lf 9002902895471056437256) (lf 16712114361) (lf 16712114361))) (node (node (lf 1269909) (lf 1135002774548742190) (lf 8707908135768241799218) (lf 1269909)) (node (lf 2072769) (lf 1080987063388209196) (lf 2072769) (lf 2072769)) (node (lf 1990885) (lf 1004411579695415334) (lf 1990885) (lf 1990885)) (node (lf 1958079) (lf 8707745985290935238668) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 1098959680724140052) (lf 4630585349)) (node (lf 2617548809) (lf 1080983770423492698) (lf 2617548809) (lf 2617548809)) (node (lf 7315628113) (lf 8265096221399022469198) (lf 7315628113) (lf 7315628113)) (node (lf 139104396091627) (lf 1044943972181205062) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731940485) (lf 3424633) (lf 8707773020082839044132) (lf 9731940485)) (node (lf 35737416622125) (lf 8265096187314162008080) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832804051) (lf 945860934235734024) (lf 14832804051) (lf 14832804051)) (node (lf 139104933028069) (lf 6789140484234552836104) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282175639) (lf 1080971123154092056) (lf 9003074050948594499626) (lf 12282175639)) (node (lf 1515577) (lf 954858784151683116) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 1044916484390510612) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315707) (lf 6789068428839538032652) (lf 16846315707) (lf 16846315707))) (node (node (lf 778273) (lf 864793393975787578) (lf 1044936275599687736) (lf 778273)) (node (lf 12953526433) (lf 8265006131814288850990) (lf 12953526433) (lf 12953526433)) (node (lf 7852597349) (lf 122607492284464) (lf 7852597349) (lf 7852597349)) (node (lf 17249050849) (lf 8707908114877520871436) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 7231862348606289805445) (lf 3457357) (lf 8117315080136474017828) (lf 7231862348606289805445)) (node (lf 7046832137) (lf 7084234350616960499728) (lf 7046832137) (lf 7046832137)) (node (lf 131405532717199) (lf 8855446078252865290324) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 127556167467088) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187857) (lf 3473791) (lf 828753594659766310) (lf 1187857)) (node (lf 7583834161) (lf 837753097467297816) (lf 7583834161) (lf 7583834161)) (node (lf 134704470204565) (lf 1004392886252634124) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986798679) (lf 8707610875103090622472) (lf 7986798679) (lf 7986798679))) (node (node (lf 10330428900450345582600) (lf 119857706909740) (lf 909834881834975280) (lf 10330428900450345582600)) (node (lf 8120639513) (lf 1008908577555300396) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766869) (lf 882810541331480612) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719069) (lf 9002749775282748817420) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1564823) (lf 1135014320964337722) (lf 9002920942854914785348) (lf 1564823)) (node (lf 14295801989) (lf 8265105211006091182126) (lf 14295801989) (lf 14295801989)) (node (lf 16443547845) (lf 129755190755376) (lf 16443547845) (lf 16443547845)) (node (lf 3383707) (lf 7231871355800711905300) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 3440987) (lf 909817289648767012) (lf 1122313)) (node (lf 8633913991695749628042) (lf 1134986279256424464) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192721) (lf 9298240000213807661152) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419347177) (lf 1098999263142862940) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1812111379) (lf 927831143100301328) (lf 8560172046994641551398) (lf 1812111379)) (node (lf 3825623061) (lf 9150368770466037219352) (lf 3825623061) (lf 3825623061)) (node (lf 1761493) (lf 1004423672578670604) (lf 1761493) (lf 1761493)) (node (lf 13872528070710259515496) (lf 801715505831755784) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12416393353) (lf 878304193596047406) (lf 134148203872304) (lf 12416393353)) (node (lf 32439015923739) (lf 1117005965339246636) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827023) (lf 1044940127917113380) (lf 1827023) (lf 1827023)) (node (lf 1007711) (lf 1044912086343614476) (lf 1007711) (lf 1007711))) (node (node (lf 10805780625) (lf 954876376337989667) (lf 8707908146763358076998) (lf 10805780625)) (node (lf 13356277897) (lf 9150539923744552026166) (lf 13356277897) (lf 13356277897)) (node (lf 15503777959) (lf 882806688410271800) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 1098959680723877908) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3473719) (lf 7748515297854340235284) (lf 1204359)) (node (lf 1368103) (lf 1080980471888609364) (lf 1099008059235991632) (lf 1368103)) (node (lf 6241787979) (lf 9298113881832055013440) (lf 6241787979) (lf 6241787979)) (node (lf 16040943787) (lf 1004423676336767044) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 3408241) (lf 9002839860469435924516) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 8043645186436697161744) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929206034056095482002) (lf 860285394489851912) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 666607514862911496) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295408787) (lf 878301993096364056) (lf 1098971775351783466) (lf 14295408787)) (node (lf 101717107957911) (lf 9298113859841822457880) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 1004410478975811604) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712016057) (lf 9002920909869565952008) (lf 16712016057) (lf 16712016057))) (node (node (lf 1319061) (lf 864791194952532022) (lf 882806687403638840) (lf 1319061)) (node (lf 516151) (lf 1135039055815114796) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 1004423674323501094) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 8117477196528920117260) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 8707854076080038838292) (lf 4630683653)) (node (lf 7046832167) (lf 1080987068958376032) (lf 7046832167) (lf 7046832167)) (node (lf 6241689613) (lf 9298122896727891165262) (lf 6241689613) (lf 6241689613)) (node (lf 131957302051044) (lf 1099000917913403462) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5301739535) (lf 3187075) (lf 1062939679261327396) (lf 5301739535)) (node (lf 3288719377) (lf 8265105194513416765456) (lf 3288719377) (lf 3288719377)) (node (lf 121510330785989) (lf 1044909887320743944) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135043461982863588) (lf 738665111048454152) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12282159239) (lf 107214061027372) (lf 990889780730806320) (lf 12282159239)) (node (lf 8120639543) (lf 1116988373152940076) (lf 8120639543) (lf 8120639543)) (node (lf 6510321755) (lf 1098983322371915796) (lf 6510321755) (lf 6510321755)) (node (lf 9298289549712696230074) (lf 8707529812508821061644) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778263) (lf 954870335869190202) (lf 8560280143281303289912) (lf 778263)) (node (lf 565315) (lf 7822347324439237607470) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 107758515421232) (lf 7315693637) (lf 7315693637)) (node (lf 17249018049) (lf 6272631656766815633428) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4764803079) (lf 3490127) (lf 765702099828031524) (lf 4764803079)) (node (lf 32438747504683) (lf 9150269686876188377104) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998050958) (lf 9298239993616737894484) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040714415) (lf 990907373118521426) (lf 16040714415) (lf 16040714415))) (node (node (lf 44533509398537) (lf 734170311808974864) (lf 1044926379994775590) (lf 44533509398537)) (node (lf 3959873587) (lf 963853888912719896) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248672278) (lf 860285394758287372) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130791) (lf 9002776794681489833992) (lf 16712130791) (lf 16712130791))) (node (node (lf 101715094462601) (lf 131952334995500) (lf 1044942872669356080) (lf 101715094462601)) (node (lf 8120639513) (lf 927847081589604396) (lf 8120639513) (lf 8120639513)) (node (lf 15101305045) (lf 1004411579561197604) (lf 15101305045) (lf 15101305045)) (node (lf 17249050845) (lf 765688905688498188) (lf 17249050845) (lf 17249050845))) (node (node (lf 8191210140627507527822) (lf 963875884313002048) (lf 1062957271447371844) (lf 8191210140627507527822)) (node (lf 56630687948871) (lf 8855446057362144362542) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 860288695843356722) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 765693303735009300) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1677860873) (lf 3318163) (lf 1062939679261065252) (lf 1677860873)) (node (lf 24741897609229) (lf 7600842263873569800208) (lf 24741897609229) (lf 24741897609229)) (node (lf 47834460741651) (lf 122606687084582) (lf 47834460741651) (lf 47834460741651)) (node (lf 140753663541484) (lf 1062977070374420584) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10134659219) (lf 963877532305375248) (lf 8560199068592405823526) (lf 10134659219)) (node (lf 7852154901) (lf 8855256894083166552088) (lf 7852154901) (lf 7852154901)) (node (lf 16711950551) (lf 1062972117002059788) (lf 16711950551) (lf 16711950551)) (node (lf 13872528070710259417144) (lf 7231952413996934955016) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3959644171) (lf 927848737299611694) (lf 1098999263142838320) (lf 3959644171)) (node (lf 12550824107) (lf 1008922871206674476) (lf 12550824107) (lf 12550824107)) (node (lf 12987084341976450695200) (lf 1062972118612672548) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105595) (lf 9002812825677532119052) (lf 2105595) (lf 2105595))) (node (node (lf 15101075617) (lf 981897981551394894) (lf 1062960569982255178) (lf 15101075617)) (node (lf 1908933) (lf 8265123229802647207990) (lf 1908933) (lf 1908933)) (node (lf 136905372803303) (lf 105015709139000) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162411) (lf 801722102901522452) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335435) (lf 3391803) (lf 9002902902068126203924) (lf 1335435)) (node (lf 127005875364007) (lf 1008923975214694486) (lf 9003074072938827055186) (lf 127005875364007)) (node (lf 7315480645) (lf 8265123235300205346880) (lf 7315480645) (lf 7315480645)) (node (lf 9224444023324234301610) (lf 1062957271447494724) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624369291) (lf 3506545) (lf 8117450188125295378468) (lf 13624369291)) (node (lf 131403384971407) (lf 9298023783451228373008) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995624981) (lf 882810539452432392) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389599349) (lf 7748299118475156291592) (lf 8389599349) (lf 8389599349))) (node (node (lf 954846693886673028) (lf 954846689523949592) (lf 9002839863767970807850) (lf 954846693886673028)) (node (lf 135802102669463) (lf 8265123213309972791320) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733439179) (lf 909808494965243924) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 9002956938666584981512) (lf 8389615675) (lf 8389615675))) (node (node (lf 1220749) (lf 963877534855512118) (lf 8707746009480191049784) (lf 1220749)) (node (lf 1564855) (lf 7822257252446690033710) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 1099000915765919782) (lf 1925315) (lf 1925315)) (node (lf 8658034801) (lf 990868890010124300) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 9003074038853966594068) (lf 11074084997)) (node (lf 3825606693) (lf 1135030264486920288) (lf 3825606693) (lf 3825606693)) (node (lf 12249124504285802479628) (lf 9298167932724164952142) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1957999) (lf 1004423676739420234) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 3416479) (lf 8560280132286187012132) (lf 11745239183)) (node (lf 62125695688721) (lf 8855446040869469945872) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832804037) (lf 1098953083654234120) (lf 14832804037) (lf 14832804037)) (node (lf 1135043461982748884) (lf 9002749773083725561864) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1253401) (lf 107214866432044) (lf 882806686598234160) (lf 1253401)) (node (lf 3825655833) (lf 954863182198259756) (lf 3825655833) (lf 3825655833)) (node (lf 8389369947) (lf 1004393987374891044) (lf 8389369947) (lf 8389369947)) (node (lf 14020102025499227619420) (lf 738667307924226060) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1319055) (lf 981891933633462330) (lf 9003056044246666379320) (lf 1319055)) (node (lf 1630403) (lf 9150512897748741242926) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 122609103093808) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 7305649324896429572116) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3277139) (lf 8117333094534983532580) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 864770297587662864) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7583965263) (lf 8855446079352376918102) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695761) (lf 1062972121699680338) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88520417976457) (lf 783715955024183312) (lf 8560090982201348735014) (lf 88520417976457)) (node (lf 133603213631667) (lf 1116976278525018136) (lf 133603213631667) (lf 133603213631667)) (node (lf 14430134423) (lf 882782499154460684) (lf 14430134423) (lf 14430134423)) (node (lf 16577880247) (lf 909801896485978120) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715631349909) (lf 136350381572140) (lf 945866977925742640) (lf 101715631349909)) (node (lf 136902151184537) (lf 1008911876090232876) (lf 136902151184537) (lf 136902151184537)) (node (lf 1826911) (lf 105014366961700) (lf 1826911) (lf 1826911)) (node (lf 16980484317) (lf 9002776796880513089548) (lf 16980484317) (lf 16980484317))) (node (node (lf 6509830169) (lf 1008911880586788928) (lf 9002956971651933814852) (lf 6509830169)) (node (lf 12027736550504384708614) (lf 9298239972726016966702) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6912794663) (lf 909832140035276850) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 828743699055116308) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9731907717) (lf 3473761) (lf 7305712384087305895972) (lf 9731907717)) (node (lf 59926672416805) (lf 8264925050528321617936) (lf 59926672416805) (lf 59926672416805)) (node (lf 102158438002440724053245970) (lf 122608834625599) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 1099008066416705644) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013723795) (lf 1008913528579162128) (lf 9002956955159259398182) (lf 12013723795)) (node (lf 7852040213) (lf 8265006119719660945432) (lf 7852040213) (lf 7852040213)) (node (lf 16711868569) (lf 738671709124853780) (lf 16711868569) (lf 16711868569)) (node (lf 136905775554745) (lf 8560117987306438590472) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269907) (lf 981880387217866798) (lf 828760193340211250) (lf 1269907)) (node (lf 16845856939) (lf 1008923970718318636) (lf 16845856939) (lf 16845856939)) (node (lf 1153045214564941984) (lf 1004396186532397094) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105535) (lf 8117396131735627300876) (lf 2105535) (lf 2105535))) (node (node (lf 352291) (lf 1080977173353726030) (lf 8707854105766852788298) (lf 352291)) (node (lf 127556637982856) (lf 8043735281518988918842) (lf 127556637982856) (lf 127556637982856)) (node (lf 16175145189) (lf 1098983324787834936) (lf 16175145189) (lf 16175145189)) (node (lf 3359023) (lf 7231952420594004721684) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522863) (lf 8117396136133673811988) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 963886879429279828) (lf 1062964968028782672) (lf 1466531)) (node (lf 120410416439435) (lf 7896134310629814681664) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742763) (lf 909834883244310596) (lf 7315742763) (lf 7315742763))) (node (node (lf 1006739467) (lf 3195235) (lf 7231952429390097743908) (lf 1006739467)) (node (lf 11068532859376786243596) (lf 7822239221555506102288) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 133605361361107) (lf 860277697908342792) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662547) (lf 7453115184498247565320) (lf 16443662547) (lf 16443662547))) (node (node (lf 7748434236364146507923) (lf 1134996725959720976) (lf 828755793683021866) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 8265069170114444247064) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711852185) (lf 122605479002132) (lf 16711852185) (lf 16711852185)) (node (lf 17249018101) (lf 8560172030501967134728) (lf 17249018101) (lf 17249018101))) (node (node (lf 14698111123) (lf 1080971124630487086) (lf 9002920932959310135346) (lf 14698111123)) (node (lf 1581243) (lf 1080983764853276716) (lf 1581243) (lf 1581243)) (node (lf 106994141370981130044981282) (lf 1004403883113906214) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023647) (lf 882782498147827724) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1089541) (lf 3375425) (lf 990873288056635412) (lf 1089541)) (node (lf 8486322024707295297670) (lf 1008926174237950042) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241787973) (lf 9298239982621621616704) (lf 6241787973) (lf 6241787973)) (node (lf 68727060930605) (lf 122608834707526) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3020038157) (lf 3252619) (lf 909817290051633188) (lf 3020038157)) (node (lf 1071961176664227982) (lf 8855364976076177129488) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995510293) (lf 1004411577682149384) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676557187077582389332) (lf 6272631650169745866760) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5838921751) (lf 1008895936929988632) (lf 8707854088174666743850) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 837765192095219756) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 990896931314827284) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599003) (lf 6051198665889813790732) (lf 16980599003) (lf 16980599003))) (node (node (lf 270363) (lf 1080971125167358006) (lf 8707773031077955321912) (lf 270363)) (node (lf 11806492703664705568800) (lf 7822284274044454305838) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8929278100447367282850) (lf 945849386612178986) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657838145) (lf 9002956940865608237068) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11074183301) (lf 3342663) (lf 7231871364596804927524) (lf 11074183301)) (node (lf 7046733833) (lf 684626311150501904) (lf 7046733833) (lf 7046733833)) (node (lf 100949364644900102929432590) (lf 9150548947436481200212) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 1062972121162809418) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706439) (lf 3383707) (lf 9003074047650059616292) (lf 13892706439)) (node (lf 62126769446957) (lf 9298275985030361579536) (lf 62126769446957) (lf 62126769446957)) (node (lf 16443416725) (lf 1004384090159480844) (lf 16443416725) (lf 16443416725)) (node (lf 8121147447) (lf 7453232278088559411208) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428900450345598996) (lf 116561319460908) (lf 1044936275599491120) (lf 10330428900450345598996)) (node (lf 8120705081) (lf 1135007169977434156) (lf 8120705081) (lf 8120705081)) (node (lf 123709890978005) (lf 1004400584444756004) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599021) (lf 738667310071709708) (lf 16980599021) (lf 16980599021))) (node (node (lf 1564827) (lf 1116994973108994106) (lf 7748542345840383574084) (lf 1564827)) (node (lf 5704818693) (lf 8855392014166615818286) (lf 5704818693) (lf 5704818693)) (node (lf 16443613413) (lf 122610311200816) (lf 16443613413) (lf 16443613413)) (node (lf 3293443) (lf 8560027921910960783380) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3539287) (lf 828752495148138532) (lf 13355901063)) (node (lf 1053944579064422562) (lf 1008885487811002384) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7584096337) (lf 8855446081551400173658) (lf 7584096337) (lf 7584096337)) (node (lf 111225898279995991998988336) (lf 1062970471157170268) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 87970662170760) (lf 878304191582781456) (lf 9002839861568947552294) (lf 87970662170760)) (node (lf 1089973376418857106) (lf 7895990173451506008088) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804116164759) (lf 945832893937762316) (lf 135804116164759) (lf 135804116164759)) (node (lf 2039929) (lf 1062924286098276360) (lf 2039929) (lf 2039929))) (node (node (lf 101715631349897) (lf 819750800632234030) (lf 120952453726256) (lf 101715631349897)) (node (lf 1116998273120780440) (lf 963883575726948396) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1843423) (lf 990896932388569124) (lf 1843423) (lf 1843423)) (node (lf 1056863) (lf 76971183046668) (lf 1056863) (lf 1056863))) (node (node (lf 1319057) (lf 1116999922857476160) (lf 9003074065242245660740) (lf 1319057)) (node (lf 127008023109831) (lf 8265069186607118663734) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 1062972119552196658) (lf 16040911015) (lf 16040911015)) (node (lf 3473689) (lf 990873288056373268) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 7305793440084505690132) (lf 1335429)) (node (lf 15302172834) (lf 1008922877850550356) (lf 1098999263142838352) (lf 15302172834)) (node (lf 1053962173196812426) (lf 8265096213702441074752) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906726091) (lf 945863680263340100) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 3178857) (lf 8117396144929766834212) (lf 9597722763)) (node (lf 61026049810471) (lf 7600923328666862616592) (lf 61026049810471) (lf 61026049810471)) (node (lf 8043744303020015894674) (lf 860280996443275272) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315731) (lf 9002641686692668473352) (lf 16846315731) (lf 16846315731))) (node (node (lf 5704458261) (lf 783715955561054232) (lf 990885382684278826) (lf 5704458261)) (node (lf 93696104730989123407855638) (lf 8265096191712208519192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2039961) (lf 1004403881905946644) (lf 2039961) (lf 2039961)) (node (lf 17249018089) (lf 909801896888844296) (lf 17249018089) (lf 17249018089))) (node (node (lf 1269901) (lf 1135014320159031342) (lf 9003056040948131495986) (lf 1269901)) (node (lf 16913006778) (lf 1117015860944044076) (lf 16913006778) (lf 16913006778)) (node (lf 1876163) (lf 1004413778718703654) (lf 1876163) (lf 1876163)) (node (lf 1827007) (lf 9002893890470824935436) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 8117513229723985657876) (lf 1409392645)) (node (lf 7046750245) (lf 1117012567442522202) (lf 7046750245) (lf 7046750245)) (node (lf 6241787917) (lf 8855392031758801862734) (lf 6241787917) (lf 6241787917)) (node (lf 139104396091621) (lf 1062958370959122502) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 79174300680324) (lf 3449251) (lf 9002920925262728740900) (lf 79174300680324)) (node (lf 26941189365777) (lf 8855391997673941401616) (lf 26941189365777) (lf 26941189365777)) (node (lf 14295916741) (lf 1004418174752014344) (lf 14295916741) (lf 14295916741)) (node (lf 136905641205973) (lf 7231862342004387381256) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429659287) (lf 1116999920173121560) (lf 828760191729549360) (lf 14429659287)) (node (lf 4362543159) (lf 963865983540641836) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956382669815962) (lf 1062954525352886292) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250203) (lf 7748299120674179547148) (lf 16846250203) (lf 16846250203))) (node (node (lf 221207) (lf 878307492936286266) (lf 1062950674377605176) (lf 221207)) (node (lf 17248559289) (lf 8855301942174068244526) (lf 17248559289) (lf 17248559289)) (node (lf 7047258181) (lf 105015708942384) (lf 7047258181) (lf 7047258181)) (node (lf 17249050817) (lf 9003056020057410568204) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1105927) (lf 3359055) (lf 8560036937906308562980) (lf 1105927)) (node (lf 7046897673) (lf 7822104113566684741648) (lf 7046897673) (lf 7046897673)) (node (lf 131405532684431) (lf 9150593983432754987092) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943791) (lf 127558314950736) (lf 16040943791) (lf 16040943791))) (node (node (lf 26939175837705) (lf 3506559) (lf 882796790993518630) (lf 26939175837705)) (node (lf 7583703057) (lf 864774695634173976) (lf 7583703057) (lf 7583703057)) (node (lf 9003002017000365523092) (lf 1004393985764278284) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798647) (lf 9002758780282980319240) (lf 7986798647) (lf 7986798647))) (node (node (lf 84122774184073) (lf 119859854393388) (lf 107757508788272) (lf 84122774184073)) (node (lf 4362543129) (lf 1080966172666970156) (lf 4362543129) (lf 4362543129)) (node (lf 14832853205) (lf 882795693293994020) (lf 14832853205) (lf 14832853205)) (node (lf 17249050869) (lf 747674507178983436) (lf 17249050869) (lf 17249050869))) (node (node (lf 1826967) (lf 927847087293972544) (lf 945863679390908484) (lf 1826967)) (node (lf 15369543813) (lf 8855401021365870575662) (lf 15369543813) (lf 15369543813)) (node (lf 16443547813) (lf 129749620613168) (lf 16443547813) (lf 16443547813)) (node (lf 3178761) (lf 7748380189865518874644) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13745036271623) (lf 3473755) (lf 90165322580004) (lf 13745036271623)) (node (lf 26941055131685) (lf 6715398548333900709904) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716473473078771728) (lf 9298276037806919712880) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1153054011731837160) (lf 1099000919389798492) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3422724115) (lf 927848735286345744) (lf 8707745999584586399782) (lf 3422724115)) (node (lf 7852204083) (lf 9297942723055982067736) (lf 7852204083) (lf 7852204083)) (node (lf 16711868629) (lf 1044912086343999500) (lf 16711868629) (lf 16711868629)) (node (lf 113643749955258445950943288) (lf 8560090965708674318344) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6789122479188201341064) (lf 864786796906020910) (lf 990907372917112880) (lf 6789122479188201341064)) (node (lf 11585104751532957909034) (lf 1135020364117164076) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1843297) (lf 1044925280483532836) (lf 1843297) (lf 1843297)) (node (lf 974959) (lf 1062926485121531916) (lf 974959) (lf 974959))) (node (node (lf 12953329817) (lf 954876381639639118) (lf 945866977925791818) (lf 12953329817)) (node (lf 1908935) (lf 8043744286519220420662) (lf 1908935) (lf 1908935)) (node (lf 1908841) (lf 1004410481391730744) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 6789203541226405904404) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3506487) (lf 8117450179329202356244) (lf 1335431)) (node (lf 3691372583) (lf 1117009268907638868) (lf 8707854110164899299410) (lf 3691372583)) (node (lf 7315529803) (lf 8043744292016778559552) (lf 7315529803) (lf 7315529803)) (node (lf 16846250187) (lf 1044942878508122180) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476787339) (lf 3441009) (lf 7453367401470543560740) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 8265006115321614434320) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1744981) (lf 1004400582565707784) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 6567707497755597504520) (lf 2007157) (lf 2007157))) (node (node (lf 10268876933) (lf 864780748853870616) (lf 6789203553321033809962) (lf 10268876933)) (node (lf 135802102669491) (lf 8043744270026546003992) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357961242) (lf 891794096455729172) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302812360888) (lf 990866690986868744) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319053) (lf 878307492667850806) (lf 7748515317645549535288) (lf 1319053)) (node (lf 516143) (lf 1135043453861691436) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 1044957720237375526) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 8707773006888699510796) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 9003001981259928535060) (lf 4630814725)) (node (lf 3825524745) (lf 1117015863829921888) (lf 3825524745) (lf 3825524745)) (node (lf 7315431437) (lf 8265123242996786741326) (lf 7315431437) (lf 7315431437)) (node (lf 138554573168874) (lf 122609103142986) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 5301985295) (lf 3219847) (lf 1098968476817162276) (lf 5301985295)) (node (lf 7583703087) (lf 8855401004873196158992) (lf 7583703087) (lf 7583703087)) (node (lf 121510330785941) (lf 1062954524547579912) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135043461982863572) (lf 8117306057544056471560) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14429642887) (lf 100066497314860) (lf 1044932977064558640) (lf 14429642887)) (node (lf 4362543159) (lf 1135002771930857516) (lf 4362543159) (lf 4362543159)) (node (lf 68725987057755) (lf 1098959680724262932) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 9002677717688710758412) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614215221262) (lf 963872585778118714) (lf 8707854095871248138296) (lf 86441664369572614215221262)) (node (lf 581699) (lf 8043708253324154880046) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 122608700391472) (lf 7315693605) (lf 7315693605)) (node (lf 17248952545) (lf 738671705970737172) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4765048839) (lf 3178833) (lf 6567806592340562624548) (lf 4765048839)) (node (lf 32438613270539) (lf 783705503087034384) (lf 32438613270539) (lf 32438613270539)) (node (lf 1071978770998018190) (lf 8265123247394833252438) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8855513644349823500462) (lf 1004423677276291154) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82209907429036952849072140) (lf 878285499884830736) (lf 1062940778772693030) (lf 82209907429036952849072140)) (node (lf 7717969971) (lf 981868287690637336) (lf 7717969971) (lf 7717969971)) (node (lf 12618104422856248573974) (lf 860288693293219852) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130775) (lf 801715503818473480) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893321) (lf 131948912074796) (lf 1062957271447273520) (lf 10268893321)) (node (lf 106115288719513) (lf 954868679756480556) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980386013) (lf 909832139095752740) (lf 16980386013) (lf 16980386013)) (node (lf 139104664527069) (lf 6789167508031340363788) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1318945) (lf 963877535526600768) (lf 1098986069003206724) (lf 1318945)) (node (lf 12027736550504854511682) (lf 9150593962542034059310) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7986815079) (lf 882810542271004722) (lf 7986815079) (lf 7986815079)) (node (lf 3375377) (lf 8707628896098669903892) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9739988966106397196292) (lf 3375457) (lf 1098968476816900132) (lf 9739988966106397196292)) (node (lf 59926403964965) (lf 7822203192758487072784) (lf 59926403964965) (lf 59926403964965)) (node (lf 63228026216531) (lf 105015306608690) (lf 63228026216531) (lf 63228026216531)) (node (lf 140753663541480) (lf 1099005865245966440) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10403094675) (lf 981874338628845584) (lf 8707773021182350671910) (lf 10403094675)) (node (lf 3825508373) (lf 9150404799263056248856) (lf 3825508373) (lf 3825508373)) (node (lf 15101255833) (lf 1098983321835044876) (lf 15101255833) (lf 15101255833)) (node (lf 13872528070710125199416) (lf 7453313342881852227592) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6107127819) (lf 954870335063883822) (lf 1062977062656868400) (lf 6107127819)) (node (lf 12550824091) (lf 1080980466318344236) (lf 12550824091) (lf 12550824091)) (node (lf 106390194929471084095471648) (lf 1098983323445657636) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105591) (lf 7231952416195958210572) (lf 2105591) (lf 2105591))) (node (node (lf 1335331) (lf 1008919577168183374) (lf 1098989367538090058) (lf 1335331)) (node (lf 1613961) (lf 8855446061760190873654) (lf 1613961) (lf 1613961)) (node (lf 16175145191) (lf 1004418177973239864) (lf 16175145191) (lf 16175145191)) (node (lf 3326251) (lf 8560090972305744085012) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597579) (lf 3440955) (lf 7748542319452104507412) (lf 1597579)) (node (lf 819750800901554310) (lf 1008923977362178134) (lf 9003074078436385194076) (lf 819750800901554310)) (node (lf 5033730061) (lf 8855419045659984740416) (lf 5033730061) (lf 5033730061)) (node (lf 1941613) (lf 1098986074036666436) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 3539313) (lf 8560172045895129923620) (lf 13624500363)) (node (lf 131403384938639) (lf 7822347307946563190800) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158341) (lf 882780300131205128) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306045013) (lf 8559955857719852957704) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1237015) (lf 954870333587488792) (lf 9002893906963499352106) (lf 1237015)) (node (lf 135801968418983) (lf 8855446045267516456984) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139083) (lf 1004413777510744084) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255332411) (lf 8560280116893024223240) (lf 8255332411) (lf 8255332411))) (node (node (lf 14832279693) (lf 981891933365026870) (lf 9002893914660080746552) (lf 14832279693)) (node (lf 1564847) (lf 8264979110216524578862) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 105014769352746) (lf 1925283) (lf 1925283)) (node (lf 8658034785) (lf 1044912086343876620) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 6272640672762163413028) (lf 13221568645)) (node (lf 3288637449) (lf 1117024662070427760) (lf 3288637449) (lf 3288637449)) (node (lf 1695823) (lf 9150666037728258162766) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 1044946177043005514) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892722831) (lf 3441021) (lf 8707854084876131860516) (lf 13892722831)) (node (lf 4362477613) (lf 9150593946049359642640) (lf 4362477613) (lf 4362477613)) (node (lf 16443482325) (lf 1098953083654496264) (lf 16443482325) (lf 16443482325)) (node (lf 2023543) (lf 747672308155727880) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 105564055535660) (lf 909828284765110320) (lf 13745439023113)) (node (lf 8120639543) (lf 963870381587218476) (lf 8120639543) (lf 8120639543)) (node (lf 6510321749) (lf 860280998322323492) (lf 6510321749) (lf 6510321749)) (node (lf 14020102025499227553884) (lf 6567779557548658819084) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1564833) (lf 1008908582051905594) (lf 9003074058645175894072) (lf 1564833)) (node (lf 1663171) (lf 9298086850338686091310) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 12818448432) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 7453223277486374420500) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355786375) (lf 3359063) (lf 8560054952304818077732) (lf 13355786375)) (node (lf 90068884532266470469812234) (lf 927820693310373904) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5436465169) (lf 9150593984532266614870) (lf 5436465169) (lf 5436465169)) (node (lf 62129722695729) (lf 1098993765584724050) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 720655664502898824) (lf 878297594512916496) (lf 9002812839971183280166) (lf 720655664502898824)) (node (lf 133602945163411) (lf 1134990677302935576) (lf 133602945163411) (lf 133602945163411)) (node (lf 16577650887) (lf 891789698409218060) (lf 16577650887) (lf 16577650887)) (node (lf 16577781975) (lf 74772159791112) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780629) (lf 136347495456812) (lf 990902974870536240) (lf 10805780629)) (node (lf 105565532897432) (lf 1080969471201902636) (lf 105565532897432) (lf 105565532897432)) (node (lf 794719) (lf 122606553006116) (lf 794719) (lf 794719)) (node (lf 9445872513900345131228) (lf 801717702841729036) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 4362346513) (lf 1008913531800387648) (lf 8707854102468317904964) (lf 4362346513)) (node (lf 14430101703) (lf 9298276001523035996206) (lf 14430101703) (lf 14430101703)) (node (lf 16040927463) (lf 990896933328093234) (lf 16040927463) (lf 16040927463)) (node (lf 3326229) (lf 882786895388868628) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10268778629) (lf 3490145) (lf 801730898994544676) (lf 10268778629)) (node (lf 59926672416781) (lf 8855220860888101011472) (lf 59926672416781) (lf 59926672416781)) (node (lf 102158438020455122562727954) (lf 120959097626716) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 6051162634893771505672) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161207443) (lf 1080953530431176720) (lf 9003001991155533185062) (lf 14161207443)) (node (lf 1387172460663029796) (lf 8855301930079440338968) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 1843413) (lf 1004392886789505044) (lf 1843413) (lf 1843413)) (node (lf 16712130793) (lf 8707691939896383438856) (lf 16712130793) (lf 16712130793))) (node (node (lf 1269899) (lf 981891932828155950) (lf 8707691962986127622194) (lf 1269899)) (node (lf 16845856923) (lf 1080981565829988396) (lf 16845856923) (lf 16845856923)) (node (lf 843877) (lf 122606686961702) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 8560117989505461846028) (lf 2056439) (lf 2056439))) (node (node (lf 417827) (lf 1117005968225271886) (lf 9003002010946742485066) (lf 417827)) (node (lf 1663051) (lf 8855392020763685584954) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 1099000916973879352) (lf 16712016101) (lf 16712016101)) (node (lf 3408175) (lf 7305739396888977145876) (lf 3408175) (lf 3408175)))))))
set_option maxRecDepth 524288 in
private def p38765 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x87c11080090b120842452c16506d120ee41d88a49f9b3f34878534f8b920f429a6c62d0c5e169a9a5c791053e07529a4c0690bda0fa29a3c0c5018200921e4c3b507914d162cb801904454d0e1ce86d9025a0c9a875c55f0f4e15d27e7c2c105862a62248c3c109213f367e68fcf095643aa7e6c4a3093e3f329a0c39f017a4962430c79f0ac6145c239886910d6231c45e887710c215d40d484d4a64b078c992451782f21c842398516a60f07b40b7509ba60e426c7dd849d213915e62af8578a67f191c32285a6a67b0e740968322a677157c3cf85750dda4ce643d88ad915e22b299bc35506a2246260fcc11183211cc60f53358bc6180a999c05d266300ec041532f883a10dc7cc532d8ba24b6a87ec7770efe1d7a248c693092143c67e990fd094243c2995cd391cc212847115329a2b23fb4250917089230414248527f8f5649fc98685a6a64f279c1a7892ea64b157c3d3857526474a241d45321877e186c2d3531f8b2e0064112488d8372070c0b747f7807a0174041425d8c0e02242c3825d111a20943fb531d80960f4298dc0fb09254c66008801901054c5e9869310a62b005404153138ad6159c288531180ba0892987c5690ad61232986c5eb0bce1e42985c1e502dd4c261e080fb09214c1e9838fc309323f12983c4a7094242e293fc7ab24fd4c161e08490a607470c8e6844123ad4c0610185e304414bfe0598296a5fb186c04f826aa5f71e5434e873c854f0e7c15342138402173c10952f985464bd6329864f0b4d097e0fe808904bd0ec63dd83b0a5e74bcc97a8f89083a3ea297ad2f325ea106c7c652f78b5e0f2297ac42125e73e5c7ca84331f094bc6217842b08324722977d2ef1db203447b052ef81a6035474252ed849a08cc7a84ecd9d9a3b9c11a8f20a5d7433c11d9154a5d3108c20f91de907721d441d420d80860832973c70d098e059435b92e5871a0da2971c5c70eb21ad2970c75b25bf12fc35b52dd907a1f7e41287dea5b7012c92452d98b26165439a523b8bda48ea96bc641072e0af40598294a5ab1e5c38d86250a7a1cfc33388bb117a2252969c0bd01c94b4632086270ccd4b3e3cd83a6a59b157c3d1846d0aed4b2e39287a90f214b261de856d0ad60fa2388c1f325591c0638087110f2103a631486251721038e07481bd01c54b1e1008047042116de05f80e08b6716cc2dd85b723cd16ce85085b3214520de0828494861f0e5418747d18fa220da962c5c524914a161c89284a5870ef403180c907d14b06189923aa57f171495ec04324914aee04a840aa573060c0bf840aa56f15ac09992b5804a05f40ea52b3904e1ff646387fca56306fc0e880e0907f20fc42747258e4a1c8c2d352af83e24ab605e80e6a55741bc869822d1dbd088e1018222a5530254206523b840648ea953d16b083a456a952c3990f6a0d641d852a3a546475494c91c4a5474a8c20f841d1f414a8e8fa84371f214a8611690b49e073c0c78d841d1e1d4a7e1cc83b0a53b17043858602a5370ef40f880e700c602fc1f45299884a10747c352978c820adc33444558ada032422a5295812a103a949c72b090e14aa948d29123aa10d47d05291886610e47c3528f9f3a483421b91d0a51b16fc3078634a517157c0f192850aee4a26417887f910221fa943c395066e4a160f183aaa5071c840bc8370a5030e6c398927f8c8a1e4293ec0bd03e2037a93dc6830b4e1b5435c48b78bba015c1ee47d1916e1f4293cc64b0ce949de3d5875ea4eb217c46387e0a4e71d7431b527180b601640cb926f86f60752936c18f03a949ae3718139064d056e0ad814f03a949a62d0858d07a1499e336866b0f214996348873305cd1c1637c87050f21498e09286c524c3052c37a925f8fd22204458525d8c9219d292dc1bd03760a9c3c28328a4b3192c1535257872a048c36383110dea204446388a8a4ab1c9c29552538b8a083a746d25304fa09ec74652539cfe09fc75d470f8dfe1c3c3c840f7877e03da33cc5e30632019411246738ce61de433c40f78c36027c20640f581ee03d40ea52518402083222ac65508a9493e1cf82a4a49b15b432a8458a49715b422a51e58b8a173c8f2484590ea211241fc8c711251efe3df883e909b226c42644cd877613323fac8b50fe921762109152825f04bc0ea47c58f8a2172420c5d907b520263e288088f831f0442044cd8b9a13341e842a1873e0a82924c20104251f6643e863b91361f62099c133026e009231bc63b0b1618da923c13502620092922c12b02520092921c727030614aa920c0b30572036291fc62b014e10f291ec6750b7e19da91dc06904491f3640d88c711710ea61c883a88f97190423387a30ac202cc0f0857710ee21f43e687cb10d21f6444c851901ae109433346bd81f20b9235bc6bd0b1a1ada5f2c34306960cc45f25113a22648ec1a6833515e148ee8898be506662c02889c347065e0d1457b4f559eb63d5414091129eb709f413d826f1eb548e679e907504f2415291bc2030532099291ad0c720ee09fc7a65233850209f47b852318cc619848dd51a5a462466420f91a4a463108c21a9192a45f05fc0c1840ea45b48b48d38437232548b6212841f233948ae91589e311d60af44b8522ba456261c15c8900a4570aec16888dea4531df43bd922780c201940ea5225808a0f42911c1e3074d) (ReplayFast.packedGroup 6 0x505e3ec8578a82b1ff43eb5413839605baa08c721281f100428c540d874e4e640a5540ba48e0ca2a04c0b7088d501e399852ea80b1b44a01c12709ad50060f680dea7ff11b416893aea7fb04b419353ab8c7e4eaa9fdcf471eb209bc7b353f9857202cc9fbc3a92776035a9fac0bb01cd4fce05f80e6a7e30a047ac53ef82f21c841b953ed82f214629f5c12d06514fa604090f0a7cf0f842d353e580ba088a9f1c27721914f8605f84570cee4f7e1f980e6a7bb1e642a1862b27b74e1c2bb53d9834e0dca9ebc5e304454f56092814aa7a707ac2ab857ca7a3172c10753cf830614b29e6c63f08894f2e0e280e0a7931c6c28c53c787e2039a9e2c1e10c7e4e6e9cd8666a72b1c74468864104aa224c3fe881b272a0a529e1c3df08a54f069da93bf905e21fc2bc53bd8f4a0ea29ddc7db105d4ee605e924ea76f0ea414387fb10594ed63d383a8a76700f492453b1817a4e429d7c7a707524eb69448576a75702d422253a98c7603629d3c8990cd14e968a9842b1ed54e8e2148f62a74320c444f539f83e615f29cec03d25894e6e9c98578a7331fa4417539782ae07529cac1b106e54e4e43f889ca723192c927538f8caa493a9c6c643052d4e2e2f193108fbb03643ee8668a7131f1441c5099883e42629c3c73f270b228c43c53838fb203629c0c23b20e50ec61cc83b0a6ff20bc43f90eaa6fb011c962537ba29244f421b8f60a6f3221443b47c98f9221da9a5c1e9253d4cde02c805b03a94c9e3e387eca62f16fc30152ff83de4a7a97cc0d70cce1f763ee889ea5ef192422b52e98026020a968c6490cdd4b3e3248676a53300f49285291893e3f7a947c64b05454a2e40d8370a50f041434982e6a4ff1b44188525b91461d0292bc20324fd49061cf934a84bb07f412e47cb8a6a1f2a152c203054921863628860a4470e7c97c4fcf84064c5a2bac79f0ae923463cb92d0919f0e4494548cd8682495a465d291251d232615f8fce8a2f158428b48c7884a4ba245ec02d25ed22ee99b932687a30efc1e848b5872e4bfa457c391259d229e3dc8674913706fc92d4841876e2102440c7a7250d21d620b929887570e441d54295872e0a52438c1df248115de2af857687af0edc1eb43dd876e0f72188c39506210a5e1cb829685230e5c148430d872a0c32185c39506150dbe1c9836e85270e5c14942d983fe0b62419c39124450e9e1c883a6874b0e441d243a387220e8a23ec3b908f90f661db83d887b70edc1ed4479877211e2240c3b9090111ee1dc847a8a33158428c44458aca11123f5c8330fd520c64198830903320cc40c48079066201a3f9c8330fe51f7641987dc836f22040db485591022152412c88110e11f6e44087da8fd322043f44007904a001a3e9c8250fa51f1e43a87c69133226c44c48539136214a401c89b10051fee44d87fa901f22bc4074863915e218a451c8bd117521ae45e886a909722f4425481d917a2072406c8bd10191fe645e87f8910b231c44247c9918e1f22434c8c710d1217e463885e909f231c427481b918e206a408c8c71021224644888a282f7229c0bd47ef916a1fba3dec8b50f79216645a88588ee723343b948c591a21dca445c8c90ee522264678772910f232c3b94885918a1dca2c3c8890b0d1fc644385868fdf22142c347ed9116161a0dbc7ef036d1fae3f881b68f931fb40db417b8fd605ea003c7c9000d1f1e3e380068f871f0c00347bd8f7a001a265c04909964dba1b8c39306e10dce1c983728a37158428d44d58ac61352269c56309a5135e2b184d6888f1594223447f877211fa9bbc55f0ae915c62af85708ae7157c2b9534f87764d3a875c1e321d549562b49254876307d41d8531184064c42912c3bb24494c761dd931ca6430814990531b87824c6a960c5ed25810836100820ca59b078496652858f4e4a129bac1f125a54ae61df92b8a5770efc95d48378d2620da94ac3bf252949961039264a5070e4c94152538402494a954c3bf255122de1db88b6a4d3011493452938ad24a4a92cc39f24b1490e2a89242a3cb17448f25373808e4942151c39f05450aa61cf82a8841f080410744598ada1162132c20504c909a6102826884cf08141335371877e4892293c5690a4d4dbe1dd83d088230efc208440b877e102a204c3bf08111af610386bc88a715b422944518ada114222bc56d08ad0c961ce832486530e74194432b873a0caa246c3c109190e161cd8384844b080c112422184060882113c203044d09ae102826aa46f025c91b42e1840e0b82172c20705c912561e08494891f0f04247421f8406087a274c56b09d10c8e1ce8322864f0e7419342e9840e0ba2171c20705c50b9e10382e684db081413643e9877a0fa2206c3bf0819103e1df840e89270f04249452f8ad214ba295c5690a5514a62b485288a5b15a4296522f877e48ba2bec5670af94d261de9348a6870d6c9a1531f8b964af2987c3c1261d4bf610292fc8b4b169498f536d8b9e4b1a935c39d24d519e61018678899b0124266536b8c9619da9b4c0e726cf01841115365828e4d8e43d87e5915e1f92152c21f044a179c15253618542031405e8082a6bf06340ea535d806a0f2296ed2dd07914d6e28286b6a6b3170430185950d6921964408864902722bc409535780c207529aac64b0ce14d4e0409351817a43c60f680e68423)) (q (ReplayFast.packedGroup 6 0x33a66fc839b0f1a07441ce839f08ae33a498e936f0012002c0068049008a089c2c98595081a0ba471f84191a36355c1788ddc9c7f330c66a82f1199133a6aaa8ce92aae1e0c0e384af097a14aa674c4c52aaa1df40df84bd0afa33a420a83f507ee32a471f878d03a21df40df867701ce36ec06a86631c732af422d8aa69bf30e741cf85ed00d2089a674ce391a4e105c20c8e6719d24c7c6b3839d0732140c28282f706ce37e2aabc39d073e102420585930026089aaaac78d03a20e741cf845707c20f8c11352958c1e4a52aa9c5d907ad554628e9294902f205c3f48146aa9f12f49a7554d82ca0d9aaa5c39b073a5526082869305d1551e3078630918b170c9124807900e2312aa2c39b073e54f2aa1c39b073e50c2aa0c68905c50d8e1ce839902ca1c341b1553f8b821ae2a9ec09304c90f762ec805507b94c2626c9308aa7703ec08e55398b9a130c6cd553787360e7417182e12a67163400692489a7734ec1b04d9b807e4dba6c2c759071d3606343931a9a771df41ce8789073254ec38b4d01aa6636041ce83991a0234ec17582f31b0a54dc6cd4d01aa6636041ce83992a72366c17a82ef1a023614a9dc16506bd54e6a998d81073a0e649b68d0105da3614a9bc70d06c154d601e8212aa670e6c1ce82e305c252842c68689001a34049248d9b05fa34eaa98c39d073e54be02e821ea96f1904a5b552d87261c74442552b9022209a9fbc7a503be0b449fb5529840a080c151543d8d2250f2186c6c705aa0cd4186473f8e3a1cfaa93d00323620bf484647cb857a1f2aa92c7b7273d548e30f8674aa434ce437b543f816e50fa9f3c40527cd547e3bb87850ce15476362812509ad546e43f88250aee069c28c54ab83c202d4a558578aa331b14092879f03ba051c3f087e910be22c426b86f507a617bc1fe551783161ccc295549f8f32527aa8ac0b9017600929ddd3bb0755522e0fa948aaa271e6429b8576aa2314d4200845b23e148a63bc9229054d515e0f0846328ad543e3688127062154361c39418aa17049436284d4903f204c40f5509a2ee3c8411f90c2aa0f090c83955058b7a0f22a81d503049608f48615503a0ea09148bb54f5a9ea540c848823f228d540e1269501848e419aa7aced91dfa090475640e9a9ea03a45c654e9868253a2a7fc34102461b1c18854fda9fa0a0413f9072a9fb3db413e8f48a9f753ec7b0827d1e8153ee140827f20cd53e67c0827b212553de861917704f63eb2a7ac0e90c5631b299dc69b267553ce0d484d4a9e304e427454ef8e364f6aa76c1dd029553ae36286f0967f048c0928b3ea9d3048ca714103a5e6231c8e4843723f903fe08180ff03a9539e09294e2a9cb047c0a554e38f3e506e0ee941a957f076c3cd8345074d2aa6a718abf08b62aa2a71c46908be30eaa70c39b03020752a6fc54b0af9517e063864928bd53763ba872d0e6248f42d34c3fa9ba31ac5618463187d5376a6e846d08ca30eaa6ecabf08c22aa2a6dc6550192115a41dc83b0d4d536613a8d40a91f049ca4754d784aa4fbaa6ac19501e9534e1b983a929a3207441454cf812653363088268a9974acc14a54c984d2025c04980e4a76b078c9da54c7a98e2afc2338ac2a98f11a42358c6aa98b1a2435c52d783be4b5c3d287fd104e0eaa3ecc7d901ad5306062821b054d505e0f0941701b11f262af81250f9215e2a49c655292552c6a6094b0a9870a840e5832aa9830b3c312846b0e6e18dc8b554bf8c3209aaa58d4b10a86151463584ff18a552c639b8637172618ac05394b11ede52f60d19172a97706bc1b954b98e361cfaa5bc2bd0ccd52d63f48816a9670bcc77454b185822e4a932c77f24ca0c9aa57c2a104c2491aa56c2db268d52ae22294a990a621f2a53c2d5250552962a081dd293d5276093949ca9470c0440687e2a94303e4170549fa6ee4e169c2873ca93b158c1c986d105aa526e1879499903223129edc79927b5525e1e083bf0a51525683293d12271524e06482a6a92306cc06c548f8da20c3aa46c45525fa4e3aa45c7bb0af952263ba8779290f14b4a42c1c52495520e1278668a9030714296547f842e0cc4866538f81924e3aa3ec1eb286551ee1fd8676a8f301149a7547780764cdc012547582c200eca39d337010551c69c29376a8df0714073546d90560eaa9d7c1e3275d4a9e953914ea8d7162c2cd86b8a8d3173c107546782da0da2a32c03d28c7172c924546190c621eaa2fc3e308ad5176922924706c949a681592150956128c8ea920724d2516e279848ca8b321ac43c5457816a035aa1bc625286d515603683fca8a7217c43b8578a8a302ac95bc0ad256d513e0be817f00495136091814a90a321ac428544b8af24d8c0a654498b9a1ae2a12c79b2849511e7b58f6308363d92a22c41f22ad510e36d8790a8831004a1fc643088950f63468790a877190c14a5439a87210d4211914ca873454c20f915ea86f02cc32092f8a86b21dc2b9529790fa226431d88770ffa0b3c0598641252e22d411d80d8a8671edc2be54318c22099a7acc27b1eb150be0f187a70af104be2b5812ea85b1e6ca14542b8f7219daa14c3a90e7e509e4518828a84b077c16280a727ed508e08b81130049508612a8372a83f1eec0f5857d03464dd29e9c7ad27a5507643f8570a83715e49b1814aa8330a84153864f04d5) (q (ReplayFast.packedGroup 6 0x2a8cadc8da12b6e34cc0548031092a3972054c56b0ada176c2ec95b2806300c4ac48da90b6207e42b4856d04be18142044031811256246d480310faa091c122822f197637ec6cc816126660334054425f87721fd43f7825f0d0219f41b58de72b3a39f2adbd5b71a0e567cadb85690ada10242c58439086e371c2658db69b43567cac495b71b4136a614082751b5156e6ab5959eab6f090455155a58ba24c721edc44107b5567ead281a12b3d56d601d9315023956ce71893491b3156c6308826aab5f176c2ec95ad9a7a4d246aa537f83c61e9c9bf83aa8993159c2b484c91c855696acf8d1f2b4a12f4ab384251a65569620f8d14ab3f5694acf4aa18882034455055a5ab4a108c2178e369c0715ac2b685db0bb2362c9a48e02ab5709046db55a78ad615b46ce93491c695696ad38e3d098a5692ad3ce3d2b4e5694ad4c049269d569e2128e6aab4b107c70a55a38c2218ca9c9d3930ccd56861208d06ab3f347c2118d2a9aef14546bb559d8d1239d607c82e69ccb15a42b692ba9c9f22b44434e438eb6156a678c7370ab50f6e02b85dd07b52a8e7278aa319e210642188e74954715a42b692bb1c8610540d18e64954315ac2b4856d154211cc551559b83ba1e7c9bb9599a6721bd2acbc4c10ab539d673a8e42ab2b04940ee87992b274d949bb559186aa498aac7c58b04d5017e02f92c8ab1b163468d4ce98b1233a2ac5c5c9099512562b585690ada102c204801b0b361252ac4c5690ada027c30d8410ab0f1a241734e75aad639d296ec0f125ba0442ac2c5690ada102c204800b0b164dba584c4671611560e3b28576ab0322b437a557faada4c7c0d2557d8b9e4af2abdc56b0ad255baabcc0492aef131408e543b816e50eaa65c0b70c86532a9d3d3a7075555d69c98668a74f4e9c4165427a84e1cf2ab9c59b0c71334e6698cf0aae31a1c987556f878220da669d3d1199a09046694ce199c24d24667556d8b964b1aab5c5690ada55a63078408aacf159c2b4875d0ab5511e3cc8740a8531e6c38d9428a87350e4a2355658a861bc499c9376aac707bc1ae929eaac3157c2a0869b0aea557e99c86f0a79706e49e5555d8bc63422a4dc6c729353a5e74b82f305ea3a4274bce9705fa3aaaaadc441153d55661ba826aaaaf1d74aa54e3f8c1e38faaaac7270a4d552e3088638aa83184431a55378dbe169aa78c60f081939de13485930445399e30d840e9c9b093483b4dfd82d605640ea4de38306156a6efc1830a5d35b62ec805507b5349e2ec8d6c9a130c4c1124cd786260b9266ac6e329e10d8e66a82eb06c6335a661ccfb1786330c67d8dfd1786349c6548d089a6b0e9c697cd450de1342669a8d089a4f068c6f18ddf1a5e349a6feccfb1786375c1788d109bf3006c0574cc399aa0bc46614de98e1a4b82697c4331a5d342668482fd1bd1379612b8259264d34d617982f11a69378e69782f11bc935de0798d769bbf0bc42198dde9aef1a0423f4d718b8e1aea6b3c60f0c71358638686b89aaf0eac6a2c831116533ee5e18d451a9a33241cd8399071e06740d18cfb1ac235c43ac8d569ac310cc6b34d5785ea35da69fc75b0d6d2ff62c5859b0d652f0e6f195371992552c1cd839d073e0e6417094a105c6006c2cd868904da34fc1c78d611a9a33ec250878307361e3c3be839f0346490c6b384cf0ebe4a546ab851517fa2f0c12a8b729bc737e46f18e4d1bfa0bf470b8e769bfb399c17e87151bf9399e73382fd1bf939c600980ae9bfb0e6c1ce82f71bf9399e1ce839906c139366828229009d38fe3ae86389bfb55046fe4e1787360e74aa04df987360e74a504de387360e74a508de3048234126f1c39b073a0bf41718689048237426eac2fd1a2135b602a844107b5340615782c5175d1f463439304809f34041ce839f2602013a108c7d10791013e6808211009d211642287ec99d3164c31c421184060e741cf8210809f33a40278d6d0b6216bc6a64d6d9c2e16f46b6404f99d2013c6804d858b2618c26aec12529d634ee92f814697db0cdc5f64cb78c1e4aa221fc5c70eae1aca027c43f009d32b6004811c992b166c35a443f991e32546a28cad1a9232a46bb82f5087e33ea658c68701f612ec9824cad87360e641778d851aed32561cd8399192a32b417882eb1b0a34d421f8dfc995b323c6f48ca987360e646c24c95991e1a5c17982fd05f23754684843f873a0e6469d404f809e323c654843f1ada0bcc6f1443f992a10fc6b84c95991e0e741cf82f3192932a66a68ca385e6375a21fc4291ab9013e027843f073a0e7c6478d45192b087c02e82471929323e1cd839d073e210617182e10b2a0054113443f87360e7473b95411bc5013e0278e171ce210a4726404f9cce013ca988c9c809f013ca988cb6809f10744208e3f009e181ca988c8e809f1074420804f0d0210fa420d531195110fe1ce839f043e0884a9880130b2632b4207851d086632c2027c41d076a55540ff87f10f8237e41ce839f043e0884a98804f0026164c6518ca9081a10fc42055559bf20e741cf85d50bb2089c02e8ca29ccf01b46fc83fc9c7f0e6c1cf861b013e09b2674cd01073a0e7c67485890441377630387ee9a3700349b74ce99a0233a46ee8d1a9beb1f1442147cb82f21c843e54ddd8a0a0e741cc850322260d9c6fa4d1b873a0e7c9b78009043d) (ReplayFast.packedGroup 6 0x34cc1b285d7827a0442043c68906260b941718015010d161672794ea8807100c054c0a90b0a09346579535048235922c2c0a91b81100eabe85ef08063774699803500be16bc0a083c9107a1f7c41a885901e21c3400383b700a24b84088813d06ca0c4c2c08d6b1a8e35dc0ff86811ab61fbc3028d2a8b0309041788dac880711fc122824f0496100a23fcdb1049a090464d95351a9511de6178c4d08c62aba201cd4301df54d464940078bde001c0188d33033a333a003c141000e362c2f785810b5e0f24077883d0fbe04442018d9d08ee04f4989870d0692361a201c141000e362c2f785810b5e0f2441a88590b0a364c077867d08fe0bf42018d3d0bae363c28a8d950eba10746cc4403800e362c23b84028baf050402f80071b1617bc2c085af079220d41db80510ad215b4ac48d7d03fa347c3f78d990c0a172c208800b2491100e2b385690ada156c2018d9488ef11dc6ca84bf1b3a175c6cc82fd27a234f22ebc5851b2605040038d8b0bde16042d783c9106a11dc6ca84bf1b3a19f42eb841d1b1d175e02f83b700a25624ab58d7d1a3e366223bc0071b1615a42b684038836363cab592bb1b3210e46674007800e12f46ca8d91082a363c7328ccf2ad610c46cc40078b0a364c077814100be15a42b685d72a7232346c8802b2b0a363c2208007185616ac28a8d992ace3652003c055076e01442b585690ada11044f68c29185635b423b88470f82001c20187f08baf16146c9814100be0edc028856d1b3a16b433e8d912b0a363c22089ed07ee32342eb8d6d0c0a21122ebc02b00be01542c28d930cfa16b40778141076e01442b4856d13da35b461588470f82001c3f88085080610446c745858ad615a41e088371b06175cab885848baf15ac2b483c1106e360c258858585ea3672077c56b0ad203c40778d932ade360a2c0c035006e1f5469e417780ba0c4c684859505c6021e189878f03a6021a0a0c497028205dc2c082f70bb637bc2c285d68bb7125cab884a70942395c6f48df68baf091c65045858ace15ac386816d0a2116060bb81410b020bf4711458182ee0504084856b0ad212ac99583c1106e16020bbc14102ee16142eb8d51095635ea2ebc497021215ac2b485db0956175c99545db892e15ac2b48e110baf123ca99930e8b0b05dc24b957128d235920bbc141094212742518d511c463854a9a8de902ed13262e78d6082ef32841278dee8283017c0a085d1092e163498785cd0b0a068c1fb84c88283125c6cd849700be15ac2b4814102ee48942648d1b091d13262eb8caf0946132466045d7892e56140e981c1048e33346ad8d6501c22a846af417782ee175c24e8d65048e32ba2ebcd6b048e32ca2c2c5851cde128c72b45858952127473041778776125c2b58569106e55c40bb84a90b0735ec2c0c2f11bd505de6b58e6f05e637820a0c497263904fe2b5856d2b59017e09f805f049a329a09fc56b0ada36e49a48d7e82170c4c1b0405f87e236e402f953504823552043c3750549017e1f8810b1aaa3634ad3805f0b2a17bc043810b1aaa0bf4ad340879a660bcc17c80871be20c4c35e410b80be16249d9405f8bde017c0858087028237c409f8d550faa54d417d95a6827f017c6c685ef027e31f2085c05f1b1a4f9408581771aaa54d417a95a682ef0bc4085c78b03a617bc9278e2719a6562471884171c4901462ea85db0bb20144653805f021656820a0c05f2b6d042e2ed85d900a2329c2ea8d8d027e39f49d995350b1a569c17d82f51be2042c043413f85e20bdc04395b31be1042e3c581d31b1a0c4c17282e3002a0dd4927822680a317642ed85ef18fa17642ed95b92b4e376c701802d0afe12ac17a83c9107a1f7c043957b1c520144078811080a3176c2ec95b92b4e0bd4043957b1c52376c701802d0afe12ac1e4883510b21604085847f028217642ed8ddb1c0656e4ad384ab05fa39f4085805118ea04fc2ae85d70b0200b42bf83c9106a216417a80872af638a423e84d710ce1fac2c1858502ee01c43de40878ad615b4ad74051805a15fc1e488350bb2176c2c1858500a21ef4043820d19c156e612394691cf9376e2ec85db1bb637c4adc95a709861734ad082f7263a39f2adcc5ef05f20becadc4ddbab420fac2ec85db2b7a569c261870d0b9a1ae43448ddb05e256eaadec2fd2b774cb473e55a18bb2176c2f78c7d806256846994c758ad615b463e934918e956e63ea8e7cab6f3634ad9c05d1a1156be6ed93491b0538a62b5856d1b264d2471455a1833a3382653c56b0ada329c9a48c8c9be315ac2b68df12692361a670c56b0ada3382acfc59b0b1a18e2aacc0932ab139f62b5856d2b5d397604982689bbb1c346ee4de78482091c6494cd39a6600c40ce8cd29bbb059426393129b530c4c1714da1898651e2699caa30faa568467f4d2b8ad215b404a8410998f0114261936e8fab331c0d187d4998f1f5401881a1198d347e0fe85ab1bb91f569b987d48feb0d140a39399074d1f563ea80310ad215b46638d331a564aec2108d1e8fab00c4ab6931f198d02a625895708063567cab5959f006202a43fa8da1097a1f526d0d5850fa91fd601880a9087234aa3eac4371a29125621b8d50815300c4acf80a9086e10c4705425f8d423152018d59f1a6600c46ba85690ada10242c592c681531314ac24031ab3e)))) (q (q (ReplayFast.packedGroup 6 0x162c2c4871129bd3dce1bd809b28313a861bd826a8dd31de43748ea1231a4d2c2e785c5075a56f45c9937324a20834004800d007a5294ae68a691e323dcc03a835715b556f62e285cf0b1a0d649b992510012003401e95bca31b3a848c655cdab9a29a2ae7c3a72b0220aaae6c0d52b4e3c8aae4c1db2ac13a863bc8ea126965722ae5c2cf148d57269ff9251041a56e401e80bd1f9d571e1668aceab8b1e343c582e505c60ddc07e81d49e670e1c1354ea19d421ba479955c3817e43c2ae0c1cb248a56fe04982a0ab774d942bc51e58af23ebe08793649e6717142e7937324a20834004800d007a56ec1d695bf0b1a173c2e2820d24a2003401e94a50cc217447d7869d26ba0e241738f33086e474a7d7c5c50b9e479421b8faeab7f16341d694a527f20d64adec2e51ee63bbc79182f51d3d4fe61678a6a9ee716342c4822505ca08cc9fc8fd105ea4372799cfaf1e660bd47b955bba4a200f410693ff03ce5292adcc2cd056e2ca2374cea10cbe1ba43bc95b914d2541c8c6cb5f24a2083401e918ca9cb539419355b98ef20b2c9a58b5e8dd31ba475055b7870e2d3aad7c4ff16ed56ae0f195609d1f14245c646e98cbe173c2e8863d26e649441068235049a0024006803d2b5656bc5c995b3075a529453482b5166619545b58e8f0dd21a845bb84ff171a21d47014e8f9d1e10dc78555b396be0da41658a6903da5292ad7c359231a2d7aad5c58d0b1208941728e931d9e0bd4760518d8596038c5344ea19d424632910c35106aa2d7c97f8adaa31b17148c685cf2b564882ad6c1e701c956ae8dd9251008e0bec81c55a78f021de4ad5518d8b8a173c910858926e6494481c8009007a3c8411982f5220234248c64ea19d424a64ad355ab8d3a1a845ca8b770ab21d7aad3c24b049a3bfaa52d4a52b43072c06f5589a55e537aab8c0bf0cad559e8759563a51220caab0c7a7277e20caa99c20d01c5541e0f8929ea9fb0b345b054f7832e4a7aa77cb97296229aaa6fd3f30cad53765bd869d16f152aea5582bd05762972a55cb2905a2295a792c2cf0be229aa750c5890b9e17149b99251001200f47504ef1849a3b32750c24d1e4a3a8476682f51a123bc2a52c58b0b121e349e580df124602f432b54538d8e1bd2a25d44b213a108484b544b883a10cc8545441831614baa08c46316d54ffe16782cd14b94fe688182331e454d761678a6ca6af18945b1532b8cca1bd44568896a63b02f4150530f90fa2264332530985722cca96bc66321694b3605e92b383ce039a938c42908623d0a921c093015d48a64088e56a30b479c901841f1f613fde1fb85d29fe700e40574e4f8b1616247274fcf83ce037a73ec2cb16bd395e45486f09c9f0a6c111801304d138c614d82669c5305f40834e2783ba512a649c78129b91f260ee87c884bb09e412e4bc383be324a1b1cbc306c538963ca95609c2314dca774e0388c652aa6fbd4fd29ed37c63cc94a49bd7077c9fc4de7aa623f3a6c8c2b51b2132ee2ef8cba8fb307843ec4de18b5e4d726eec2d125ad376e06292289b8302dca204db982f250426dbc1e127fd15d62af857491a30ac44684db18f3e23326d6c7b9253d367625993089b0307aca6f48bd876a22f2419c7a7106512ee25d8d809b3302fc97b4d978ad2490a003c0071b2d36560dc81c501c9364e15982ab127d364615588d89b1f081c102838f1b1b06041c24d8ba0a63ecc25590469b0f174495e4d83a9ea08f41258eb89aff147420740598126016402e9271283209926bec03b02c604726bbc5df0bc21e42695c54f1a550c3e363830e9adb152ca3e4d618126023c92744478aee52a42234d2b8906346e0c1852a99c30bdc17d8ebc99a71e143c08695267d333e0e181bb034932ee30585bf0b4d32be03181d4994f01b438b85cf193753d464bc249049e541a649c2b907464acc45a4c8d83ce02ec0ea4c7d98fa0bc417e918898fb40b41798ff498eb31d417982f1203931d67f982fd230930ae615918f05fa3fda615c2f305e240ea550c04f045a08a4648412ba61a0894095935693db50f417349238ada02fc0ea492183b6051a467c9211246169a433c55f0ac6317a41bc61b013e154420747df8c9a169a3ecc2bd016611b43ec92cc8f1f1e9c46745db8c4e1e5c33345d7816a119431f84468b031a24359447f813a14842074403812609aa0ffc7790f021d7a0a0c7b52ac504463cf94ea81df1e7c0ee94532a1502a617e82f51a8d021e16780d880bf1a2435a402f805e017c9969535194209346db405f805e07040e4805f01de042404380a92a72379c6a5870d25c20692054d5ab1aa1021e01780871aa2090412380a91941021e017805f01de001c7329539098651e423f8087022205046ad84171abd050612382f1192d04466ba8247197503be2f78d331bba11fa054d5391b6d017e122824f1aa254e4645402f80be092c12780ef00be091405484030b5e17bc6668031005e050407883c9107a1f7c1a4811080bf17bc23f8ddd1a66050401a85af079220f43ef80a901e21c3402f85d706d1017e003847f0e1a021c97085ef1bba34cc01a85af02820f2441e87df106a02a407884030bb60d5ca348581000e017c1db805103a607042b4856d199a351c6a18d6b049a07fc340842319161fbc6ad805d0c0a0394208800b0105176e38685ef1bba) (q (ReplayFast.packedGroup 6 0x24c98e4d1fa532347a7a5c58b05ae05ec94c92d7119249c453f95ef07ee3d2aaf7c3ad0f1a1e2c01c94e501da01640aa81d5018202baa72c7810f161de46f3805d06ae020a938c38729c93d2e93890a108563d2a1e7d0b504fe3d1a0bdc2d7079e05ec2ff858b0b1257bc32b80bf01ce07c4910c2c3244157be05e92af01ce07b41b455db9842116c605506183160e120bdd061079e05ec16b858b0b12576c32b9221017e0eb407355dba55e576aa25d44b215a428420d90beabb719548c682bf1816308422d95daabdb575412685d38ba6430aaf5c0690445574e75282351d7156fe3868368ab670194ae9506182f64b5a1e7c17b079e0b5a82fc7810f161de43c28679248140ae83082711e95174e139905e879f0b0c1e785c10e2a29fc32a902b2b660b045538ac30ba6578c75e55b39d6a08cc82554e5a16a537c13f84031e8d40ae16183cf14fe195438a85c10b16393cad995d501aa2a9c56185d3218e09cc83145d38d422abc27f94e4879f0b0c53f95df2bda174c1e780af018256fa2e9d5ed11920b0c53f83ad0b12174c1fe870d25ce4b84af5902aabdb232416195df14fe19541d685890f021e2c3bc87852bda0f3c0c780af2482004cae955ed8ba60ff438692e725c24d24af5c4d909da426caf0c2c1155d577e6fb824d1d19576e75a824d2165575675d8ea784e63a9a79dc27f04e63ceaae8ce971d7956ce85a94df04fe0a6c72e8f46aa571e840ed952aa9cb116c55e54dfa16a09cc82d54b183b6573aa57c1a11f9505eea99817aa073043caca4bf3824a048c5f94f738d8e1a84aaf85788f871a74a75417ba0720b5c2e885c507fa173c2c4817a84bf1a7412f417ba6e649441068a7f001219541f484f909da13ec1608ac314a62abc08786a1207a09fc79b40ed838a3dcc150408ba96231ba037c69d0f2a02d42b281d90de222c445487e910aa06dca968885028e052c22280ed01161c6c086806f02f61f0a53fc2c1055629faa56c37705cd4e5e9cb81cb295d4e5e3c6878b0f0a0754a56832aa55b30841568bd4a05307748144d019a022a641568a7ea0531b1c091879f2051488615f82ab175d40e616182d6a05315e443d87e5102622b4814502b8caa1e343c583e92586004caea5029861e051c17a86f09fef3fdc331866120713fde815865f20513abe08786a12076197c81e46e9821e1a8418142d78dd2537c16b87791d5e0ec494f9507171a07bc5348adb056a2ccc32a8b6b08c60d248464eaf9d5e0fec3bc8eaf16be0b2c53482b3166602f49568b9324421e840408adb03b60e9c415880f0fca01b43c0878b0f0a424411a90451bce53947fb82d30d2e0bfa956c5ff16be1e343c587790f0a1c5c356838f068657840c081e7272e2b6a757c7791d5e2d7c94f950703de29a456d80751d5a360c91085ff17253abe16582b314d24b345994ca78ef21e146538d829d5752745bf488f8f2a1a7437842d785ae0feca6f86e905ae3abc04086e929be0b5c7578eab111e0eb42c7858b0b1201f403c92ad0cae4f9405f80e52b130d94ac4809507e2114aac4c78d0f0a5174012832b0202248a956c6e929be0b5c7578eab111e0eb41b292ad263a02f403e858f0f1a1e2c758937503aa024c92352ad875a1e043c587790f0a0c649208eb1831e4dd2757c16d14d20ad4599865516d63aac4478eb100b20fdc75740598f1a1e2c01c808300b24d82758cb330caa2dac534805d010600fc01c8eaf8ba64b84a458b8d08c6232a755c7151a3f0fdcae8488f96be0b2c1598a69111e2cca4abc67903a9223ea3380810caa2dacaef8b5e85af537c37495b305ae0eb438a8b932b12170453495a71d7a035485b45f38f3e07742bc42d7875a0b5c4478adb06ae56245c9878d0f021e2c3bc8a690be6255c75c8233019e413caed8f4892af17343c687810f161de411a824d1d763abc752812b031e255a2f9c5d30be60f2c1268b770d424312447c58b0b12223c32b8b33056a4fcc534488fa55a19545c98a6900ea3ae411a8ea50be617344474957886e39fa447cb6b1d6a0ff4231934909e62e322f9c5d31d7a0f2c3508b7685af0eb42c4835906ba2d0c56d82d71666088410b904f049a3a9216bd2ad16861b9c4ab858d0b5229a403a8ebb1d7208d47528e4f24760a7c7538eb12b8a176475585f305ae347c44755e18d2e1ab43578b9516ee2afc087882b101e0c0aad9d4df2bc22d7c1598b33059629a405e878d0f160da41b095b303da04b493655e1a9be2d7c1598b33059629a405e90f116be0acc599865516d6577e1968adb03b614245c6845b2ac1573622d95c8a9bf1ba496b83fb0dd25734a6f8779253e07bca8392d70b8217fc9fc95df2bc2424aa6fc6e92b9a4b5c9ff95b9017a17fca6f90f12b8d577eae5834d27f1573637495cd25ae0fecaef55e9859e299aaefc3ad2b12577aaf1c23320a5577e96b95e32bbd579e7d995e585ea410aaf1c5ff27f21704af0c661216e1a741c6935cabbf3aec85a95df0caa5762aefc0d508ba297aaeec2cf14c1576e0c7812aabb30adc1678a56abaf0adc56455898b161624ac455d580ce506493782a0aba70c6411255d18e1a174aae6d3ff2b9a17fcadc935306d1573637492d7ab9a4b5c86155cd8cc2197c85955bdab7a2d82a95d4ff2a560e9aadec2bb1669537ea7e835521261984846518d83e6) (ReplayFast.packedGroup 6 0x164332817b03e250320bdc66502f6462413e8f5b04f6393c1148f52a313199402c918916be0acc8718b32a313199402c95b921c702f4ad64eabaac615da35ec0ab031e1af2332c17b0416199475590358346522a755c665071a40d40bd866500b22e3411e8b950f3207c42c7858b0b121e3431e8387015602b40c78b4f0d7a1c7432b8923248e04cc7558b42a06b19941c690349d2f082474b8ea305e23bca777ceef1d3d40d615b866502f601642c483870156063c0d1819d0d7a2c9c59b903516611af60f887792a0e02f4882950c8ccb05ec1148241047a016435e866521c62d7c1598b33017a07cc2c787810f161de405580ad028a46346f383fb21c9438e33286bd02f6090411e80590b160b34adc865516aa462487192a923da15245ad84012345438e02c817b047a1af41208665059a56e432a8b5523124d5c8d746658d7a05ec02c866516be2e341598b3320be2d7c1598b33045208f45ca80bd0b1e16243c6878b03ce02ac056818f034607540a295710a86438a332c241059a56e45ae905f0cc947b60f987790af94626adc86550b1619848c692a907e20fec8f6844124011af602c91890d7a56e28c4cb5f05661af4599466596c656e432a8b5508c21e8c31e86250a861994a0e889ca1bb21a46dc505f817a163c2c4878d0f16079c05580ad028a063c1c581d52ae2506281ac6250f2e1c74233854327b61cfc81a81a711720bc494546bd817a163c2c4878d0f16079c055818f015a44140ea81452b820d7a357c35f0a1e0d820a2c78d0f16491ca7081d5283205f410d802480b305ec02c8229028a09f47ad827b1c9e3d4a0a2cbf90ef24d2c35e8e7d0caa2dac2b2823f0452090411e8bf90c7a0e1c1c68b4f172a0e4c38e814515b605041ab8b9316861e549994145969e1c7432a8b6b14d207640a28b8d20be118c3cc86971be22ddc3579189172505160a28b930d3a1e549318b7f09d62ddc08781a8828b0d642808b4316ee048c16a86a5021e528c0a2505f94d2076432a8b6b171a118c3cc905f28ea2e4a82fca690caa2dac5c68463169e07a42c685890f1a1e2c1ac93ff16860b8c82f46bd858639f432a82cf14be159411f8229048208f45fc858d0ef218f41c3838d03d2296c9ae929f0e3a1e5ca7295cb0d7a1704a778a6721ba0d647e84eef85e23bba86eca5b0f021e2c3bc8a5905c60b5486e8de71ddd53be34b879703ba11846f88a610d5e46249fc54e5872605041ab93f914b24cce3638ffba9320c3235ec2c317f20e349ae8797059e1de40f4929f070e08fc1148241047a1634ae586bd1ff64fe434e933303531bdc45887e9029b05340d48148a667043c27f8a609ff7296c1ac850114b20b8c53082d50d4a043c77990df26663fea35ecbf9071a4d743cb877903d24a7c1c38e7d0caa297c53381dd08c21af49fc94758d3a4626a9085788d7b296c0f4858d0b121e343c5835927fe296435e905f831a51d416a91051d813f4627f86b680b32fe43bc94f702f639f45fc819d048208a411f905f0b820eb42c68589070e063c8828fd11d960bc402c90dd06ae0b8a882c7810f161de43c295b32481417e11f8229048239f45fc8209220a082c1d6819d0b1a0e340c7918929de569caf7905ea313063c1c383ad06b20d7417180591d2e417a882c23f045209042c682c3059e39f45fc83ad033a08241c68387031e4d74aec93f90d3a417c01c805929ca0d5c7e9910505c60bc43309188a0bf3c8c82f8eceabb3296c0ce835906ba2964171805905aa3a5c7795559abb20bf4178912d2ab24642aecd03d1fae0bcc20183751ff14ffe2c6835905c631f273eca7f2bb229a415a8b3297f323249ff8e7d14d1292e9a492c3054117fe52582c917f1174e16382c915210b5e139905882f717fc0bd82d70ba60fec94c8df7049657c22e9c5ff07f60b5c0bd820d2bda174c118c24b0462413a2e9ce4f0496174aaf6d093212209cc82c8e4f046a4112918c8112a1d2a2e3d090a48bff05ec16b85ff2461292e545834d066a292a545ca8b06662952918d2310b8a57ca918d2312bda57ce74682492be157b63bc9507253e07bc3c285cf0e2e57dcaf68e4f0f0a1de4a83929f03de1c5cafb95f314fe06f46539251001650641c482c115861a7456255f785860b0456195f586aa294aaf6d5ed1f0209c488d55f39f0609fc8df55f1a9f6424aaf6c27f04e63d5a918c0e3119117fe0bd8779269617fa5fccbf9069a0cd457a4bf997f20ccc5904d019a020b1c16482b114e5329e91891af0cbe46b22ffc17b05ae329c2e185c50bfe3cec4649221017a039c0f695ed05865622af6d093210e10a48464ca785ae05ec10688c9244202f40738ca71136393caf64ca7817a039c0f68ca7222653d2ac4c2bf06aa2bfaab8c06504495176a2e8efd046a3b0aa2ec24d04664392815c24904623a9279dc2bf0586309268fcf3b205505ee0bd83fb1a3d50362c5858926ea55c407250a583b6503283ec2f51f693ef68528fbd05ea41f2045c08b158549c604a80aea1432b0c1628c249e97428413f8f429d6308d4828827f1e71016601c94e500b129fe1618a7e9a3f05ec2c7858b0b123d2caf883ad1d62195c9f280bf01ca00e404080791a3e5622758c3ad0b1e1e343c580bd26ea00e40408d1f06ca3ac40ea831924e25172af8cf4b02f6020468f8368a4e3))) (q (ReplayFast.packedGroup 6 0x585c8818b5d2c832d54afdc45b21f1440e2c480590c9617f4b2385c92c2e172c2e392130c92440cb208ad115ba116cb2185030d4a2b4a881cb31171e57ec2818b4116ea085c35290530482440ab20c61f00b219243cc964108b62db428196490d4a2d92b20c58900b2192c2fe85c92c2e172c87cd64121f1484e90980592c8f17f433955f18f2a150c0ee9565a93e1da4ab252138f2a0164324864b0c7a171c2df85cb2be22b3c5ae8b5516520d542a181dd016e116c2b884472ac6484c43d887707a601b434d9499109e538c5ab8b391b8204945ad8b590906335287cd0b3045243e2b1dc7952c913b560718ecf1cba0a2c76a5369a7ca4da2af8c0590b9616fc2e386492be22b44b1d8ad8abe3016430f85c70b7e172c2e490390ef2541c2c4864b2c2e0cb43ca86492be21a74b2396498a860774a3856478d3a1e541c38b4d0e3a1cec45f88ad29d613b45be56459656116c59856438b9616fc2e39212ac83090411a904aac7b0ff4276929aabe30cb4945963d0d3657c4b1fc10f029958f65ba8b652c77116c34e9212a5170934119823f209d3b4e1378ed29eb71e5434d928a9c4b1a6c3ca962b29d5347e7ad8d1e9be30774712869b0ed237c2b1cc45b151d57261a295c8ac6f043c9b256358aa24f3ab19cb5505722caab18cb3705722d8ab17cac905722b3ab16cb5d05722cc2b15d4510e81297e52f845b14cd4cae69d86f091870dd41334819869a2e6c5cf962902460c3c40c8bd90c561c744618795265558a65cd82d5173d589e3cf862b0d3a150c3a056258f3e15e272bd52d1cad588e3ca952cac3f2044b0f55c585ca571400d8015019558863ca8b69169a2d042b2871d05aa526e091949aac3f206c185828b06dd4d969b28572a0730164325903914e7587452bca57057e0aac5394a5794ba0acc52b561d85820b2c15a8b28ac3304e4195503980b217f481c86729f8f08fc7e35039ac32162402c864b0bfa1724b0b862f0b96171cb0e82c1055629245418a810692142427c850314fa29e453b854320715876160820b05562a0c34e90c52c3708d4829561980b2192c2fe862f0b96171c30f86490b1a1de41c381e9253e0cb4b0d960f2bf6142428182e32c265864a5195b518f9586eb0596110f2a1a7490996192c26522c27f853109e61d0445f880f115a1bdca7582410dd22dc2b0cd61908b6297ab0cc2b508c62caab0bd3e52bd60ff2b0ad03b04823f2ab09ca67056a2cc2a38d471288d584652382b51591583e53582b51669484e909960d848242dab05ca6d056a2cdaae1c0812b8558261558aeaac0f0b0452955d78586575aae5c2c32b95581609384d4ac070b0456256019f9609ec79b549982461f94456814b049a514a601c6c7072a18f41c3838d180631b416a871d0f2a526418755ff88da5702afec46914d157ee3bc87852bf30d6438b55f7a0c609c47a655f3a82229a2ae8cabd05822e32ae0c46114bd417e16193f89f7b093411f8fbc985730ac7decfbd2b82431263ecc7d216e3f0417a907e80b3417c02c838d0c6d3a5e74b95d0abe31e543f187e9114622c4af7c73b0ed21bc2aecc2c115853d5eaec8f4104de3d5aaecc27b04e24162ae0c2f505fa42029ffc69d17214cae34e873aa0bf417c9958bf927fe020456d95b9857e2bfa9ffcbf900b21de49ff81f324e615f29ffd5b926ae1954995905f00da01642df85c70ef21e149ff871709f20cb415f8b6b171a2dfc3d3812508b6506a9ffd5b917f2417c9ab8655017a4cac15f806d0f1a2dac5c68b93069e57049ff8b7eab83049422d94e2ab73417c5fc93570caa02f4995805916be56e403685bf0b8e1de43c28c2103ba570438b84f90a060cb460c8c11024a53b43f2887b2bb65762af6c7990a824ddaaecc53f0ae55706610813d00da3cecac4879f2b82306409295db283557063c693ff80f24ffaa77c1e7124549d693a814aa6570b345fc93570caa417c02c82c326551bae37594e2a7ff079c9ff80e4a65716fc2e3861f0ef218f43c28b550102571c98794fd0e2e142427c832d16ba1184a77530f86aa17c430f863d261e2d74279845d16b21b14995530f88c2077498755b9a7a618daad3c33b28a546362798b58a0bf2fe48c695a7057e417c9ab865516d62e3402c85cb0b7e116ca5155a797f2463482f93570caa576c02c95638b9616fca51552186d253d2a51d4a3049a090475a505f859a0b0c5fc918d00b216fc2e387850ef2417c38b832d26ae19545aa861f0c7a2d7423084f90a1e53ba7d7c7a3024a14fc0ee8faf0aed53be5ae8b592b8e1e8c09281dd2836093498754e586aa5722a55c52d0a4e061c98254a58156051282fcbf9231a4d5c02c861f29fa2d742f886370caa2d5423085910c7a4c3c0eb905f2949528e859823f1e313aae3d38eaaa8eb4e644905451914622aaa0ec7a30af150663d185709f7b30ac7e34c7598ea3ef27eccfd904de3f2a995c79d265550369a483fca7ff16442c794509a033404a558a6926134c245af5357a44256e45af82b3166501662c8805881db03b40ea53338d8e0d0437a530f8f464c3c2bc528b8a8a1d02936c54316f5498e08081d4a4b7496c414522da4be052a900d22d1f023ddc20e8f78a3db2d7415d8b30a313052c92f86f09ea7117c5b54e4f82720ca2332c69b0ded05ee3c6878b00c201940f4926c80b3) (q (ReplayFast.packedGroup 6 0x4d747928664abe7016431a54e794d22dfc03a94e6ab8357cc16795c0abd3572c56d55ddabd22e329fcd3f91725360e6c1824929e9496eaee8b769767496c5d95615855659baae2c2b31659558e53582b91669537eb168a6695cf2b9ca6f4a578f32598a3a0c71d0d361cf202cd5630e820164324864b2c3a1d8452b555f819607529d6c79f0d4214fcaaf4aef8ade2bba405c543275a22ba3b0c5890bfa591c04084fb0b9243c41fe80bb07d11bbe16a86c705fe1bbc40581af2ce51bbe17f880b101a206c45583710ec21bbaab1c38d2b8a558c3a080590c960b04155850b2c2a29f2b39c811061d598e2a18570ab8b558c3a0814100b2192cae296152c7b0b041558a80ac2b17f42c4964701021724b0a55c580b2558c3a082ab05821e7c2fe855f0ef207bc94f83570c96162431e820b2c7a0f2cae28a8314de589c36388b92a5a0e1c538563d8bfa1de40f7929f06ae0504324864b0d6e0e1cb31832d0d3a150cb13963d117e068c40782ff2ce229c416a8a6eace302040715663acc62efab1ec69d0c5643049e8921eab8b0204b1e556380b2558cae280590c9616243a0877903de4a7c1ab8221028259c2767c16d1d9d537635094dcace3162c2fe850b1662584cb2380810b8e172c9458b8f27fe3b52b2fc79f0d3a597aae2c0592b8a591ab2fc57110f621e445688a30de21da497d5645856a2982b15c55f0c7a2cb459a8b250d421e7c1ca86c70de222a44428387071a2c9c38e8b36ab8b17242df87790e8207bc94f858902ca5714040961587fa13ec94d55c580b2172c2e3856f0e821de40f7929f06ae1924325858d2b8a31f4577c46914bd2066b2290f88e830164b23961510321d0402c864b0c5e0aac577561590321d0402c8adf2ac718bcb235451812e09a2881cb5d16aa2d6c0ee96252952370240cc8190e82016432596470c5e40e681c82ab057e2eca81ccb3705662d8a40cd1030a12016481c910310321d0432587792a0e54946f481f10b1217f4b2384ff0c5e4da41558b9716f60684350810f1fa608d481d536583ba14fc2559364a20720643a080590c9217f4b23862f2ac60aac712cb9108b62dba428cdb910a23702576c52f038613a240cc0590bfa2062573c27d2c5520663a0805915ce13fc40c4ae7a0721d0402c864b0ce618bc59b88192a4a192c339862f0b96171c2848bdf17960684087820b0d423f2a40cc6490c9619cc3178bbf2cc62f623a0d10305561d0402c91030c962b843a080590c9640e440c95250a62440c2c587792a0e37a41968ae70bde19ac2fd85c515da1a74712961495cf1de481c9507065a01643a088190ce6187c325850909e613fc5768ae715ca1e54a28474180b217f43a04e2584fa597a3a0d103055620642848059207220643a08e252205496e5d8869b174d3896339861f2a4a14c4325965d09fe59bc34d925b09e6389292dc79503b6496ca574e2597520d54712566f857e2e9ab36c69d0d4a2f223a0c8190a1201642fe8740ac57448c13790b4ac2b1e54b1586f68e83016481c88190ce6172c30f87792a0e5494881864b1bd213cc27f8741055658545e44741865a14c415587950d3a1d0445f880f115a53ac37b8bc104821ba2b33c45b15c5206640c910300b2192cb338ae985562ba2b33c0590bfa016440c910305561924325966315c5206688180591032599c2fd87850ef219cc2e38717065a192cb3581dd05561e642a19377110620c41d386490c96598c5d256679032440c02c864b2cce59ae15582bf1759599e40c9667220559a62769348accf07743cc80590c9659742a1937710f2228cb1356498e3a0dbaa57c353115d206688180591032592415585fb0ce6171c2e5864b0416140c5e28545021e1a94a5790c0acc7116cab1564980b20aac3cc85fb0ce6187c324864b2c921a94b31845b0a062ed2b31c5fb2ac5206688180592072598c155864b0c922ee42b28bd70f2a1de4a83832d03e2162431e87850d3a18ac40c838726d22e7c105871d0e7622fc45c880f2a5a0bfc36282d32c322f32b31d1030556598ab32c8ad114657bab31c0592206192cb30c649174718ac0ee961b177a116c9ee871d070e2e8ab2fd23504e63974831551b88021c6ca5c951b1181206639b8bd7070e2062af7c69d2bdd2b8615f82ab15c1597615f82ab1761484e34e95f0a207016488192130c96597cb2e85092cb1597e2848adcacbb440c28487792072541c02c91032a4a37a490995250bfa591c27f85cb16f258560d0810f0d4a5852ab1c6730b96192c2c490f927ca558ab2dce5d04d2025c06f565996c20acc59a565796620acc5ae5655848208a476556538f32506ab0bc53d0a862e12881c0592c8e17242e585fd0c92192c2c491032c2e592c87c565180da506ab27c347069a2b3aaafd55f0ae158fe4518f5aac371a74b1d521380b2591c2e485cb0bfa1e5432585892c2e484c27984ff2c36590c1aa81db25160acc5978b2d024a1b1434d9188ac37016481c85fd2c8e187c2e385cb0b12192c2e49617242613cca92853109fe586c3ca8acf16b22d5c94583550d8a1a6c37888b10fd258fab0dc7950ef2541c196869d0e8222fc45686f70482586aa28c69b1eb65144a75521380b2192432592132c86592ca72964d85662cc2b25c2b32c89590e1598ac8a2070164324864b0b1217f4b2385cb0b92) (ReplayFast.packedGroup 6 0x4c24b17d62f148d558eab18b6095df29a452e864915de5392984c66529be1e7c31e81a926121924b198e0307fe118c3c0968d29ca2ca4b4796312c6a440ab47c66503524c240ee86492c66118cb12887b115a1e7c34e94eb09da2d62b46c66503524c24324963308c60774b12887b115a203c3cf94e516ae043c35086e91c4e091c37956458cca583c33296132c8a59e63bc934aac8b1994b08838d065a484cb225675856a24d2b37c2b512655916332960aac3b5914596480d849a1bca0d4c6652d1e5a4c27f86652cde06a43bc95072d2259d4aeb83572c3a1b1c1c6880d0d3a59e42af879d070e0cb431e86f1115254b4b465693ad2619940d4850b2bad5a4e3bc966f0cca06a4a839691065a575cb3c8357056e58aab48c35d2bad06a633281a92d1f19649ab41a983521424332967903ba0e341c3880d08ce18942a193db0e3a5a3615b8b26ad13077408785412b2559f60e183848353196433281a926ad59ee3c087790ab21aac3af41a983521994b3a41a98ef259bc0f886650352165432c859b0cae02fcb3d857d03460392b3dd66f0cca1de41c69507065a59e4909880cace7068490f561d856e2c92adec60b0c6547b6091961c835306a427f86652cfa47b40ee86652cfa56f43ce865908ce15e443d88ad035204f402c87810ef2593cb3d855909da59cc08886970dee1d7ab3dc6652b7a1e74b3d869d29d65a22b45c203040e0c92b44c4ed2ce55a1e99c86f2acfb06a4b3786650ef2541c1969675071a203427f86650d3a57c4b3c56778d3a5592406c2b7166d06a633287812cee06a4ade880d2cfa59cab42c71d11721cf2b41c86b11155a0609e856f0a2159f63ce813d2c9e043c35094eb1aba22c40ed81dd10ca2d74a85847108e62d6c2a58d1aace72cbc15d8b58835359bc32c866500b21de4b399675035259e435c810f0d42177cb3e967f8342522ab3ed03b0cc640b22efc5df0c0559ee5b182bb166d59deb3b866509e659e615b8b30acef59bc33287790351203659682bb16ad1bde305863483531e8c32c93572a0e0cb4b3996750d421bdc33186f3035222ac406823f0dd159d615b8b348def15bc09e86f6ace70adc5965029868240a23efc6510fbd59be33286591cf914062808b8cacc70d04995562d89f62b6ab0ec6c7265557a63ca869b0de157762438d1aab8f122468d52b5a48a4ad2ae0c0bd0f1a1e2c07a819d1afa49f2792c8ad1e4a1a5ca75532b821e1a8499555bb87820ef44a58cd5127153f6b2795aaa9cf24fc4a085a6a94b081c1e086930b4d514e485890d0b4d4c3e4ae89610b4d47964a889530b4d3ef67de8e968ccb19948f24f258da2049c3c0878510c6204c79246658c9619949a98bf8a3cb192c3328bf90ef247940f9930f15b62d7c0ed834f0a1213fc279857d0e222e4c5bb8b7f00da1e8409286c502961f843f4885f11621354a7584730d362e1c2a48b94a61f192c3328bf923ca07cc9ae80bd0ca6195402c95c70a121c44072860329fa01f41aa82cd12822d549878ca7294a0d9a8f2c64b23ca514ca738b8cab03140c5c954e78c9613b45bf85030c962b6c092866500b2194c3018b5f0f4e2b6c1a78369041e53d403690a4a9331b1409281dd0af2506c43d824d2b01514e33295c723ca19541668b5d16aa07743d1846109da2d64a0e887b115a514c2818b60a8a70d542f8961ca3cb192c332865523ca2b6c5b58b8d08b657245af51e5a8a6199432a95c7059a2d745aa8b570f4611840ee84f923ca2d62a29c64b0cca514c56d8b7717262e345af87a106aa0774a738b43293221ec29f90eaa9cf19943258bf9017a539c0f393c6a9cf192c56d8b8d0cca2e4c1aa805917f24d744ac92f516be2ddc288864b19aa12245c385332acd514e33286552b8e0b34a7e8b5d16aa2d5c1aa85f103ba1184a0e887b115a1a8437951e5824a0d248f240ef824a03bca7584a32b7506a608781a8890b121466a535d840a080c98e41a98d4206a2332c6651ee7194c35e93749e4b1354a47847105a61a523f1c6870d711bde2f886a10de622c4455887f0fd2203437b8ad9021e1d8e374823f02991bdea0e941903ba15041c68ade8ccb192c33286f70a16577237bc77903de4a7c1ab832d0c96050432a95c10dee141492d46f7a7f21e7c3b18a690dee2d0a3b1d3f90f3e0b3c7928a5928a622c443f9419071a15049ae46f783c23dca332c66509fe1994284864b24b619941d8832d2bd24fe4a738a6900ea1a84087814d0fc61fa440688b10dd20904379c6f70ec61bcaa73c64b24b657a49fc865300b2180c1d8966329ce1e7416783b1065a193c32a87810f0a13ccb168a6311621b14092886509aa11c42398a650d2a37a4295852703121032a73d3f90f3a3c94af4832d041e0d9418986a1021e4a2c0d446658cca140c332864b29ce5772332c64b0ca6016433286030ef21c549a556638c96193c32980592ca60b3c4aa895925e9594e46d88d90b4d539e32595e90caa0774ae093f92c4a21ec456879f06aa13b4a73962d859e3c94531961d8d8a1bd2332c38d0c9657a4aee925b0caa570433284f92c3a29a45bf8b9500ea04941a49652ac3b195432595c10ef20b3c53181252c3a1c349a5561d8f4607743bc87850e2e0cb48f246658c9657a4aee925b03ba1954ae093f90f3e589443d88ad06aa19946f88b948ccb))))) (q (q (q (ReplayFast.packedGroup 6 0x48c08781dd028e1f84408830b05aa56da4afc6651cf90c365ac82b3165d043608685050619254e3ab863887ab2c9415a8a58861b0c34285810c861b0c341ea86652cb1188631085a71b2624ca310c2b312690f56186866507aa595a2c2c1e108c615e21eac3d5061a0d2c33285850c9218840f1964b2ac118861a586650f3e191c324864500b22ca449f894116aa169c22386210a7e4eb42b886c510ee2d64427895f1b822d6a310c34b20721504b2f45858cca05d2186c3d50c8e043433280590ef207bc94f83570442083c1868b3503de4a7c1ab8b45042e2de41c68b970d6e1a94829823f1d9d0c3608681ef0ef24a7c1c694dd070e0f543108357065a192431e830d16d22d045c88b4d0aca1b1c3ca8e56861b04340f78779253e19943228387071a1adca6e864706ae08840b6832d0c7a1e7cb15858512a62d1c5a986c7042e48a418649538a82038c76a81a3046643fa2c2d4dd2c1613ec2c2462183de1de494f83570cca18f45ba8b2d167a157c3cf8397042e1b1c1c6838716f62d2c38e8ffa87ab04340d486650ef22ccc5c98b8d16ee0f545af8b93068e2bba1eac79f03de4a7c19683571686085c36386a10de222a4408830d2b6d043608684ff07aa19943109643159d18861ea8ad303522b6c3248ad100b22434485933f15ba04343c083b1065a0e341c38adf29ba2b342a287950e3a1cf445f88c1115a2094a758db915aa2b5c2a595c687ab043427f866507aa59641ea8b7903522e4c332810d071a2e5c35b86a5021e583ca9281a103ea199432380590c410f5608684ff07a916163ca89530ec60e4c38e858487ab0d340868b6d07aa016432295250aae18e48f64b6d8cca3f4c08693d3170253745b68e2503b23572712ce2514b935763ca810f1c4a35748c64fd3821a0f543228059071a18e47e9952523db068c339910387f6038a7e9c38d0cca582c3ca838d29ba0e1c332863d12a60e4c38e8fd30b0b158c2c24fd38cca0434279876287ab06a41ea8b5f16ee38949e98b948caf16542cd86569c4b076c3d088af0a8a34bc414876911464bea1eacb77071a0e1c5ca8b4f0e3a043c2a292fb07aa22fa5c4c5651b721c84b414b8196ae2cb415c8a6096db58c4536448580b2191432396530cca59d4242495394b60ad4593476394c60ad45974621a6d2083c7e944858c8e191433280592ca659bc99f43d58fca203c3b1410d835204341ea8adb15ba2b64567864915a2116ca7e43d5821a1994b2c810d035201641ea8485171a2d744a889530c921e841a981db267e2da431086ab07160e9c5a6882f104e209440d851b170a121c6cb451b880205e4390928316a2146a310cb7512a2254c99f8b5d03b60d4c3d086a1021e35745be895f16da1a1c31091ed1681188666a83ef0c412db63248b69170a10045ba85390c8a102481181a123fd2d4623882d319a525662a692928c431d64339448587aa0434b278621090a25624a5c3c1077a33544a54959835201644aa89590dee2bbcb3d95cd0fbe2daa577cb770f9314fcab346218352199402c8b2916be24fc4a08649267e2d545778b570f92365c3104aef8f3e0774350810f1aba2d644af8b5b0a664ddc43d88770fca22b443481470de206bc3b4940e92bf12246cb495ba57a492401e80e28f9319245aa84870c43116c8814485a9ca1924332964a888f116c5aa43d5821a0f545c88b5d157e20a4451882b115a4ffc1a987a10f02111c69794eb0ed22df497d8d2b2c2d111e5c88b5d157e20ac456880f0fca4ffc1a98b750de6043c374824702990f56086964f021a19949099038826b0c9c1928135044505d6ae28b56821b0e340868adf03522b6c3248ad115b22b743bc8aef2a0e0cb42a1845b2cbd0436242810d071a2e5a086c4850ef22bbca83832d171e04345a2812302ea2de43cc81dd0cca2cd43c0863d070e2d4416a871d293a587c5c088771a564ddc29b8b8882eb1e64b44410d871a12143bc8aef2a0e199459a81a9172619245b680b700b225844ae933f0cf62e3c0ee839712b6257c196863d172e1e64712838716a21c742768b810a86116c09287c92b2a527c9ed8447283605cc0ba810d0d46188402a83d5264d38962428aef03522e4c0f8960c890b2bbc0d48665090a2e34712838d16620e5c3bc9507065a19245c8863d070e5882a6fc1cb01cd38961c68e249fa73f2c1148fd29c4b121402c895303522e344a8933f15de07c433286452992191c3bc936929be2d34a83864916d215945988397065a18f45c893ff0f2a1c74712960d8cca2bbc323936900b24c22712c4ed0b0a2df2242caef090a1de45c3c3652a0d121657781a9090a2e1c3bc838d0c92541c19692131c4916163628584aac7072c07254df8f021e1416e967d06554c2628886470c8a1e1409c832b040e529466a83bd278e4cfc1f283f101720b7c01280ad01c52e1e3bc9507065a0e349098b94890b1de45779507065a2e1c32386490c8a0774b128877109e0164107879f0cca18f41c6930924262cdc5b794df281252641e984851705537e4b189650b4d4c260ee962510f622b435b94dd2c1a1bca5c3c059041e1e7c0d486650bbe52645bf8b8719aa1794af590f8970f0e345ca8df12cbe2ddc29b8483170d2bbe0d486652c8a537cab1962f26122bba697c353157e1a7469753098cca5914ab1964f0cca) (ReplayFast.packedGroup 6 0x1de43ca8b2316b6076c1a994af105620a445688a30de613fc3c08981130618ac99f8aef17a214f4a5c46f3811619cc2f7966d0de52d6e5d28bad03e654943158d81299210245d58401224209c40d18f969647022c0868b2316b60774324810d00b21e044b78971174a4cfc22d862b15de38445d54b2396462d6e1a985432acd2c8e5d9862b2c752a66591808b153204341608a488f9b1f3439f4a99811629cc0458a992c7a043254cc38d15310f56086805907a92a6608682ab153129be1608a6e953305d4045810d00b2083c27f86b71532522c350810f0342068cb004175964605d25a9c45b27b92d3634e879f2ac92c8e155810c82eb0e340ba4a7b9f6a09cc7e44175811619940ba8a7b0c921de4a83832d0c7a2d345ec8bb90f2a0e1c2b28b9f07261c745918b9b2c52526a591c059011619940ba8a7b0c8a2d344c186471302169c3248bb917b207c40868781041e082c5918aef0c7210245e8862b080242b25a6c1750ef2541c1b2808b0cca05d453d86470c9219140f8810d00b21e041078b232cc2263c4c68bbf0b4e0e1c1058aef0c7210240748bd31a3e14d420081a321512c8e3239369261129ee3bc9507065a2f549098bdc82eb0d340458175021a39f453d82c114f929ee0ee810d00b20e1c55b87810d3a0b0446f88dd14e24cfc38e8aef293e14dc53d4ab785822a0a0bac08b021a2a641608a7d02ea2a0a54cc2c114ed11c60458bdf021a0164b3686b7070e03a41ead12d04de09c486392bd1f6103a630a826681170434325808b01d21994adc40e981d24f4c332808b07aa192c08682bf184103a6086808b0cca03a454c82bf0c96193c32a87810c7a30946138795181615940f980bd09fe304427980e52b121a6c60c92a90d8a53ac45888a910ca54b4a858bfb08e2510460f4a9981d2192c332808b021a42841a68a99058a2b140ed94af105622b455b84ff155d2ade3d0869b29d613cc55b4a9981d213fc32586650116309c08690a101d2304454c84f318312a6654c81d90f2a0494362834d265503a6332808b07aa192c6358c6d18421e541a981db074e20ac41488a301d222b43ca95ee964334ec37a46bd88ba10048fa4145abd258fc455408b87aa192c04581450cca13fc58f414580b205145a6864b071a56f4045864f021a1adc3328b211646097c35e862b218e09bc13d95591f610516045864b021a581cae5808b87aa192c0a2866518d60e34a0f808a969b4af494c927c8d7b07a4ae0414587aa19940a2941f07aa19940a280590c960e34ade810d071a13fc35b825f03520524087862b0a8a59cc81e41458ef207a494f838d0c96194c32a810d00b228d45198c3925ea15945a68bf70bbe574435e820f24fa082c03e8144969b1de40f4929f065a048c601462184fa09ec79a43d58c960434332862107aa56e2310c64b021a0f5479d83d50cca15bc3258655021a18840369589169a0afcaed4b51a9f653e25a6c79f1c4e506c087812529ca30442768c188c430f5432580590bbe0da41078d82828b02f42d185a10c96193c329810d00b256f40a29105263a4e5c2018eb11bed0f561ea86210ef2541c0f880bd0b4616843278653255e01f41b28145220a4c749cb840326e905162d185a102fe0512597c27d04de3f5a577c54f2bb92a9e1898c7c87ab192c08688c92cf2192c08686652c0e043432a864b065a1994553830d07aa05242768aee954f0b045534aef8f3e0b0455b845b29310f565fc817507a92b5e48c8341132d2b36b1286c52b311886325810d00b218849ae92f51ee6217e16182bf13c51996161810c8c43016432585df0cca18843258bf90ef2081410182a1037a1d8e1b2929e8ccb1e142428621a5ea0ef41dd84d5a6320ff2242c2050406081ca6143d5871a06a2186d05f2bb106a6161960282eb07743cc854126ee21e4451887b101e043c352944704fa0c0a0a4c2c32bc10436086850f02ea043428481490a062dd20a4c6650352191c1ea81750ef20434284965703e24da430086732a0e4f44945832d06b22b64087866516622d0410b8123021a052427c87e124622df20bac10d0a0606a4086860107aa19cc32386490cca05d4b218ad1159e07c49e893692bf505d60d4810d0c020f54339861f0c8e191433280590ef21e140ee830d2a0e1c5c0ba84850d2e1aa481c87990a8251c2186c3d5065a0c340d4810d0c0219cc9e886650352192408686010c8e088426a862110be13e43b1485f959a217a40cc8192a1d2b360ee810f028e1f8440890f9159a2b5610b950e959b116c59d485f967a1b4410b928b06222066a5a94ec8ec757ec5b34621821a13e459f44d58ade2062186c1a9021a180432386450cca01643bc8785061a541c38b81350d121212186c665021a0d640ba832d09f20c3409281dd021e051c3f2882b106619940d4864703ce4da402c820f021a18043249640890b1884a7343d5821a19941ea85092c250f563329611021a2b341ea85032c390f563328a730ef24d2c33283d502460774196810f028e1f84408885f065a06a424285a30b42043433280590e1a13e43b186d1291e2d4426a4acd8cca06a42428a730c8e04343bc878506b204d434486010e2d06a6086850f0352140c086495f9d9208fc82541a983522b6c5bb895f0cca4d5c33281a9166604343bc9507065a0d645a182171d1e)) (q (ReplayFast.packedGroup 6 0x403424f90049d7f0d4419f8b389d73090c75f4ea5a09e3b2c75c8ea504723ab2765cefd048a08ac7654efd9e163bf2827d1b3049e08dc121904ea36746cc822823b212146ce123822d21c93c4e781841308523c4a87bc41321ed465e05e93689e3b179c1114f0b845e3b0a782cf05095612848d94f05a33e128c8cb4e9d80ae07ec04693269d373c1474d8e9d093e3a8a782cf050956128478e4f059e16128c7825309a7023b949848ea8a7034e5c9c09040a72f091c11690d4a6f33b941228ea8a6574ca425184ab22a14c26123822f1d7d4bee7738ea904ee3b426fbd0cd1db208b48334c21a2d609dc8864bad98420adc5d64baf85362eba349c6931bed16d62da85b2879f0f3c13e8fa104f60f3a979d06f05023d9a956d073222209dc8bb52919a3e0432937d10904ee41a2918c7a32ae941863d2862920c140be3d1902ea45b1e343c5922981fe123a817c4670c524e6a80bd02f093e405a611c7a507552b5e611835315ad484e3d28666a3db4a447f2518da77e4a12896c7fd052d44863d1939aa20b4e4c2b950ad83c642863d393c0a0c3199c44f88310751417e3d290a4a097171c02f503f883e468a7fdc4bd2b493fe678080cf1f0502860e181cb014249127e9c30f035e0dc2463c69b0a82527a081d2f30206231c21c843523953dce297855a8aa73704a5485529c4b0b8400d8e249eb73dec0678ef880df0d34362812500dd3cee9bc85849e6b049491694ea9e4b189439f4e2585c200547124ed58a964f3a60fc7a1183d205640188149da714e45c44ecf88be30e26a2c69d0f2a077c1a388af1a8a53aa766c8a9111d3b260f096249d63078c2bc4e5791461ce2405c1e30f4e202a566c79f159938960658c029bef04142494a5594aa2a6c1a68a4c94ab0d141a38a549abb1a743508ab29a771554a3e4c6d90fe1612613c8ff057623a2612d29f03760ca2576c7810f0a2bb2611cad70676245260fc795184530663c6878b0f0a0cac0ea8c032959302e2e3863098071e343c580fd24c52fee27f936e97bf12c42954bd38c4a487a5e7c5e507d12eee7e482f521052ece05f845295d31e7c3d08c20956f0bcc7fc4a7d8f42573a53cc7a1296129d60dd95a0910f06eca6f417babb6119c22e8c088123184c206408b8ef204340458ae902f6221c3258653119207bc94f835702aa4c4407682a101823fcc086864b2532016437b8d1e811f024404781d494e305b494f417b80b2221c325864f0c6a022c574888700b2192c2ef810d119207bc3bc929f041e29c43298357176605ec1124a7181162ba4443810d0c961de446481ef253e0164107815901da347c1c695bc81db1e343c5829b053a03b2537c38d0c7103a63c6878b01d251449374887811613ec574810d14fe022c53981ef0a1601643bc929f06ae0cb4324963d0c7a0aac16088df14ea23745378a7d14f24cfc2b283950d8e1e7c7928887071a0e1c55b871d14e12ede004800b01950dde080837705c12ece9458ecd04fa574a5d8ced31d752ba602c808b01022ba42ef93510ef20164040820f03da04343c687810f164d5ca8383570416039c0e2812b2516574a5d7c61504d12ba604580812b8607b408680590f1a1e043c587850c96191c32296712cb64af49b480e70176141457492671753082caea823320a209cc81f4ba385aa523a574c67328f22a661fe84fb07d1199604d81d482eb0aac5d4408b821a022c0ba86652bae5822332c1751532022c08680590c8a2b840f88ae929920e343324ae9821a022c0ba8a9915c20164574820f175e0e240748ae10c922e8c0f886470f1a1e043c5878526d22b9c93390f8975f043404581750c922ba45d18ae100b2083c3228639070e03a45734ba38556599a5d0c1b928dd2e6e30992a882eb0434155817497035294267480d8c8a18e23e4c9df08b62742379c34d24251996a9281a312b618e468f4471840a081c4ec906113590f56b45899482eb1994045810d00b211c45ed86f702ea0e341ea93d325590f561c68baf06a6261c4c283d5178e59ec3ef95cd17750f561c68baf06a61f220bac08b08e2199402c86f717b62a64086877917ba1e5431586f32a0e05d41c3832d01d22e8438e869d07aa1cec35b88bf09d622b4a758bce8de718ac5d781db295e20bc414887f11463d6c5e3851b09fe4ab228dc7950a864dda238c51b071a11c22a9c45b0ae511c62a98a990a361914324808b021a01645ef86390c5611c45d18bd70dd31554a9245538a360e3454c851b02ea54940458645021a016431c81f12992256c0d18d1e8a372a6404586f30a362ec42a98b6d17ad154e3248bbd08b6572228dc6f30c922a6404580590f0220343d081db06a62e041d386e9105e209c2a98825103626045dc8983267e2bbc3558bd10a362e6a374c35303b61e841d3882b104e206c5b68bc5115a203c3f2810d021e1a8437481470de209bc0d7876906e62e6e1c58b9e9703203402c8b8106a619243c095672b9a14d44b98975176e2bbc99f4b81901a19241a995672b9a14fc5da480d901a2eb45b6c5572a49203602c897112de4cfc3248ba50c8a1e044068ba70ab22bbc2048b5baa222eaa406c1dd0c922e9422d962510f622b43f2834d021e1a84406814c8aa7154ca9246f381160434379965c964706ecab146f3811640e432280590c72192454c808b021a) (q (ReplayFast.packedGroup 6 0x16a47108e3319f200d42148e490b96397e0cf8d309c93067c67e4e339afe38842c58e330b96358caa884131ab138ce298858b0852104c65f4e219996172c2148cf29aff11ec21584130b5200dc67c858b1afe067c17e8e209aff16a401b8cf90b1a162c6738ce31afe147400d84ad0925388668e95511a4535e625584ad1a6d35be28e84131c8112d625a847a9a6f15842b1855f188213cc62444b7896e4c6a67cc49f1a6d12d625a84a5093e10a4215841319f112d62d4842b084e10a420984b519f234de1e4938908f133e62c58cbf0b7e33bc7318e412aa2396265fce6919e63914aa88e5a88f315842b1867d08f112d601b84b50b7e17146b944b5806e35bc2e584291ce511eeac58d370ac2158c25a8e21006a10ac2138429082633e47368e7b1c92183caa88e5f01e2128423d87c510720f242de931f1af112d61fa83f7197e39e4ac58d37096a397c71988430f8a58ec24b95a5048e35e225ac4b50b16172473d8431085a105c67c8e6d2aa2392225ac4b519f201149f844b5886210642178e7b1c9239b430784b51afe002c9b7563f8c1e35faaa9c5650ac6554ab1dc5610ac603c423d4e338ac60fdc1f58cbf07ba38cab19c0fb0049562eac5963b19f1562eb198e21086210bc73d958b1cd958eeb198e21033e39b42168e7b2c6b1314ad456338856109c67c819f1cd95186a0e946109ad58c69d9858927c93aae0f18eaaac5f1aa435687deac570e7436c8790ab23076403a9590ac531edc9d89279247a4f4caa54e67813e399ab12c5fb0bea169ab10c7b70c9215f40de8456ac3f016491e55f7abee09ec1378f5c9bf300346fc54bf801e00740575227a44e089a7f8c59d0b1e18e27ddcfbb05fa0bcc7f84da9a87a36a283dc37d297d3eee7dd82f520f5583632592592c1a0a8ab0ed43d05c5585eb0b8a190d422912b0bc6a50d3a285a4abc95724b1584e151924f018a0892347c0130182089492c468b8d1e1a2c3c856118db61e4434784e8ac1f53c407b80c1249d582e3dc960b26d55836060826aac17192c1d885670f720e642fb85fd291619d43ae95570546493c062822506361e44b04c60d0c71581e80c82f12305580e2f18224ac03187c93c55fb8d0a1a0c3c84d3f8e1634fa08dc11502364d1aaf7c0750a0a2c62af5c7b124f157860ef82c507514e163cc85410d4a1c749c28570a71b02dc9c646d58c86085c45a46d38daa1b4c2d35399869e4e62aeec63f08ca199a9ddc1df27751f760ef80b50f4a18fc23287dcabb70d6c9f553bba7760362aecc7b70ced4e6603a82cb29da4e6494255d5824a1b143d083ab10561f9443188ad1242542c25186f0ab9b1ed4a834d578f465732088c79f068e355c08855d38f521d7aae8c3df29b5573e3b78668ab9b07842368578ab970d4c9424f3f9e4e0bd479f507da0fa415aae4c1e72b8f1d740d255c5803a103a9f0c6490f56079c9f055c184160a1aa4fc217062143563dc8649017e48f433a8d67249508e6a4f90d5048a08e482045e98bd21e42adcc11702260e7c9a381d502fe508aadbd529004a4d1c02e82a6a1cb08a411e90e4ab43080c154558983be4e6aab2c2f12019201e0ef83a8852f15941cb8643100e0a5aab1c12d02dd174eab185d305a20b145bb556395222abc1638a608ba72d5c2e98c10a81f503c8a9917509563f9aab0c4a722a136162c48d84a93f451ca4f9066aab3454c8b784a11fcd509e3cd9427157d53f630b8408a9f30fbc22b54e78f021dd433854e58bee17f4392518d83c64632a6fc7810eea19d2a6ec5fb0bea1c92a69c32b064a53260968368a77b0ab412a87a50c824ef414a81ab0362534a9dec7ff0ffa20744138373034e4ef2a61d43b287e2154402402f805e2a8aa5ac7b10ced52c62df85930c1a1c04301539585624e52430c53310c13d5668f8f548b6b187c2da4c1f8f3e307a574c79d15d1502632194089c6318547184aef8e562bbaa57c7272c69393e3718e4ea95b17b4af55269892e49a29e2c465278950de2359436a46348c4a0e50d5a1aa08ac839549f845e4332a4ec34f06a22c4a951d2a31f2f3e5c2148431082e3e12a4dd49b293a10a42188f76a93b3dec21b9194a93746bc8ce842b1f0151c632a83bf28e202429dfc417232548e621a84271ef5448e1fd8672a16b109c20a914c9eab48e49508f5504ea3dba7d0d3bf22463e8413a90b4a9332cf410b8b2ca91f0afc0bd51cb944228b42398a149f2f3e5c20c842b23953e5e7c684131f2d51c600e92f4a7ff43e49ff5441a88205ea90dc5bf0c6940c6818921aa8df017478e532b88363e42994c1dd205d3d167a384131e89486e90d84a1207540c624f84ab265208bc8185329893e12ac7e151eda65647b499454479eda08bc7a75441859a27f422d8a34a83f10bc21a914ea81f503c7f684a51fbd503e25484a722b14ffe8379169045e434a891d3bf22454e4e0f985b6a6131e8c9c994188bcf179c1104bad975a0acc1668bd4a20b1e8c882504fa09e4c229cbd39718454fc6257936ea7833b648a3823b21994efe9df827727e14efe7a3827920b54a8691c82771ea943ee773824720e93c6e87d92a11e354e8626c8106a7374ef49cbd3a124254c9e3c6878b01fe4c128d9c5c90ded42e602b93269f8b42e47e284a32181413e94596552ba53c2e38a86029dfb1c541fe4ecb9ffa) (ReplayFast.packedGroup 6 0x623d80270db6147442d94db08de14841fd83f50a3e08642b0855d0ac619f41eb8001108e210c3e987c508f2120424b849f0946000c00280eb18f6327c6898db500ee04f41ec85f91aee15ec28843d987f6327c30183d90e2a362411b8dec87b3180c111850f19590f5e7008845194900062b2856307ae0f642bf800100aa33e464f452190b615942b18e2d1cb214841fb8e190b72127c67c847900022282290ce5910b638b42b2856307fa32d4290805508f222866fa83d890b70fac1f883ef196a386472c8845805a16e467c46db843211ec2b085630abe315c25b85090d42316210cc47b043215842af84ed09e613e4624869f8d4231a234cc09d081d177e3b881ad036a1d9c93043d18f0a1124274430f865a096e1a0926b17e9086627984ed08f6086428e825b0956127c691819f0856339a12dc25b08de009c42d8219077e15742af8a0d085210ac1e8830f0b8639ca1e8c1a318e10c3e23783bf10b6157c50682190852096c28e855d061e170c72d430f877e216c10c842b0852147c18781a319e50c3e23d847910b2228433e846f0abe283463385b90aba499c31887370ea21a9c6bb86e7262d096e23d846f004e216c10c851f0a3a0efc2b2855d0abe1034954801d085210ac6798cef18e2339c633849f24ce18c42a6854918590866279830f092e147410c825b043211ec23780270a3a0c3c290885b077e0f42290c4cb07ea39642518d2c87a30f7c27c802708de11ec2b285610ac638647078e0107f619f464f805507b2210c3e2848101e637641038c6709d2072c2ef845684b7216c1df802708de15942af840d255227dc61c800b08d60f445528e1907f60fbc6338a7509d1086618784970a3e216c013846f08f613ec27c8c89092e148428f851d077e1d9c2b1855f07be3354a6d92f7039613a436d86df2642169c00781f7040e28dc4698927130226841e883850d3e1a644668da51c0226fc10c88b704b62112644c02708de103400583d11c3231ec1df85650aba157c95489f719ba319c644430f8a3a13cc276830e991310c49338e1c98cf178436d85a6861f13e42b2855f185a009c23d81ad036a1d9c62784fb07be2c3c66a8be926660d0445888a90fd220440a382f5061d216e42d851d080a319c27985650abe13b46164c6789e613e423d85650abe30ec34d8d97187930063d5867490b7183c42d84ed004e39cc1fa8e1d08f613cc2b0855f189210ac2558e5f19e5216e42d84f30ac2157c3148b8490b7216c214843107ea4e2242dc02709e6184c30785610abe319c33787ab0ab612f42148e18804f009c214885b1cda009c42d846f1802320e216843119064dba600c85b004e11bc23d8497085a10c46008c83808a33aa42dc02708f610a42378431271212f426592252b4a322225bc5610ac6157c7198c40804f009c42d84b6979b183c2d3485b88de11ec42d84972b4a51e4ad48d9b1912320c25184a91799322665c8cc4979b216c24b846f26de002cad494792b4a2f3423d4c839906091c67e4bcd9912106417e8d291a4658fc68e485b88de11ec5e68c0100160114024803f00960fac42d847919120bf41238c829913332c6b18d69083258fc6ac485b90b61f04aa98d1705fa354a600d36f07d612f42578e2b1caa554c6fa8478979b11ec23785650ac2158c2af853119124dbc1f584ff098a12bc2768c3118ae536c217951718022f3423c885b0f82554c68b8cdf05fa4c7c6a94bcd8ac6157c5e68ce7299e369c12a8b7c99730bf46654c8980960124022847b191210bc6624c8985fa10bc66544b7804e11bc23d84b71cd232e4644885b0f82554c6e74cb9892e12a49b780491a613226237847b08f2396c257936f008a316e2178cf2896f009c25e95a527e235ca013cc5b0856316c013847b0b5a12dc24f8cf908f200b442d8cb90f82554c1f88e2e896f12dc2098e44896f109c1ff8e5b1cd232fc28e859b096e35e4698402788f611bc2158427082634dc01381a31c75009e2d6855d077e183c94a92a90c6a18e4644800f004e010c0208cf91986170c6a795511c91353e2b1855f1caa348c2a4854d0956310a69bcce31c7e33aa644c09525524f840574c5b88de387462d8cdd083210bc7038e3f1c25316e2f7846f18b6322431a86390f564b3c2b285610abe4aa4a578c369913183c70384150346384a62dc46f08f615842b18c890c1a183c9e98ed509fe34dc279850918b61a6c62c4c89a7a618e22e1c6350c7219243d587270f221b6ca9b44b58b2618d2237c4b508f6170c2e88d7f1a9e11bc0d1842d1b89215e2b285630abe30c443386490f6219ba237c65d0aca157c1fb963b1912035442b846eac77091c17e819d1905353e2e485d11a9d562e07c811ca7e30fdc1238cb89aff17242e88d7e9b9f0fac7174d7f9a9e10c42168ccb19d60bf40d08cc49a9f35cc1208dce90af215c3df955307d6354a2e1c4b50b86353c67785c30b9210c47394d4f896a170c2e48e73085a068c73144b5896a35fc6a78e1d08624e260d18cdc9a9f16fc6a78e189b6b03546da4e7b87be36626bfc4b51afe38642df8e1d1cdb10b47094d7f896a384c2168e1d1a9f172c6a782411b6912d625a8d7f1cd939e62148e689cdb39b421484271cd139b62e584271c9335a41208dc49c6713fc62b4e218aca158c2af84ff186135fe2158d7f08f6)))) (q (q (ReplayFast.packedGroup 6 0x137437384970d6e0002187c30f092e15842af856318ae1c9c000875b0eb2139434f85cd26e2210e64187e398b639a2272d4ab0d0e14a226ec4dd0abe0c3c2b184e51632143c43344e5861e137443385610abe158c62b8001021e1f8c6308d97196231cc27247e38e6e158c26e855f061e0004087856118ae125c42186bb0d0a1a1c3f18d1b0c9256f462e8625034234c2421c0010ac6157c2e685c70b82215c62e88431c3a34c465881a11cb6126473448438cc219746e547e38aba1a1434395fb1a36068463944e58ac6157c50e8a1f0ac2315c2ae87272c5e58ac3c88bf10dfa0ccc68644dd861e15842b185091b023162187c30f09ba13cc2b0855f09f231a226ec55f0ece06d40d685610ee2000418784f307be113c27d849700021dc42b081ad036a1d9c2af8b1d10861b9c3f18cd4889f1a5c2e685c107fa13ec03684dd1639112e2e385c10cdd0c3e279830f089e1f1426d844f061e1f1422586d70dc61dfc0e8855d000257ec05f81c5092e14ac21f84fb09ca365c35944e580021a5c3b881ad036a1d9c2af85cd0b8219bc1fe94c700da13942358a89108e2942272cbf7108e2c7a225c77f09ca112a3e2c1d1039615743c883df09d2148c228444f8f0a0c3c0e5844f09d2000434383c1089a02fc27986490abe1b6c3e244dd869a4622187c4f9108a0c3c1f3849700020f7c229845709ba16442d186b889bb0efc00084dd07a21a1c28e87df0e5e22862e6869e89bb1c9c00081c309ba1d6c2954845892e000427c86b68d3f211434f485b880e0efc099802509160f42423c34123111a7e73c8e128913492c24486db0c9256f434f4845884e10b470e430fa786211c24b80010d2e1dc42b081ad036a1d9c2af83bf09e613ec27c83df108a289c6348b1d08ae1a4c3ef85cd0b820ff4036830f23110f9e32883e708ad211e00087710ac206b40da87670abe1a1c422c4f309f613e41ef8b1d18d23354421d66317e91cbe1df85c717991b6e00085c70b9a122434fce4508263872244c4170852381a243c6010ced1206024936e830f061c012444b838a112c297447b83ce16da001d5c50b4d000623d85610ac6157c00184810002315c27c869e88df11442298785004f072c27440018002009c23d848708de216c22884530f020714297446f890e000439784510002121c3978bb30782000c237855f0c921b6c24487c58fbe28cc23588fa8db7158c2af86db18b91cbe240802708f60fbc1f58e19094a35bc73146db8ac6157c5d9846b156917e622884530f025202294c5270a521e04a42457f8316501a243c00308f612042b1855f0aca30c427c86a118751206001800108de12042b285610abe13b46168a0d1892283c1ef852115da12243ef448180060004013846f08f615942b085630abe287c62b8c31143a310c24087810fbe121c42d852f038a114a240c5630abe000c621850318be141458c856518620004013924b037a1202001c50909e611ec2b085630006316435084b6800713fc00080030afe17e470384271c7517e620984151c2515fe000802708de1cba001c4ff09e60004013846f08f6000c2a485f90afe1b6c397d22507ea33bc20c8e408db70004013846f1c32381c1f7841708a2387432495bc8bf311ec00180010ac61b6c1f585f88db711445d98649155611ac62245f9804e11ec1f7885b1ade38622bfc4270856104c2558e3b19c6067c68e452188a2492c26c83e7038a0f5c29743d995da11421ebc72b0e5e169a10cc6492495000610c84f30002009c1eb8e6307b2109c70c43d987ae0864013846f07b233bc276937087b3000401383d7085e398a1ebc219000211bc23d855d07b2109c216842f0afe0fd463d8e1d0c1e4a54290809529e24a543078c7b077e15742af8e0f09360f5c2e1c19d099d15fe1fa8cdc87b30fd40008219077e11bc23d8e13085210ac7348ceb0c1e4a54954857f09da0f622bfd2950c1e000463f821908de157472a852189b6148c933863487b331fc2ae855f093e0f5e50685c2843300041df802708de11ec2b085630abe148410c8c57143a1014203857f18860f5c2fc83f50db60f646948e131caa10a421580fb1cd233ac020802528be18d236dc427085e344c0ce8cdc8bf3009c2378e63084e10bc70c937119dd177e3d896250ced15fe29085610abe158c10c8c57080a287400083bf004e11bc28285031632317c24081b9037a4a4c3ef85a70a8f0f8422b448186aa158c2af85df00da4fcc03a8ab48433142c28484ff0002522c290802708de11ec2b085630a8e1edc3d6848107ae086462c8c6318ca10142a286250c6239a210cc5630d362c6c10c8c1a89031dc40d68563188e30342408b0a8a8f00040f5857c87af12a41eb83f51cc5148600080270ee215940d685630abe30c4a458c0708f230cc2858b0509030d4c53e44798ac6157c2b28509186108661a9821887b3127c1fa8e1287af12ac2548e1284331dc40d681b50ece2c82002c0bf08ad000610c802708de11ec2b1855f0db6147442d8521000600046cc860107b20f5c2a38505156a317c58c95ef00090f5e2b1855f18862aac623850b07ae2c2a1ecc51d0a4218042b1855f0a961a8462f43d780ea00161aa85de800715942b1855f186238842848549185230cc34d8c34800311ec23780270db6147429083f50002383c214928d1cb5) (q (ReplayFast.packedGroup 6 0x16062c091950832464a2c0c42b207d1136214844c8abb08247dd96068a8f1f341b745298c5218ac62a45218b26162c30144f58b2e163c30144df8b32164430144dd8b3e164431844b98b3a163c3184489840a5682098c39d0262498c241c6d9064d11e699f8670889f11e470d839b089e4bf4aa28e05084a336a227c4791c3636cc1cd839d073e368c2278273164e2c9424194a10911120e1ce839f164a0e6c5938d110906122616a8dd689071e0c1cd877d073a0e7c1cc95491c2e383470f838f09461d7c2ac8b2c88f336cc02784790466327223cd4651a9a32a470f8dd507360e74a508ca2889f013c1458da2889b0f0c465842b084e3ea2225c1db03be29421f3ce4b07ce3994ab58ced086239aa1f3ce3d07ce39ac20b8e4a87cf0f9c6b5931f1c961064676440583f642e21f3c40507cd11262338b68880b10141fa8e14880b15b4202856908924aec71e44498826392a202cced080a32cc2248e15089654e417e8e6e88970fe4018444999da107c71e84372ad639aa202c23f1b8d0f9e55182411b8d0f663cd8347115e20acb328828860f0cd416a86c70e3a0c1c76643d18f7219c2183c81110363f4a12dc53b0a2d06e60dd929e83130e7c3298790804f4cfc33b4001837213fc01381b900024f4c35b40278372009c27a8478830f06240c341b987a215942af80270ac230dc1838551187a153c298825b0ac630c400086970ee21db43b384f909f61acc61d8581160e166c34286871bbe4aa40dc8739117e22b4378832d068249ac5f341b9886206e21e8c0270aca15842af8c37060e15442a7825b0ac630c4000936f001613e4359859b0d0a1a1c2068dde860f0f4412d8001198e00041e884cd0aca157c0138561186e21140c1825b13f227dc2b18c31034a079c552846b18724cfc18383d907ae34ac42143d98bee13b40da866e860f21140c189f913ee0c1a1e8c001004e15942b0855f186e21140c1825b13f227dc34f8307860e164c3ac8c0b0d6a4cfc2ef430f8eb218e2183c3d70e5e14b212dc6db0002171c2e6858b004e4aa412d80010b8e1734423425b99e606e62148cdc836b1ec43d586b2804f00040dc8707061e009c26184bf0d3e171c3a586b4804f00040dc8707061e009c3d586b30b8e17043394027800206e438380270e9a4b7a0d6c3070a21009e01381b9000252240d6869f0b8e1d2caa341ad8372009ca44830f000217349b88c830d661d2c3f140278372009c3dd81ad07a213cc45b402783720f440d685610abe158c62b832d0ef21ddc1ef84ed09f6009c58e869304b506b61e886e7061e06e43bc80010d2e1dc42b081ad036a1d9c2b1855f07b2315c1ef84ed09f6115c58e80bf0de2462455c844f11660354359883107561ebc60e43d987a206e43d686e71fa200021e8c1b907a215842b1855f18ae1ecc62c43d189e606e400085610abe1c1c634430f83721de43bb80010d2e1a24343830f07a21ecc3dd83070eee1dc42b081ad0ece158c60b8c591a6a158c2b08c17065a219c19d93fd17dd0f462af830f0ac206e43bb877900021a1c2b1830718ad0c3e0dc877500021a1c68d81b900021d3438392de860f0f7c013c02708ad06e6000844907b21a1c0dc83df08dd06e6000844b03720c3c2b0855f0906000422584bf080e00041ec86870b461684225844903720c3c2af83070f1a192422683d1189a06ec09b813308d62ab403e92b701c10c1e344855d0abe57ec1ce804f18ee2fa41838de918f10f66225844903720c3c000855f09120f6425f8a0d09721f7c29084050b4e1b7c3e283e68973157c0dc830f0002112c25f8a0d091211242e685c70b824b4462686db08d62ab405f83df07fa115c03c807d10b50f661e083bf077a0f62244c44b03720c3c00085610abe120e25f8c48889715840dc855f0896112418784ed1891112e224844b0a5213642fc444b8892112c0e2844d0f8a1dfc26d852a88971124225878107be115a225c55d0002112424183e7080a0efc244844b1142169a225c1b9061e157c22544898aba0004224848307ce06e4187855f0e5e112e2258a0c89071a1c29581c3038e0f44afd444b88921574241852b0386071c1e8879109be115a224c1b9061e00042b085630abe315c50f8a1d188613742248c610d561c9c35887df290e10142d385470abe158c0dc830f188600042248c610ac2315c26e8727038a2f7a224c1b90ac6157c2258c5d0e6e13741878c430ac2315c000846b156a02fc224852909721222224c1b9061e157c2b18c4309ba112c53e8c5d0c4a194439b8a1d143e158462b80010aba10142248c0b0d3e32042e695fb0b4d29f62af856318ba11ac55a80bf0e6e158462b80011766115c202878118161a7c25c8d1a8ca3157c2b1865108d62ad41f080048897137418781b90abe158c621856118ae000450f8a1d0c92112c5778183140e1cdc35a85f50ced281e1eb85a7080a14b226ec1b9061e157c2b18c430ac2153c62b41b9800206e425f8563061e13cc2b08d81188112deab986b2837313cc18784b7273e0c3c0dc856309fe2aaa0dcc57d0372525c18781bf037a00042ae856308d613fc5038c450c92588422595fb27ce492a187c30f27a6137245bc50b10cf15842b18c1706a62c5a42bc33b117e22b4af44847886210ac70e48458d0a1a1c68d44e588961aca187c30f09bb) (ReplayFast.packedGroup 6 0x20fe05389408faf278c47587d7059225023ebcc5d18b227444f1863f11d611941dd83bf18be1f5c41f889d0cce18944f5914d0aae0dc241fc465016a21549e6840118c11f5e23280b50fae20fc06b81d90a162462630c9db0a97152c621483f88ca02d420f8437279a20fcaee47d78c7e1f5c3ed884f113a4f3420e866698bf1e7428489e698bb23ac62c89d113c611941dd83bf13be1e8c9e2861f254d316632a8c5898b726bc38d857f13b531661de83bf0192116262bc2cb0566237a624c60107f9311e32484509887060ca4b4c418a8a14e45184c3d91d62504157897098770eec1df81029873515ca0a943a986f54444f84c35877a0f040918125185130ce064924c9863007c00880ae9853266c66a8a08983b534494144798b1216542fa84789837119c3129104982f48eca494c0b83ca5382604c1ef0f720d5c94f4bf7a146467c17b90188a471e442918bf68ea31d443a28790980f07c495247bb8f721eea5fbc68b09250dfe0c1837f25b12fd63d58ce897e30d5c99e415b82b606925f7c16d04612fa68eb902d094248225f3c8a125452f8e05f80e490bb0b8c9d048458c320df41364231908a08c442e48b797c608a445b4be39ea2090479c44759f7611d25efc60b0c1a1e4258fcb1f26ad2f36091834129d92c86047955e963f2fe404587f0908f192c4234b1d859e0b34526430d861a4fe258dc777253d2c6697a85a70c22493a58bca9b057e29aa58ad44f03ce075407280ab248d2c4e305861127712c36534941117192c2e2148417212d2bd6a49809115e92c262c58c94960f41ec1d78790960b102c9514b038da2049493a940295ff10748d14af581ee0a8a577caef06662bd257dca5305962bfa356c68709251aa635486ad0b4d2be6846827d235d2bd61978afe95df2bd41a28be28d0b1a147d686851f3e1a142148f8a955700ec5554aed95da08d4120905095db430c1149100956b1b641954aab82c20472544c7b1004d29f653e82b505662a4253ecba7059629da538c7770655294602c95bc904718444114a4f949e411c11a909e949f090411490ec941b2834120822921e9283685582352091247622f8c08916f08d47a448af93c20b3c47448a1817e02e42064893a35a10ac7bf48679e8210ac846485d908a411411a909090b719cc0458639108f1eac33b484584824392052c0a515f5210e3bb87850ced208ead88267012e0a9a410cd612b6d207e09292752a391fee3248bce8fe302f41534219817e08623f6d4a91aad1fae2f186068fc7184420147c78f6218049b547c18f564d52303c12d2ae1176608686708b571b8cb0c455da2760bc47f644758aba428a1eed17b1ee209e488a408983de558a014c0550bb20ee401485ab03fa022430387f10fda1f043e3847507b9147e30b851f081d1f7e28f94fc8f9b08949808061249d1f1636c95da8f7707bc53844058ad6510a0d5c4010e4205e46dc840510de06ac42984448e5f17349b746cf81ea04740a9935e8d9700ecb1946a38f3a20ac41688ad1132573c37a4395872a048c3f545d78bae2c7c22e8b068baf116c5844547809e321c1198d408a3314d420084058aee516428c4371883a21721b7c20b1d510c2e15780b301ad0bfe17a9076852318dc8bd42879b0a4c5a141c7971e4909663dc950684af4a64a9941b184ca099c00d872e82e70f7c5d941718bce4c0433b40a583d20e3458a87bb16261ed494f92a5070e2b4c1968af315f20b5438e829115ca029416082c3149e2c44b0593b1161e094c31585430f32151a052c38d162a1eec58981e90f6a2b4c94f832d254a2bcc1c38af905aa0a44572871d04160e64141825304ae09649c78b03050e0dc4a5381b1035e069c0b88173161a15a41498a4f014a2c44325924f054603141128da90b12083c83240a58aca0b5448e87970c4e18fc23595dd25f2225c44e8893014a203c40988552a5a0bfc18585d70d961b3c3518404852702f498e924f03aa194cab84287871a2c543dd8b1303d21ed4569929f065a4a94579838715f20b541488ae50506094c9c78b03041620843fd889905262c443cb86272bba0a1c52780a325a50a4e3dd8b130f6a0e1c57c81e9254a2bcc16a929f065a208c43f838d162a2b4c1488ae5271e2c0cb0593b1161e293c3cc858485070e3458a87bb162607a456992a515e60e1c57c82d50e3a082c1b788210ff618ac14142918e3a0aac10b825505220dbc3b7882110060a4a3ddc7bb15a60e3458a869d0dce1adc0f4929f0f722c441a582c322951eee569838d162a1a7437386b704160e1c1d78af90e3a1eec58887c505820aac5278ae52c164ec4587825321aa150cb13862b160622e422d881b27b24f6a3e2d07727a2494c928820d22f64d540058f7104f2099488a47bb8586189c83b93d122f50a4638e8255052206c40d98373103e0c42332c265012e1992148c2550e3a0a4440087ff10262074a5d83108f670b2c1a892848ee308ac1168ed88edb3ae48664767857a19043a6c7a31aae11b4aba474b9e0a3b2a397c5930b360b9c09a46db86d20ca2358c4732a151aae1dd84b925451a7e217842d1f191a4e3499099214d1a4e20c842b212d1a16342842b086e4842342d1e30862474a337c78528de0ca2328c60f081d17e60ed95d486c70d8c66445df8b3e164431c45818b023ddc7bd84131ef1))) (q (ReplayFast.packedGroup 6 0x16962d2862b128116962d289e30d621af42ed87c88d7b1af43588a5713bd1af635889df0a861e643c593868b4b1ac44ef884b0a621af42d2836f12e219044a082b12611212e32c86b113be1cdc1b789711886276c29b84b912820ac48b945a5877a0efc23085a48d7b0dbc4b886410cb223ac91581e108da4412358c6b10a96276c39b884b13c612e431286bd13c61e5c1b7897107760ef41df92a31766028c475922b286d1af625c89e3077e1af44e8484b909615544e9854b13b61cdc2d0858f077e0f042ed89d1080213cc28489d713ce1acc239869b23f51ac62a589db034e14f4425855513a6217c2ed89d108024f24436850b09e61424431891913ae1ac44f3485f909615544e9854b13b61cdc1de83bf0782278c25c86250d7a27442378bb313ae23ac239846b240d212e2a589db0a7a07ac39b83bd077e15f4a3e877913c612e4228862523d22744906844123f91e2e1df83c10e3a316a2edc3bd077e311a2d2cbb313a114563259628888b0dd458d4443877e544221dc5490aed0dbe62c836f0876274400f859d077e0f044a0844313d6111432593b12c5209ac4ef87c90afe18ac2a187992a36276a222c36f0876250422189eb13c6189c62c89d10b1e167431983bf0782217c222857f13b610048b044459282217c4f589e30f2e18fc4d7845d0bb64b5444a89db1146310c2988c3a8887163c2ce84430c6a0dbc00f859d0889110e1b7801f0b3a110c222d3b1071609aa221cc5906de10ec4e883bf295e276c200894113c618a442f9160887702f400f950d0b4a10ec621838d0b42163c00f859d07760f0460386b5070e09ac9d893b9088a022c26796170a2910ee21d80bd003e1674a8684431e664ee2221c1e70f0a1de43c587812a0e0c640c99240887702f400f85972a1a4c440d1927c86df10ec1b784430b1e004400f859d0c6a02bc473481f815e1aae1df86aa8fcf05846154443860a00642ce8597044a23ba043c1d900ea021a1b7c43b1096163c00f859d00220dbc1c6844303460e1c1359249103e1f9a46dc31b04491f9e49c83571219110e0f4858f0b3a36b4319858f002249242d08023003e16740d1838704d60b9c7aa8939163624321b7c38d11b631642d0858f002249241b786e70d6a110c3f3481f8c723d52221c34d0dce163c0089249027a4c64221893906ca01d41058eac888701d434e858f002249241de83bf197a3c547868ebd03f2082c1d989451296110c220806e8fcf0d340ec813d18b20ef41df83c1140a25944d580b519aa289498c812500ea082c160814b103e3acc3f3844127510dbe09e88db263201d42c7801124920d244b082c106dd25862c7801124921684011893912c20d6475681a1070e3a6417382f11dd52c6e0f78357025a2c6c1934c6186ae04b49324c5d9346335450f48e787760efc95148db91ce23f42c7801f0b3a004446d8557070e068c31c826b24923d5261dc6270e7d2d364718cd511e9239e2988b4d0b3a169447388ef870e5832473c5310b1e00449248c5911de0efc480863f0f46118461d838b295e239c0d588f89877163c00f859d070e236c319826b03463d525a6c1e9169a4a944824b4d877a0f0466a88f50d8a1e7c62c88ef06962d3448084610be256642b84b4d86960e34604890911ae07745a649978a66310c47c484b909610ea437c86f14721e8c51f486f8f3a1e7c51a44458b1e16741dd83bf0889214e1df8a051462544451e4445833a1112426c26b0545212e1c6884a8a2b0eec1df83c1281e458c8ba91710a2a282a425c58f003e167400880af0c7230ea41fc41d23e11f5e3ce85f12b211d9689a917505e641c22bbc3bf078255522b2c63f224111163198102887731644e888eb077e0f0422f843b135e15fc4ed8401186220fc1df8f90887b4f4c4f5443b887610f44ef947d0fad10ee21e89df11d61f5c9e989eb0e3a14c43db8c5913a2117c05a854b0aaa276c4e984011b7221bc434884d10a622e422287652c0210ea21ec8eb18b2274422f85a10b1e0eec1de83bf0782078462e85311096276c2bf89af087a31844f587990e3a15dc43c88a30aca110c4cb89e70a9e274c359869b0e7210748e149978fae18043eb8c5913a2317429888eb08be078463089eb0f3215dc43c88a307820efc42589db0afe318c4d7456598ba14c44758c5913a2117c0f08c6113d61e642bb8879114621dc1e083bf1096276c2bf89af0fae1594a96899713ce1804631c7b10e7e187c9aa4997877a0f0436386c5132e33544eb4c618782212c424cd9713b510f662e853111d6078462c89d108be02d421e8765088a213ca1a443d91d631644e8845f18ba14c405a81e11092318421e861f1096276c3eb857710ee213c222876f18c627ac3d5927898c70f041df85310a9e377c4e9877526aa17bc300933b13cd318662c89d111d602d422f81e118ba14c4424884b13b60eec1df83c1014652bc2a78ddf13d6274c38c87990aee21e4451843b0c3e4a8a21dc3bf078210ec39c8c5f893e47ba425cc5d0a6223ac0f08c5913a2117c05a84011096187c424883f08792126424884d109e21f4ac18444909731644e8840118ba14c447581e108be1f5c62f857710ee21e4434884b1b72250491f89af071627aa62fc7930f3e4d5430089e698bb23ac00f8011015e31644e883bf1886276c29a84011f2a) (q (ReplayFast.packedGroup 6 0x28e429f8573088628fc233941910ee21e443488a3074e27241418512874f110c21d8121077e0f042bf838b0ab60e9a289ca45295e28bc6dc85a51401110e2b9843b1472048450b853f077a0efc1e08d991402116c2218a2f0afe365c4e48a450f32295c43c88a30e7e0f042218a2f1b2e29142d0858f0b3a165c315930e888710ec51c83bd0ae63664500845b03ce048450b853f0a26110c2ad838d087a43ac43b884f1b82262c05e884707f6039a221c3bd0ae63664500843b088628e22b9c9050b3a163c2d08597261e10ec51c84690242285c29f81e10ae621f431d80a70616262c62c836f14020b14a2b48bb8116229a297c3bf078214bc6f1852690931094a2b480987760f048e784ab24111f26816849f20251bae1dd83bd203a127c807454d877a0efc1e0901f204a110480d443b8a9a176c5008121142e16842c783bf07821baca92843b09e6288c2a593d3145e1acc200847323de47ec215858789563e4c0cf901e887715342ed8a010242285c2d0858f07760ef41df8587145e10ec3598a450d4a4c0a2c3c54d0bb628040908a1707760efc1e084010b0e471a375c54d0bb62804482845f077e0f0437591ef0802152c51746eb8a9a048450b84f3144611cc6b68a2e8a9b15349e98a448d83127c7d1458788e613cc511454d947e048450b85a10b1e0eec1de83bf07821cdc31286b3097215345d98a0108ba48548ea849f240d15362d0858f02421cdc3598a17097228fc31286ab0a9a2414235854b033e49a22a6d3d3074f04842d0858f0d6628fc0908a1707760f0452284b90a8a18940fcd21723be127c90f41218242161c21e4121874e07e409083a70d822804482854d08da176c51f46c1874e048448284ff1472118c2a6c3a10a0a22ecad54121874e13fc51c854d0dd6262c1b795ab0a0a1b0409046eb874e16842c7859d0b2e4c3c2a683a70a0a24bc0ee8587087a1e9c75882ad264515361d383bd077e2ecc22d8a00874f14141d344f58a6a24921d3c4ed07760ef440483a709ea0ff21d3c3fb00da0e9c4048a2109fe1f242ce85970b1e168446781dd0242153450d83bd077e119c2f994e910fa18ec37589991766114c22888f501622122375c4670be621dc427951108024f3425f91f303661bac8fb480989fe1f241d381210ab2153450d83bf0bb654444f947c9987a0e9e28283a68f270ef41df89708dd30d4c545454d8a9a15da360c32d1176188e3d79506874f048436083a709fe24a43118577124a14d41c6956708791b0e4f188d68d830e3445d46238ab204821d3c1250d8a04842c3843d03b61e841a683bb07820e9c3fa882b021222b437886970b8715642674587871a04821ecc45b2ca1048609083d912c913ae1de83c10d8a277a1ecc121148a1414498834d0f9216842c786b507760f041ec843d0f42076c1d387f5105e042443f84cf0a6215548758a3c87b3007c2ce83a106de09a4090898f0b1e004492482ab041641541d0836f131e09541b9c38713990b660f48dac851f3d5c147428da20e419c13b914883f313fc51c41218a0a0a3421e85c31176163c00892490b421ad4090892f157e20ac41787e510fe07e462d8a39145e14dc87541f9892e0eec1e088e7099e13ac0848a23035f049449041218f3604840d7888f116620c41d288332bc20b1c49486e9125906be2d0858f0b3a165c1de83c10d8a1b1c4678cd51229048634e879b07660eec1e08abf03b634bc415882707b21da436086c30d8e1f94407881b0c4616d4a138531099e04244908303060206bc09081f904ee161c1b9880905b1170e3cd85a10b1e16742cb890d261e279c697428fa20e419c13a8f60851b0a342c781e918b614142d086b50b86007c2ce83a106de09a42c78011249216842cb83b1253e1e4c3dc86331eaa2504486930f129e077429b834d2ced0a362c780112492007c2ce83a106de09a462d85a10d6a165c196838712c2170c7f88f55261e24d44a7893d0f2a1a742b0830702f224e44a593450d8a53ac454881b2a5a0dcc146828f21b1170e1dd83c10346170a28dc1dd0a353176159932498b7153c62146bd8f2a1bc435e88aa987b13b450f4c3b877a0f0436286c718b930c62b1856114351ba637488d6969b1edc33a4999877a0f044cc8cd513e527ae1de83c11699279e36286c72b75278e2d2891a8f930ef41e0812502461f224efc6c70f9125a61de83c112d233544bd49db943633544cf49d79cae21e24e9c38d087927461988ad4935f08941534971817e11624b0c71d0e3626f24a2c36f130525062d0858f003e16742cb91e504d23d5248cc63f0c8227e462c898291df0b4415e836f087a24440a0898a91d715544f846318bb618c2473c555142d2256058845290a308fc1148ec0839307243c8484b8db20c92424c08b01b11f264d58cd514491e2e13f80a30c3e4a8211cc23104711cf6158902e8aa714d4428443d8aa610f42d2c3bd077e2eca21ec5a513d60f04424843d0f9227444ef85a513d60dbc4b8853510a21cf22a9c553087a277a2a9c5a513d60f04424836f12e2154c4f188eb0b4a27ac3e5873d871626ba2a9c73d11d610f44ef878b03c2212c298836f12e222542a989da912b16944f5885f8782365a21ec5a50879212e618836f07760efc61e94388f1711b423189e30e7b176c4e846bd91461cf2358c3bd08a1) (ReplayFast.packedGroup 6 0xe4c077879501e60a5412d854b141614f400f861f0c4a28543db85db13e22e24321927912ed007e07780f30242096c2a58a0b0a7a158414a82830f2a1c742d0858f00521acc1c9801f0022585c0bc8739118222e441288851b7218f447585db0f26207a12dc029024216842c786b301de0a0c3ca80f32c2e283c2a183bb02f209b412d8ff123cd096e1dd83bf0c3e068c12d426d8e3a0efc113826d03464cba136c3bf1fe2480a113c543082610744eb8a5682f3163c2ce83bb077e145a079c0ef0b42163c09080290d660dac14180230032007c2ce83b30776165c1de83bf07821a6c2a2839505d205e4168836f04da089c1e280f285a30b4461d879505a21d0442b89a2878b048401480ef05061a6c2d0858f0d660eec1df81a31fe2096e8c2932f239a10947c74179850600a407783950a960dac01185a105d2151434d858f02421acc00c801f0b3a0ecc1dd8597077a0efc1e0817904b60dbc136822709ee03ce8ff921923c247ac8c5912921fe1a0407983c5078e17743048e9c89ef163c2ce83bb077e068c31c92a282f3151434d87950e3a0eec1de83bf07821b143638513133a05e42a9930308de266212dc5450d361e541d08741117e22b4af4833b15ae267c27b825b13390e561ca854b072a0ef41e08cd501de1514141869b0f2a048401480230a5e14440968c61087a0b443a08a1f117e22b4a75832d24c90e5618280ef0a8a0a0c34d87950e3a16842c7812100521acc1dd83bf072a1b1428981790aa64734200899923ae176c20b84b923cd154e1df8519279221a445c91f708521ce228cc58f0b3a100420e8413133218c490a439581de1514141869b0b42163c09080290d6616741dd83bf072a145e8ff91e1083a18e490f4395877a0f0466a80ef050616842c7812100521acc2ad83950877068c3554395986215143ca871d0726176c1ca89f5143610ec442864312fe0dbc28a8d4511f110ee34d87952d090e562a2869b0f2a096c4f98db910d222e43a0425b8a8a1c741dd83bf078211cc12d91dd23f621a420e88b90e710b4638e81e3118d03be01483bd07820b4466a8a250506048450c844301de28c4430851708e628f443688632a160e52077c0290242286422183bd07820b4466a8a250ac60e7421d828309d60e4c2b4854b030615cc51e8a050f3e116c2b8887b10ee220c45688851062190c4c7836f01de24c40f2812d03aa02f43d9890881df078c3cf835301dd110e2988c4318810b4601481211432110c51e854b188200a42218a3d0a9628c414183930242286421d89ab05a228142758db910da218c28c42d18ac213ac1de83bf078231642ed898f1486154c3ce888910ca0b442378a24888700a421d828309d6048450c8393077a0efc2af879f0cb628c42998861144a110c43b88850c7a199c2288a048ccf14cc4308a250886437443b465b85061e7c2af8029135610ec2758393077e0f046ef8c430ae61dd43c08531140a116c2b8887b10ee22b444286430c7e263c521836f2b4e17bc33b4573877e0f046ef87810d61154e3218641140a176c521451985a20e9a221c57503ba13ec498443b877e0f0438c87211bbe28c21d3c4f314490e5628589308053217c014430b87760efc1e091c923f212848104295850604841de83c1052906ae7c386c11f3500a69e98283024200a40d58a0b1452253c3cf853f072a23e423481e1061615e44bf888306de20c4af0439586d6007c2ce826b077a36641c693b113ea10f44bf845b055a4eba0d5c02903560e544e9430b88d2078476480a710fa18ec18543958a6a43ac43b88691b72176c141812113e221844cc833b2acd06ae01489d305061e840908a0f0a720dac2d0858f003e16742cb85db13f236e40d588730c8620c44c191e504d657849d888fc85a311ccb0242958d8a1b1c61440d78c7e19044cc8c5912d100a6221828302420ef41e082d1074e31640148a15146a28b44c3890110c2157c0bc80b308d207845108ec919aa220c4d3839509f624b2014c2d1074e316443783930506048401485610e420a5461d8a0f1306246447e8773111614e405982bd08d618ec44c886b0cce4fb428b8425143e035c27d81d912510a560bc87210ac231644378393050604841de83bf0a6a119c2b8888310fe0a54444863d0c8211644bb88df016221840f0896912f60e5427d8910852b1b1436389690f9627aa014c393050604841dd83bd077e0f045058a2912fe144c47c853f0abe119c2b880b3057a1d9c32081e10fb221dc43e91050ffa221431d8425086e0a5438f80d9238200a48e342d190de04841dd82d106de146431f845d0356282c514897f11f214fc15e81e11c061f6488280a310e90b464378121087606ac5058a29145a23e429f845b0ae2078c1688e0310fa441431d88488a3328d4516898708b6154a221c5a5074e110c28c863f0c86261a28cc86f024206ac5058a29145a25fc29f838d087a0aec9924513877a0f0436286c713b5110e1b785a5074e21bc21d81ab145228b40f18443205e253a221ca2d06de0b1c4a741ab888614d422d81aa88870e4c141812118763b4c507443b8ed618fc51a8a2d03c6116c0bc8518874f21bc1c98283024227c44fc89fd13ea157c43084670a661c844cc85710d8e21ec43f8889115a19044ba836f0676569c32d878e850704841df8a170876)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58da141c283003e0dc4036871506d50dc600f82830e1a007c141801106820e44284858f24920d6421e802900461c54281811d06e20e4c48f8a15186a283c0ed87c70f4e53b44bb87e5056651b21cac45b18f90e4e1dd83c123da3f34527823520610dc600883410046007c1418503023a1c5498c85a50b1e49241de83bf06264d143e3892d06e227f450a8c2b18ea31f4087824108823efa1c8c01f0506163c008924906821c3438a904f0626140c0118011023a3a5a1b9c7a72319051e014814b028e043c03a88f086e3007c1418359087a0d041de83c119aa24b451081250052007c2818509142a28d4087947525090a0e1de83c119aa0dc45108341125a04941418029003e142451a87a7273224042d289fd06e60f649594373803e072c05e934502410dc61a0837126320cea1b8c01f0f8e18049a2867302422c8c98f823886d70eec1de83fc8507007c21e87b506de4d140dc812081b3078400f86e7077a0efc3d18d5711de11b443e82d10c76246c44a80d88053007c2848029003e0eec1de82830c02143c26a4283803e143c141801f0dce24a446b892d1aae11b40f088ef0f4621f494b88991222316448d82d10c7e520a014c34300510d06287801e80530cb4014843c8677007c1dd83bd18910ba627c801e85a302d423193830b090a0e196801f069e10f4136c7b52695096e3b8876c844f0ae49c641f98a12007a090c6d9065103be3cc93768053573400fc01f0a9600a407781f90b42163c090826d0d66007ca3e8283077e0f0411382d108560ba48fd825b1f310ba61df83c1093e161a168c3bb077e0f048e391cd0d3628c423983a6844f09b4090802901de07e42d0858f0d66176c141859d0776104c20b82e90d3618e48f3401f824200a413684430b42163c35980ef03f2176c00f828307760efc1e082d10afe156c42982270d36104c8f042d19382116c4d9426da7a603bc0fc85db04da116c168426d803e0e2c4e0425b8942067c811422787760efc1e091c923f2127c8ff41f983f200a409085a10b1e096c35c822684b70eec1df83c118be4712113c3bf23ed07e6113854b044e03bc2ed8029050604842d0858f04da1acc174869b03f251f41dd83c1033e2fa20fcc3bb04b607e2174ca3108022812136c2270aae51f407742278052089c29881790aee110a113c26d10be0a0c00f83c1077e09b42bf89c10f3e00a409085a10b1e0eec359852f139a1c6434d822723ad09b607785db003e048414a826d136627d419d82830f3e00a409085a10b1e0eec16886b3140a1a6c38d822723c10b4600f838b136509b62008029050604842d0858f04da1acc2ad8a310d36483a136c51304d90a56514840113f103be014801f050604841df83c101de27142bf8a2d052a21bc51a82d1239614e41dd83bd077e0f0423789fd08b610048e2857126720ba219dc38b0ab50ba61de83c119aa269c36384fb125a048c1a093650de10b46141802901de007c4e283c1077e15fc5168539052a0ba409083bb05a247648e391cf23ba156c3ab841723b50b46141802901de007c4e282e9024216842c786b905a10ba634d838b14850b461df83c123f6104c904429587820efc00f80ef138a15fc0148283024216842c783bb052a472c9e986b3148612e434d921d241210a48ee429581de0a5416889fc852b03bc1e083bf003e27142bf8a2d0242100414a802901de0f041df801f138a15fc5168539050604842d0858f077647e48e3855723de1acc52184b908521a6c90142d1877a0efc1e0846e852b13cc8e5425b883e475a0fcc3bb078206aa0a2d1a51ef903ce8ef91fd08264832077c029003e03bc16880f3028a15dc4de853903f21d6414a40f385a203bc014801f050604842d0858f0d6612e407989cc828b14c416880ef0052007c14183bb07821d6c8f6885f071a155c12d843d1382051419d937e85a303bc1c582d1078200a409085a10b1e0eec35991ed033e1aaa168c3c1077e15fc01481210b42163c1c586b318820a561dd83c122ea45bc24f915284b70a0c362802907760efc1e0838d0aae067c21e825b08e645448ae841f1ed1096e514846704b507e61dd83bf22e60dc48af40f38d3618948bd40ef8052007c14181210b42163c1dd83bf078203cc36286c7028a15fc28980ef0d6612e4275869b0c4a480c28c91e6828b0ef41e089b919aa264a079c14501e607e42338283005209b61c6843d04b70d1c9d641f98b42163c2ce859723ca0b1c158894482f314fc29c8a28828b03cc141879d005204842d0858f077e0f0435984b9028a15fc620855b02f228f4233857110f622b40fc865f2c2e1bb20fcc3bb078207e20bcc69b17a505162d0858f02421acc141879d0052007c1dd83bf138227342a1869b0c4a480c8f3921f044e156c38c852e81e703bc07982cd087903ce014801f05060ec419683730c4a0512077c01f07160b341b7896d056224f2014c1210052286400f838b136900a6090801f136a00a41c3843c80530a0c090801f136a03cc14a8795005203bc0bc85db13e2096c478845f016a50944a3425b8722176c4f883c1077e15fc505853d0e36158428a89770c86221445c94b882f31cdc21d40f38242007c4da873707820efc2bf855b01df16842c781210e6e1acc1e083bf003e26d42bf8a0b0a7a585c0bc40298c56251a00fc2830242) (ReplayFast.packedGroup 6 0xe9e16a83a6877726241d9838712d6081c1008203065a0b54499820b0dde410c11a906487670e344c6869d13120ecc1c9893287670e344c6869d131207a41c3896b040e08042c8859f0406212c4b382d5126636b44c286330c4e45fc17c9082874f081c1008331041641e21c9c20b070e25ac103820104060d644b382d52086419411a82c3210218044c2418b8bbe3d5206bc18b01ad0d761ae86b6872307ac2aa81a486e30b6c1c2436f8caa02421b5c1e308c218fc01143418df61c1c3c8433b8f6e4f4c27243118c9619ba185d16d1fc60ba617e906e83f300d496e41798f621c5433b414d829a42d48af841322a505368ad91670836453a0a3c0110e5a1cc4b1240d98c021924a5a40d7840e0814399838480533d948a6843722c1008e3d293a6803f2c7457d40198b720f22008c01f0a1e008c00c81f9002224a43d180290ae214c462184f4805307e4008892901b200a401195ab087a00641b7891110fa2264468838d126100460fc80d9003205341b7843d02f207743d180110246049406b873d12d100460ee80290046506c00c941d10f61f9400f80110a06051a008d34500da007c3da858f00224924a8382958e2a413a0bcc1f9029a0dbc06c801913060ac414a8310829b008c06c801900520b1cad581db12324182011c01f0a1e007c284814d0046036400c801f11fa140c1648310829b008c00c801f08da0ba428188f107220c2a011c01903f205342308023125105360fc83bd077e2ecc00f89f905d2140c18589f10a6214cc62189f480470064014801f004600441de84610a060474507810f068215342208fff0e1a1baa06cc01f0046004417481790a62140c284850f023a0dac06c8a1f14120c2c087837081b30dac008801f02f2036428780230a06047428483c1077e15fc01483bb077a049419d89c1141e043c1b883930e961c541fe806d074e053421e87e106b220445d189a2874f0064014905e87270064014801f0b42163c38687090d761d5c804865d20150dc6014801f07760f0481290030e1a1f2219dc36b003e0ba40bc850f0a0614c400c830b06764d8ca0c436b803e143c2d0858f0b3a165ca29433b8022007c17481790a1e008c281811d0a6200a41dd83bd061653b41b5945481b3007c28482e90052007c01183bb00220ef41e080d9143e28a4281850f141e0474494810f08e6153480289f90e2a169426a40d9803e140c0bc853105d20064014801f0b42008c2c7859d0776165c00883bd0782143c08e830b06d60ff4036833b01b2247c46789250d8611cc2a691a90e1a20221b5c029003e163c00887090e2a4924a93430b80320ef41df846108da1b0c1b5830b11e22ecc4f8436b93e6169447a430b80321e8c01481dd024a043cac9417985d2310c00f85a10046163c2ce8597002205e414a85090a1e04741b5830b143e28244678a1b0a66043c813436b803211ac23388fc86170044011801f0a1e0474284802907760ef41858a0f123e282c29a833b235601b477e430b803200a4185847314523ebc492430b87760f048e79205094e40920bcc01f052a143c0bc42958a06007a0bcc3bd077e2ecc014801f00460eec00883c1023a14241b5817907fa1c2438a874a82f30ef41df8bb3003e14241b580110046047400c858f07760f041fd9249213605e418582952ab2119c120920a86d70efc5078c3714150d06014801f07760efc1e0901f2022400424f870d20450cee00c87a30052506c713810f18690c460088023023a00a400f83bb078224a450791ed021e1c347ee4283821e1fd200cc2830052007c1b5833b062200644d3890105d20d042d28509144224b451a812703ba052c3f087e5102221eca878217130e0dbc1d087a7288215e200cc01f0f6200642cb82250052008c00883bd077e0ba430083711b324d041a086730a060e9c21e83c52a0e1c349e8811d141a4ffc1c9899b123e28244f881dd08822c0a1d3c0190b2e08949a082b3057e24d21b8c01f0c021ec400c8597044a0dc49b58c5686e3007c2c78011087a050498c83a686230cec1b580190506165c112802906220ba41d9836f087a0f141b888e3068223d446f88d7024e085c40c4371803e18043d880190b2e08942d080230b1e0eec00883bd077e0f046cc950706e20b9492485030e1a4ffc08e91ed133625dc4f88c75042e110486843c583f2007c47e89a306e2007c3d88023077600441e095070a12260c281870d042e283c08e8fcc87670ba400c8597044a007c1de83c51b324d041a08509078e268c4c1821707650f1e01481e3250a20ac3f28813078e26749ea8914878f00a42d0858f0b3a165c1e388cf15aa24421e3c02928990f1600f860107760ef41a084d4876700a400f83bd078227e49c688010fca204ca878a1f09fa1b5c2748929023e076c0a543118506269c1b58029003e0ba41a08509144224b451a86d1024e53b43f087e5102220ac1d983108677033419d834126310ece10b898711020dba19dc33b0766007c287850905d20dac0148a21146a24b43688127273253b41b787e1130e2044a4f43b3803e0a0c1dd83bd1892269a1d3d249209d0dae00f850f06d50e46298899686e31ec41ae950686d701b41418029003e0ba4281850906e2169419d89fd125a285451a8bf303ba116c1b5437186e224b403a890086e301b419d436b8a7e)) (q (ReplayFast.packedGroup 6 0x18c600892228c13004496545dd802249ea2edc0110e49169e00892468b4b00449224133802204ca012c0110049168600885a68b3b16741378f588b3b416c1388f468ae315c491a459780220e7c6b092b48b1f3ca417e8f5c8b0f3cfc7a64585802201f441080e48aef0a6c948457384f609f47c6457184f609f47d845558402080c82782390042003c2aa85711f6e05840d0819d20e23cf421a957720d115c62b082070ae208bc89b82f322f115c62b08203040e432c2b1c2f321b115560848561040e08042aa8c2b045e0bfe17f90648ac30804101904f047205b42ab870d25c9155e2d185910e1a1ad22aac2070402080c2aa905305e2437a2aac2070402080c17e95e48aa717c4351454d86620d24489454786ce444c147400380060fec2a3454b8f0219da0e4c1c7039111be103820306c211bc6c745478612177c3394539840e080c55a4003800606e2297c79b0e7d1466114877086e30ad436a40ed80da326a074c0ed01d106160c283708a2f2a842a345138f7249e2044c3570111112e0f1844a89ef364405844f59b2602c2275c09320f51396008828901624d1a26ec3c31e2503a630a80e889ab0d4c53c44b9a5164e0219cc3392a551226ae18760890b4e3c525446f8efe0caa001c003061200742cf83f507de36642ef840d087b3e5c093c1a30299000e0018309024d0a5e12d904120ce08dc75441278bbe080410280b7984241ba001c309016e00442d185910b3e1664007895128fa34ec6b685df03464dbc00192a2816f02c41038203016e16ac49b8217024e4ed421e8296824f02c410382030b5624dc10b88270ffa4e3473d8942816f02dc09380b1040e080c49b8443842e10f616a90ca824f02dc0588297276a20ac4098949126e085c093833724fd02de18480b7052e078c9da882f10fe258c49d80ef01ae14dc4a6429792760e1c49f40b7861202c42d182010b2210f44b18949127e1e6438e8259078a0f6486a832d1216257435a894303ba0494362869d016e462414b822d20ed10f618480b118ba150c4b1430981620e3421e844316da4f841848255127e25444a181e3276a1e9c417887f08b615e2184c44316da0e2c1c689ad137e078c850838b27c22db41844443871a02c41008203088624fc46c81df06860e8c41787db08de11c6438806d255511be9e9846912a1110e058838b087a095410588e5297e08040538f3c887b0804101820520aa4324117822d22220fec768443b816210ec15c82bd13c110ee61380b0861326fc22d89b0855f02c415982b713c106de4028803036e0c243b942ad81620ab415788e888031c6438d871d08e10f66103820306b2212a1e2c20704062fc21ddc01d0b3e103429a8543145652bc52043a78be219a21b5c1d900ea1e8c16841b98402080c82740b18372080c102928f01610b1639f9429077502c60dc83a726ba0b1405883c511fe118c4fd40b1840e06e4a948781040a080c15081c5070a1e14242935d0402003c9ff84df016205049b092ab06d60b3c47288e105aa214483f436b840e23fc4e189a507b224aa058c2c5037254a43c28485040a080c15080b126ba08041b588ff13c2269416587a7066e4aac03693ba86d70b140dc935d0f460dac16688ae86d7080410193ff0bde081c0dc95290f02081415081c5070a1e1424280b10c7a4d7400792ab20de434c334806d26c208ac44b84fb06d64eec40989d5135a2e8c4ca42c583724d7416283a70402080c102800f13ee28cc47d82cf078a4aac83790d327fe01b49b0822f09be05043ee89dc816b02d49dd436b858a06e41d388fb11da0dac47443d985aa01d477643c5858a06e41d383d9078a23ea1ecc2c503720e9c236846513ed0f1e6db93af078b118447643c1840e08146c643bd8e3a14f420093ec877723dc06b88e48767117423588ec874f032432a8488858b081410181b9054254a40de928f0b461644a3887790b22003c9e9857d09ba15549b781a3254506e60dc8933058a167c2c88635074d06e60dc8933058a2614314896f058e167c2c88635040e08040ce83939fd641d41789138866b167c2c8863504020814a5f8f54858b24cc19a88dd014e0b141dd83931ecd0cd61dd8393126608041028335130254947d0875d0bbd0cd61628393037225bc00e859f07664eba162c933037225bc16288dd040208141dd8d1f0bbe1d74a928981072600742cf93e1081a0cd4a578eab0a6a25f21ddc393037225bca5f81a32a4a26041dd83351d550eee0d194bf2a4a260400e859f0767150c29a898d12fa4f8420694ae8727004449981b912de168c10085910b3e166410283b3297e068ca3e898103c6116c4b9821927c2000c4c685df01ae18ac2a19127217e25ac137839287670ecc2ef83bb130211a422d88dd27c225ca1ddd3d30bbd0ece49983a7840208147aa43938e3a50b219ac1b912de080c1a28347065e243c4c487c512cd06e649981b912ce0e1c4b583a7072606e44b38335070e25ac1b283a683730ecc1c3896b0b46081c1008591040608142d5897903720cb41ac89890d8a0e344c686b50e3a1e5444788ab11461cec499820b20c609cc83b41b9840e080c19283230eee06e219ac20704060cd45f88966866b05041d9838712d6168c1038201040a26241dd82d5066a460488b907925c60ef48bf43bf89be08e21dec2771265) (q (ReplayFast.packedGroup 6 0x5c007814101060f6401180b10402080c15a854d209e1c540d3c207040201be8a5906705e644ba011c0b1004601bc15a80b111fe021e15888d8804701bc04382ad0162081c10185990ac217bc26f929d0df2142442581a71342269447083d503c219041a18022810f0e3415680b10b46081c2c882030d6a15842ab85ef1096069c4d288e11352190405987970cd2227444f87db1062021c403891302822652156c5a30b220ab428484ff0d710ab6103820300de158426f870b0df20c940d389a511c2095623689a0834f02c4101947e80df0004324806f0f62121a06bc2010406096c1a1906680df168c2c892e318021ad2000c06f0002069c06b41f79d5252cc76b41b7a196158c82041a78b3e007420685a3040e00841008591001e142c22f84ff0a124dbc0d3811d0d7227fc23a86a10826081c1009023230e0bc485741a788be27ba06bc45f08d227da000c1b704aa241c05888ed0c8601bc0008207002e080400e859f040616640d388e501ae104446c84f7041641b48208441042e41ac47085ab07d1069e103820303ee23842d583d9034e23cc48188a90d8a588a0fbc0b1040e005c1008203001e085c18382d51206432c8218141010621420dbc8e904aa241c47681b711fe07dc0f181db11f6142c46a41f791b223a43cd81f711ca035c1e088f70eea1e0415685310a6e51f447d42ad91d21e6c46c82ad075220a4451952305890956476806f08b64f4c47d41f781620ab412a94cb075106de1d9806f816201bc0db82bb057a1fb485682bb00de07dc19793ab036e02c43d182d1113a52dc21084250fb10cbe501838d139d0aee0fb890705760e3447442bb91da06dc058806f0c820aec1e393b503c64e6c4178855084250fa0fbc06f036e02c419781f7057642b20fbc1f711d10cbe03781b701620af432081e10bd10b4643f8d56836f0cbc03782d1036e0cd44a189630a5e24fa19ac65906690cbe168806f065e02c451d83870ed62542197c2d1003a167c20694bf0ee21dca168c38d016206dc059806f057a1904100820505a2273cac493f70f16250a168c1b70e6e02c4059806f057a190416887a52b124fdc403882f10aa10949d541b780de196405888ed11f606dc483838d071610ec16888e511b209549de94c30e321c841ff8ed511ed06de32c81f7087606da0fbc0b1070e1db446c41b791d21e5c0588641036e20b444c8625242506de1038203074a2afc196832f11aa4cf447041a7840e080c2d583c507b223cc46a890303171b141a6888e814f3fb47ed82f31f6d01be0c580b109ee06dc1c3838d00de241c4b189cb140628ec12a80a7187101be0db838709ee062c0588397040e07dc10181a706da27dc4698951137e190c12a943b0ffe2074b2482d5134216ac1e283d9143a249c0378a3686db0e1c05882070402080c1b6893b06e226dc2d58991042e082c8204371870e0db44d885a3004200742cf84d107760dc438c871b137610349e78ddf0a9e4c121ddc6c50da2271c1ec899086e302c432187990abe0e5c79d436d83c21c741b693dd12850db638e87990abe02c41cb82070406190c1b68805111250ec12a83bb129216ac1b889368777168c2c8859f0b321b14368930f07b224da1b6c79918d9069e05888ed11f6236447287990e3a0954a1d88050ffe21fc40e9421034e15e20dbc4f70776062c0db88fb215a23a20dbc0b1036e0b448568a3b13ee0e2c4df895104aa530ca1d83ff0ffe52bc40e94d7144d0b4605889cf13d20e2c4d6893f04aa530ca1d83ff0ffe52bc40e94d713b106de05880b3040e080c0db836d03c21e6420089cf132a190c2d589d50af20b4443b912d0402080c25c82370476180456689e48803150c9d7436d8162080410189dd0f36201c41787db08e106de05881b713ba27dc3cd8807104e1ff41b841b7a15a078405889cf036e26b406b893f13b2544c708887710fa1ff431d943b04f2515a0dbc0b10c8610043cc81e10abe02cc1cb82070406081410b83712192432c1b681b685730ab43c982b9127d1e4e15688d88777062c05888ff056a02c44fd8a330f2629043cc83bb13c20e1c4aa89c304aa50ec636880487770eec519479381620e341c589e1138625549da825529950eee1dd93ae8f1f0ad405847738bbe4a8a3b8c591001e2fea0c5c201040a52fc3b893d303151dc62cf801d081a1dc446c8943127e14bc9e989628a5f02c415c879b1bd6201c417882910aa228c6e0943f129a109421180d70a5e24ea3b8d4bf0b22003c1c685df17f64a8a3b6d39511c91dae9ca89be8ecf170435d476180ce32ba3a0c6f10349027e04f861b04d10b1e31f82c720c11cfe06380248e7b0e140ea829926cd1cee04a8045015e1724307863927c218d22bfd2a90afd1ce63c287790e2d0d160878345024a51d41d145e98a86306a2bac5e50bd111ce362853308e653cc2ba401180222a22399c01116311cc60088b148d5300443544479802211e2365c0110d951c960088a0687af00441eb41878022061a013c011004d1c7e00895b68237004408d46fb80224ada378c011289d1bbe00894dc8da7004436946ed802256e2375c01128151b5600894e48143004405046c38022334a360c01119751ac600895148d570044a1146a380224bd2340c0111925199e00894768cbf00449a6465b80224cfa319c01124ad) (ReplayFast.packedGroup 6 0x37f227bc0070cc90a4e00382928313001c0c44131800e04c226fc0072451132e0039610892b001c4f6447d800e1bb2237c00712ad023e003808e8877001c3454401800e57ea1ffc007244d0f9e00394b087b7001cb15412b800e04aa1eac00719190f260038d76878f001ca1e43c5800e53521ddc00729c103fe00380fe8773001c333436d800e4cda184c00724810aee00386328517001c98641fb800e379a0eac0070e01074e00386088383001c3824177800e499a09fc007250103d600380f48153001c3c84085800e075202bc32d192e360c9bc4051812a1ceca78404b80ba4f5a01ac58d0c0500c6025954e805f165435c4007800e4f44003820f005e001c2c492c900124942017c0072532001c01885c5005e0ff2018c007005e0a2c1f381a32492002c2b4856d160900be003828b1ff60f9a015cadb20522d0a003c28b07ce06841ff80310612001c0178d7b19fe00ac38a8aa305761b9c251828b07ce074c0e0856d0a0600d46a881a307ee56146668c8b1abe03841ea8d5a806b128c1dd828b07ce159c2b48de11072224467886a680570ffc184802f19fe03c46bd84a30776001c1dc80a90ad215b401583fb07ee05dc5518d511abe34f402882bb006a37840fd8057106a1ef43f787bf010a18141ed84111ab500ae0178cff07fe0c246bd84a3000e0a2c1f38c8b00aa00ac6a1813f06da1f3c3e987bf107a00646a884bd07ea56145518d5f1a4e356a1b6c07701aa357a09fc02f1a86322c1ff80a9006204f411983c51a7900be1e383ff027e00c417e8d3307f611f4017836d015214141e28d030466341a1e3c3ff061204fc17e8d3307ea11bc24f85bb07f60f1c003847d079220f43e98055005e0db4989813d087601dc06a8d06827f04fc1fd847d07fe100209fc3ff154609046e940078ad615b409f849526920fbc1f88007045a11f209fcd55027e0fbc1f88aa30476322a24ac3ff1a320bf471a447d87fe330417e8c8488df0ffc71182fd1a2910ee69083ff1ca60bf46af417782ee00c2200c23f1ba500c601783ff1bfe0a2c1f3840124a600bc2b4856d087600c46a592bd19b211bc6fd95691be64cb420f8dee88df00bc14583e7086e3fec6f74031806200bc1ff8dff0ad20a2c1f3856705fa565c6874031805e0ffc6ff828b07ce11bc6a582fd1a1e00c40cf8cd888df00bc23e8def05160f9c3ae8dfb08764af4237447d805e10ec1ff8dff08fa0bf49968d4a88fb0a2c1f384cb1a1d11c600d826a88df10dc66c443b8b160a2c1f3843b0b9617440d1802f0ad215b42049200887700bc1ff8dff05160f9c200cd4b05fa068468743d581a2556a017c3d524a600ba0e7c009044500be1ea8aa30faa0bec0e7802f2532093c66041cf87fe1e1c196877b0e2e073c10a832903824a7c5f243ff85160f9c2b38569097e390a1ecc4c11af90f561ea828b07ce0f643ad92e1097e1c2469981a305ee0bb46668d470d121aec6b885cd092a35d21ecc3d91af60bec67f43d985ee0be469c43d5851606841f343c7878e00d40168c84878f34540158ca0878b0c4c1b243c18e2a55321dfc2c105562a0a184c5690ad602a4ab783091a490eee33e867f1aca55ec6a343b386c2141c1af43a986a22fb206cc0d918590e960b283978e2a0da21b8c5410a662e2a1b6cd0f0e2a34ca199cce904490c2673082fd1ac902a60548d3919fe0bcc68540a98152160a158c59b0b1a18d2145c28b06660ac4184433388360ac420a8e0a85630fd41458333082a106c70582b105160ccc211841506da3684672436d85620db4b1a8d3286db0ac41458333084610546728e5305fa4c7c6af428baad60a2a199c30907ee2a8c1998caa866b172431a4333849a36f2184ce09084e38da15dc5ad0b6235ea158c28b056210b42108e368563391c20a8e50851715a42b692bb051610b421c8ce4851733d42178e50836f02fc9ef8456834f2eec17e8ab681b3118c2328c4c81af00e4a3940b383ce4da2043c3990f721a2a011c32d04b2444a00bc5d1258d003e07884a108f9000606b80d90002021c3248023002e003c33a81a7010613dc15881b70b22167c11b80b314de0da20d3c4f70a16008c05881b7034e0a2c10b89a08517008c0db81a7051611a415d41a7825a0f141018207267a0364043830908dd035e06c80870046081c10187770f72069ca6980d68573532419540d980020364043428b8162085c47041a7857202c2059c0b1040e080410181a701660a2c82290e705e6436a197c43922ad0b463dc87750f56363a162c2fd1fdd0af61038203126e4cf448540b3840e0804102911720b20bcc88e40878046005c1008203001e02cc47f808712060b1426f82bd0106413a162c0870402080c1df4087816623fc01180b1040e080c16288d505a2212c4708333010e069a168c2c5002e0804101800f01060a52162c0b3004602c410393430282238421d8217036d02ce3c780b309be155215ec2070402080c2f887e7209d0aee1038201055b44cc8b682f320dd095679e8f5f05e63dc206bc36117ca069a059c023055a10ec0db820701ae4d0c05880b30a1a085c12a89a4816702c40598217132a26940ef83430c8237749cb93f704f224da0dbc2070402080c0db40d7855a10ec0118017001e020c158807501ad0ac6103820103ed035e1008203209e245c38a80d6855b)))) (q (q (ReplayFast.packedGroup 6 0x222c3da92a506b21b6427c81890536226a445c3fd11a613ac376808b11ae072c14c888b0eee0ebc194488b873e02a4371888a91af022c376839f054e07a41c3818f1106138404245b1875a16c246ac0ad0f9d234e27586ed11720e7c46a88d3037a0a741e888d70f6a200c94f48d78ec606a4186820d070e100c34e859b16120b8c46047638f5e1d8a469c8d30126543437648d191a20ff246ac8d301261bb405e950c91a71bb41cf8299032e0e1c0c78403010a164cab84855a55e1bb23ffc2bf05822a72376c6ed117219ca376cbf9017a1bb43ff808128011ffe5fc86ed01261f4e14480b1031e02b43ff41938776021497e819302051bb637690e317f11bb65fc80bd11a60fc4a6d88550a12523c37682a700b2083c87c46ed91a60fc404994db17f2079c0c7839f06da02b442a8509291e0a2405880bd010a169c0998721033a22e43e9835f0dda2be496b8aee90ab2fe40f3839f017a063c0428093051202c405688d306da0fc4a6d80f70b4e04cc390819d034622e458f836722261f4c1fb944b04fa424c42a900a91a74b345fc48d189f22f3a467c7a907b51f6e928820f00121f6a45cc8b9071a22e44238bf9017a233c3f195ac919f0e2c45cc8b90c6e231e325942a918317fc1b28821212a46040ce956491732024308838f04c20df431b863919d2192c2e585c711720afc1608a9d041623040f294b515360d2c34e90c5212a08d41b09053053219f2460ca4d069223041b48a9b0d3a4252460c7b107b60d7c11c81fb1b0522fe27d86e491730a24058839f017a079c9a080850c6608942d380ad164522be325828901620e7c3d886d3015122ae1458224915302a414588710449214e84690890882422a253c4a7095644a23e2c7c5213a12a485147c5894e12ac860427384fa09cc3e2470f8e1e12a425391e704fa428a387c70f10a6487a256c1bd038a55fa245c0af034a12b4288848b0ab5228e306872d8e5a16823e5c0090f95227e98893408dbf101436f85a0913b166c13541ab951e2a54a888a96819f3a6c06a80cf0355225e5598ab1150e0c1c546488387fa207ea4693488bd30774526427ba13617a413d8883103e3e3a44ac43b099d22469dc87792a0d222e1cf85672585222654f84611559221625884c8910712842558fa6910310ec43cc0ff260921d643a84a70952467a43ad199095646e2439c4a5200d21c637086dd0b4121be14480b1073e09841bd85a50109097e35b825f0ae121ae5978a7a90bf119c42f4869a0f6200a09dcdf9015e04ec04748618c2e02a242fc4691c71215e8d0827d211115ce2b98f4a90ab0bc48bf46a98d5207fc25e92248c431884793827f1f91214e25584a923bd21467bd827b2119056e0f2815a90931b94054483d90460a8a41cc6110b4120b6b078580904b006c09d48219f0609ec84a481f89523e2240ed08d04de446240cd09504de44722c7c26f04f6163a164c0a9070a0f1c372425f9032097c55882c918a5206635286a1158e0b24637425f9aba0b2412f43c5878a06540c687a285370e7c1fe87d526920a6ca46837d0151204e1cf924f0a0e20261bd809b2b61201e1bd8084900b1d1c3a980a890071c0c38980a890032c4c31c47ff873e169433247f5837e074407347ef8c721c8c2d047ed82a6057c042454d8aae153431c44e189c20ff23f3c0f725451f7604e94f08fb7162411247d98bd6236a3eac3fd09f2121218fc215009e0f1c18f85570b411f4e02180bd042a013c95e85890b1601646b093b904d61f3c03283ba8f9f089437885a701091f2e00a871e8f7f01143258d610f7d1f167da906305ea415a3dfd2cd015d1ece1f794da8aff1c6c7e044118126186c97e857f0821158601c805d010607942b047a3827602123ccc5c712a51e5e2e486388f2701140574791962657cc9dc478f8b12164c2ca801110b505560b38155011d1e2e0f880e48f0f195c360477b8b7e55020b4c15702d202123b9c08f015d157607c802485ff157417f477185ee0bec83b476d85ee41ba3b5d077246645ea3b0c3cf25e645aa3a8c13309d1061e0c3852a8e7b1d1c1e4473b8ea636121ebc3d70a4d1cc63bb87850ce91c8607e813a8e370bdc17d90b68e331e0c296455d85fa1572387c27d04e6417213bd071221e09dc8b9470596a253ec8a44701857e0aac5d240b795ce02da2ced3fb01461674837827522190b961e382e48df30f5c29641478736051c05446ed8dda0bdc1758ff48ddb400c178917c8da316fcaa346cf9ec6453c20c914c8d4f10f4953468b837a504a33ec39d025a0212334c5f32512572a333c1e7077519960f680bd010919362e487328c8708242ba823f04823c8a320c24d0ae918ce0328061010918960e292b9245e193422b460980720204921444988ba1122302c01b023917a62f486052066129480a46058932126c80c45e9a02e40da2e8c0c925ed17163cf933324be2f322ddc7470c7116c61cc831b063215042cbc09b0109160e36c95f88aeb41dc8bc82471dd115b6206840b0c2e14aa003c0070e79021e00380868ad7001c3b04569800e51ca06bc00701ad159e00385748683001c1a04563800e58722b0c0070b2d157e0038b2082b7001c0ad4557800e2f7a291c0070a45153e0038c0a8a9b001c3a84541800e2c1a29bc0070e6114be00386ce8a1b001c3874507800e) (q (ReplayFast.packedGroup 6 0x4dbc39c852d16460e3406780650cee51bc323878509ea58541af80270656529416f8aab04f514b63c683f11b32037406d92a9031e0214296922d071a13d41af83150d85220e354885d80ca0e3491046a98b0618dc2a5c7b10a95160e04585830ea60e343544825855602c2354c0650cee48822c1c58300ca033ca328ce9016608e22c1c08b0b0650ac31b4583819e02041b440cf819e19cc2c180650d5220661c68a728b07033c03286a90b0629ca406c01310491f5631c859b117e155a3c8c18f011e157c00480ae8eeb15ac1f4426786fa099a3b1c43b26091aa6067867301c6033c354838d0b051aa606781e727e6063c3fa888707aa039c0568065299e4c7c27a86b10d521eac317862d0cee216c38fc50328f22342354c33300ca152c1c790390f620e140c2965d06c2412c5f2869d10311a060c2838e8a97152c33b45838f7250ac2a5d61f10190cce3ba854a819f019453f80e300ca033c53f42658f6a160a067c20d019e0ccc60381f107320194443808f070e0e340d1819d04ca18dca4580890d011a8e16d86b08667019453f83331b0e033c0f8839900ca063c256904e8d03194c330c2ab0d01194e05b92d70cc2198c137912a86670ccc0328a7e8667033c32983328d032f545ee8bdb15d618acb0d46538086063c0f88201110e0ff407386b1070e067495e85890b1a217494d40cb8036032a327c18f0c65190620086b90b121b92256c633043d0cce03282dd87fa52b482742938efe0de4195425f85160ffa10ec75d095906a65d8827d1d4d033e910806580ca097c067864b251e0874149942b03510a4e3d586090e8e07ea10ec673019d06a6067864b04be4ec49c880c103960194a3281a9043a0e3ca5a829300fe1c7c0c2816d05b90a4e1b4828f0582295210ec06504be033c9478ce9262106a612f80cf2722030403293b11fe5033e067838d04be019406781a9043a022c52881412532347c01c808300ba4d8210ec25f00ca033c31b9299249e03040d48ff31a3d06a69dc931d03e2022c32992a52621033e032825f051202c41cf8bf9017a4c7403c807d0a6e0a92032c293118e0a4c1c6829300ca097c31b80cf16360504044808b01f2493c27280470082347a067c29300ca234c12f808b277218dc0d480650546087418688d906660834996820f24a2011c2e7834d04be0ff424284d909da13cc0a48eaf019e37c455e43338116097c1518293249e4ee406086371a3e0674435810f02920e1c3c984ed11050a4e149864b296a0a4c339825f05264e440e581bd00ca4a3c10e864b29820a24058860906660e3c23e930b06261a046c646098c960a24058839f0bff18b43d5862f0e8e0f4643880a886670da49e88d8285bb1dfc1bc832685770afc1608a968527019412f828901622fe49dc878100b2022c329864f0d460a4c1078d1f05761aa412f8bf92772194c3ea808a85770e3c16e8d8c8527097c3c88bf880cb097c03282bb0282022c151924f00c20a4c3dc83d106661822149c06504be0aec0a0808b249e0a8c03082250b12083c2ca81cb03de0a4c1cf830d0b76347c0ce816f075e14140a486b90d420e1c2b18e970c8230aa2ddc7630f5e0cce3a388c085770194287806504be0a4c4649391251e01841128589041e17ac2ca839f0b76347c15d825f00ca0a4c464928f2722018419945bb80ca097c14988c92722072c0de819d06c205ba149c39f017a07b4149940080cb097c03285ff0f6a16ec45c8d1f11b6192c9479391118201843a3833291b7097c45c8d1f071a1d8a460c39f0546493c03088aa9173083c928858900b2002411282a28ec7361452896128ddb018411245bb84be01942dd864b07a24a3c9c88061071a0cca2ddc25f00ca16ec2ff819d041a23641c6863710d6043c28181488bff097c032808b0546493c0de80610ec608942c486091b0a17fc1078d1e8c130ccc1e845ff8bfe097c04582a3249e01841128589257a165403281bd0ec616ec18681a90d6a0b8c34e88c08bff0e1c03245bb873e07c493e8293831e0a4a032c25f00ca2324947939100c208942c485930bfe1ec445785bb26a90aee3a382ba8bff444c1b3825f00ca2324947939100c208942c485ff041e0a3a2ffc0651192097c947939100c208941b38589257a360a032c25f073e02f498e82a500ca0f540c78fce85370d7c38b425f85361bb42ff8141011622e41e8808125320e34304825e8bff0a6c37688b90bfe234c04587cb10aa022c1e8830d0106002c01c803d070e0e3413581a916121a742b848d985820b0c529485581161f2c14480b1073e02f403e85368bff0a6c37681e9070e23641c692991172236c2ff87b526aa21523e5c0130f95236e376829b03d20e1c96988d9851202c41cf8093031e100c06b836d0b26185405e88d5054d09fe45b827f15d9150684a907905ea3ee214dc6ed051202c414d814103de022c2a08089025a222ea60847c8a831bb445c829b0282022c1e8854124fa0e1c1c6888b04bf141412f45418126067427586ed0536050404581ef073e0e1c0c784030b26166c27d86e5015215046ed868b135d234e0f492a485371bb4469829b1172577a46bc2c1058657d2469c3871115226e1c4888ba4a2083c005958e90ab4a7c0d485030e1a052435285708bff022c1e885ff06ca2d4214dc85501261e4c46984eb0dda) (ReplayFast.packedGroup 6 0x41ec303829903ca165a049c64b073e067438a86530352024c9c8400780b229cc325839f04e603cc032856102b205ac0038d1f07ea17f433a87ab077a0a640c943bd80b209cc68f8a7300020ef2003c56101e605ac0ac805914e6192c1cf80650bee18ac327955d000d18ae02c8a730c96019433a87ab01e617f42b0815900024a3c1dec361077a0e3a003d4df0cea1eac1c7818f000d158602c8a7304e603cc03285610c55188604d8ea08ae701641608b168ac3192c000819d035249642f185610a27181c98541a987f61a2a079c06501e61c5437a40f38e1e03cc02c806504e6144c1fa85730e7a06a427f948b029206846f48621095615c20d4c0f304e6016403283fb1d1a144c1e780d503520fbca6d82c3858638e239ec0f304e60164289830d11ae2d42289c70f0a2606a2396c26b2c1a178c347470f80b201945fc860106d21bd6079827300ca18ae1fd8e8d04922d42139d25300c906a602c80651cfa180402c8e7d117629ca0a1c05905820aac52440f380ca03cc38a8142834f4e4494780c52c05050e07981430f6a53da0a1c0f300ca01643008bf881e7019495f808b07f603cc1cc862b033a050c1d686f5054606a42f1864f1a121c3c94e8273034e08fc863470f81e6144c31546f581e618ac03285130e1d050e02c808b0c560674079806507f64afc37a924f028606f46d688d88deb019407986f50e1f14841c384028c5701640458e7d114e03ce1b48059011629cc0ce870117f201941fd92bf02860fbc1fa86750ba21edc3d582bb0ffe068c07b85430c5603ca06bc19701ad1c061608059057e293237ac7b929ed1bae1cf81d509d60a8a330c39f054e0a8c28680c120f5194e1cf865305450ebe1d786b6877b098c1ba887106550ebe3a7872c850f100444a41bf837e07340b7427d8b7e0a1c99a8753163e0e641de405980ca0fec02c80e282eb026c135405980ca016413e8175073205040458825075e02f41538d610bc619e433043af80ca05d41cc8059075e09f40a086eb0dea0ef61de82868deb09f402c817500ca050437585211cba4afc1ab930101022ea2375c05904fa05d41ab8141075e0e6403286eb0b7e17dc1c687d48dd709f40ba86ab828222ea220c23f046641320bac27d03da0164032817524421c5422044738416578a220c39f0116148458f93b90806178c33c84eb06f60dd4003417584fa0194300935300ca11042df84f504fa016419685ef2cba068c0c7947d2cd617dcae185050f3e13ec65b961502ea1be436286f5116222cc43f8865106211cc41982ab1755110613e81ed00b20194220839f017a063c237444180ca18040458c01011613d413e81ed00b2019495f80ab0346067405685a5088221ac28283f52c2a1adc38744419cba54f41ba859306c219d49b48a7084fb019402c827d26ba02f41cf81e70156063c0568441010a54342d3835e8cc3079c0c780ad07aa1f3a13ec05900ca1c5413e922103460e34a4582c30cc10ef639e9316872b0f2494e429380f24fd20c2d3d7004a0a4c0c2427d80ca1804032827d0cd619b42df861f00b20cb495f81a3033a063ca3e836906ca0e641c6838721aa1bec67486390bbe32dc2ab86f90d7e0c5c155839517722f5c5cf8bd917a20ef444788ad10d90e561ca8ae3177a586c5df427f914604fc18b838484fb0164032827d114e1c54045427d80b20da402c871500c90166032805904b2573429095070ef207c41cc827d017a22441538d6104d6178c1bd80852ae22154957427d80ca0fec03280592b9a09643118287257e148472e827f049206a202cc27d26a609f405e839f09ea019495f81e70156063c05680850882169c153949326822c7c02c86f70a121aaca478af88d570b0c57744418bc618cc3e7427d89ea09f404093e9017602e4355868a82eb0afc0ba427d833a2b8491084f500ca4afc05181e70156068c0c795252cd609f4336866b0b7e533c30085f7036e597438094f10df2110481c87470c5a1bac40c80a88dd74884a92966b09ea21c4011845b103911060ee84410ed22d4a220c0650bde13541558b5a84fb488405680ab03ce2b8427a8065257e18042fb808b016619d40db87770e021bac4038023013e2be41f7885310ae09f422048198fea0fe4661480780ca4afc1fd81428b7b1e7437a45b58b7216f42da90c68e5b100435c874309da212237dc5c108021ad2361c68b21e10ffe2f183fe8d5304fc1c7409389d6024c5d7850c8ca713ac286458f8e1e21aa2c3ce5d016d050e0d4827f028621aa220c441234d04fe1cd80a9027e1cb22c1c8a3030a0b222a5c80709ed14b62098f9484f70614358427181561bea133c61904cd033eafb858f0b0e09c483e406580ca033c13d86731cf90b5e3d5867084ff09fc88d826f212509fe13e82d684f7033c032881904f504ee0cb813a84f718dc2a5827a81af063c06b427b8c6e022c0678065046350ac53940cf84f619cc42e827b019e01e403292210462301c10f929900ca0b0c2964231819e019491082310f1602e413d807925323d5473b827e8463033c03292210732209413d807d00f2020406d8583253214dc10f82308b07033c06d81f10732063c042882500ca4a641b285a70632024c329852d85562bb43158bdc84f7033c03e808128ca160c35487530eba1d643a388830c5e18b427c85030cee))) (q (ReplayFast.packedGroup 6 0x2ac05681e70346050c31c85df2a96183c14980250d020e421dfc26f0c5a440c9f092a90eba0ef600383f502990ebe8a0913f082644f21c8c00706ce008c8a29141082a44fa1c2c6db0a8d0d760038f6320d209d488442c39fc21064795426f84de19ca160c00727c6410215fc37503ce13da0e7c20f24a216240e742bba1ee43ba155c4dd1e1109be1fa800704de440c8b59157084e52f2146c66526d109be13783fb0bee09f696680b284df0fd488192bf04de09f4214812a850f10a4834427d84de440c9a0809f085a10a420b81a3239109be88192bf016e4d0404f826e84e743a420e90f284df001c353426d83e24da2095c007025504d61ce85a110e20f1c09a41d78dfe1ec41029545028e143430c84028357001c6688dcd05023502095c12b22ad069e00392fa83271784372416787fa05341f484d909da3dca0aecba1042a013c0f392cd07fd0306aa180c0829318b431785db07a1050e3a396088257001c93740f3800e0a32060c0071b3e536466840878d9e10ac2098f6480cb001c1ee4059a20e452413c8f60800f019402c80070b7e021c53f88c904fa030407983590dee16ea079c059010e0194003827d04da2322067c57f0e360be481640c1800e01943bd808781e60304032812b1812069c09580650bee03cc04380070182494c33681ef253e05041cc866b02860f1c2008165019d04ae07980c10732001c032866d0b7e04ac0a49391251e03143ec96030aae182431c4149825601942fb860106ca0164b1e806524a603cc0608399010e001c335866d0286100436e95f702ee1a743a383be82870164b1e80f3010e001c000865f25c6064cafb412b81e603040438065000e19b402c929f037a4e440a186012c7a09cc1aa8f5681e7001c03280c10b7e0e640a4812b10120eb4237809701e656c20a4c12b000e1844060839900ca19ac33685bf00b200046d681bb037a49642f185a1078e05244388326829303040958065000e16fc30880f30e5904ae00380c100ca16fca1880f38712552a060c00700ca19ac33685bf00b200041ae80c10c0217dc09580f327224a3c0e281cb018a580c304831f064e1dfc1c2838e825719ac1de836906c2057444540f380ca001c336835d073e19ac02c80010b7e17dc30885a1078e202407981490d1e41ec1ae80650bee1a3c30080c1073e021c003866d07ea057c0958be515ea16020a4c87127f903ce03280c106ba001c335805901e61f2c99840f3800e1844404806506ba16fc0b38149042a019438086010ae6001c060956d02120d741cf80872226580c42892ef0c6603cc0eb8123102e53fa0b3c06501820fd438080070cda0d741cf866b00b200042df85f70b42100430085732ada042404385ef107a4964451813f037a101435f887109aa444c410885125de2a4ca8c82bb09fe15f4548875d0d361ffa079c059057e2a12060c35d000e0194335866d0b7e016400080c10bee0b0403285f701820d741cf8087000e19ac33685bf00b2000440486110b420f1c21d80f327a20ef4083816707ea204c02684e482cf0e7c03f816709ca11ba079c06506ba17dc06083fb0d16144c92c40c180ca0fd41ae839f010e001c032866b0cda16fc02c80010c0217dc0799391251e07140de81cb01820314b01831f0c1209cc1fd804d09ca041c21d848b1ada0e44a2d40f380ca18042b987010bee0d741cf80070cd619b42df8059000218442d083c7080209cc079836702931824aa540f3810e11d41a6820b10cd024e2df8638810f001c032866b0cda16fc02c80871ac21e4c0ce8149012603cc15581ab03de30246d68813018a580c1c3883c83570fbc0d1948b0cda05241cf866b0b7e000413781e927224a3c6d681c50396031437c96030fb2182413f81770aae163c39a41498bc2178c0a4409380b2001c03285bf0cda19ac043828703560674000809305834e4494781c503520314b01860904fe0e3a049c059000e01942df866d0cd6021c14381ab01260fec6b0819d00021844ad885a1027e1b741b081970ac10a1e0d1947c8357019402c8087073e0fbc2fb8601000e19ac6b0819d0f26068c33685bf000209bc9c881cb0356155c2d08287099506ae02c8001010e001c03285bf0cda19ac0d1839f1ac21e4c0ce86010bee09bc9c883ef0ba232dc0e286f90ae61c042f786bf09aa0b040d5426f8c2213ac2d08405050e14420a4c2c30311021e02c800703460194335866d0b7e533c1ae8399257e021c0f7814118124a7cb1e81650bee0fd428283af02921a847ec87c504de129c88f4087833a01941ae800707ea0fbc30081a3291619ac33681e9253e11cc04383cf0a2233541b2447380ca001c336835d00b219ac1cc80d70c0217dc0f4929f0b7e58f495f80010cbe16846fc8557070e12541b292e306363a5c0c984728b1f0f3c265c4cb0a210f3e1cc80870802133a1aec05914e50b0e275928e85570e640cb8dad254a1bac327960282930b041558a7681e7183c537400780b201940798273000e29fc0a483fb0a160fbc1e78e8d29b60354161414980ca001c079805911920504290808b03de29fc139819d07f60fd428281490ac2068c1c6838706ba100c2c74561835205bc3f582a6877b072c33c82a6800f03cc355800683271a741df400784e603cc02c806514e60e7c32580070bea024c68f850d0cc2) (q (ReplayFast.packedGroup 6 0x4409180ef029617bc0118547159e2ce45b08b5d1b6208cc2e24023804603bc2a34023829603bc011812300222b3c59c836716c217bc00885fd0bee256c833815d16ba07cc28a83fb26d237da0aec5c5045a36c20a5c0ef0a8e03bc1b3848b02ba0a0a077c6010f6219dc0a382830ce60d7c9e893ff09720e34008810d26821c3427c85030a120cb432480ef16822e445988b75042e1a9486c40ef899618240ee8b3f02961f843f2881110f603bc5c18b4713a22cda091c0110bf20e8411b83670246122c13e87ab2c3e256c0458675056617bc2fb83bb07f636640718ba1110e1fd465b83d5044a4d0459a8b2515922cac3d088cd0452214a13ec123074208dc1b380110bf2122c2fe85f707f6256c13e8df689171eac423817105050eee91d83ef0505051e3d8820302e24ec432595eb16264dac91e81470e59086610c8d6724b90ce65a0821716610a0e339848b047105760f38293043e05741418672846f14242818236850733a40f393b1017a4d043479571077656c20aed38b02b908de3d880110bf218043e3867709f2043432482368247079c00885f907420d7c09195250f6e36040d18be301ca038c05c83f708161602091c123002217e419c41238a12140c00885f90b6e2b645a08b9116ea076c091879b050517e61a78337159516de265956686730ce4ab386532b56559c00885f903ce13b42db8b3f214a01b49f985da8ca70044265433980222b645c78b410672085410b93411661193e200953e8c571c9c054460988b62b422dbc54315bd08de11b8b3116fa2d045b482170b6e543a11bd28526fe209c3fe853f046d17e63d0879b172d176e22d854316dd08de5968b6529324e32115c04f0bb608dc1158c868bc33afc5b083371689177e37185108bb7013c64c822d1a9116eeb278b61069e2b722dbc8152719167610a82210517013c145458f8b5652b466a453b96ba2b645be8b7503b60d12265c53f24d909be29d8b84802309bc008848b8b96256a1c8d1d125e23e220e3c1c70e310b0e05580ad05850d8e1b18cc285870e742d38025010a0404195429b8d26132c7a1401180220a6c137838d0bbd004614d838d0021059e17e91788023004414d90d502ce0a6c0f8839104de50ac07380e301761c7a008c1670a0609bc14d839102ce567c00885c90b8e50ac322833303e24a941c382e319d2227ca1890d5000e01e403e84f90de20b0c245956902990b0e00381a30342167407288a105fe0b0a245c52b279e228499343859df646d4123908e8537122c137829b2b3e177c0b387b10722001c33b8011034619242e483848917038c1c88167091609bc14d959f0bbe05b43d888430022171c38b448b8916038a29cc42f082a109c7c244dd86da1e8a245c26f053633a41c881670f624dac9f2959f0bbe210c59180110b8e1c5c03e838f06be079c1dd86a306550ee6a3c8cc285370ee414d826f02ce1ec41c887f51742221c33b83d50c921c7a1dcc29b04de1d740b387b10722001c33b83f70c920e1665b814c853759c4071826f0c5e059c3a3862d115e1ec40f3829b073a1b641ed946f1b2a2c8c072832b2b9214e405c80f907710a6e13781670eb20e443d888430535059e1c8838502ce09bc2458ce901c6570c0f6826f0b060ff454c80bb278d122e1c6826f0e8e1eac0b38385072213741ce80e30b06570c24545838a0a51e226ec26f02ce0e1426e8361110e58d498344dd89ba0d841c283910f5609bc3a3816727c2122c0ce81be89170ff40f6848b174215aa26ec3910f5609bc3a3816703da0e1495880e10b6e02ec245c3fd0ace2a6202bc05729e9059e26e83850722122c0b3451386a617e20b3c38509ba0e740b3826f2a4a1d74674839109e60ff40d185128ae7088c5d0863282cf13741c2839102ce122e13785c9073a038c4218ba1110e1efc02283d509160cac36d82070f7207c4013808505be1ac2245c26f1e3a02cc5fa867682cf13741ce8385072209bc00385730f7207c49f983fd0666038c5d082930ace32dc24581668ae713741c283910ae515fe00983e88ae70ff442188870db617b413e456188021aca26ec4dd0a8f1ee45c3451383e64f2c9c9877489bb0d9c01183850722001c76c9501228d13561a4834306962c02265c6931e89129e91c91ab08563df2239c1250dd10f3e7b8907704ea44521c2c38501b6063c1e78473070a036c0c783cf072219dc3be816888e71e340b443cf87ee0e1403c80db007209bc239878d0c9232dc1e784a70bbe14da253c26f000e122e3ae814c879f09bc23983850c9232dc3bc8b87079d11ce1c280790722036c01c826f000e50ac33b877d0f56177c29b802306ce11be8a0913d084e068c8a243cf800e008c1b383ae870b59c41fb83851646192ca3786450f0a001c1e786db06561e2c46188a1010e16721e7c3850ef22e1c1f883ce880b3d8489e842b22810e161f8826f0722210c591942b0cee1eacb3883850b9201f403c8ce90bbe03041e786db07ff4f9405e853687bb45b47f182f522650f3e6cc80230a8e0d9c07b8580877f05b411c438599d218e4aa58b1327ca0e121ded4471e79051e3698146872318041379103077e0e4486a8cb703460ef21c8c3bf220609bc335866d0b7e0e440408ba1110e1fd48788665299e02b42ef8ce909f61ac42c1838e87230efc881826f0b7e) (ReplayFast.packedGroup 6 0x4321f9c00307760fec1f987b1088219da10bc21717850fce1b483f707f6448ca32800307760ffca15864901220fca1ffc00307760ffc220c6490c960244539808687ff448c1fd86770f5633a43d8800307760fc41ff94f107ad0ffe421800328be4bdc2e881cb044629cc194911308090fce2c08087047a0a6a1ebc581010e001c2dd4087810e1b3c8ad841f1ecd0f1e449919a8777002c97443a994c20b2c5ab4391800e3edc7f582811e550de601c8e7101050af615e842915fd0af68d38413235d0a3615e828c868b0ea45f0833f18250cde3dc92fe864f456483482fd1fbd033e067952686470ca438a86da86231c54a3342d18866459a15dc3272d16169a155c1a923e23e7420f91d0835314e40d4427384e60b4415d8233055509ce7818f1b046609ca17fc2ff1ede4e8c7b342ff85fe453c182c43722d50bfe218842b22ad0a4e149914085bf3be411f908c857b0af4213842d23390b465858417047e08a476342c390ce421a15fc24123590af68d79195086646aa149d149085244f20f6c4a703da10bc7bb428da36e466421491aa82030404042427d9b9a09ee21b8cd084db0d3c19b8af284b33bd421b8efe846f51749e0422ba27a10ac7b041ed894e46620ebc43b07ad06a61c892f10a590616acf802682971b7c05441478f6211e2059c10905fd004660182e08007000c05981d7030a052c11580110bc62e8430381ed0519004605981850006075c0a5822b04b2051c09e80110326178418282bd03da59c49f481a9110e0a4c04780410aba0c8a0c9c25b20ce3ab41199044830b075c00181850bc6064a10cc215009e07b45d0828c832707b48cb93e8830b064c001812d03da59c41498489030a1e141958207046d06160c9839d000604b40f69671011e075c1498c0926820864398867506561eac168839d071e0afc0568184843302cc5d081d70bee000c0f684892ce2064c604839d26824fcc33694cf0b06086427a827f02920e3a10cccb7024d064e0eb800303264afcb384193832602cc28b81d7000607b49f980112ce2221c0478219114e0434955810d01220fd421e4193800607b405993f303ae038c65b85170cda19ac2df81470b06050c0bb819d0a2e141427d864103260f1cacf875d04f508660a3836083af02cc001935104da52b405980032ce219cc2c183fc828f000c0f6827d028e17d40eb864b26d1075e0598003028e08649d880bd03ae500210cc1470bea09f400181ed26d1051e13e87b10166000c0a3805704324d540e74219a63e0862141c64b0bcd051e13e800306b6051a13ec60104d9052e95f92c514ea052a12dc25b0a3208fc11e8ec284db02cc13e904e843329d4a31814b808e4c1a059c0810005022e1a5834316c101f61bc82e2804718cc11140038432008c0458003110e01f432586470166052c2fe80230116086400180e3110e01f433586490022043432386450f0a0e74161832b03e2081c149808f0b420b7c012804525521a9a0a5c00301c60864011808b110e01f4106864b0c8e052a03ec7ab073a19dc33a85f70292080c10392e50645000e00182192a4a0fec3ae8672800709b403e864b28de0044086878501b603740118079000509b6141821880fb0864045802300fa2c8c13693750f160a0c3c286450c8e51bc19582070d620b7c32f96470b410a0e3d5947a84db1eac1ce82830cee19d413685f70b460522141c369062109b63d5839d002219dc33a923d07e617dc0a4862d261e514c8f28d9909ea24fc4a1845b0cd1086610c802305060d1432580e3110e191c3c281f104da0834149832b209e081c2fe82378cb60b7c11b43458432192c14188870c8e022c01180b305871e1436d42b38bfa1682141c0790432192ca378011021a1e14011828303e20acc06d800380060b0a159c28304324a64011807d00f2192ca3786490022043432386450f0a2c8c3c5832b0172081c01282df0b4217f4b2393ff29e21724043428387f60864325946f068a0a0a11bc0ab015a009210cc2370776038c95f88870116008c1ce85fd0bee0fd410c87b92a0e07c486a92af114e050c2b9808f0df653c405483170346067413dcc7d029a3a5c23a8427088108661dd8219017a221c091421984321cc411b85f70776221c011839d17420f5404582230db5086611b83bb01c60fd410c81a32a49086611b85fd004608dc336839d0c72155c371808b0c1e08641ff80110776038c2f785bb0346053481c827b05662b3c5ae8b6116b2077456642b39016593213dc27b088e2d7213dc2b304f6176c59843ff8b7e20021ddc3fb046d0d16045836884fb19cc98f80e2846f08dc33980e3263e022ca1580110b76548211bc67319d208da13dd5672c9908dea15827b004608dc03e8079073a0ffa13dc4f50aa908de045942b00fa01e44218023073a1b6c0e585368247199c1c7408b8f6218043e386730cee191c045862f12b6048c0a5c0b3209d048e300867301161ec433b8011021a008c284850309f218bc4ad86490f8e301ca3793ff0a76182422d81dd16aa2d9c1a28b6481171ec430086770c9219cc28184f90116038c98f947901df5034827408b80461f1c30086730f621b641ce85570666301c03c807d1b1e0e741c7853728a209ea011c0ef0046022c0a585fd024654943db84f3169a0fec3fa854d032605763ae959e8247))))) (q (q (q (ReplayFast.packedGroup 6 0x3584434413381ae007401c805d0106036c06e80032a620fdc28184f907e204cca9782a52622536c2c4859510f2104415743bd900a568a157d5410d4d04ce00e803900ba020c06d9531026507ee15284eb03f504ce101853681af0fdc1bc80d700f204cc1b2801d041a0e6406d80dd007202ac1c383bd047104ce1bc800308de0abc26a801d01b6037406b836500722c7c9ab810d2a620a9498885851ac217ac07f8133163e4c44003806d09d611cc0fd873b194d11be00e84d501ae0d9423743ff884e451206bc39d083a001c06b800307fe109605882b712a9035e06b801c883b15541ffc37900f2007401c80db073a14da1f9c45b16d504ce09983f109d1040607e810087b3000c31b43c78cba45221dec2030f9e14dc2c9826b05490de61bc801c86df2fe492c8a7286230c441cf8707021a10043f88341262218642c4866704d505168d281450c9a106c7bc432f9fbe12647f24311854a4c72161c6a307fd09b61988af684573f748a582f5225d07560ea8f63065e454a0eac1d5086610d47b741d5a2e610dc7b5417b86920d0c567405b86ea3d52025c7a5016900a620e8028803f0d241a1833115e100761fb801d0ba60fcc00f839900b608ac02593750c12164c2c593e5276643e40ea817a809708ac02d83f1003e0e6400e85d307e60eec136939d1cfa536c465840d15ea147c29087b500950756309861703aa1482136c22b00b609b4342824b293509b694c805b0b4608ac00e88cb07b20eec1f98e7d0ba608ac00e88cb0a3e0fc400f839929b62bd41b7840d00ba1f6440186df0f5e1aca115c01f0ba6183c21283bb0ba6016c1f883f30dba53c202dc01f0ba6016c3c586bb017253c417f405b85fe007402d914128ca1a94837405b85fe00741f9801f07f60fc4a3285d30c1e0eec206840f29b617849ff401fa5320fec00f805b003a17e2090c7a90e2d007e1fd83f300b60fc400e812129360da43868641003d048602d801d0ba60fcc30782bf06d21c34090801f8a0613e4ada801e80b7016c2e982ff0c1e048645095ac80b700748a78f670b4608ac02d941f22ce0f64340405b89aa0cb42d1803d27661fdc041858d0b9e140c27c805b260a45b40909165093e09b2115c5a3003a3d9c8a0836905fe507ca32906f22ce450438683d90cbd00761fb801c82f757342908608803b0fec00e82c30b4e0b0c11583f106222c8c00e83f302f61aeca6d8005175a19bc2338aee82f70b0c1f983bd02f50b0e115801d293651941618241078d0c461f9831104560fc436e422b803a08ac17f863128ca09142bb45a78762142426a45779e7a10ac834404b80ba012c2bb86608a9b419c2a68fdc803b0fdc00e839907f60ef42d38d95164607c449145a7803a0fcc1fd83bd07e2536c73e801d07e60fec1de83f129b60eec2e982ff28ca19442d385e1873201743ec93e528de36143d7862a877b174c18893750f1602e445094f10b26162c17f93e527661782188c5d307e60eeca7882ff0d0a001c3318f5314d1007618883f307e20074a6d83bd000a51bc9ab82ff28ca169a1dec01d06d2140c1af870d06220fccada86e5077900761b485d306be0e7438187130dbe10340058013003a0eec05c8536877b0bfca328327014e10ac18983bc8b4f0ef421585a68dcb0fc4a6d8d008dbf184c43042e58732043417246dda9b639f235dc0bf0f15147628e940e8d5704349dc93568ccf1ca435d451d8a3a47b22e9d2990d560fdc1fd8667053609042e946cf9f0e108c8e246b386ca4b7c55346ab87ee0fcc951927303511a9617b82f91fc645b426395b48d471dc47db82f91fd91a4e7f182f1226517e6125823d2165174e8e985f923e5007e2e9801f021e31f43e4849120491a063b68fe28cf345b417d8fe28cd347b424880a68ccf0fdc04340b3816641ca332c2fd1fc506260c495b3061119861ed88aa857f0afc84645718f6a1b642b8465f9fc60bf48b645d98a42486a0b3c5d914c102ce0b38fe8814f02cc05340f781ee027a329c41920d919368d28f7687a30e741e84641821a4d5c9dc94db0fcd18c68aa8f6d085645a2304cbe70f1517e620f8f9e8bc32bb45278437116d107620e94451edd1096450878a883b107421245db982e536a2ebc51f015110962128f62806f4e3c97e8c32806700dc019417b8bae0d3c0bd40f7a9b603da19ec5f916720cf456745d38a06174a2eccb7508da2dda239cb5f17262b6c2398b7e806b165401a45d1838a493a136c26d17c20cf405245c5818220121f3c3e72435169e2d39154856b0ad415b82cf15050ad656282b517b916de2db82b7059e2a022dbcbdb056a2b0a019c0331e79169e867822f20d112d62c484b4854b54c402e952f017a0a922d1c00d26291216a5685ed0909160e7f4907305e244da2b9cb7514c2118c5b2457186b23092118c003021a08c22a6c2f1225d151e223864c8a7716643c745398ae21daa13bc00704ed0b1e22e82c683f312840fc452d888e1cca28cc0072b8111f60f2847c8a2f001c956451581561f4a265c007215912e633587868917001c2ec4489888e18c2142c007050901f6348807c88f300dca824447a6ba0002220c62f0c5a000c00085a085170854145411183c604421f3c60b07cd0ffe7ee906705fa452a1f9c00307763fcc1fb83fb00060eec1f9942b0c920244043810d800e) (q (ReplayFast.packedGroup 6 0x1942372c55109251b7636e86df88ce57f236eca6708d62e32367c07f00f6009235fd335006a122235dc01d00ad075e15280ce8203040417041c78b2a071c0eb4317873a0c5c2ab46b385fa3aa234fc69f0952126c8124061a47630cc03040c788aa52b406346a58d3e481425190268d4745bc7f384a322e91a7e8169209093a483a34ccee91dc6126c770466fa2da459c24d91648ccf003466b85951a11195e06184568c9b2e04053464782da0072321c081003904ce0998aaf08be30ba320c23304523ad2318d04f06261862315c643218a393475e40119082158c14f80108c333ef405342a189ca0a8230bd287099d184e1ce835e8baf45448ac849b22a515ee2bd85d68c13556424e95608c0b115415245e186262102063c45308a2031c78e449189b212422e9c1652b150a9642f82a48b7316e49d291668b73507c7b184271ecd0d2610a821f009e0d222d3d4a320de45a41238ede8b2f13949274099813253c2030d4ad043e179c0308458854b0a94552845d1c71030e061873e8aff115c06186508aef14141b442b985720d822a5c1510109148e8c3841f1ee9006600c85b91075147e005860489b70f2498b4495802a3422247c46706e50ebe75e90c50476414a1b7c2e30cae158a1a2c60f0d310ceea6d923b08dd07ae73f824f1e9106fe30b92a8825f090c12790bc824f049c287812700060004097838d075e18bc31681eb17ca0ebc13181bf075e04bc09381e5111a571c093930b0252000c000812f075e18bc31681eb0d164c7c1c582e1071a0dbc2a6412f84c60ebc09781bfaada3a92097c3af024e0794097888d034a098c2bb412f83420ebc19d848f024e06fc0f2888d0d1604bcab180030a0a567c21f887906de47b41a2448f824e06fc0f2888d0d1604bc1d7833b04c604f4001836f2b3e451c89e8fdd0a0a16bc0fc887922850fa600995b0875f098c339433b866e049a15ec4c72a7d09b604b87ec84c7494c0c941eb90e24faa03ec1a100f9064617b8fe28287025c2cb413fa8a2152a09ac0f90929049e0a1850904da049c0a187b7026a160433b86470c920244279857f07f904d609381430f6e19dc3c686470c9213cc1fe83e903d60644a3e41278c020cec0a182bd076216fc33587b7024e17dc09f412782860af41d8833b0cd616fc88987b700060004131928f076216fc33587b7000600042fb81350c1e29cc093433b8c02050c15e83b10cd6000c19d840514e6524c416433b82860af427f84f306760ec42df80031bf235b49e9947d091e4a5431c819f0c221d2c9478a7d075d0cee33593d32b3e0cea15ec601057a09b613684d4857b526c13684d502861edc33a925d0c8a4aa415e447385fe0ffe086867487af136c291426d8762050e0a1826d028619ca13cc497260a1d2a09dc743068102be05780130275050e3008142846f001c11b414383da050c136d3d100ad050e0f6814309aa1ee40a1951f184a09b209fc0030002444c09f928f026a183c1eb413f80060004308813f1045098ea6782630fc508de7f58fd504f23caa0f6c5fd041e064a0a1c23707fe07b49478003028629cc20241438b4e16fc1ff814308e617bc001839902ee1afc20280070a3e29ac5238a672472566a1ffc1ed251e169c33680030346065c94f8a73227a0ffc8a041ed8b4e16fc2e9955703d9174e30885bf0fc60e2c31c45cf90ea3ff4439900c8b4f526c0d1828c84b3096474245a394ba0dcc53345858132103a2bbd31f1d4915c60de811b034915b604c8084870711a41b943258ada0c9421a8437236d0c967c084331ef9098e13183d110e20e0c192406b838a01aa2b6d19d233210e47bb456b9096007a2aacf0105fa3a6229bd49d014a0d54609423d847a092475a451fa27a3bd411990e0857b0af48ce93bf232913a6145802289cf139c43c43bd877a45f21f2c3e500d513767428f7f048e3d02253c34b06622d1214bc457018e4f5a12dd06f1dbe090c8a04193852e064c12d902a88e74bbc7ad914088df1954237413f90e204fa237c0c9055106460c8856a889b178c3e64425a0e2090c7714077805a01da20ec81f2959104e0ed8c22882346b477c824721190f1e1e99460877b46c4179908c86f318cc9eb4349831a18ca19ec34906962b72188c0bd28a10b0608082e684db0d241a5826c83db07b42539194855f308c1d58ae918d50aae97e84548353232c22681a8854b11ac76741fb83f611a4b1c41fb923a2a5a0d4c69f23be10c47c4407d83520aac03e86ce826711742358a9e81bb117461640d79cce115203ec435265501e61e39146803b0fec00e405d8582435a00ec3f700f20de406b81fb2b9a0e6402e857109f21c3400e820d033a0434401807d01b903fe003842481bb0fc4086800501b603740c784dd0156068c07f856d026501e61bc80d703f6573400e80dd041a01e40ce805d0ae2036c27c870d0732063c0428721014d07ee1bc81fb00ba08e60019357021a1fc20fdc05d03f60074106823883f710741af4131832e063c042405d81ae007401c805d0106037409887b5254a07ea099cc7d08ea30ac2138413048242a2098c01d0072017404180db01ba000ca9880d70266001c9ab810d0b0a358492780f501fe0fdc28182a502624c4419e85890bd60c441de874b194e2dda152c01d0072017404180db2a62000c9ab810d249e) (ReplayFast.packedGroup 6 0x464421981a32315148e051932d230610dc21a85232322462c2e58e3e82ab05541dd4239847229ca2a5c7af0f562fe21d4c00707511496319960289d713ac2c9861100f9145631b87b907324f440018c09003a1454827831b0aae13aa28ac63709df000c1fa806289d71e5c03144df89be079428844dbad0e17ca25dc1131c511256000800d002a37e43a04471880618840d2425f8006097c2af8159024d0ebe25d931b0e461d7a0b5c5d702d61bd20a7d07b053a02a2041c70d298900ee01d8083029e11f21a4c58d0b12125466b4295a0f6574a0dcc003083904761d792aa822b0b341a783aa81f716c41b240df806a00740714021834206749b9802101be04542758035003a07c41ac84490529037e01a801d03e2067406f847100061ac42cc85911e1606e2010c035003a07c40ce80df017602e493e937308e2000c010811d0d6216642c881b909de180a010c55d003a008407d858f06920d9482783ef09b513de01a801d01cd13ae01a948b0a2112ce259953a88e3010401d80e280b73d5402d847105c113862b584d489b71b5c3a84499829a32dc2dc44738b0e1d82210d1d5238a10848e8445b886620fa1f3c64327e509b6086859714e509a634d96872bd9081610285a504d1009608b8113040a0094378826c84d309ac13484e50a9d0f5689b8ed7048e41921dcc68f2b6109ce18d822084233cf474182471ed903360668b8c839b18cc3ec40ef9de20842066d5ab16bd020634f86a480ef043405340558f0213ac9dc403580aa058c02a8035033a4ac202ac081006a141402a80a3015a03bc01a81cd03a20e6428280cd00ed03be109872f19850336051931f077101569588035ace2020401a819d0d8500d6b3880030a1e03bc29081590262228428a818f07aa4f5c0d1803507ce4afc0b283ef0a0a23140408219019a116c1ab838705c60154139940e88b708e40a64459831a152a10cc0352a7d03be04080e321e202b427d850508b203bc9b785890432413a077c0bf01dd116605f80bb0a0a5694239895a875f19044af4381985e116c626433b9d2e30ac123823b2bce0eba0e4d3390b79027622c809d07020722198c34306622f82155c2ab0675121600186aa88eb103435340cd8b6a16ca02ac13d019a11d474b805518e911ce2c48a98870b0274206412f825e0e121c0c525081d00be2c4802e82472dd48568b568137026c1c0889d058101de0d1813102461df43c1875e80ab015403b4211a2ee3c84119910080ef01dc01682108897540c8a491bb0482424a224c399279649f425643f388920fcc5c641618896058218bc44b062e076454b441d883a1304031819d03511076281850500c619cc39894df0bee17f41b480cb0f7202a4322925307fe19340d18472863b083405340c1818213da18bc44b02c22bf216ec42722ad0a6e83782ad0ba6197a0ccc1990ee509fe74a86b31dd107a60868d01073e02a20b0c1e10bd1018e031871500c6143c0b04171821a16e20b0c01d02c105ae252849922e1058603184f907fa1c4c06593d1209e4d24242841d00d252b432a837d0cc103569e8904e81970e64309407da7221bb415140638c8e4f4403180d50ef21e043c684db07fa179403e84fb02d6032c827407da5ca01f206ac0630bb203540b584fb00fa4f441fe87530e8e413ca568069090a1f64404818881ab01f403193d106d20d943a98747073202a426d831b209d032ead980e9090901f631b806380c61d64035c5c72b3e1ad2031c64727a2018c325866b05b9018e03187ab00021d1c317862d07a20e341b0406782c20072031c64700ce19ac33685f70b7e0004031838f06c20604aa5827e80c7000403180670bee05ac03581650a0a19ac33693d107320d5c1c38563014e3a5c63e823f046603546c5889680d719ac33685bf00d60d5c18d86a880d719ac336822502e2113400985f92b61019e03183fd09f605649e8904f0bda52b420e92c30a9d018e031806706d20eb41cc83650cda024c2ab8317063a024c2df954b0c1e4a3c1cc866b07de11443c8807d27a2000403593d10346029c14d823f1d2d019e335866d0126085402786110aae0c6c226406387fa0da41b281e9070e50ac324864b295a018c3fd84e10b56567c17380cb1831018e03380632b3e30622b0c5c70ac11c66741823b1e9d17e61b2822500120054062886f0b2d01ae0268ccf034a01ac3a0456d800e029a25cc009002a15b216fc2a10971096e12d823d847a0b7a15fc7190bf20afa38cd16920de09148a04717a12a09048de470b8e164d62387c3eb08a51c1e28287038a1e1ada380c3fb024d1bfe28183688a7b130c1fe45358a6a2ae429e8ac08df31be4556845f18591be622d8469153d14d62a1853515751bd68b7849f22e91bae120824d1d21104620886eb1e32091475a46eb849e090c859412f825e3c7c1228eb68dd33c5c8588247241505261ce8148857b001c99441ab8e120af2060c0c10355051e2cc8146853b185414e455d840e1572328c2051071181e000800312a90e6e0f388d485930e6c16442198c0e08620a4c7ab02910c7e103831e88ef001c9db40d988ee03644444565980a30442b28c0e8adb0f8c32b4465961a57fc533846516d11246259849089473cc47d584a31f49036623680d888df2b3c1b98ad881af035c237429d853a51421a2c3450ada))) (q (ReplayFast.packedGroup 6 0x1d8a160c04f0581052e027814a87e7013c43c4131809e04c21f4c04f10090f5e02786fa878b013c1e241ed809e07b21e8c04f0fd905a602781688793013c45543c1809e12b21dfc04f0c650ebe0278568874f013c2b1415b809e056a1cfc04f0a5d0e7602784008737013c1e4436d809e0db20e9c04f03a5070602781c082ef013c0bb40f5809e03d2054c04f0151021602780848733013c4404395809e22a20b3c2f90491048e0b3812287030b2c1668a6d00062e521bfd4ad1e3a00121bbc6bb0d9e015a1b7c04f0a190d8e02783950e861c2a1a2c54700c50cde99a805f0e2d0c460f9858e8277013c30a813a859314c477486990952129474a8edb07ea012413d8056856b1d7c39383ae855f3f1c74f42ab8086007407783be852f19cc152427d8b6e1a7415a423b809e1dca11ac043003a2fbc077d2990087413c021823b046a4f4421b80ee846b010c8278235049a08cc99690ec846b010c827827d046a4cb4762427da09e4cb4783423b8476010c827827d046a0834740427da09e0834745423b8086413c10692ec8087413c11d8043041a3db2021c23b0086413c99692eb27a210dc8bb423b8086413c11d827d041a3d3a13ec043209e4cb4975823b086e4f4486b40d58d0e2212021c0d51dce3b94827827d00861c6499684371db509f6928904e84f7059425942738692492212fc25f23ea106c906409fa9b6027c13942398c92536c14b422f869a1f0a05dc6c10e7102e633c914080bb083400180bb00ba0c4405e829d017221140d3c04f045d02ee02e80b9017a036c05d8e77209d017606d81a700ba145c1238239037a07442c980b7000e02fc05c9075082e1034836423981b6413c02ec04f01b6069c05b8007017e02f405c81bd038a000c1bc805d047208b483a841720d90176003805c8473013c0df840d012208be286852083d30ff429e9448809f08e4027932d03d1013e6a0804f04f608bc6e4427b87ea07a613d81e91b5e09f466882af033a341417d957d1ba109f6227827b085636fa0f4c1e90c8609ec22781e9253209f4051856683d309ec64881e90476013a13ec06304f909ee0f48235009d07a611c81e91a0a0b2413d8e171ba20bec1558dae84f736ac68282ab05da36ba0f4c2c9033a07a4668827b1b9a0f042278435083e370c6dd83178eba1b4213dc44f059207a40ce827a83d30f040ce85ed0f061df43c4839903d10b266e48239809e08541cf839904710abe661819d055e33ec17c8cf6855f159c1b142ab873a0e6438a8360853713643e841558c86055207ec00305c20ddc1b780fd12450a0e3ce83a684e30fcc001845e83a3163c9b4414f83a2053a08ac1db0229097e214845a839b1e240e6408f8376023a094c1290975058618b856f02c1080e00185e883db080c1cd41c7a50a0aba0d4c3d70ec5052e0f38270827f17147aa4011991e0042047c1cb09cd01de0a58673066e05943dc814b0cea19141ff925d00ee0fd423a4077827e0e6403b814b03de1d6c19b815907ea023c0d4413f80ee494c1c4814b0f7230240f780030cea49e492e83ff1c4a029a03bc7bb0bfa083c38383f502961ee433a8337027e059403b413f80060cdc20e850b09f630241bb814b0f7219d432294df24ba49e419b81ef0732000c0ac81650a0e2edc1ff813f0cd20a6c2b98f5504be00541c382e08297052c19b87b909de19da0a5c66b27a21eec1c687b91812413c0f7839902960884256815f86fe16720a5cc09209e0a0c19b800309d503de2df860f0792057c94680030cd6071c000806307a2052c1fd83ef111a049c1f480f70591071e2df860f000619ac000801d00c60f4409381c71cce11320afc5bf0c1e057c94680030cd600041e88063003a19ac0f683ef01ee11320afc5bf0c1e00d40b1816502a6057c1a28635038f0f242df80010b4219ac093843b07a2071c9809517055503761c0846701b9128e251860d049212747d3460d893612a4797460b9f8a182c7e5849d2175182e24d84a91f8517e617c91408bdb190c95845e98c6e17a41c594308bd318dc871838b0fc5179627785d98e2a17622dac5c91acd16ce349906e846308c473e4249a05a092481e85b308524062124c2491f963fb411f82410b6909262e585b32032092498f8f37083e18d430790228b670fd42d945d7a5261c922d9c5b307ee3a8a2d9cfed049a40ea124c5b320320fd412486728b67092481e8429205909267f685b31d460934124903b09de40322dacea307f640ea2d9c3fb20764a647e582411fd916c601c92708b4b49ac18f8e4e8b330fa441e41c78e56071c21d87dd0a550f060278215073a0e641fd83f50782049a1b8d47900c509be1b8826f1721163e05e84f68aff1edc9b5456ba2623f7c17a9158829f025c0a7445f94be117c2348b6884e7114414e8452819715fc065931f0b9215ac32180032a8212d437b87f527722014139904e8b0f00d435d4567833a330a065c50309da15ac2bf803501961d4c3a383690c860ff42b3929a8aff15ac01a931f0d7515ae00185030bb10cd630783348abf20340a1443f8efe1ddc145827286831d5c25f87992b3e33a4305843f0b8e155c1a0455d8afe55a21a8caa906a207ea2abc60d0fdd0fa6b0183e90899148e29190852276155c120918e8aaf44ec1fd8ef30a4608fc8424523a65a460c2918f75263e) (q (ReplayFast.packedGroup 6 0x2c9b785b881ef18bc00180010c1e0fa436987470eba19dc1fa80f6835f171c18741ad870e0c1c52d41a9862616720c5c4b105350626261872e83035674ac5838b0e05032e0659478824b119c918411f817e052c23d4115803e120c26a40fd86fe179c25c40e18e161d3c1b140819dfe3be42188e84804b01240d083f50a1e125cad283f7009200941c6875b0eba0202050c2e12b1a0b8a040c0350ce62fe416180350ce62fe41b080a70626010a03dc7d9031101261fa80b100f6009424b95a50a1607940508049034a13ec0e281810a1e0fac227862508a60204ac381e90eb21d3c1ce810d0b66142c01a8296810302041388007075d028605080b183ca00d408984948143009424b872f26de17240ff82d70b1a124c1f584970a16079401a80010cae0a94040839f09ca08c4050407b804a125c28581e5006a000401f83ed07f201ec9b787410e5e16342e48113007607fc249865704620b5c050402587ee0092050c2a50cdd00961fa84970a16156c0f280250c6e56a40d2818100ee0e3a012c497014202c408981170902162c1028013004902c60508e67092e142c2ad81e5006a069427d81c5030205d4287844f0e1e2ff414b80808143125c285855b03ca028405881a507d61892058c0a1092e12042c58585245e0f42050c4970a16156c0f28035000202c40d28113022e028404280c3092e56947aa84970ab609bc13886e8816306340e284970a16156cad284fb0a1e113c38786b701020a0413840a3814614240388a7707062f12052d4ad0555028e0388a77014607640f080b115c9028e0518ba7014a038403b8ae481e30fbc1fa82390e010386070807114ee03c45e080fd178a01d49ea87e9116204549e98bca822b062c5e440fdad0203c60388a7701fa21ec3f2807501e103f65e484f3178a01c453b84690be503c62798bc501e203845e4807114ee1e7ca7681b308ba505a078c13d014a028c5d387b901c22f240388a7709e62f14a768bcd08c6047c5cc8bb50dc619241ef81ad188e06a4082832b047250aa051c0e1179201c453b83a103be1e840788bc50a162b9453e83ab00ea20ac3f293d5014503c607880e12b5503c6038846914ed03865e480e1069a2b92070cbc901c20d1c5d340e180ee0292058c50b178902965e38bc9014a2b941a68ae501622f140388a771aae21f444c887b115a11b422e8bc90be20a0c06bc76f0b7902c60388a77179213cc3eb8bc0814b142c5e28bc9178e17c40388a7708da07841a58acd09f62f02051c4f3178101c608a8021006a01c407082910162035c5e280a5006a2c3c1a7800301fa104c41487f918a2189c05e864329b619541f083e308f6028c05581ed050a094c15440d780e20084233800301fa42b2058c0350042045403880e10c86000c07e81e7016218a407893f301ad03c61a784cb161d035e14887a518464e5c417863f10fe15e461640b181e21ea408a807101c2190c07180ab03ce000c058846701ba2f1405f865529b612e4ae883e1073207b46cb80d681e300d4010811500e20384148800301fa0e8429b81c701e214442a9846701ba57445e240f1891e313a070d3d30c8607cc07180030c6e01740734071822a000c01080fd178e01c400193d3006a2c441a781db074620a43fc80bd0c8607cc07080a30a521462038c003004200d4588834f01fa31341b98003189a2f1c010803516220d3c08a80fd016201c462a854326fd01c6001803516220d3c07e807117d603c4ae880dc81e3000c62692851056218c622940507a6536c06e4071806a01c436c85de80e300d40018b11069e03f46269285104e206c41588630fca01c406e407384360f92038c03500062c441a781db1426284432a95d129b631141e983e1024a06bca8e93d509ae134c629807100e61b2436680f103a6233c2d487290e4e2ffc6258de527dd0a460f181db161d04560108b2d0622000c5bb87a5006a2b4c08a882f10fe2dd40018b7708ce50ba07ec007059a2dda052c2c7185900861e380a5006a10d435d8021052210d4155803501fa0f1c35d836506262f240018bc70be2160c22ec007165910d601a801d05220f1c0018bc7014a07c40738ba1017e0de45da845d02390f1e1e392bf01bd0f1e14881cf01dd03f614880a50f6a000c5e381f1165a001c10592a5071a0e1c5cc80fd17962e7416a862729290af61df83c8852302940f8858e814b2e9c1e38b57006a000c60880a5000e0a4460781dd08ce18a415e95d10ac90a460038c13000630449e986b7182a1a743138290878f0f1c2848c0e878f2d5c27c82bd800630443148467006a02940ee856f000e303409282bd0aca1dbc1e394da843308643d5841a875f1a8c1d78fe509360922162c541058a09241788522858b0bcc16242818c16128c13a82810869050e0a1907a886b3f5c893849d22490ebe351849d095245c2164c2c91dc5070e0ea88370051055e3ac843482ab070c0ab83ae809f013c0aa40f7809e03da07ec04f01f9116e02794ee88b3013c2af4143809e050a227c04f09bd0d060278340889b013c2924025809e009221dc04f08b1026e027809a8203013c0804199809e0662011c04f004510d60278560883f013c2ff40af809e02ba20ec04f0af506a602781a8826b013c09a441b809e193a047c04f011d105e02784e886f3013c1bc4401809e) (ReplayFast.packedGroup 6 0xe2c0ca81a103fe00947aa80590876044c08b815109ca030202cc35f06d2233c3d4814306320332012c00b001a0e3401281190dfd009600581a103fe0034016838d004a2fe42a583a50ce1009600581a121fa06540068067065a4dcc0168001071a4f4c0128b7516ae29849da88270ffa206c05681f700ea2b4c21d8113022e054427280c301462d94113821506565262012c00b034207fc1c5800d26e600b41c693d3004a299c45287a92ba604d439387650a662992012c00b001a019c0d0937305920e2c0ce838d114a07fc9b987a9056a04d412a80d10cdd0036005819d005a0e340d0800d004a1ea42a5808b2292451421c8f60804b00341c6805d071a00b4005819d0716068487e81ff026a00949b980590226045c136806e80b34dcc00e832500530fd402b4025831a06840ca92fd029e03d41e895790205003600581a121fa06340ca838b033a4dcc0168001071a001c7aa870525fa003409083f52871003626a8be5025a19f40d880c508f9002e0059253004a001c161800b071a0e5c282800b24a60094003800d00521d741fa81c31ea900a600681e50016494c012838b005a06941fa817f00c63d5483d829508e249dc290400d804a002c929838b001a54f40168371034609dc1fa812b084e02da006c1a3005a002c012838b071a001c1b881ff0e2a3004929852106c2100c35f85bf03fe016c151400b804a001c1c5838d00521ddc3bc87a90ea61d54005800d014d012e02580f2801b0e341c5802500521ddc3bc87a90ea61d54005800705860e3401280290ef21ea43a9838b0eee1d54005800d00b2178415540598546042c00382c2801b00340cb838d0716009401487770ef21ea43a987550016001ca9e84030b36029c16082990555012e26a93fd17c900360148753004a001c1c6838b0eee1de43d48755001604fc29c839105f61c141b481e5034a071404d80a68017001c1069251041e002c006858b0b1a09ac173823700ca0bec02c8369057207940e785d1034900a601280070156028499693d124a2083c005858b00961544014404b81424944006838b041e1634173800b0b1609ac2c4800927a202ac0258025000e00b49e98ccf03fe43f4338832b04464e3c15283dc8143012c0128007014102ae012800700960834050c2ab00b7029c18982c280970094003838d00964f4435782c28097012c01281ff0346154400380a1000e029c7aa861500b5012e012800707160e9c02580ab0e92032c066831d000e3d5499681d4819b1dfc133814f054d032e01287db0ad902ae1c58025000e0e9c025875f0346154405380a1a65a4944107800b0b1600a6207802880970e9c00393d1014d00961c5802d00020e340128bf914e604342a5804b09161d1c20f83e9107a23042f583b880970094016838d17f20434539838b0002012c5fc854b07fd02361658a668097107c2cc4025871600b41c693d30156009405393d124a2083c929800b0b1609ac0258b5d14ba0aac0e787c1271e143c5af8b5506d62b3a025c0a7041e162c928800b04d6029c92993d106860aac0e787c1271e143c23285a306e611bc0668b6900ea012a012c0ab07160e349438d97011a125c8f683af265a068c16180a1004a1b6418a831306460aaa046c0ab071a02342818b56811b4f4c1c6802d07160b4c9438d97019602ac0ef80db104e206c05685590b860d0c04687150766191c996863081b70d0c1d140cb94ba299c52d8a65183a4ed2055c0db27a6032c0558b7481b70e2c24b80db250e029c9969251041e503c006858d0dc9036e1c68d9723da0ebc99681a3058600941b440cb871a032c0558b5681970e3401693d3276a209c40d80ab015a029c9e8925301de073c3e08122815b0e2c5a582d3250e4a0c6cb8b7281570e341c5808b0ab215dc046c2c304564cb430b405d82f6143c04540538c120cbcaac402d81be056c1c68485005a0174029819d265a0c2a029c02d015a0622016c05d019602ac0b4914f005a456c20594f10aa20b448b5402d80ba032c07280ad0006037435881c502b60e2c0b480db02e2067488681fd1dbe453c05e81cb011a00b4082913300a6084c837405385e23f8a016cfe3005a0ed40759165020e1284109906f08f20bdc41a91410f7a178402990d282e305c40ce8fe282e345b417e820d20dd05a60ad838d0909056e07280bd071654f2073c55706dd03960f384f681bb4f4c2cf85910402111c9548635034652bc239894d12a254444a140cb83ce0f9a02ec1e707ce4f4c0f380df0c8609c4073800700ba4f4c0f380df00060e2c3ac875d01ca0ac40ce80cb014e503c94382c1099e02fc06e40e583ce4c7c10e80e481ef001c1e7404d82d2000c02685b10c1e024c07b800107e215740c1815b28be101c22b81bd034a1b2ca8b942b071d056e307800301ee103402685b107e215740c181690132056c1dd4169809a183c23f809319d2066c1b6801d02d202640648223055501362da860f0c72024c674959f01ee0ff40018063024e01a42e5860f035e210c19994b52856576411182252c1e5234ae8938f04c20dec733837505764ff4288804d0a56367426a82c4809b068c260804c81ef183c07b85b5035e18e42e5800300c604340d082c281ef183c32492a90b6a05c2048c60f00060004317875d01ee0434324865b081202441c292a912b2)))) (q (q (ReplayFast.packedGroup 6 0x1561e48055043d016e047810d02f2023c1ac805a811f14240a0801d000e1ed4a83929f037a04342438e7d08ca18dc927889b0479016e25a810d0562176415582210dda016c1a2408b88820132042c7b7000600040c2867280ff178c2df831e80cf12fc0dc406589de03c202dc203277101668b4824f1dbd014ea4583688037007400d81ef253e1ebc0a0935a8037014c00e814100ee0ec4033801b00b20dd49c780648037007403380530282006c02cd29900b1006e00e81ef253e1de43e5805305c60b842ca859b003608944264053803a07bc94f87af00b6014a033c01d00ee007401a92991cfa0b0a032c01d006a4a640eb405b8e0e0072029c01d03de4a7c3bb93fd27d61ebc0a0807700ca016c282805280b700740f7929f0eee4ff43bc82db088a01fc2cb4053803a01dc0a081ef253e1ebc3bb93eb27fa019401a83b1250e014ca4683f700b5019600e803527ca58c42c482c304fa16dc1a5833680b730fc06c834b0e95014e0f7929f0f5e0504029868b2ac6040435b805924a61f6c155405985860b1400384a680a707bc94f87af02821adc94c80ce809706448a04049971a42b45af40339d0e3c3c0698edc805f0bdc0b3402d84be1082011c23f04663eca00fc28b0445002e00f808b00160e3401195bf0d75008e00580990eb61d0c3a785c10e120e6c1fa860300ca19d200fc5050132002c0168001071a008c0868bf90a96122c10c86ef003d008e024800b005a008c1c58df92b0d008e024800b005a00041c58023005e100c2c9858b0c2a074ca35402f8046012404d81e50132022c005838d0e9e1d0c0c78033005e1532019c32d00ba143c025402f8a1e056402c402380160e2c02480230156100a011c7850efe012404c800b005a000401780230b9a4dc430e85dc804701240d1800b0d06008c04d81e5005a014c047809702dd00be024818f0346002c3418023013607941c6850f039a0d8435c85ab0b9a014c05887d080470e2c02481e500160e340118687006600bc28783612a7e04b43a78743031e028c02cc05b057100ce0058687005a000497e8403295e164c2c5861528d6123436b81d2805f026c045838d005e0cc42a6402f8016008c343838d0136079404c808b005a4f4c28793fd24d6558c99e86e12a7e1e141f993e505ae03240194023871a0e2c024809b03ca022c005812900461534198850f27fa558c99e86e128d61e1401c93e50806165a011c00b0e1a0e3402481e500160d840968131038a008c0e687770efe1e1400f82aa8047071401782b900460a7c03340498136079404c808b00161a5c1c693d300b202842a78085030605f4054958700ce04340748f5500ba15340248b4b16e62d5c5ba9285104e206ca538b3d06b62de408884fb16e10126005809b00b20794050808502fa02a4033810d0eb6060c356804900a502a6005875b013601640f280a10a9e026404580a91eaa11c4055c13b28d502a600581e50d06026c02c80a10a9e0b04016838d0eee02643bf8785003e19c45fc808b00ba153437e836101470c6c15540a1838a1d6c0d2409b82a6045c08981e5001606740c0809b0716042404c808b00161a5c0168001071a4f4c3a7874300ce063402d863d021a03a404282a106563d54061805d01422ca45a48443167102860508a6706722f0c59840a1a50a20ac40783010606028416a8b27042e296a050d285104e1ff43d38b3b14b22c9423180b5045a22d204dc1170016054c08981e50eee1dfc3c2801f031a02142728417055502663ac800a80f701ec20b4097807208ea045d469001501be18d80678e9e1d0c0544065821a006202cc75b199d00ce06c80b70245007e0e0841a803300648b582dd22e5006600c914f085a454a00cc42905a100368ac842922d9002e006800b2c6a003400c802d00c5006600c838d00ba007c006800b005a000402c803317f229cc086854b0c5e18b408d80c9018a56a404c803b028a049c3a2839480670034005803300b30674005401f8016067400f800d001600b4012d63500c5007e00c838d00ba0e34016801f004a00340058033ac6a1012012cbf9272229ca00fc38b001a184400c800b071a05d4ad892fd00360f44abc817b0a3e15640a24019801a002c9b9838d004a00641c5819d032a06343a9874707d204d400f808509c60f4401995b110460c8422c4033851e493c20b84e0803f0e2c00c800b001a1d4c09a819d004a4dcc1c681cb00660a3c08a8113003d00ce04b95b0803f072c1c58019001600343a981350e8e06340d08195004a001c1c68115022e04642728417267a0cc45f284fd080256a40b54019801a0094003800b26e600b4000838d0e6e0e2c0ce81950342063402c80f5010a007c096801d2af2019414780f706ba135401986e7017619ec00c84a50849019600e93731c62064a00fc00726e6528403783d1003d0166005818d032a06743c087790f0a00940069373005a00041c681cb053a016c1478329003e2f9408981170242030c16f402580160e3401287850ef21e041c5819d032a06840c680590396016c0b2829d03961e149b9835f06d20cac07c8e75250e19ec37380f7000e1cdcabc835d02d600cc00c405b8612105a02cc00b032a10ec07a800d001600b4abc8062804b0e34012836906be003436c83e8804b0594005400d80164dcc1c6819d001a) (q (ReplayFast.packedGroup 6 0xff48a784ab094245b48b280d5031645040828032808717bc02c9140807b4cb42dc403ba2da494c174403385da44ca013d141007a084c01d402587b20092010c00b00bd004e02284bd095e0fac1fa83cd0796004c97b8c470c920714010855d0ce50086a2f80030002061c92a85d719d2539a009c3eb095e12f402283f5008601141fa86730052130c25784c5097a001402283f707ea13fc281850500260f2c01080330f564cb40018001004e0aac42183330d7606a434a403380060004acf865b04e255a430f8aa9285605840fd8c1f00b614d40198f711e560bf423b403381a2108c019402180060004010939080b73dac20c915e80270f2c339954b0f56211ca66943100261ca400f82aa808b0fac02284ff054a014401486dd013e4cb47aa4051866a46cc228404580520fdc07140438ce60ccc293852b038a4bdc3ee402987ee00a201dc2fb22d900a66c38029006f00ec2c4803707ea0aac0f381d0807700dc0228189265a00d41fa9225098a140c3188364806f00dc0228197047500de1fa8037244a1624ad982aa806f0564022818907ea13b40ce932d008a02bc18a8319067500860e28570802b400c0108ffd07ea0052011c00b0c6d005601080151ff900862158f2d084e068c8034015802a0fdc74c4015802a402c801842d0862401c0d18f2c802b402480182471f723fec803842f082a3cb40289000800b00dc00a8005000e016c1678659061a39f407f8037021a008452381ef001629b40118a5906ae5304096803b08fa558a011c0070359008602d8005000e0b3c010800b14d900860028021000e016c1678a670cb20c341a585f10d3a119c26d40058042016c01b8007006a001431180432bae0adc5988b350de62cda002c02100b600dc086800700c2008c15b8b31039e016c15b94ad006a007401b81f1021a001c5d0800506f22cac23094a28047043401b8061006a016c00e803703e200840868007056e08d45989253036e2cac230811c804300dc08683b10042008c035806180c21fc2035c02100b60b3c003850b148d018601a93b9017a03ea011c05b0cb239f401a95d6804313fc010805b0cb2008c18686a10145008e09e801d00b60adc038810f004600dc02d948b0342037c047931f1fed008e01b81f524a6522c38881a117420de4011402180b60adc32c80370742018427f80210145018609e80370762016c32c810d092e043c03080e10d6e0d94037823480c30924b3f803680b700dc1c3805b006e1ee408682d9002a01dc1b2800b0a2a19d202dc037000e002c00a8b93169e2e543ca805b065a0184534806b060e2d0c1ab8adb00ea076479a8b7f09e62e346f8805480d7002c0038b95002a1a745c940618016001c5ca8037002a2e4c06f869d000e00d456d832d00162e545c980372be240d45c6405b800e002c5ca8037002a2e4c1d88b8d06961a7402d80352be22b6a02dc007169e002c5ca8037002a2e4c1838b430d3a0d2c303810d1cfa29a4a60805b00763fe4a34935900ad00ee01d801a80b700dc1d8819d041a006c73e8037002a001ca46846504b6528c08e93350bc634242e08c7c80ab13b45bb4043806a00749578037806e000c01a801d259a4d5a01bcbf9000e00dc02183ff0f6e117c5fc80430ce61ecc539404397f229cc27a804300aa152c42386d5073501566748043806e2fe453984f5021a001c021814900aa0fd42da857f08aa117a02ac06300b5010e5fc804300c601843368054808729cc5fc810d00fa184402183f50b92216a030cbf9006e29cc2bf80070bb6117a02dcbf900aa1edc336854b006e29cc003853b2b3e09c4045845480ab002c5fc810d0cee48f4021803714e613d4003809319d2567c308860f0a5a4e3c03e83f5037a117c2d2857d0a1613fc1a085bb075216046fc819d04f1010e5fc8a7309ea0434a5a85fb0bea039caf5403797f2043402a8179006e0da402a403780aa0cb402185ef17f2001c01b83ff0a961edc0308b6116c629745ae81e1159a09a402d8b5880c3001c1658381011a29ac0f18acd04d2298c02dc4f10751015602183fb047a494c021cbf90ce6010c00e805480872fe43398037801600dc0218055a7a2528a021d59f19d22fe4539810d000e00042df866d0ca214b42ab848900fa07140de80c500f60f6c03f925300ba0f5c1de403787f6043453987cb28ca33a45fc94b500d6058c63e80cf071e34241ba928e802300440a0801d00861c540a0801d04c6010a008c7b526960e1c1d687db002a1ed400880370e1a029a01bc70d075a1ed400a8141031a0efc112801d0fb6113400883d507820674108923b0aea0bcc33f906b076e00dc27c83c4806f41cc2d685d50512002c00e923720aa097467490fa802b1ed40a0801d002a015415588d30fb6015c91d810d075a016c01b8221078210fc2c981c50139016e030838900b64e3c110815f0781016e30d862106fa0af202ac10d0e2a00543da929f037a53e200ac09b0e2a1ed402d81f10282007404d83590556112402a8099002a0674172870d0c31016e3da805b01360d6405080990282007400385090e2a1194a5140a3800e496a050c601028e4d5411082aa813702640a0801d0f6a541c1d88d83047a18041524099a4a60aaca3482650fb5025e04b802f0aa9025e7568ce11d21008e0118e9104523a4a047c6eb055d) (ReplayFast.packedGroup 6 0x1dbc0e440538016000a028c5f10b79011e00280290346002400c40238046011a027c0230b61013601181988097008ca63404980462982022c02314d900fe0118a66807b008c523403194d6008e01880050012037c0d180228063007c12b8586804700a400c40018002008c0184037898600f2009c01f000219ca001c6370003009400080090086000c01f80132b4a015a001c003000a00da001c0010c92311c03286770f560132000c0450016000c000800900864f4402583ef07d633a40938069269248ec54c926b0092147c07c8376809300249e88049000a0b0a025c043008a00241f5804a8093011400480430092130c025d669024d0126005959f1ae101161f8800b00120fac093804d018d00fe02183fc806318dc01882a507d60142018c5c90f5a13fc28486f702ae00c2019c04b2a1100c601483f7008a012401883f5001200fc208803308323bdc75982451e210126024800900520fdc00995a507ea04bc217803e809301141fb80291e2e3a2421180331e1d01162e492db001200a4b1a83f700920fd401f804f00520124029963508320114019c5c90065014e0048f41211a10bc20c908f21161d742da404fa16e423417d8fc080930fd4004820901d9011685782fb1f7d00fe02284dc803f001402a40118f6a4d2c1ac8010801300fc02780090092522c1fa85c9003d0026027803f00920fd42e48009003f1d740424009809e00fc02494330376142c28483670f6e13fc1fa884306664dac36d801f0012017a027c03f0a12142c9398052807f00fc012401180220d7a01fc5e500c6008c024803f0f26013c0528058807f01242e48067007e00cc00582ab018e0182033c0490026017a031c04300c6012442387bf0b6a1154030c0490b6a00142e4932d04e2552c10880610ca5018e0118049066a1812030c049000a09d42e4800f00661064885405fa69e012202dc0051d2a3b5c17a82f11dd251a4754405587ea015401bc3f5006e126400c4037806e000c1fd80e3001e0fd4011843d25522e6c0df81a6806f0fd402d927302ba000401b860f0346021a02dc00f07ea10f417f92a9033e4aec2cd805b054a13fc2a487670a3a04ca02dc00f07ea10f43ef82ff17360dbc954859b0b164aec04a819f0e6219d420e87b906a20a4c03386f9036a147202ac05500b6068c17f405b80ca49ca02ac019029a019494640498046018a022c1eb048a090c745403584e60024333402b80b601145c9804916be1ed4015832d269500ae02a803515b601145c9805f16ee043c0158b7f2b2a3a3a02fc0452b0101560228055172501260228b9300162e5402480558a8a150c2808b76809301145c98005264a3a3a022c02b16fe00d456d8005008a2e340248b5f0a2656ba024c045171a4f4c5ca805500921514ad74055806a0d3456d4049808a2e349e98b9500562dfc3628387169e1a7438e86bc808b016c3cf803515b600ac5bf851b10f622b4117403580be011401a86de808b142c00280490a0a2ddc2858b8d070e0e345a79385172900aeb1684f300561b740158a6909f22e4c2798b8d03ba00142f9887d0c760d5403a949129c500ae02a8b5f09f213cc303864300c24abc015806b017e047c07e8044805704f4015406b89e609c2030c64300aa2d7c27c8b9309e62e340028607027201ac2f988770ffa213c038806116d601bc59980bd00e6052a038c643000a49f4599806f08f62daa037d409271a0f4c10a8cd50b560e1c943406b89e604e4138806182e60f7c312845a80ab13cc27c8b93171a0d4cab3853f00a9017e2858b8c80b7002c5ca405980520ff2025d0fb049a090475d404783760552022c13707c9010e3239465000a010c00e81630585010e00e85c70a1e14143ac84b68083004c007403d8b9a020a01dc2fb05f23f22011c003004500de2fb82b28067183c31c86350ea60242015cb8d00562e4a013c2f11d290096002800f8066003c8b684c3004a12fc2dc931f00310096019800f22da131c26184bf20de012c3868026801f00cc007906f004a13143324025801e41bc34b865f004a41bc17c9141229e06747b380e300c60c12007c697004a00dc007916900763f8c012800f26fa45a201bc0250066131425e8697017200dc01e40338066010c837865f004a010c2d3804300660ab40198043008a178c020820707ea0bfc2dc80870b7e183c2d0868d0d2205dc18b4041a0de45b402085d30bf10116012811c80870094022800f22d2010c30f92bf05fd010e0218fe32ada45aa022c043002e3f8a021c033007600948b495a5001d00ce0198fe3099a4b9c02192e7228206ac344913305d64db48374043804a45a400782be806700cc38485c107ea54fc021868922660bb48a0957d1a7e16e2019c109004a45a4022800f00660afa022c5cd2b4a010e084906f0d020bc48a0808322650096323802480671c346f48027a29e41bc7f1916705e244cc34492e3086645aa012c0251fc60fec01382be804b058c00e400fa29e3b7c2f783fd006622f4021883510b200947f1800f0d2e0f742f792c10555003e8a7916d001e12fcabe803c801f45b406a91650b5e132433d800f09a237a406a9165008a04f40fc40458e1a1444a4595be804b010c00581a1004a0062019c5ef07fa453c0198fe3008e4db48b6849f22ca09ec248913322da0bbc8a040338bde))) (q (ReplayFast.packedGroup 5 0x3639b869d001a51a40208014801f00cc002801308da003a009c0090066001c009805300020d5c1968141000a2e3c5a085f1008622cc3f98027042a007c15540018012001c0148141000a006c04484a7004208340004013803a004c025800500464dcc002805b004600d492982aa802700cc0038011067a0014029801f007201e4009401180220022009c0750031002600980050012494c0154013800a00249e8820d000e01740004009803e001400a8007002601740108009005a009200ac01520e5009e00a8250804700547544021802a419a00bd077002b00a400f8015047e090400b4015803e0054011820900420f54123802680430054104801f0b05005e00a80231ddd005600a83f50046082402b8015006e00a400a83f500460824002827f048e02ca00ac029002a005c3868021003e0d241554017803e008c0324015802e011c0298209002a033c10484290075005e026802f0012001400b806700bd01361048005064d00be0118209012e08fc1614015841200bc00a8bf68093012423385f310f6049445680d6809701d4026404983c2077401e4029800a014c0ce804a80074f4c0148003000a012a014d035009200a4284850b09fe001c9e981a3033a16ec35b80470b9d012628484f309fe4f4c0038b7916e22d5c5bd8d4500910006000937a807700ec8498015237d0136019803d08d6009201ec0070079010e363833f00a100e600e80588067001c009402d8cc6018a011c6470086008c1fb83fb0d0a526c125804a80470fdc0118053009e068c016402387ee014c0118647051a0074287850b069600ca011c0390046013200cc01315ba2b642f881e100a9001e005800300c200a403081a3000e0062030c0070097000417f402b809600ac1558035265a4dcca34856a8097002403080168057002400b800f00020a1c015820b0012005c007865d002500ae0008009002e003c21491548027004c015404180264d62019c0130095000601980170002003a019c03307ea00a402083f70421019e17e800c80cb082402b40638cba005a020c0412b49017e21b8f2a801b017c00693d1002d017e1618009002e003602f800c80c310a4007405f87ea4cb41fb862a806710c40074017802e3b9c1fb8061033a0bfa00bc0610066005c02f4033803e01b4019406180be4cb483a80611fd60bf41c9803722f501860308ee72292093c00f917680c300747f5816d07f6112c030953522f5018600e816d05f6452202fc2ff0346006201dc02f0076431a00ac2fd0029016677c80591dea0004014808080b301640298efe80b30f0c02c8ef50866068c77d40598c3e096202ac74d283a) (q (ReplayFast.packedGroup 1 0xcc0088005028200c42f88001001a002c02240018022014c00040118066001c007803f007a004401880050be20d54024400d8d3a00349b992e7002d) (ReplayFast.packedGroup 0 0xc00780070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38765 : (runProg 6 (evenMask 217) (s38765,get4 s38765 0) p38765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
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
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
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
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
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
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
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
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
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
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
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
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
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
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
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
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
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
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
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
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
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
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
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
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h38 h78 h84 h86 h88 h90 h94 h100 h102 h104 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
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
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38765 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3539,Z7110,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4644,Z7815,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1873 38),Z5694,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u100 Z2690 100),Z6535,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u100 Z185 100),Z3763,Z7224,(R u100 Z185 100)⟩,⟨Z1095,Z4811,Z1095,Z1095⟩,⟨Z2109,Z5947,Z2109,Z2109⟩,⟨(R u49 Z2932 49),Z6715,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4040,Z7395,(R u65 Z449 65)⟩,⟨(R (R u26 Z1311 26) u30 30),Z5010,(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R u108 Z2280 108),Z6106,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3106,Z6828,Z3106,Z3106⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4354,Z7577,(R u79 (R u78 Z647 78) 79)⟩,⟨Z1490,(R Z5406 u86 86),Z1490,Z1490⟩,⟨(R u49 Z2515 49),Z6242,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),Z6980,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,Z7148,(R u65 Z31 65)⟩,⟨(R Z965 u84 84),Z4684,Z7852,(R Z965 u84 84)⟩,⟨(R u38 Z1932 38),Z5747,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u38 Z2761 38),Z6567,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z244,Z3842,Z7255,Z244⟩,⟨(R Z1176 u88 88),Z4877,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2145,Z5992,Z2145,Z2145⟩,⟨(R u26 Z2981 26),Z6746,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u15 Z513 15),Z4098,Z7466,(R u15 Z513 15)⟩,⟨Z1387,Z5054,Z1387,Z1387⟩,⟨Z2330,(R Z6144 u104 104),Z2330,Z2330⟩,⟨(R u63 Z3140 63),Z6881,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u94 (R u78 Z716 78) 94),Z4454,Z7658,(R u94 (R u78 Z716 78) 94)⟩,⟨Z1606,Z5451,Z1606,Z1606⟩,⟨(R u113 Z2537 113),(R Z6296 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3271 63),(R Z7020 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R Z7174 u88 88),(R u65 Z66 65)⟩,⟨(R u20 Z983 20),Z4726,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1978,Z5838,Z1978,Z1978⟩,⟨(R u63 Z2815 63),Z6619,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3878,Z7289,(R u79 Z340 79)⟩,⟨(R u20 Z1194 20),Z4900,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u108 Z2175 108),Z6028,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3019 63),Z6766,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z576,(R Z4272 u86 86),(R (R Z7505 u88 88) u104 104),Z576⟩,⟨Z1404,(R Z5348 u86 86),Z1404,Z1404⟩,⟨Z2360,(R Z6178 u88 88),Z2360,Z2360⟩,⟨(R Z3203 u30 30),Z6905,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z746 79),Z4500,Z7733,(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5488,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2569 113),(R Z6380 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3320,(R Z7046 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,Z7200,(R u65 Z126 65)⟩,⟨Z1063,(R Z4792 u86 86),Z1063,Z1063⟩,⟨Z2038,Z5859,Z2038,Z2038⟩,⟨Z2875,Z6672,Z2875,Z2875⟩⟩,⟨⟨(R Z401 u104 104),Z3998,Z7333,(R Z401 u104 104)⟩,⟨(R Z1282 u90 90),Z4955,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2224 108),Z6068,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3062 127),(R Z6800 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z605,(R Z4308 u86 86),(R Z7544 u88 88),Z605⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5371 u86 86),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6210,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),(R Z6947 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4542,Z7765,(R u15 Z767 15)⟩,⟨(R u100 Z1797 100),Z5601,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2622 113),Z6436,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3432,(R Z7087 u88 88),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3559,Z7115,(R u65 Z19 65)⟩,⟨Z864,Z4652,(R Z7822 u104 104),Z864⟩,⟨(R Z1918 u102 102),Z5728,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2719 49),Z6540,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3771,Z7229,(R u1 Z200 1)⟩,⟨Z1129,Z4834,Z1129,Z1129⟩,⟨Z2121,Z5963,Z2121,Z2121⟩,⟨(R u113 Z2947 113),(R Z6724 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z459,Z4048,(R Z7401 u88 88),Z459⟩,⟨Z1357,Z5033,Z1357,Z1357⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6118,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u108 Z3111 108),Z6846,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4362,(R Z7617 u104 104),(R u79 Z659 79)⟩,⟨(R u94 Z1530 94),(R Z5410 u86 86),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2525 113),Z6255,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),Z6997,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R Z7155 u104 104),(R u1 Z36 1)⟩,⟨(R u20 Z971 20),Z4696,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u38 Z1936 38),Z5817,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u38 Z2769 38),Z6580,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R Z268 u14 14),Z3858,Z7268,(R Z268 u14 14)⟩,⟨Z1181,Z4881,Z1181,Z1181⟩,⟨Z2155,Z5998,Z2155,Z2155⟩,⟨Z2992,(R Z6750 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z539 79),Z4108,Z7485,(R u79 Z539 79)⟩,⟨Z1392,(R Z5316 u86 86),Z1392,Z1392⟩,⟨Z2343,Z6155,Z2343,Z2343⟩,⟨(R u127 Z3154 127),Z6886,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4466,(R Z7667 u104 104),(R u15 Z727 15)⟩,⟨(R Z1630 u30 30),Z5458,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2541,Z6344,Z2541,Z2541⟩,⟨(R u127 Z3291 127),Z7032,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3671,Z7180,(R u65 Z70 65)⟩,⟨(R u20 Z987 20),Z4736,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z2015,Z5843,Z2015,Z2015⟩,⟨(R u127 Z2840 127),Z6627,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3882,(R Z7293 u88 88),(R u79 Z346 79)⟩,⟨Z1198,(R Z4937 u86 86),Z1198,Z1198⟩,⟨Z2179,Z6034,Z2179,Z2179⟩,⟨(R u63 Z3030 63),(R Z6772 u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4290 u86 86),(R Z7510 u88 88),(R Z589 u44 44)⟩,⟨(R u26 (R u20 Z1408 20) 26),(R Z5352 u86 86),(R u26 (R u20 Z1408 20) 26),(R u26 (R u20 Z1408 20) 26)⟩,⟨Z2377,Z6186,Z2377,Z2377⟩,⟨(R u94 Z3213 94),Z6914,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z750 79),Z4508,Z7744,(R u79 Z750 79)⟩,⟨(R Z1736 u36 36),Z5492,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2573 113),(R Z6390 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3327,Z7051,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R Z7205 u88 88),(R u65 Z130 65)⟩,⟨(R Z1072 u86 86),(R Z4796 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u38 Z2045 38),Z5864,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2884,Z6695,Z2884,Z2884⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4006,(R Z7355 u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1287,Z4962,Z1287,Z1287⟩,⟨Z2241,Z6086,Z2241,Z2241⟩,⟨Z3082,(R Z6805 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u108 Z609 108),Z4320,(R (R Z7549 u88 88) u104 104),(R u108 Z609 108)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5393 u86 86),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6219,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3237 63),(R Z6953 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z4550,Z7792,(R u79 (R u78 Z787 78) 79)⟩,⟨Z1817,Z5634,Z1817,Z1817⟩,⟨(R u113 Z2634 113),Z6446,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3437,(R Z7092 u88 88),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,Z7129,(R u65 Z23 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4661,(R Z7830 u104 104),(R (R Z914 u84 84) u90 90)⟩,⟨Z1923,Z5735,Z1923,Z1923⟩,⟨(R u113 Z2733 113),Z6548,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3823,Z7235,(R u65 Z225 65)⟩,⟨Z1150,Z4852,Z1150,Z1150⟩,⟨Z2133,(R Z5974 u88 88),Z2133,Z2133⟩,⟨(R u113 Z2956 113),Z6731,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z481 u14 14),Z4064,(R Z7408 u88 88),(R Z481 u14 14)⟩,⟨Z1366,Z5039,Z1366,Z1366⟩,⟨(R u108 Z2291 108),Z6130,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3115,Z6860,Z3115,Z3115⟩⟩,⟨⟨(R u78 Z706 78),Z4422,Z7632,(R u78 Z706 78)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5414 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6268 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3263 127),(R Z7009 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,Z7160,(R u1 Z41 1)⟩,⟨(R u20 Z975 20),Z4708,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u38 Z1940 38),Z5824,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2800 u102 102),Z6596,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z300,Z3863,(R Z7274 u104 104),Z300⟩,⟨Z1186,Z4887,Z1186,Z1186⟩,⟨(R u108 Z2165 108),Z6014,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3008,Z6755,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z550 79),Z4120,(R Z7491 u88 88),(R u79 Z550 79)⟩,⟨(R u26 (R u20 Z1396 20) 26),(R Z5323 u86 86),(R u26 (R u20 Z1396 20) 26),(R u26 (R u20 Z1396 20) 26)⟩,⟨Z2348,Z6163,Z2348,Z2348⟩,⟨(R u127 Z3165 127),Z6897,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4482,(R Z7672 u104 104),(R u15 Z732 15)⟩,⟨(R Z1657 u88 88),Z5462,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2545 49),(R Z6356 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3295 127),Z7036,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3682,Z7186,(R u1 Z89 1)⟩,⟨(R u20 Z992 20),Z4747,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z2024 u104 104),Z5849,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2849 127),(R Z6648 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z366,Z3886,(R Z7312 u88 88),Z366⟩,⟨Z1202,(R Z4944 u86 86),Z1202,Z1202⟩,⟨Z2189,(R Z6046 u88 88),Z2189,Z2189⟩,⟨(R u63 Z3037 63),(R Z6779 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z594,(R Z4298 u86 86),(R Z7525 u88 88),Z594⟩,⟨(R u20 Z1412 20),(R Z5361 u86 86),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u78 Z2384 78),Z6196,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3217,Z6929,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z754 79),Z4524,(R Z7750 u104 104),(R u79 Z754 79)⟩,⟨(R Z1763 u102 102),Z5499,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2577 113),(R Z6398 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3352,Z7065,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3739,(R Z7211 u88 88),(R u20 Z149 20)⟩,⟨Z1079,Z4801,Z1079,Z1079⟩,⟨Z2083,Z5879,Z2083,Z2083⟩,⟨(R Z2907 u88 88),Z6702,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u1 Z415 1),Z4024,Z7361,(R u1 Z415 1)⟩,⟨(R u26 Z1296 26),Z4980,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u108 Z2272 108),Z6092,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3094 u44 44),Z6816,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z618,Z4328,(R Z7556 u88 88),Z618⟩,⟨(R Z1470 u30 30),(R Z5397 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2475 u44 44),Z6226,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3242 63),(R Z6958 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4624,(R Z7799 u104 104),(R u79 Z792 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5639,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u20 Z2665 20),Z6460,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3467,Z7097,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3579,Z7136,(R u65 Z27 65)⟩,⟨Z935,Z4672,Z7839,Z935⟩,⟨(R u38 Z1928 38),Z5740,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2744 113),Z6559,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3829,(R Z7250 u104 104),(R u65 Z233 65)⟩,⟨Z1167,Z4856,Z1167,Z1167⟩,⟨Z2141,Z5982,Z2141,Z2141⟩,⟨Z2968,Z6736,Z2968,Z2968⟩⟩,⟨⟨(R u78 Z498 78),Z4080,(R Z7427 u104 104),(R u78 Z498 78)⟩,⟨Z1375,Z5043,Z1375,Z1375⟩,⟨Z2319,Z6136,Z2319,Z2319⟩,⟨Z3124,(R Z6866 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u78 Z712 78),Z4440,Z7648,(R u78 Z712 78)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5436,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2533 113),Z6288,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3267 63),Z7015,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,Z7170,(R u65 Z62 65)⟩,⟨(R u20 Z979 20),Z4716,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u38 Z1944 38),Z5832,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6614,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3873,Z7279,(R u79 Z328 79)⟩,⟨Z1190,Z4894,Z1190,Z1190⟩,⟨Z2170,Z6023,Z2170,Z2170⟩,⟨(R Z3015 u90 90),Z6761,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4264 u86 86),(R Z7499 u88 88),(R u79 Z557 79)⟩,⟨Z1400,(R Z5341 u86 86),Z1400,Z1400⟩,⟨(R u38 Z2353 38),Z6168,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3198,Z6901,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z742 79),Z4492,Z7684,(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5484,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),(R Z6368 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3299 127),Z7041,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3697,Z7190,(R u65 Z115 65)⟩,⟨Z1032,(R Z4786 u86 86),Z1032,Z1032⟩,⟨Z2029,Z5855,Z2029,Z2029⟩,⟨Z2859,Z6663,Z2859,Z2859⟩⟩,⟨⟨Z378,(R Z3986 u86 86),(R Z7319 u88 88),Z378⟩,⟨Z1261,(R Z4948 u86 86),Z1261,Z1261⟩,⟨(R u108 Z2217 108),Z6056,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3051 127),(R Z6794 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4304 u86 86),(R Z7530 u88 88),(R u108 Z601 108)⟩,⟨Z1427,(R Z5367 u86 86),Z1427,Z1427⟩,⟨(R u78 Z2393 78),Z6203,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨(R u94 Z3221 94),(R Z6939 u104 104),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z763 15),Z4534,Z7755,(R u15 Z763 15)⟩,⟨(R Z1787 u36 36),Z5505,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2597 49),Z6411,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3395,Z7081,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3759,Z7215,(R u100 Z174 100)⟩,⟨Z1086,Z4807,Z1086,Z1086⟩,⟨Z2104,Z5907,Z2104,Z2104⟩,⟨(R (R Z2911 u88 88) u104 104),Z6707,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z440 65),Z4032,(R Z7380 u104 104),(R u65 Z440 65)⟩,⟨(R u26 Z1303 26),Z4995,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6099,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3099,(R Z6822 u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z634 15),Z4346,(R Z7565 u88 88),(R u15 Z634 15)⟩,⟨(R u94 Z1480 94),(R Z5401 u86 86),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2479 u44 44),Z6231,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3250 127),Z6974,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4636,Z7804,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1860 100),Z5650,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2681 100),Z6478,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3528,Z7105,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3540,(R Z7111 u104 104),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4646,Z7817,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1891,Z5702,Z1891,Z1891⟩,⟨(R Z2695 u84 84),Z6536,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R Z188 u84 84),Z3764,Z7225,(R Z188 u84 84)⟩,⟨(R Z1098 u30 30),Z4812,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2110,Z5959,Z2110,Z2110⟩,⟨(R u113 Z2940 113),(R Z6717 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4042,Z7396,(R u65 Z450 65)⟩,⟨(R (R u26 Z1314 26) u30 30),Z5029,(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6108,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u108 Z3107 108),(R Z6841 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4356,Z7596,(R u79 (R u78 Z648 78) 79)⟩,⟨Z1491,(R Z5407 u86 86),Z1491,Z1491⟩,⟨(R u49 Z2516 49),Z6244,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3256 127),Z6981,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,Z7151,(R u65 Z32 65)⟩,⟨(R Z966 u84 84),Z4688,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1933 38),Z5749,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2762,Z6568,Z2762,Z2762⟩⟩,⟨⟨Z247,Z3847,Z7256,Z247⟩,⟨(R Z1177 u88 88),Z4878,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2146,Z5994,Z2146,Z2146⟩,⟨(R u26 Z2983 26),Z6747,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u15 Z518 15),Z4100,(R Z7472 u104 104),(R u15 Z518 15)⟩,⟨Z1388,Z5055,Z1388,Z1388⟩,⟨Z2338,Z6147,Z2338,Z2338⟩,⟨(R u127 Z3151 127),Z6882,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u94 (R u78 Z717 78) 94),Z4456,(R Z7660 u104 104),(R u94 (R u78 Z717 78) 94)⟩,⟨(R Z1627 u30 30),Z5452,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2538 113),Z6310,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3272 63),(R Z7021 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,Z7175,(R u65 Z67 65)⟩,⟨(R u20 Z984 20),Z4728,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1989,Z5839,Z1989,Z1989⟩,⟨(R u63 Z2826 63),Z6620,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3879,Z7290,(R u79 Z341 79)⟩,⟨(R u20 Z1195 20),Z4901,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u108 Z2176 108),Z6030,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3023 63),Z6767,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z579,(R Z4282 u86 86),(R Z7506 u88 88),Z579⟩,⟨(R u26 (R u20 Z1405 20) 26),(R Z5349 u86 86),(R u26 (R u20 Z1405 20) 26),(R u26 (R u20 Z1405 20) 26)⟩,⟨(R u38 Z2362 38),(R Z6180 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u94 Z3210 94),Z6907,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z747 79),Z4502,Z7740,(R u79 Z747 79)⟩,⟨Z1712,Z5489,Z1712,Z1712⟩,⟨(R u113 Z2570 113),(R Z6386 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3321,Z7047,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,Z7201,(R u65 Z127 65)⟩,⟨Z1064,(R Z4793 u86 86),Z1064,Z1064⟩,⟨Z2039,Z5860,Z2039,Z2039⟩,⟨Z2878,Z6691,Z2878,Z2878⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4000,Z7339,(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1283 u90 90),Z4958,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 Z2225 108),Z6071,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3063 127),(R Z6802 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4310 u86 86),(R Z7545 u88 88),(R u108 Z606 108)⟩,⟨(R Z1443 u90 90),(R Z5372 u86 86),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6211,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),(R Z6949 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4544,Z7766,(R u15 Z768 15)⟩,⟨(R u100 Z1798 100),Z5605,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2624 113),Z6438,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3433,(R (R Z7088 u88 88) u104 104),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,Z7116,(R u65 Z20 65)⟩,⟨(R u26 (R u20 Z875 20) 26),Z4656,(R Z7827 u104 104),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1919 u102 102),Z5729,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2727 113),(R Z6544 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3773,Z7230,(R u1 Z212 1)⟩,⟨Z1130,Z4836,Z1130,Z1130⟩,⟨Z2122,Z5964,Z2122,Z2122⟩,⟨(R u113 Z2952 113),Z6728,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4058 u86 86),(R Z7403 u88 88),(R u26 Z462 26)⟩,⟨Z1362,Z5036,Z1362,Z1362⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6120,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3112,Z6847,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z660 79),Z4364,Z7629,(R u79 Z660 79)⟩,⟨(R u94 (R u78 Z1536 78) 94),(R Z5411 u86 86),(R u94 (R u78 Z1536 78) 94),(R u94 (R u78 Z1536 78) 94)⟩,⟨(R u113 Z2526 113),Z6256,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3260 127),Z6998,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R Z7156 u104 104),(R u1 Z37 1)⟩,⟨(R u20 Z972 20),Z4698,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u38 Z1937 38),Z5818,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u38 Z2773 38),Z6587,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u78 Z275 78),Z3859,Z7269,(R u78 Z275 78)⟩,⟨(R u20 Z1183 20),Z4883,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2156,Z6000,Z2156,Z2156⟩,⟨Z2997,Z6751,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z543 79),Z4110,Z7486,(R u79 Z543 79)⟩,⟨Z1393,(R Z5319 u86 86),Z1393,Z1393⟩,⟨Z2344,Z6156,Z2344,Z2344⟩,⟨(R u127 Z3162 127),(R Z6887 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4468,(R Z7669 u104 104),(R u15 Z728 15)⟩,⟨Z1631,Z5459,Z1631,Z1631⟩,⟨(R u49 Z2542 49),(R Z6350 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3292 127),Z7033,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R Z7181 u104 104),(R u65 Z71 65)⟩,⟨(R u20 Z988 20),Z4738,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z2016,Z5844,Z2016,Z2016⟩,⟨(R u127 Z2841 127),(R Z6640 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z349,Z3883,(R Z7307 u88 88),Z349⟩,⟨(R u20 Z1199 20),(R Z4939 u86 86),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2180,Z6035,Z2180,Z2180⟩,⟨(R u63 Z3031 63),Z6776,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4292 u86 86),(R Z7511 u88 88),(R Z590 u44 44)⟩,⟨(R u26 (R u20 Z1409 20) 26),(R Z5356 u86 86),(R u26 (R u20 Z1409 20) 26),(R u26 (R u20 Z1409 20) 26)⟩,⟨(R u78 Z2378 78),Z6188,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3214,Z6915,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z751 79),Z4510,Z7746,(R u79 Z751 79)⟩,⟨(R u100 Z1752 100),Z5493,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2574 113),(R Z6391 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3335,Z7052,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z139,Z3735,(R Z7206 u88 88),Z139⟩,⟨(R Z1074 u86 86),(R Z4797 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u38 Z2046 38),Z5869,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2886,Z6696,Z2886,Z2886⟩⟩,⟨⟨Z406,Z4008,Z7356,Z406⟩,⟨(R u26 Z1290 26),Z4963,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u108 Z2269 108),Z6087,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3086,Z6806,Z3086,Z3086⟩⟩,⟨⟨(R u108 Z610 108),Z4322,(R (R Z7550 u88 88) u104 104),(R u108 Z610 108)⟩,⟨Z1447,(R Z5394 u86 86),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6220,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3238 63),(R Z6955 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4552,Z7793,(R u79 (R u78 Z788 78) 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5635,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2635 113),Z6448,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3445,(R Z7093 u88 88),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R Z7130 u104 104),(R u65 Z24 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z4663,(R Z7831 u104 104),(R (R Z915 u86 86) u90 90)⟩,⟨(R u38 Z1925 38),Z5736,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2738 113),Z6555,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3826,Z7236,(R u65 Z226 65)⟩,⟨Z1151,Z4853,Z1151,Z1151⟩,⟨Z2134,(R Z5976 u88 88),Z2134,Z2134⟩,⟨(R u113 Z2958 113),Z6732,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u78 Z486 78),Z4070,(R Z7409 u88 88),(R u78 Z486 78)⟩,⟨Z1369,Z5040,Z1369,Z1369⟩,⟨Z2295,Z6131,Z2295,Z2295⟩,⟨(R u108 Z3116 108),Z6861,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u94 (R u78 Z707 78) 94),Z4424,Z7644,(R u94 (R u78 Z707 78) 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5415 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),Z6272,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3264,Z7010,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,Z7162,(R u1 Z42 1)⟩,⟨(R u20 Z976 20),Z4710,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u38 Z1941 38),Z5826,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2801 u86 86),Z6599,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z308 15),Z3864,(R Z7275 u104 104),(R u15 Z308 15)⟩,⟨(R u20 Z1187 20),Z4888,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u108 Z2166 108),Z6016,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3012,Z6756,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z551 79),(R Z4254 u86 86),(R (R Z7494 u88 88) u104 104),(R u79 Z551 79)⟩,⟨(R u26 Z1397 26),(R Z5324 u86 86),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2349,Z6164,Z2349,Z2349⟩,⟨(R u127 Z3166 127),Z6898,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4484,Z7677,(R u15 Z735 15)⟩,⟨Z1659,Z5463,Z1659,Z1659⟩,⟨(R u49 Z2546 49),(R Z6362 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3296 127),Z7037,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,Z7187,(R u1 Z91 1)⟩,⟨Z1023,Z4748,Z1023,Z1023⟩,⟨(R Z2025 u104 104),Z5850,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2850 127),(R Z6652 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z369,Z3959,(R (R Z7313 u88 88) u104 104),Z369⟩,⟨Z1235,(R Z4945 u86 86),Z1235,Z1235⟩,⟨(R Z2211 u44 44),(R Z6048 u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3045 127),Z6791,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4300 u86 86),(R Z7527 u88 88),(R u108 Z595 108)⟩,⟨Z1413,(R Z5362 u86 86),Z1413,Z1413⟩,⟨Z2386,Z6199,Z2386,Z2386⟩,⟨(R u94 Z3218 94),Z6930,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z755 79),Z4528,(R Z7751 u104 104),(R u79 Z755 79)⟩,⟨Z1765,Z5502,Z1765,Z1765⟩,⟨Z2593,(R Z6400 u88 88),Z2593,Z2593⟩,⟨Z3359,Z7067,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3741,(R Z7212 u88 88),(R u20 Z155 20)⟩,⟨Z1080,Z4802,Z1080,Z1080⟩,⟨Z2084,Z5883,Z2084,Z2084⟩,⟨(R (R Z2908 u88 88) u104 104),Z6703,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z426 1),Z4026,(R Z7370 u104 104),(R u1 Z426 1)⟩,⟨(R u26 Z1297 26),Z4984,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6095,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R Z3095 u44 44),Z6817,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z630 15),Z4338,(R Z7562 u88 88),(R u15 Z630 15)⟩,⟨(R Z1471 u30 30),(R Z5398 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2476 u44 44),Z6227,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3247 63),Z6968,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4628,(R Z7800 u104 104),(R u79 Z793 79)⟩,⟨(R u100 Z1854 100),Z5640,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2668 u36 36),Z6464,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3515,Z7098,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,Z7139,(R u65 Z28 65)⟩,⟨Z960,Z4676,Z7841,Z960⟩,⟨(R u38 Z1929 38),Z5742,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2745 113),Z6562,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3830,Z7251,(R u65 Z237 65)⟩,⟨Z1168,Z4857,Z1168,Z1168⟩,⟨Z2142,Z5984,Z2142,Z2142⟩,⟨Z2977,Z6738,Z2977,Z2977⟩⟩,⟨⟨(R u78 Z503 78),Z4092,Z7432,(R u78 Z503 78)⟩,⟨Z1376,Z5046,Z1376,Z1376⟩,⟨Z2321,Z6138,Z2321,Z2321⟩,⟨(R u63 Z3127 63),(R Z6867 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u94 (R u78 Z713 78) 94),Z4444,Z7649,(R u94 (R u78 Z713 78) 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5439,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z6290,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),(R Z7016 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,Z7171,(R u65 Z63 65)⟩,⟨(R u20 Z980 20),Z4718,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u38 Z1945 38),Z5833,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6615,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3874,Z7282,(R u79 Z331 79)⟩,⟨Z1191,Z4897,Z1191,Z1191⟩,⟨Z2172,Z6024,Z2172,Z2172⟩,⟨(R Z3016 u90 90),Z6762,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z562,(R Z4266 u86 86),(R Z7500 u88 88),Z562⟩,⟨Z1401,(R Z5344 u86 86),Z1401,Z1401⟩,⟨Z2354,Z6170,Z2354,Z2354⟩,⟨(R Z3199 u30 30),Z6902,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z743 79),Z4494,Z7685,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5485,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2550 49),(R Z6370 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3300 127),Z7043,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3699,(R Z7195 u104 104),(R u65 Z116 65)⟩,⟨Z1038,(R Z4787 u86 86),Z1038,Z1038⟩,⟨(R u38 Z2032 38),Z5856,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2866,Z6667,Z2866,Z2866⟩⟩,⟨⟨Z380,(R Z3988 u86 86),Z7320,Z380⟩,⟨Z1273,(R Z4949 u86 86),Z1273,Z1273⟩,⟨(R u108 Z2218 108),Z6062,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3056 127),(R Z6796 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z602,(R Z4305 u86 86),(R (R Z7539 u88 88) u104 104),Z602⟩,⟨Z1430,(R Z5368 u86 86),Z1430,Z1430⟩,⟨(R Z2395 u102 102),Z6204,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u94 Z3222 94),Z6944,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z764 15),Z4536,Z7757,(R u15 Z764 15)⟩,⟨(R Z1788 u36 36),Z5506,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2598 49),Z6416,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3397,(R Z7082 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3760,Z7217,(R u100 Z176 100)⟩,⟨Z1088,Z4808,Z1088,Z1088⟩,⟨Z2105,Z5915,Z2105,Z2105⟩,⟨Z2912,Z6711,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z441 65),Z4034,(R Z7381 u104 104),(R u65 Z441 65)⟩,⟨(R u26 Z1304 26),Z5005,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6102,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u108 Z3100 108),Z6825,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z643 u14 14),Z4348,(R Z7566 u88 88),(R Z643 u14 14)⟩,⟨(R u94 Z1481 94),(R Z5402 u86 86),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u108 Z2492 108),Z6232,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3251 127),(R Z6975 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4638,Z7807,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5660,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2684,Z6488,Z2684,Z2684⟩,⟨Z3531,Z7106,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3542,Z7112,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4648,(R Z7819 u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,Z5725,Z1911,Z1911⟩,⟨Z2700,Z6538,Z2700,Z2700⟩⟩,⟨⟨Z194,Z3765,Z7226,Z194⟩,⟨(R Z1100 u30 30),Z4827,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2112,Z5960,Z2112,Z2112⟩,⟨(R u113 Z2943 113),Z6719,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4044,Z7397,(R u65 Z452 65)⟩,⟨Z1341,Z5030,Z1341,Z1341⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6114 u88 88),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3108,Z6842,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z656 79),Z4358,Z7604,(R u79 Z656 79)⟩,⟨Z1499,(R Z5408 u86 86),Z1499,Z1499⟩,⟨(R u49 Z2517 49),Z6246,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3257 127),Z6993,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R Z7152 u104 104),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),Z4692,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1934 38),Z5750,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u38 Z2767 38),Z6572,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z259,Z3848,Z7264,Z259⟩,⟨(R Z1179 u88 88),Z4879,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2153,Z5995,Z2153,Z2153⟩,⟨(R u26 Z2984 26),Z6748,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z519 15),Z4104,Z7477,(R u15 Z519 15)⟩,⟨Z1389,(R Z5314 u86 86),Z1389,Z1389⟩,⟨Z2341,Z6148,Z2341,Z2341⟩,⟨(R u127 Z3152 127),Z6883,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u78 Z719 78),Z4458,Z7663,(R u78 Z719 78)⟩,⟨(R Z1628 u30 30),Z5456,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u113 Z2539 113),Z6311,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3273 63),Z7023,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,Z7176,(R u65 Z68 65)⟩,⟨(R u20 Z985 20),Z4732,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2001,Z5840,Z2001,Z2001⟩,⟨(R u127 Z2834 127),Z6623,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3880,Z7291,(R u79 Z343 79)⟩,⟨Z1196,Z4902,Z1196,Z1196⟩,⟨(R u108 Z2177 108),Z6031,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3024 63),Z6769,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z586,(R Z4284 u86 86),(R Z7508 u88 88),Z586⟩,⟨(R u26 Z1406 26),(R Z5350 u86 86),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u38 Z2365 38),Z6182,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3211,Z6909,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z748 79),Z4504,(R Z7741 u104 104),(R u79 Z748 79)⟩,⟨(R u38 Z1729 38),Z5490,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2571 113),(R Z6387 u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3324,Z7049,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R Z7202 u88 88),(R u65 Z128 65)⟩,⟨(R Z1070 u86 86),(R Z4794 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2040,Z5862,Z2040,Z2040⟩,⟨Z2880,Z6692,Z2880,Z2880⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4002,Z7340,(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1285 u90 90),Z4959,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2229,(R Z6076 u104 104),Z2229,Z2229⟩,⟨Z3068,(R Z6803 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u108 Z607 108),(R Z4312 u86 86),(R (R Z7546 u88 88) u104 104),(R u108 Z607 108)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5390 u86 86),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6212,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),(R Z6951 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4546,Z7767,(R u79 (R u78 Z785 78) 79)⟩,⟨(R u100 Z1800 100),Z5606,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2632 113),Z6442,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3434,(R Z7089 u88 88),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,Z7117,(R u65 Z21 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z4658,(R Z7828 u104 104),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R Z1920 u102 102),Z5732,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2731 113),Z6546,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3774,(R Z7231 u104 104),(R u1 Z213 1)⟩,⟨Z1133,Z4842,Z1133,Z1133⟩,⟨Z2130,Z5968,Z2130,Z2130⟩,⟨(R u113 Z2953 113),Z6729,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4060 u86 86),(R (R Z7404 u88 88) u104 104),(R u26 Z473 26)⟩,⟨Z1363,Z5037,Z1363,Z1363⟩,⟨(R u108 Z2287 108),Z6123,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u108 Z3113 108),Z6855,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),Z4366,Z7630,(R u94 (R u78 Z703 78) 94)⟩,⟨(R u94 (R u78 Z1542 78) 94),(R Z5412 u86 86),(R u94 (R u78 Z1542 78) 94),(R u94 (R u78 Z1542 78) 94)⟩,⟨(R u113 Z2527 113),Z6260,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3261 127),Z6999,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R Z7157 u104 104),(R u1 Z39 1)⟩,⟨(R u20 Z973 20),Z4700,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u38 Z1938 38),Z5819,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2781,Z6591,Z2781,Z2781⟩⟩,⟨⟨(R u78 Z284 78),Z3860,Z7270,(R u78 Z284 78)⟩,⟨Z1184,Z4885,Z1184,Z1184⟩,⟨(R u108 Z2163 108),Z6006,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3002,Z6752,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z544 79),Z4112,Z7488,(R u79 Z544 79)⟩,⟨Z1394,(R Z5320 u86 86),Z1394,Z1394⟩,⟨Z2345,Z6159,Z2345,Z2345⟩,⟨(R u127 Z3163 127),Z6889,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4470,(R Z7670 u104 104),(R u15 Z730 15)⟩,⟨(R u94 Z1644 94),Z5460,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2543 49),(R Z6352 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3293 127),Z7034,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z87,Z3675,Z7184,Z87⟩,⟨(R u20 Z989 20),Z4740,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2019,Z5847,Z2019,Z2019⟩,⟨(R u127 Z2846 127),(R Z6642 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z353,Z3884,(R Z7308 u88 88),Z353⟩,⟨(R u20 Z1200 20),(R Z4940 u86 86),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2182,Z6036,Z2182,Z2182⟩,⟨(R u63 Z3035 63),Z6777,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4294 u86 86),(R Z7523 u88 88),(R Z591 u44 44)⟩,⟨(R u26 Z1410 26),(R Z5359 u86 86),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2380,Z6194,Z2380,Z2380⟩,⟨Z3215,Z6916,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z752 79),Z4512,Z7747,(R u79 Z752 79)⟩,⟨(R u100 Z1753 100),Z5495,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2575 113),(R Z6394 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3341,Z7058,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z141,Z3737,(R Z7207 u88 88),Z141⟩,⟨Z1075,(R Z4798 u86 86),Z1075,Z1075⟩,⟨Z2050,Z5870,Z2050,Z2050⟩,⟨Z2896,Z6699,Z2896,Z2896⟩⟩,⟨⟨(R u1 Z411 1),Z4018,Z7359,(R u1 Z411 1)⟩,⟨(R u26 Z1291 26),Z4964,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6088,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R Z3092 u44 44),(R Z6811 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 Z611 108),Z4324,(R (R Z7551 u88 88) u104 104),(R u108 Z611 108)⟩,⟨Z1464,(R Z5395 u86 86),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6222,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3239 63),(R Z6956 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z789 79),Z4621,Z7794,(R u79 Z789 79)⟩,⟨(R u100 Z1848 100),Z5636,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2636 113),Z6455,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3460,(R Z7094 u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3577,Z7131,(R u65 Z25 65)⟩,⟨Z917,Z4664,(R Z7832 u104 104),Z917⟩,⟨(R u38 Z1926 38),Z5737,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2739 113),Z6556,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3827,Z7237,(R u65 Z227 65)⟩,⟨Z1153,Z4854,Z1153,Z1153⟩,⟨Z2135,Z5978,Z2135,Z2135⟩,⟨Z2961,(R Z6734 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u78 Z492 78),Z4072,(R Z7410 u88 88),(R u78 Z492 78)⟩,⟨Z1370,Z5041,Z1370,Z1370⟩,⟨Z2300,Z6132,Z2300,Z2300⟩,⟨(R u108 Z3117 108),Z6862,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),Z4426,(R Z7645 u104 104),(R u94 (R u78 Z709 78) 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5416 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),Z6280,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),Z7012,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,Z7168,(R u1 Z44 1)⟩,⟨(R u20 Z977 20),Z4712,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u38 Z1942 38),Z5827,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6600,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3866,(R Z7276 u104 104),(R u15 Z309 15)⟩,⟨(R u20 Z1188 20),Z4890,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2167,Z6019,Z2167,Z2167⟩,⟨(R Z3013 u90 90),(R Z6757 u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4256 u86 86),(R Z7497 u88 88),(R u79 Z555 79)⟩,⟨(R u26 Z1398 26),(R Z5325 u86 86),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u38 Z2350 38),Z6166,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3175,Z6899,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z737 15),Z4488,Z7682,(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5481,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),(R Z6363 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3297 127),Z7038,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3686,(R Z7188 u88 88),(R u1 Z92 1)⟩,⟨Z1025,Z4749,Z1025,Z1025⟩,⟨(R Z2027 u104 104),Z5851,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2852 127),Z6659,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z372,Z3974,(R Z7317 u88 88),Z372⟩,⟨(R u26 Z1236 26),(R Z4946 u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2212 u44 44),Z6050,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3049 127),Z6792,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z599,(R Z4302 u86 86),(R Z7528 u88 88),Z599⟩,⟨(R u20 Z1414 20),(R Z5365 u86 86),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u78 Z2387 78),Z6200,(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨(R u94 Z3219 94),(R Z6932 u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z757 79),Z4530,(R Z7752 u104 104),(R u79 Z757 79)⟩,⟨Z1782,Z5503,Z1782,Z1782⟩,⟨Z2594,Z6402,Z2594,Z2594⟩,⟨Z3372,(R Z7068 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3756,(R Z7213 u88 88),(R u20 Z158 20)⟩,⟨Z1082,Z4805,Z1082,Z1082⟩,⟨Z2087,Z5890,Z2087,Z2087⟩,⟨(R (R Z2909 u88 88) u104 104),Z6704,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z434 65),Z4028,Z7374,(R u65 Z434 65)⟩,⟨(R u26 Z1298 26),Z4988,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u108 Z2274 108),Z6096,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3096 u44 44),Z6819,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z632 15),Z4340,(R Z7563 u88 88),(R u15 Z632 15)⟩,⟨(R u94 Z1478 94),(R Z5399 u86 86),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2477 u44 44),Z6228,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3248 127),Z6970,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4632,(R Z7801 u104 104),(R u79 Z794 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5643,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2678,(R Z6466 u104 104),Z2678,Z2678⟩,⟨Z3517,(R Z7100 u104 104),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3591,Z7144,(R u65 Z29 65)⟩,⟨Z961,Z4678,Z7842,Z961⟩,⟨(R u38 Z1930 38),Z5743,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2750,Z6563,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z238 65),Z3831,Z7253,(R u65 Z238 65)⟩,⟨Z1171,Z4858,Z1171,Z1171⟩,⟨Z2143,Z5990,Z2143,Z2143⟩,⟨(R u26 Z2978 26),Z6742,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z509 u90 90),Z4095,Z7433,(R Z509 u90 90)⟩,⟨Z1377,Z5047,Z1377,Z1377⟩,⟨Z2326,Z6139,Z2326,Z2326⟩,⟨(R u63 Z3128 63),Z6873,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),Z4448,Z7650,(R u94 (R u78 Z714 78) 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5447,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),Z6292,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3269 63),(R Z7018 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,Z7172,(R u65 Z64 65)⟩,⟨(R u20 Z981 20),Z4720,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R u38 Z1948 38),Z5834,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2806,Z6616,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z334 79),Z3875,Z7287,(R u79 Z334 79)⟩,⟨Z1192,Z4898,Z1192,Z1192⟩,⟨(R u108 Z2173 108),Z6025,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3017 u90 90),Z6763,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z565,(R Z4268 u86 86),(R Z7502 u88 88),Z565⟩,⟨(R u20 Z1402 20),(R Z5345 u86 86),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u38 Z2356 38),Z6172,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3200 u30 30),(R Z6903 u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z744 79),Z4496,Z7686,(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5486,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),(R Z6372 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3317,Z7044,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3703,Z7198,(R u65 Z117 65)⟩,⟨Z1046,(R Z4788 u86 86),Z1046,Z1046⟩,⟨(R u38 Z2033 38),Z5857,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2871,Z6668,Z2871,Z2871⟩⟩,⟨⟨Z390,Z3990,Z7329,Z390⟩,⟨Z1274,(R Z4950 u86 86),Z1274,Z1274⟩,⟨(R u108 Z2219 108),Z6063,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3057 127),(R Z6798 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z603,(R Z4306 u86 86),(R Z7540 u88 88),Z603⟩,⟨Z1439,(R Z5369 u86 86),Z1439,Z1439⟩,⟨Z2401,(R Z6206 u104 104),Z2401,Z2401⟩,⟨(R u94 Z3223 94),Z6945,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z765 15),Z4538,Z7758,(R u15 Z765 15)⟩,⟨(R Z1789 u36 36),Z5507,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2610 49),Z6418,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,(R Z7083 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3761,Z7218,(R u100 Z180 100)⟩,⟨Z1089,Z4809,Z1089,Z1089⟩,⟨Z2107,Z5918,Z2107,Z2107⟩,⟨(R u49 Z2920 49),Z6712,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4036,Z7387,(R u65 Z446 65)⟩,⟨(R u26 Z1308 26),Z5008,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u108 Z2278 108),Z6103,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3101,Z6826,Z3101,Z3101⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4350,(R Z7571 u104 104),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u94 Z1482 94),(R Z5404 u86 86),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2504 u104 104),Z6236,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3252 127),Z6978,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4640,Z7813,(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5688,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u100 Z2685 100),Z6490,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3536,Z7108,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3543,Z7114,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4650,(R Z7821 u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1912,Z5726,Z1912,Z1912⟩,⟨(R u49 Z2707 49),Z6539,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3767,Z7228,(R u1 Z195 1)⟩,⟨(R Z1102 u30 30),Z4831,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2115,Z5962,Z2115,Z2115⟩,⟨(R u113 Z2946 113),Z6723,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z455,Z4046,(R Z7399 u88 88),Z455⟩,⟨Z1343,Z5032,Z1343,Z1343⟩,⟨(R u108 Z2284 108),(R Z6116 u88 88),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u108 Z3109 108),Z6845,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4360,Z7611,(R u79 Z657 79)⟩,⟨(R u94 (R u78 Z1529 78) 94),(R Z5409 u86 86),(R u94 (R u78 Z1529 78) 94),(R u94 (R u78 Z1529 78) 94)⟩,⟨(R u49 Z2524 49),Z6248,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3258 127),(R Z6994 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z35,Z3614,(R Z7154 u104 104),Z35⟩,⟨Z969,Z4694,Z969,Z969⟩,⟨(R u38 Z1935 38),Z5751,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2768,(R Z6576 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u38 Z263 38),Z3854,(R Z7265 u104 104),(R u38 Z263 38)⟩,⟨(R Z1180 u88 88),Z4880,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2154,Z5996,Z2154,Z2154⟩,⟨Z2986,Z6749,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z531 15),Z4106,Z7484,(R u15 Z531 15)⟩,⟨Z1390,(R Z5315 u86 86),Z1390,Z1390⟩,⟨Z2342,Z6154,Z2342,Z2342⟩,⟨(R u127 Z3153 127),Z6884,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4460,Z7665,(R u15 Z726 15)⟩,⟨(R Z1629 u30 30),Z5457,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2540 113),Z6327,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3274 63),Z7026,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,Z7178,(R u65 Z69 65)⟩,⟨(R u20 Z986 20),(R Z4735 u86 86),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2002,Z5841,Z2002,Z2002⟩,⟨(R u127 Z2837 127),Z6624,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3881,Z7292,(R u79 Z344 79)⟩,⟨Z1197,Z4903,Z1197,Z1197⟩,⟨(R u108 Z2178 108),Z6032,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3025 63),Z6771,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4288 u86 86),(R Z7509 u88 88),(R Z588 u44 44)⟩,⟨(R u26 Z1407 26),(R Z5351 u86 86),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2375,Z6184,Z2375,Z2375⟩,⟨(R u94 Z3212 94),(R Z6910 u104 104),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z749 79),Z4506,Z7742,(R u79 Z749 79)⟩,⟨(R u38 Z1730 38),Z5491,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2572 113),(R Z6388 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3325,Z7050,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3724,(R Z7203 u88 88),(R u65 Z129 65)⟩,⟨(R Z1071 u86 86),(R Z4795 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u38 Z2044 38),Z5863,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2883,Z6694,Z2883,Z2883⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4004,Z7342,(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1286 u90 90),Z4960,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2231,Z6079,Z2231,Z2231⟩,⟨Z3071,(R Z6804 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z608,Z4318,(R (R Z7548 u88 88) u104 104),Z608⟩,⟨(R Z1445 u84 84),(R Z5391 u86 86),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6218,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3235 63),(R (R Z6952 u88 88) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4548,Z7768,(R u79 (R u78 Z786 78) 79)⟩,⟨Z1808,Z5628,Z1808,Z1808⟩,⟨(R u113 Z2633 113),Z6444,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3436,(R Z7091 u88 88),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,Z7128,(R u65 Z22 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z4660,(R Z7829 u104 104),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R Z1922 u102 102),Z5734,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2732 113),Z6547,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,Z7234,(R u65 Z221 65)⟩,⟨Z1142,Z4851,Z1142,Z1142⟩,⟨Z2131,Z5970,Z2131,Z2131⟩,⟨(R u113 Z2955 113),Z6730,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u26 Z475 26),Z4062,(R Z7407 u88 88),(R u26 Z475 26)⟩,⟨Z1364,Z5038,Z1364,Z1364⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6124,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u108 Z3114 108),(R Z6856 u104 104),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),Z4368,Z7631,(R u94 (R u78 Z705 78) 94)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z5413 u86 86),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2528 113),Z6264,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3262 127),Z7000,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,Z7159,(R u1 Z40 1)⟩,⟨(R u20 Z974 20),Z4704,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u38 Z1939 38),Z5820,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2790,Z6595,Z2790,Z2790⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3861,Z7271,(R (R Z296 u86 86) u102 102)⟩,⟨Z1185,Z4886,Z1185,Z1185⟩,⟨(R u108 Z2164 108),Z6008,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3005,Z6754,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z545 79),Z4116,(R Z7489 u88 88),(R u79 Z545 79)⟩,⟨(R u26 Z1395 26),(R Z5321 u86 86),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2347,Z6162,Z2347,Z2347⟩,⟨(R u127 Z3164 127),Z6895,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4472,(R Z7671 u104 104),(R u15 Z731 15)⟩,⟨(R u94 Z1645 94),Z5461,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2544 49),(R Z6354 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3294 127),Z7035,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z88,Z3680,Z7185,Z88⟩,⟨(R u20 Z990 20),Z4744,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2022,Z5848,Z2022,Z2022⟩,⟨(R u127 Z2847 127),(R Z6644 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z365,Z3885,(R Z7310 u88 88),Z365⟩,⟨(R u20 Z1201 20),(R Z4941 u86 86),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2187,Z6040,Z2187,Z2187⟩,⟨(R u63 Z3036 63),Z6778,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z593,(R Z4296 u86 86),(R (R Z7524 u88 88) u104 104),Z593⟩,⟨(R u20 Z1411 20),(R Z5360 u86 86),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u78 Z2381 78),Z6195,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R u94 Z3216 94),(R Z6918 u88 88),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z753 79),Z4522,(R Z7748 u104 104),(R u79 Z753 79)⟩,⟨(R u100 Z1754 100),Z5496,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2576 113),(R Z6395 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3351,Z7062,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z146,Z3738,(R (R Z7208 u88 88) u104 104),Z146⟩,⟨Z1077,Z4800,Z1077,Z1077⟩,⟨(R Z2055 u36 36),Z5872,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z2906 u104 104),Z6700,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u1 Z414 1),Z4020,Z7360,(R u1 Z414 1)⟩,⟨(R u26 Z1292 26),Z4965,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u108 Z2271 108),Z6091,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3093,Z6815,Z3093,Z3093⟩⟩,⟨⟨Z612,Z4326,(R Z7553 u88 88),Z612⟩,⟨(R Z1469 u30 30),(R Z5396 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2454,Z6223,Z2454,Z2454⟩,⟨(R u63 Z3241 63),(R Z6957 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z790 79),Z4622,(R Z7797 u104 104),(R u79 Z790 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5638,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2647,Z6456,Z2647,Z2647⟩,⟨Z3465,Z7095,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3578,Z7133,(R u65 Z26 65)⟩,⟨(R u20 Z922 20),Z4668,Z7838,(R u20 Z922 20)⟩,⟨(R u38 Z1927 38),Z5738,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2743 113),Z6558,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3828,Z7249,(R u65 Z232 65)⟩,⟨Z1154,Z4855,Z1154,Z1154⟩,⟨Z2136,Z5980,Z2136,Z2136⟩,⟨Z2965,Z6735,Z2965,Z2965⟩⟩,⟨⟨(R u78 Z496 78),Z4078,Z7411,(R u78 Z496 78)⟩,⟨Z1371,Z5042,Z1371,Z1371⟩,⟨Z2318,Z6135,Z2318,Z2318⟩,⟨Z3119,(R Z6865 u104 104),Z3119,Z3119⟩⟩,⟨⟨(R u94 (R u78 Z711 78) 94),Z4428,Z7646,(R u94 (R u78 Z711 78) 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5417 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),Z6284,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),Z7014,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,Z7169,(R u1 Z45 1)⟩,⟨(R u20 Z978 20),Z4714,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u38 Z1943 38),Z5828,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6604 u104 104),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3868,(R Z7277 u104 104),(R u15 Z320 15)⟩,⟨(R u20 Z1189 20),Z4891,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2169,Z6022,Z2169,Z2169⟩,⟨(R Z3014 u90 90),Z6760,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4262 u86 86),(R Z7498 u88 88),(R u79 Z556 79)⟩,⟨(R u20 Z1399 20),(R Z5326 u86 86),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2351,Z6167,Z2351,Z2351⟩,⟨Z3177,Z6900,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z741 15),Z4490,Z7683,(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5483,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2548 49),(R Z6364 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3298 127),(R Z7039 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3689,Z7189,(R u1 Z104 1)⟩,⟨Z1031,(R Z4784 u86 86),Z1031,Z1031⟩,⟨(R Z2028 u104 104),Z5853,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2855,Z6660,Z2855,Z2855⟩⟩,⟨⟨Z377,Z3976,(R Z7318 u88 88),Z377⟩,⟨(R u26 Z1239 26),(R Z4947 u86 86),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R Z2214 u44 44),Z6054,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3050 127),(R Z6793 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4303 u86 86),(R Z7529 u88 88),(R u108 Z600 108)⟩,⟨Z1426,(R Z5366 u86 86),Z1426,Z1426⟩,⟨(R u78 Z2390 78),Z6202,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3220,Z6934,Z3220,Z3220⟩⟩,⟨⟨Z758,Z4532,(R Z7753 u104 104),Z758⟩,⟨(R Z1786 u36 36),Z5504,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2596 49),Z6410,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3392,Z7080,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3758,(R Z7214 u88 88),(R Z163 u36 36)⟩,⟨Z1083,Z4806,Z1083,Z1083⟩,⟨Z2095,Z5903,Z2095,Z2095⟩,⟨(R (R Z2910 u88 88) u104 104),Z6706,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z437 65),Z4030,Z7375,(R u65 Z437 65)⟩,⟨(R u26 Z1302 26),Z4989,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u108 Z2275 108),Z6098,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3097 u44 44),Z6821,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z633 15),Z4344,(R Z7564 u88 88),(R u15 Z633 15)⟩,⟨(R u94 Z1479 94),(R Z5400 u86 86),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2478,Z6230,Z2478,Z2478⟩,⟨(R u127 Z3249 127),Z6972,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z811,Z4634,(R Z7802 u104 104),Z811⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5647,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u100 Z2679 100),Z6472,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3525,Z7104,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3593,Z7146,(R u65 Z30 65)⟩,⟨(R Z964 u84 84),Z4680,Z7851,(R Z964 u84 84)⟩,⟨(R u38 Z1931 38),Z5744,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2753,Z6566,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z239 65),Z3832,Z7254,(R u65 Z239 65)⟩,⟨Z1174,Z4876,Z1174,Z1174⟩,⟨Z2144,Z5991,Z2144,Z2144⟩,⟨Z2979,Z6745,Z2979,Z2979⟩⟩,⟨⟨Z512,Z4096,Z7452,Z512⟩,⟨Z1382,Z5051,Z1382,Z1382⟩,⟨Z2329,Z6140,Z2329,Z2329⟩,⟨(R u63 Z3137 63),Z6878,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u78 Z715 78),Z4452,Z7651,(R u78 Z715 78)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5450,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6294 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3270 63),(R Z7019 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,Z7173,(R u65 Z65 65)⟩,⟨(R u20 Z982 20),Z4724,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1977,Z5835,Z1977,Z1977⟩,⟨(R u63 Z2814 63),Z6618,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3876,Z7288,(R u79 Z335 79)⟩,⟨(R u20 Z1193 20),Z4899,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u108 Z2174 108),Z6027,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3018,(R Z6765 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z567,(R Z4270 u86 86),(R Z7504 u88 88),Z567⟩,⟨(R u20 Z1403 20),(R Z5346 u86 86),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u38 Z2359 38),Z6174,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R Z3201 u30 30),Z6904,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z745 79),Z4498,Z7687,(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5487,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2568 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3318,Z7045,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,Z7199,(R u65 Z118 65)⟩,⟨Z1048,(R Z4791 u86 86),Z1048,Z1048⟩,⟨(R u38 Z2034 38),Z5858,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2872,Z6671,Z2872,Z2872⟩⟩,⟨⟨(R Z400 u88 88),Z3992,Z7331,(R Z400 u88 88)⟩,⟨Z1277,(R Z4951 u86 86),Z1277,Z1277⟩,⟨(R u108 Z2223 108),Z6067,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3061 127),(R (R Z6799 u88 88) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4307 u86 86),(R Z7542 u88 88),(R u108 Z604 108)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5370 u86 86),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6208 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3224,(R Z6946 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z766 15),Z4540,Z7764,(R u15 Z766 15)⟩,⟨(R u100 Z1796 100),Z5508,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2621 113),Z6434,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3420,(R Z7085 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3762,(R Z7220 u104 104),(R u100 Z182 100)⟩,⟨Z1092,Z4810,Z1092,Z1092⟩,⟨Z2108,Z5939,Z2108,Z2108⟩,⟨(R u49 Z2921 49),Z6714,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4038,Z7394,(R u65 Z447 65)⟩,⟨(R (R u26 Z1310 26) u30 30),Z5009,(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6104,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u108 Z3105 108),Z6827,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4352,Z7576,(R u79 (R u78 Z646 78) 79)⟩,⟨(R u94 Z1483 94),(R Z5405 u86 86),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2509 49),(R Z6240 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),Z6979,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4642,Z7814,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,Z5690,Z1871,Z1871⟩,⟨(R u100 Z2687 100),Z6492,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3538,Z7109,Z3538,Z3538⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38765 ok38765)
