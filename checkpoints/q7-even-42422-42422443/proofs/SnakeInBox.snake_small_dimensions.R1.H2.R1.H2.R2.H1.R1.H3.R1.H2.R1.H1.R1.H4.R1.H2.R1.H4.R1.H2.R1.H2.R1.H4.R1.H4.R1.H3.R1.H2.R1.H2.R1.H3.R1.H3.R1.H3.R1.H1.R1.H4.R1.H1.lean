import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s25193 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178869) (lf 57349) (lf 57349)) (node (lf 1319055) (lf 860278797688422412) (lf 1319055) (lf 1319055)) (node (lf 8634058124478159274122) (lf 14966161496) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16309182643) (lf 127550328864816) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268778631) (lf 85772107743256) (lf 10268778631) (lf 10268778631)) (node (lf 12416508069) (lf 1044957719029415956) (lf 12416508069) (lf 12416508069)) (node (lf 48934106587207) (lf 9002677717688710758412) (lf 48934106587207) (lf 48934106587207)) (lf 68727732084845)) (node (node (lf 26939175837705) (lf 8264979110216524578862) (lf 26939175837705) (lf 26939175837705)) (node (lf 1089973376418857106) (lf 1099000915765919782) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1827035) (lf 936830092259754004) (lf 1827035) (lf 1827035)) (lf 3293449)) (node (node (lf 31337759285257) (lf 9150566962934502342742) (lf 31337759285257) (lf 31337759285257)) (node (lf 516143) (lf 122607895412792) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 91266713255974) (lf 16577781927) (lf 16577781927)) (lf 3227973))) (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 4362346525) (lf 1004413776973873164) (lf 4362346525) (lf 4362346525)) (node (lf 100949364644899552838074382) (lf 6789032397843495747592) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121147447) (lf 7305757431078695960632) (lf 8121147447) (lf 8121147447))) (node (node (lf 5033517067) (lf 138548666662936) (lf 5033517067) (lf 5033517067)) (node (lf 1400875) (lf 891802892548751396) (lf 1400875) (lf 1400875)) (node (lf 1549304248956297302) (lf 7674692288364302270476) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 1153060609204125884)) (node (node (lf 1204243) (lf 105565599039546) (lf 1204243) (lf 1204243)) (node (lf 66524279136281) (lf 1098983323848310826) (lf 66524279136281) (lf 66524279136281)) (node (lf 942181) (lf 765702102512386084) (lf 942181) (lf 942181)) (lf 3490073)) (node (node (lf 720660063086346376) (lf 122608834625599) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1153027620231119008) (lf 945864779774967878) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2040041) (lf 8560280133385698639910) (lf 2040041) (lf 2040041)) (lf 3490127))) (node (node (node (lf 10000343173) (lf 1966115) (lf 10000343173) (lf 10000343173)) (node (lf 15101075617) (lf 1098983321835044876) (lf 15101075617) (lf 15101075617)) (node (lf 15101206735) (lf 765686706665242632) (lf 15101206735) (lf 15101206735)) (node (lf 66528306077753) (lf 101162318233656) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86321394720907) (lf 1135039057694261272) (lf 86321394720907) (lf 86321394720907)) (node (lf 12684927117) (lf 1044940127917113380) (lf 12684927117) (lf 12684927117)) (node (lf 1810525) (lf 9002749779680795328532) (lf 1810525) (lf 1810525)) (lf 2023615)) (node (node (lf 15944596496403) (lf 138552827412566) (lf 15944596496403) (lf 15944596496403)) (node (lf 67623924949035) (lf 134153237332016) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925315) (lf 7305739405685070168100) (lf 1925315) (lf 1925315)) (lf 3326245)) (node (node (lf 14698111123) (lf 74773166424072) (lf 14698111123) (lf 14698111123)) (node (lf 14430101703) (lf 990902975072010314) (lf 14430101703) (lf 14430101703)) (node (lf 1639378441399517284) (lf 8560136020396645777450) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3359067))) (node (node (node (lf 13355786375) (lf 1080947483116503056) (lf 13355786375) (lf 13355786375)) (node (lf 1876133) (lf 1004403881905946644) (lf 1876133) (lf 1876133)) (node (lf 16309248211) (lf 828737104132898824) (lf 16309248211) (lf 16309248211)) (node (lf 1153058410315186360) (lf 8560280145480326545468) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5301723143) (lf 9150566931048665137180) (lf 5301723143) (lf 5301723143)) (node (lf 1071961176664260750) (lf 860290894061338662) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1843421) (lf 6789203541226405904404) (lf 1843421) (lf 1843421)) (lf 17248952545)) (node (node (lf 1677910023) (lf 9298167921729048674362) (lf 1677910023) (lf 1677910023)) (node (lf 68723570860061) (lf 1099000916571226162) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241445) (lf 9002947946860493013028) (lf 15638241445) (lf 15638241445)) (lf 3424567)) (node (node (lf 103914386137229) (lf 990866691188293640) (lf 103914386137229) (lf 103914386137229)) (node (lf 58829979639883) (lf 1098992666073096272) (lf 58829979639883) (lf 58829979639883)) (node (lf 1153054011731804368) (lf 1098979471933243440) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3162467)))) (node (node (node (node (lf 90119) (lf 3375481) (lf 90119) (lf 90119)) (node (lf 1269903) (lf 1004396184787566604) (lf 1269903) (lf 1269903)) (node (lf 14832771213) (lf 120953527591004) (lf 14832771213) (lf 14832771213)) (node (lf 13724936103172250681444) (lf 127550597431344) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10268778629) (lf 8264843990133075312664) (lf 10268778629) (lf 10268778629)) (node (lf 15637880999) (lf 1004393987374891044) (lf 15637880999) (lf 15637880999)) (node (lf 65426781003799) (lf 738667311950757900) (lf 65426781003799) (lf 65426781003799)) (lf 68727329235005)) (node (node (lf 44533509529617) (lf 1080981569990737966) (lf 44533509529617) (lf 44533509529617)) (node (lf 93696104730989123407855638) (lf 1004403883382341674) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555800657) (lf 1044916484390453268) (lf 53332555800657) (lf 53332555800657)) (lf 3293453)) (node (node (lf 84626873552489231146975240) (lf 1117024663345496150) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564847) (lf 945860937725395004) (lf 1564847) (lf 1564847)) (node (lf 1621361843598311524) (lf 801732000385220646) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3162439))) (node (node (node (lf 1089541) (lf 963859940656201752) (lf 1089541) (lf 1089541)) (node (lf 6509830169) (lf 1004418175020449804) (lf 6509830169) (lf 6509830169)) (node (lf 131405532684431) (lf 6936642379230459625480) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712130791) (lf 846777890921480248) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624254603) (lf 1080969473886257176) (lf 13624254603) (lf 13624254603)) (node (lf 12550791339) (lf 936853736860024868) (lf 12550791339) (lf 12550791339)) (node (lf 51133398278219) (lf 1044912086343942156) (lf 51133398278219) (lf 51133398278219)) (lf 115457138689183988937637950)) (node (node (lf 5570256915) (lf 117660629778496) (lf 5570256915) (lf 5570256915)) (node (lf 106115288719513) (lf 105015977410608) (lf 106115288719513) (lf 106115288719513)) (node (lf 876579) (lf 828752495148138532) (lf 876579) (lf 876579)) (lf 3490077)) (node (node (lf 828750302635262088) (lf 860264503768612872) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 2654308) (lf 1004423676470984774) (lf 2654308) (lf 2654308)) (node (lf 7315742795) (lf 828755793683021866) (lf 7315742795) (lf 7315742795)) (lf 3162451))) (node (node (node (lf 11074183301) (lf 1008923975214694486) (lf 11074183301) (lf 11074183301)) (node (lf 352291) (lf 1004392886789505044) (lf 352291) (lf 352291)) (node (lf 15101206673) (lf 801715503818473480) (lf 15101206673) (lf 15101206673)) (node (lf 113643749955258445950943320) (lf 8117459208518689669180) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 86321394720901) (lf 105563585773596) (lf 86321394720901) (lf 86321394720901)) (node (lf 12617859212) (lf 90167202013220) (lf 12617859212) (lf 12617859212)) (node (lf 68725987057693) (lf 765693303735009300) (lf 68725987057693) (lf 68725987057693)) (lf 2105473)) (node (node (lf 1243008891726479364) (lf 138553498501216) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 94905178124558541550600218) (lf 1004406082942500914) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876069) (lf 828752497295687716) (lf 1876069) (lf 1876069)) (lf 3326247)) (node (node (lf 1286173) (lf 1004403881100640264) (lf 1286173) (lf 1286173)) (node (lf 14430036103) (lf 111057922941002) (lf 14430036103) (lf 14430036103)) (node (lf 7449731119) (lf 828760191729549360) (lf 7449731119) (lf 7449731119)) (lf 3539291))) (node (node (node (lf 13355901063) (lf 123154966773776) (lf 13355901063) (lf 13355901063)) (node (lf 56628003266567) (lf 1004411578487455764) (lf 56628003266567) (lf 56628003266567)) (node (lf 133605092909203) (lf 7305757404690416893960) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255332443) (lf 1044949469739286608) (lf 8255332443) (lf 8255332443))) (node (node (lf 11745239183) (lf 9298275991627431346204) (lf 11745239183) (lf 11745239183)) (node (lf 167129056133136) (lf 936839988334166054) (lf 167129056133136) (lf 167129056133136)) (node (lf 15101304989) (lf 7674674278363839266836) (lf 15101304989) (lf 15101304989)) (lf 3187075)) (node (node (lf 10268893331) (lf 1080987068756918336) (lf 10268893331) (lf 10268893331)) (node (lf 139101174472891) (lf 1004411580903374904) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047274567) (lf 90167201955876) (lf 7047274567) (lf 7047274567)) (lf 3359035)) (node (node (lf 6936696433977169445004) (lf 105012488142856) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1486246156383641610) (lf 1004423677276291154) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 7852679219) (lf 103359999082544) (lf 7852679219) (lf 7852679219)) (lf 3342691)))) (node (node (node (node (lf 9518673074317735018500) (lf 3187075) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 1564823) (lf 1004400582834143244) (lf 1564823) (lf 1564823)) (node (lf 14765654156) (lf 127550597431391) (lf 14765654156) (lf 14765654156)) (node (lf 16712114419) (lf 828760193877082162) (lf 16712114419) (lf 16712114419))) (node (node (lf 1187977) (lf 100065759117336) (lf 1187977) (lf 1187977)) (node (lf 15637717129) (lf 860285396368900132) (lf 15637717129) (lf 15637717129)) (node (lf 999917328870719638) (lf 76971719917580) (lf 999917328870719638) (lf 999917328870719638)) (lf 139105067245757)) (node (node (lf 114908697059469) (lf 1135039059170656302) (lf 114908697059469) (lf 114908697059469)) (node (lf 7010591510958326464662) (lf 945860936517435434) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 141302345474209) (lf 9003056024455457079316) (lf 141302345474209) (lf 141302345474209)) (lf 3522833)) (node (node (lf 84628054252200188107194376) (lf 1135039062123446362) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 96718788228421268288176160) (lf 1044940129527726140) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 197920146923620) (lf 828753598149492774) (lf 197920146923620) (lf 197920146923620)) (lf 3293511))) (node (node (node (lf 73733) (lf 1116999920173121560) (lf 73733) (lf 73733)) (node (lf 10805813401) (lf 990868890211549196) (lf 10805813401) (lf 10805813401)) (node (lf 8781650092566125265038) (lf 738665108900970504) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880247) (lf 891813887195267128) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624369291) (lf 1080981568514342936) (lf 13624369291) (lf 13624369291)) (node (lf 15772115115) (lf 945846088077295652) (lf 15772115115) (lf 15772115115)) (node (lf 104576584825608357357895706) (lf 1044912086612508684) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105567)) (node (node (lf 12013707411) (lf 138551351017536) (lf 12013707411) (lf 12013707411)) (node (lf 12953526425) (lf 122609505796144) (lf 12953526425) (lf 12953526425)) (node (lf 1925349) (lf 945846087204601892) (lf 1925349) (lf 1925349)) (lf 3440927)) (node (node (lf 6107144219) (lf 860277697908342792) (lf 6107144219) (lf 6107144219)) (node (lf 21744091140) (lf 122608834936902) (lf 21744091140) (lf 21744091140)) (node (lf 16040943787) (lf 990885382684278826) (lf 16040943787) (lf 16040943787)) (lf 3342675))) (node (node (node (lf 4764803079) (lf 1008926174237950042) (lf 4764803079) (lf 4764803079)) (node (lf 1400995) (lf 860280997248581652) (lf 1400995) (lf 1400995)) (node (lf 1522279352254513235) (lf 74772696662024) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 113643749955257345633878072) (lf 8560226102284798001212) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10537246853) (lf 16107405340) (lf 10537246853) (lf 10537246853)) (node (lf 26941189349415) (lf 1099000915631702052) (lf 26941189349415) (lf 26941189349415)) (node (lf 1567320846489067548) (lf 9002776801278559600660) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 8658034785)) (node (node (lf 10537312403) (lf 1080977172481032246) (lf 10537312403) (lf 10537312403)) (node (lf 7010609527555859234970) (lf 1004418177570586674) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047258149) (lf 846766895805202468) (lf 7047258149) (lf 7047258149)) (lf 3359023)) (node (node (lf 51129237020685) (lf 891787499385962504) (lf 51129237020685) (lf 51129237020685)) (node (lf 14027382921) (lf 114355585351760) (lf 14027382921) (lf 14027382921)) (node (lf 16040911055) (lf 1044932977064558640) (lf 16040911055) (lf 16040911055)) (lf 3318163))) (node (node (node (lf 13745036271623) (lf 1080966174814453776) (lf 13745036271623) (lf 13745036271623)) (node (lf 10847144907794593103878) (lf 945837291984273428) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16443400341) (lf 846751502642413576) (lf 16443400341) (lf 16443400341)) (node (lf 16980599003) (lf 1044956066809086040) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892706439) (lf 16107552814) (lf 13892706439) (lf 13892706439)) (node (lf 11289920815357025861650) (lf 990896932522786854) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16980353181) (lf 828743702544842772) (lf 16980353181) (lf 16980353181)) (lf 3285391)) (node (node (lf 12282159251) (lf 8265105228598277226574) (lf 12282159251) (lf 12282159251)) (node (lf 12953559197) (lf 1004418177973239864) (lf 12953559197) (lf 12953559197)) (node (lf 6912794663) (lf 765703199339659302) (lf 6912794663) (lf 6912794663)) (lf 3375425)) (node (node (lf 8117414155484147122316) (lf 1098953083654496264) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15772278987) (lf 1099000918718709842) (lf 15772278987) (lf 15772278987)) (node (lf 16577896691) (lf 1098981670956531760) (lf 16577896691) (lf 16577896691)) (lf 3178861)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (node (lf 8191210140627507527822) (lf 1004406080392364044) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 61028197556295) (lf 1099005867393450088) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712114405) (lf 8560136024794692288562) (lf 16712114405) (lf 16712114405))) (node (node (lf 1812045835) (lf 119856968712216) (lf 1812045835) (lf 1812045835)) (node (lf 127554490237064) (lf 828752497765449764) (lf 127554490237064) (lf 127554490237064)) (node (lf 66526963769431) (lf 828739303156154380) (lf 66526963769431) (lf 66526963769431)) (lf 1153060609606975676)) (node (node (lf 936828446616682632) (lf 123157516910646) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653868811560468630) (lf 1044940128319766570) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9445746397716005126304) (lf 7674593222366639472676) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3293461)) (node (node (lf 88520954912905) (lf 9298276029010826690656) (lf 88520954912905) (lf 88520954912905)) (node (lf 869299194305118368) (lf 1098983325056270396) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16712016101) (lf 8117414160427787976742) (lf 16712016101) (lf 16712016101)) (lf 3260747))) (node (node (node (lf 2483200005) (lf 11678277678) (lf 2483200005) (lf 2483200005)) (node (lf 10805780625) (lf 1044957718492545036) (lf 10805780625) (lf 10805780625)) (node (lf 184723389923344) (lf 6272640657369000624136) (lf 184723389923344) (lf 184723389923344)) (node (lf 9150697582724241866934) (lf 9002947957855609290808) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1206973497100812292) (lf 9298140881439586730008) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8633913991695749628042) (lf 122606553071652) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8191345281055680184474) (lf 6936714443421567451156) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056415)) (node (node (lf 12013756563) (lf 136353267253326) (lf 12013756563) (lf 12013756563)) (node (lf 1116998273120780440) (lf 122610311200816) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1925351) (lf 1098968476816900132) (lf 1925351) (lf 1925351)) (lf 3195173)) (node (node (lf 10537361547) (lf 747672311309844488) (lf 10537361547) (lf 10537361547)) (node (lf 1468220762757849094) (lf 1004417079669555274) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1126030764498567338) (lf 8560090984400371990570) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3178841))) (node (node (node (lf 4765048839) (lf 136355549569144) (lf 4765048839) (lf 4765048839)) (node (lf 160535408844834) (lf 1004400583371014164) (lf 160535408844834) (lf 160535408844834)) (node (lf 12470512453668972421138) (lf 801715507710803976) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 1153058410315284712) (lf 990895278289256508) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1140973575) (lf 8043744272225569259548) (lf 1140973575) (lf 1140973575)) (node (lf 131403384971431) (lf 860285396503117862) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832853149) (lf 81369766428692) (lf 14832853149) (lf 14832853149)) (lf 17249050849)) (node (node (lf 10537312389) (lf 1117024661198012470) (lf 10537312389) (lf 10537312389)) (node (lf 9224227823600260169882) (lf 1044940128856637490) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 958565) (lf 909817290588504100) (lf 958565) (lf 958565)) (lf 3227955)) (node (node (lf 85837127663781805736280084) (lf 945830694914506760) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13960265864) (lf 1044949469739343952) (lf 13960265864) (lf 13960265864)) (node (lf 1153054011731804368) (lf 101160975794224) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3473761))) (node (node (node (lf 1188963496369373188) (lf 1080981567977472016) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15503581351) (lf 122605479329812) (lf 15503581351) (lf 15503581351)) (node (lf 16376283284) (lf 936823495189987336) (lf 16376283284) (lf 16376283284)) (node (lf 16846250203) (lf 1099005860212736104) (lf 16846250203) (lf 16846250203))) (node (node (lf 44531361898509) (lf 8264961095818015064110) (lf 44531361898509) (lf 44531361898509)) (node (lf 133603213598867) (lf 1044957720237375526) (lf 133603213598867) (lf 133603213598867)) (node (lf 778331) (lf 846758101054357524) (lf 778331) (lf 778331)) (lf 3350935)) (node (node (lf 14429905047) (lf 1117024662808625230) (lf 14429905047) (lf 14429905047)) (node (lf 1564735) (lf 1044936275599810616) (lf 1564735) (lf 1564735)) (node (lf 15638257831) (lf 846767993437683750) (lf 15638257831) (lf 15638257831)) (lf 3522881)) (node (node (lf 188431) (lf 1004384090159480844) (lf 188431) (lf 188431)) (node (lf 15772246155) (lf 127550328922200) (lf 15772246155) (lf 15772246155)) (node (lf 16577880275) (lf 1044949469739221040) (lf 16577880275) (lf 16577880275)) (lf 3309933))))) (node (node (node (node (node (lf 90117) (lf 3277173) (lf 90117) (lf 90117)) (node (lf 1564833) (lf 747674510333100044) (lf 1564833) (lf 1564833)) (node (lf 14832771275) (lf 134153237332056) (lf 14832771275) (lf 14832771275)) (node (lf 9224480056519836713138) (lf 7248478256) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268778631) (lf 7084252369413516525592) (lf 10268778631) (lf 10268778631)) (node (lf 11208532105) (lf 81371108990996) (lf 11208532105) (lf 11208532105)) (node (lf 48934106587159) (lf 6789140486433576091660) (lf 48934106587159) (lf 48934106587159)) (lf 70926889558125)) (node (node (lf 44531361882121) (lf 1080966176827719726) (lf 44531361882121) (lf 44531361882121)) (node (lf 8929061901273685835922) (lf 105014769352746) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827031) (lf 936830093601931284) (lf 1827031) (lf 1827031)) (lf 3326217)) (node (node (lf 48929945329673) (lf 9298140915524447191126) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581247) (lf 1098983324787834936) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 1098969576328527910) (lf 15503777959) (lf 15503777959)) (lf 3260741))) (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 6509830173) (lf 936825694683004940) (lf 6509830173) (lf 6509830173)) (node (lf 114912858300615) (lf 6936606350433440595976) (lf 114912858300615) (lf 114912858300615)) (node (lf 7986798647) (lf 7453331383668640809016) (lf 7986798647) (lf 7986798647))) (node (node (lf 9597722763) (lf 7600923333064909127704) (lf 9597722763) (lf 9597722763)) (node (lf 10994736881380318601250) (lf 1004411579561197604) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1549291054346977304) (lf 846753701665669132) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 1056891)) (node (node (lf 3422724115) (lf 123157785346106) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023577) (lf 105015306240048) (lf 66524816023577) (lf 66524816023577)) (node (lf 876647) (lf 8560054952304818077732) (lf 876647) (lf 876647)) (lf 3375389)) (node (node (lf 828750302635278484) (lf 14965997631) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1630403) (lf 1004418178912763974) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 1044926380263669798) (lf 1925227) (lf 1925227)) (lf 3539279))) (node (node (node (lf 11074084997) (lf 1966243) (lf 11074084997) (lf 11074084997)) (node (lf 8265006124671490523280) (lf 1098955282677751820) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1843409) (lf 6789167505832317108232) (lf 1843409) (lf 1843409)) (node (lf 66528305946681) (lf 1044936275868319800) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10537246859) (lf 95667980976156) (lf 10537246859) (lf 10537246859)) (node (lf 103365502861452) (lf 1044925280483532836) (lf 103365502861452) (lf 103365502861452)) (node (lf 68725987057755) (lf 6789149498030877360148) (lf 68725987057755) (lf 68725987057755)) (lf 1958111)) (node (node (lf 10182728842672787832836) (lf 123159932829786) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94902964506261946789871642) (lf 860288695843356722) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990851) (lf 7453313358275015016484) (lf 1990851) (lf 1990851)) (lf 3162407)) (node (node (lf 12550627467) (lf 801715506838388744) (lf 12550627467) (lf 12550627467)) (node (lf 15503843527) (lf 1004423676739420234) (lf 15503843527) (lf 15503843527)) (node (lf 200119438647396) (lf 8560235099588448108586) (lf 200119438647396) (lf 200119438647396)) (lf 3391835))) (node (node (node (lf 11208351879) (lf 7084252365015470014480) (lf 11208351879) (lf 11208351879)) (node (lf 1368103) (lf 860290892853379092) (lf 1368103) (lf 1368103)) (node (lf 14698569875) (lf 8117396129536604045320) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410180968632) (lf 1044938474891575356) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5301985295) (lf 1080987066340999196) (lf 5301985295) (lf 5301985295)) (node (lf 1071961176664227982) (lf 1004406082137194534) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16980386013) (lf 6936804515414115024916) (lf 16980386013) (lf 16980386013)) (lf 17248821441)) (node (node (lf 3691192343) (lf 1135039059975962682) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311901) (lf 860290895269298232) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547813) (lf 945846087607533604) (lf 16443547813) (lf 16443547813)) (lf 3506487)) (node (node (lf 121506572181645) (lf 1004423672310235144) (lf 121506572181645) (lf 121506572181645)) (node (lf 50033081278475) (lf 1099000918584492112) (lf 50033081278475) (lf 50033081278475)) (node (lf 140753663492304) (lf 909830483788398640) (lf 140753663492304) (lf 140753663492304)) (lf 3195235)))) (node (node (node (node (lf 155655) (lf 3424633) (lf 155655) (lf 155655)) (node (lf 1564827) (lf 105012756086796) (lf 1564827) (lf 1564827)) (node (lf 14765654218) (lf 122610311331932) (lf 14765654218) (lf 14765654218)) (node (lf 1675405039932162148) (lf 1099005860212703280) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1122437) (lf 1080949682676662296) (lf 1122437) (lf 1122437)) (node (lf 15637733513) (lf 860280998322323492) (lf 15637733513) (lf 15637733513)) (node (lf 103367511432038939215151126) (lf 6789149493632830849036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 68726792364093)) (node (node (lf 82209907356971112272592904) (lf 1080983769014026286) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 93696104730989123407757334) (lf 860290894329774122) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 106390194929471084095537184) (lf 81371108933652) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3326221)) (node (node (lf 84628054252200188107210772) (lf 1135039061855010902) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1581121) (lf 105015977639996) (lf 1581121) (lf 1581121)) (node (lf 197919140266084) (lf 6936804525309719674918) (lf 197919140266084) (lf 197919140266084)) (lf 3211591))) (node (node (node (lf 872488965) (lf 963877532842246168) (lf 872488965) (lf 872488965)) (node (lf 4362346513) (lf 105012756414476) (lf 4362346513) (lf 4362346513)) (node (lf 8781650092566125297862) (lf 7674512142180183867400) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130775) (lf 8560136028093227171896) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476787339) (lf 1080977170467766296) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 936838888822538276) (lf 11745452171) (lf 11745452171)) (node (lf 67626072694859) (lf 76973062422540) (lf 67626072694859) (lf 67626072694859)) (lf 2105595)) (node (node (lf 5570453523) (lf 123158187999296) (lf 5570453523) (lf 5570453523)) (node (lf 136902151184567) (lf 122608163455024) (lf 136902151184567) (lf 136902151184567)) (node (lf 942115) (lf 846766893926055972) (lf 942115) (lf 942115)) (lf 3522845)) (node (node (lf 1269787) (lf 630578720997998600) (lf 1269787) (lf 1269787)) (node (lf 2654212) (lf 1044943972181205062) (lf 2654212) (lf 2654212)) (node (lf 7315742763) (lf 846770192460939306) (lf 7315742763) (lf 7315742763)) (lf 3195219))) (node (node (node (lf 738671712145571973) (lf 1008923977362178134) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 417827) (lf 860278798225293332) (lf 417827) (lf 417827)) (node (lf 1728595) (lf 828737101985349640) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950812216) (lf 8560181066288524214332) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537279629) (lf 117658213859356) (lf 10537279629) (lf 10537279629)) (node (lf 103365502861452) (lf 122606553235492) (lf 103365502861452) (lf 103365502861452)) (node (lf 1567320846489067610) (lf 6789167512429386874900) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 8658067577)) (node (node (lf 1243008891927830532) (lf 16644964472) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 103916399648939) (lf 1004411580500721714) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315726437) (lf 8560118002699601379364) (lf 7315726437) (lf 7315726437)) (lf 3162411)) (node (node (lf 33537051025429) (lf 846751500964691976) (lf 33537051025429) (lf 33537051025429)) (node (lf 15503777927) (lf 1099000918181838922) (lf 15503777927) (lf 15503777927)) (node (lf 16175194287) (lf 846774590507466800) (lf 16175194287) (lf 16175194287)) (lf 3178845))) (node (node (node (lf 13356032135) (lf 16107307024) (lf 13356032135) (lf 13356032135)) (node (lf 56628540137479) (lf 1004413777510744084) (lf 56628540137479) (lf 56628540137479)) (node (lf 8929206034056095482002) (lf 7453331357280361742344) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255135803) (lf 114356457766992) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745222795) (lf 100067235512366) (lf 11745222795) (lf 11745222795)) (node (lf 1466419) (lf 1004417077253636134) (lf 1466419) (lf 1466419)) (node (lf 139103322218653) (lf 7748461254658811691028) (lf 139103322218653) (lf 139103322218653)) (lf 3219847)) (node (node (lf 10268893319) (lf 1117024661869101120) (lf 10268893319) (lf 10268893319)) (node (lf 12685107357) (lf 1004413779926663224) (lf 12685107357) (lf 12685107357)) (node (lf 7047274535) (lf 8560280132286187012132) (lf 7047274535) (lf 7047274535)) (lf 3506491)) (node (node (lf 8117288054694580748428) (lf 74774039224328) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1486246157188947978) (lf 1044950569250971730) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 7986896979) (lf 990895278289027120) (lf 7986896979) (lf 7986896979)) (lf 3178857)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 1826967) (lf 860288693293219852) (lf 1826967) (lf 1826967)) (node (lf 1695823) (lf 127558314983528) (lf 1695823) (lf 1695823)) (node (lf 16980549875) (lf 8560118010396182773810) (lf 16980549875) (lf 16980549875))) (node (node (lf 1253513) (lf 102264782405656) (lf 1253513) (lf 1253513)) (node (lf 15637880969) (lf 801730900001177636) (lf 15637880969) (lf 15637880969)) (node (lf 1108007568553951382) (lf 76973062094860) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304224719037)) (node (node (lf 114908697043081) (lf 102266795671606) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653869361651925158) (lf 105014769680426) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564942032) (lf 1098959680724369428) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178773)) (node (node (lf 84122774184073) (lf 9298276025712291807322) (lf 84122774184073) (lf 84122774184073)) (node (lf 96718788228421268019740704) (lf 1044957721713770556) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16712016103) (lf 9002839861568947552294) (lf 16712016103) (lf 16712016103)) (lf 3342663))) (node (node (node (lf 1409392645) (lf 963877533110681628) (lf 1409392645) (lf 1409392645)) (node (lf 10805813393) (lf 1004423672578670604) (lf 10805813393) (lf 10805813393)) (node (lf 1712209) (lf 6789140484234552836104) (lf 1712209) (lf 1712209)) (node (lf 16577781975) (lf 8560181064089500958776) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624500363) (lf 9298122867041077215256) (lf 13624500363) (lf 13624500363)) (node (lf 15771984011) (lf 1004418176631062564) (lf 15771984011) (lf 15771984011)) (node (lf 121510733439179) (lf 9003056020057410568204) (lf 121510733439179) (lf 121510733439179)) (lf 2105535)) (node (node (lf 14161191059) (lf 117661569302606) (lf 14161191059) (lf 14161191059)) (node (lf 16711688377) (lf 115461539381296) (lf 16711688377) (lf 16711688377)) (node (lf 1990885) (lf 90165859450916) (lf 1990885) (lf 1990885)) (lf 3490079)) (node (node (lf 6107127827) (lf 738665112055087112) (lf 6107127827) (lf 6107127827)) (node (lf 1630279) (lf 1098987168514957382) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 1044928579018031146) (lf 16846250187) (lf 16846250187)) (lf 3359063))) (node (node (node (lf 2617368583) (lf 1008926176385433690) (lf 2617368583) (lf 2617368583)) (node (lf 1466531) (lf 105013292957716) (lf 1466531) (lf 1466531)) (node (lf 1522266157846519826) (lf 74774038839304) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 136905775456441) (lf 936852083834486844) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1155205) (lf 138548935098396) (lf 1155205) (lf 1155205)) (node (lf 91276186993368266130636814) (lf 860280998456541222) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15101305051) (lf 828743699055116308) (lf 15101305051) (lf 15101305051)) (lf 8658034753)) (node (node (lf 86321931657349) (lf 8265105215404137693238) (lf 86321931657349) (lf 86321931657349)) (node (lf 9224227824150620029098) (lf 105015306551346) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852630117) (lf 8560136017098110894116) (lf 7852630117) (lf 7852630117)) (lf 3326257)) (node (node (lf 51131384569877) (lf 1004411577682149384) (lf 51131384569877) (lf 51131384569877)) (node (lf 15637995657) (lf 122609505861712) (lf 15637995657) (lf 15637995657)) (node (lf 16040911023) (lf 97863783039024) (lf 16040911023) (lf 16040911023)) (lf 3375457))) (node (node (node (lf 13745036271621) (lf 7600923328666862616592) (lf 13745036271621) (lf 13745036271621)) (node (lf 10847144912192639614982) (lf 1004418175557320724) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16443482261) (lf 8560136001704948105224) (lf 16443482261) (lf 16443482261)) (node (lf 16980598971) (lf 127550597431384) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892968591) (lf 138550143057966) (lf 13892968591) (lf 13892968591)) (node (lf 102816619585683) (lf 1004423674323501094) (lf 102816619585683) (lf 102816619585683)) (node (lf 16980353181) (lf 7305757411287486660628) (lf 16980353181) (lf 16980353181)) (lf 3293443)) (node (node (lf 14429642899) (lf 1080981572138221646) (lf 14429642899) (lf 14429642899)) (node (lf 16980123837) (lf 105015709204536) (lf 16980123837) (lf 16980123837)) (node (lf 16040927463) (lf 6936741474914936373286) (lf 16040927463) (lf 16040927463)) (lf 3408193)) (node (node (lf 8117414157133615890572) (lf 1099000913752653832) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13893197963) (lf 120959097602136) (lf 13893197963) (lf 13893197963)) (node (lf 16846332147) (lf 108858899480624) (lf 16846332147) (lf 16846332147)) (lf 3195245)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (node (lf 1318945) (lf 891789698409218060) (lf 1318945) (lf 1318945)) (node (lf 43435743043599) (lf 134153237332076) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980549861) (lf 1044932977064869938) (lf 16980549861) (lf 16980549861))) (node (node (lf 2885787659) (lf 123155503644696) (lf 2885787659) (lf 2885787659)) (node (lf 1044936279761125512) (lf 1004403882979688484) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 53332287348761) (lf 8560117989505461846028) (lf 53332287348761) (lf 53332287348761)) (lf 9445872513900345000124)) (node (node (lf 936836693155233932) (lf 16107618358) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1515577) (lf 1044957720505810986) (lf 1515577) (lf 1515577)) (node (lf 1153045214564843680) (lf 747687705345048612) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3326229)) (node (node (lf 101715631349909) (lf 1135043461646352504) (lf 101715631349909) (lf 101715631349909)) (node (lf 1153027620231151800) (lf 1099000917242314812) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16712016101) (lf 8560136018197622521894) (lf 16712016101) (lf 16712016101)) (lf 3293515))) (node (node (node (lf 172037) (lf 13087801408) (lf 172037) (lf 172037)) (node (lf 12953329817) (lf 105012756578316) (lf 12953329817) (lf 12953329817)) (node (lf 184724396580880) (lf 747672308155727880) (lf 184724396580880) (lf 184724396580880)) (node (lf 2039929) (lf 8560235107285029503032) (lf 2039929) (lf 2039929))) (node (node (lf 1206980094371930122) (lf 1080987066072563736) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 12684976293) (lf 990896932388569124) (lf 12684976293) (lf 12684976293)) (node (lf 9224371956933029675162) (lf 7674584206371291693076) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056383)) (node (node (lf 14161436819) (lf 119861129461846) (lf 14161436819) (lf 14161436819)) (node (lf 1531963) (lf 127556167467056) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 7674647265562168016932) (lf 1990887) (lf 1990887)) (lf 3227941)) (node (node (lf 12550643867) (lf 1004393985495842824) (lf 12550643867) (lf 12550643867)) (node (lf 1468229558850871302) (lf 111063492919370) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1639378441399517284) (lf 6936804527508742930474) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3211609))) (node (node (node (lf 9597689991) (lf 5756068777307456864272) (lf 9597689991) (lf 9597689991)) (node (lf 1315106069256880132) (lf 828743699524943892) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14698602707) (lf 6936804508817045258248) (lf 14698602707) (lf 14698602707)) (node (lf 9445854497302812360888) (lf 1044938474623008828) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3154255887) (lf 8265105201110486532124) (lf 3154255887) (lf 3154255887)) (node (lf 131403384971407) (lf 1004400584578973734) (lf 131403384971407) (lf 131403384971407)) (node (lf 16980353243) (lf 990873288056373268) (lf 16980353243) (lf 16980353243)) (lf 17249050817)) (node (node (lf 702645114753925252) (lf 9150449853951027707962) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1548349) (lf 1044932977064927282) (lf 1548349) (lf 1548349)) (node (lf 7852564517) (lf 8560199067492894195748) (lf 7852564517) (lf 7852564517)) (lf 3309875)) (node (node (lf 85837127663781805736280076) (lf 1004418174752014344) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15570878600) (lf 1044957723055947856) (lf 15570878600) (lf 15570878600)) (node (lf 140753663541480) (lf 990893079265738800) (lf 140753663541480) (lf 140753663541480)) (lf 3490145))) (node (node (node (lf 1188963496839159814) (lf 1080987065535692816) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12282290311) (lf 990873288258060308) (lf 12282290311) (lf 12282290311)) (node (lf 134155184259220) (lf 6789068428839538032652) (lf 134155184259220) (lf 134155184259220)) (lf 16846250171)) (node (node (lf 26939175854089) (lf 1080963977804431406) (lf 26939175854089) (lf 26939175854089)) (node (lf 837769598262853778) (lf 105014501408806) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 778327) (lf 9002857866071852417044) (lf 778327) (lf 778327)) (lf 3178761)) (node (node (lf 1253401) (lf 1135039061318139982) (lf 1253401) (lf 1253401)) (node (lf 532543) (lf 1044957721445335096) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 891803990382477350) (lf 16040911047) (lf 16040911047)) (lf 3547567)) (node (node (lf 86441664369572614215221262) (lf 860277698176778252) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129207314800843) (lf 127558314950744) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880243) (lf 114356457701424) (lf 16577880243) (lf 16577880243)) (lf 3342701))))) (node (node (node (node (node (lf 155653) (lf 3309941) (lf 155653) (lf 155653)) (node (lf 1826977) (lf 1004393985764278284) (lf 1826977) (lf 1826977)) (node (lf 14027415693) (lf 134155384815704) (lf 14027415693) (lf 14027415693)) (node (lf 2007157) (lf 134148203937840) (lf 2007157) (lf 2007157))) (node (node (lf 1122439) (lf 7895909108658213191704) (lf 1122439) (lf 1122439)) (node (lf 15637733541) (lf 122605479493652) (lf 15637733541) (lf 15637733541)) (node (lf 65426781003847) (lf 738667310608580620) (lf 65426781003847) (lf 65426781003847)) (lf 68727329366109)) (node (node (lf 44533509398541) (lf 9297996778346138517550) (lf 44533509398541) (lf 44533509398541)) (node (lf 1499191) (lf 860285396771553322) (lf 1499191) (lf 1499191)) (node (lf 1827023) (lf 9002947938064399990804) (lf 1827023) (lf 1827023)) (lf 3178765)) (node (node (lf 48932092846101) (lf 1080987070233313366) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564859) (lf 1099000916973879352) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 6789203551122010554406) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293509))) (node (node (node (lf 1597587) (lf 878287699444989976) (lf 1597587) (lf 1597587)) (node (lf 2214797329) (lf 1004417075508805644) (lf 2214797329) (lf 2214797329)) (node (lf 131405532717255) (lf 666607514862911496) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986667575) (lf 7674692312553558081592) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403029131) (lf 8043645190834743672856) (lf 10403029131) (lf 10403029131)) (node (lf 10994736874783047434250) (lf 909832139095752740) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1549304248486510616) (lf 8560136003903971360780) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 1056887)) (node (node (lf 5570207763) (lf 16107651130) (lf 5570207763) (lf 5570207763)) (node (lf 1405158271937331224) (lf 105015708942384) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 942183) (lf 765702103854563364) (lf 942183) (lf 942183)) (lf 3391773)) (node (node (lf 828746454143238280) (lf 12818571352) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1663171) (lf 108864469663814) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 1098969576329019430) (lf 7449976939) (lf 7449976939)) (lf 3211601))) (node (node (node (lf 10000375941) (lf 1966275) (lf 10000375941) (lf 10000375941)) (node (lf 303139) (lf 1099000914021089292) (lf 303139) (lf 303139)) (node (lf 1974481) (lf 6936741458422261956616) (lf 1974481) (lf 1974481)) (node (lf 70926621024345) (lf 9003056044246666379320) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10537246859) (lf 100066027552796) (lf 10537246859) (lf 10537246859)) (node (lf 12617859236) (lf 1044957720103157796) (lf 12617859236) (lf 12617859236)) (node (lf 53332555816989) (lf 6936723450620822208532) (lf 53332555816989) (lf 53332555816989)) (lf 1958079)) (node (node (lf 1243008891927830546) (lf 16107913306) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 94905178124558541550665770) (lf 1004403883919212594) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990819) (lf 7674674287159932289060) (lf 1990819) (lf 1990819)) (lf 3211559)) (node (node (lf 14698373275) (lf 1004400582565707784) (lf 14698373275) (lf 14698373275)) (node (lf 13893165191) (lf 1044946177043005514) (lf 13893165191) (lf 13893165191)) (node (lf 1957999) (lf 1044928579018358826) (lf 1957999) (lf 1957999)) (lf 3440987))) (node (node (node (lf 13355835527) (lf 8264843985735028801552) (lf 13355835527) (lf 13355835527)) (node (lf 30239724199943) (lf 1004406080929234964) (lf 30239724199943) (lf 30239724199943)) (node (lf 16309182611) (lf 828737105475076104) (lf 16309182611) (lf 16309182611)) (node (lf 8389615707) (lf 9003056046445689634876) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956875) (lf 9150593952646429409308) (lf 9731956875) (lf 9731956875)) (node (lf 35737416622097) (lf 1004411579695415334) (lf 35737416622097) (lf 35737416622097)) (node (lf 15101304989) (lf 7305739396888977145876) (lf 15101304989) (lf 15101304989)) (lf 9482761497348356702400)) (node (node (lf 5838675991) (lf 1080977173152120896) (lf 5838675991) (lf 5838675991)) (node (lf 12953559227) (lf 1004406083345154104) (lf 12953559227) (lf 12953559227)) (node (lf 134155989721252) (lf 990882084149723172) (lf 134155989721252) (lf 134155989721252)) (lf 3522871)) (node (node (lf 121508719730837) (lf 1044909887320743944) (lf 121508719730837) (lf 121508719730837)) (node (lf 1486246157188972619) (lf 115461539430482) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1990771) (lf 936852081955274800) (lf 1990771) (lf 1990771)) (lf 3260771)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 1826971) (lf 122604942131212) (lf 1826971) (lf 1826971)) (node (lf 13960298636) (lf 1099000919389798492) (lf 13960298636) (lf 13960298636)) (node (lf 1675407238955417700) (lf 134148204101680) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10268844169) (lf 9297861658262689251352) (lf 10268844169) (lf 10268844169)) (node (lf 12416491657) (lf 1004396186398179364) (lf 12416491657) (lf 12416491657)) (node (lf 103367511432038939215052822) (lf 828739301008605196) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 114852675792889672658288700)) (node (node (lf 82209907429036952849072140) (lf 1080987067548958766) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 101717107957927) (lf 1004406082405629994) (lf 101717107957927) (lf 101717107957927)) (node (lf 106390194929471084095471648) (lf 1098959680724205588) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3457297)) (node (node (lf 84628054252196339615170568) (lf 1080987070501748826) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738222010417) (lf 122608163684412) (lf 35738222010417) (lf 35738222010417)) (node (lf 1621361843598311524) (lf 828753596807315494) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3227975))) (node (node (node (lf 1409359877) (lf 1008913529116033048) (lf 1409359877) (lf 1409359877)) (node (lf 6509830161) (lf 76972190007308) (lf 6509830161) (lf 6509830161)) (node (lf 8191291231262545068174) (lf 666607517547266056) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712130743) (lf 846777892263657528) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624270987) (lf 8043744270026546003992) (lf 13624270987) (lf 13624270987)) (node (lf 15772016811) (lf 1004417077119418404) (lf 15772016811) (lf 15772016811)) (node (lf 50033349713947) (lf 1098955282677694476) (lf 50033349713947) (lf 50033349713947)) (lf 2105591)) (node (node (lf 10134659219) (lf 16107700288) (lf 10134659219) (lf 10134659219)) (node (lf 12416639129) (lf 111063492804656) (lf 12416639129) (lf 12416639129)) (node (lf 13060808272824844976162) (lf 891802890870849572) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3359007)) (node (node (lf 1946378251) (lf 666607518017028104) (lf 1946378251) (lf 1946378251)) (node (lf 21744091140) (lf 1044957722384859206) (lf 21744091140) (lf 21744091140)) (node (lf 7181262891) (lf 945849385739485226) (lf 7181262891) (lf 7181262891)) (lf 3227987))) (node (node (node (lf 1105927) (lf 1117010363385823267) (lf 1105927) (lf 1105927)) (node (lf 1351843) (lf 747678908379611156) (lf 1351843) (lf 1351843)) (node (lf 63228026216531) (lf 846751500763267080) (lf 63228026216531) (lf 63228026216531)) (node (lf 113643491687329514818043960) (lf 891816087560699964) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1187981) (lf 119857237147676) (lf 1187981) (lf 1187981)) (node (lf 12617810060) (lf 1098983323445657636) (lf 12617810060) (lf 12617810060)) (node (lf 1567305453124927516) (lf 6936741465019331723284) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 8658067553)) (node (node (lf 86321931657363) (lf 16913399932) (lf 86321931657363) (lf 86321931657363)) (node (lf 138001394393259) (lf 936846585403932722) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852597349) (lf 828752498637864996) (lf 7852597349) (lf 7852597349)) (lf 3244331)) (node (node (lf 18143888187405) (lf 860290892048072712) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486466157489704943750) (lf 945870277333106768) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943823) (lf 936846584397054000) (lf 16040943823) (lf 16040943823)) (lf 3244381))) (node (node (node (lf 7305658333200028598407) (lf 1080963975791165456) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10846928735012479320070) (lf 936830092729516052) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16443482323) (lf 7674692286165279014920) (lf 16443482323) (lf 16443482323)) (node (lf 16980599027) (lf 1044949470007853136) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706443) (lf 102266258800686) (lf 13892706443) (lf 13892706443)) (node (lf 11289668611578869858322) (lf 1004418176765280294) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 2072797) (lf 8117396136133673811988) (lf 2072797) (lf 2072797)) (lf 3227907)) (node (node (lf 12282175639) (lf 1135039060378615872) (lf 12282175639) (lf 12282175639)) (node (lf 16980091067) (lf 936849883938816056) (lf 16980091067) (lf 16980091067)) (node (lf 7449927719) (lf 1044925280752042020) (lf 7449927719) (lf 7449927719)) (lf 3522875)) (node (node (lf 8117414157133615939732) (lf 122604674187272) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12175328519692063694858) (lf 1044957723190165586) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 8255332403) (lf 1044938474622779440) (lf 8255332403) (lf 8255332403)) (lf 3211625)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 1564815) (lf 828739303625916428) (lf 1564815) (lf 1564815)) (node (lf 44535523139655) (lf 1099005865245966440) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104933028069) (lf 828760195219259442) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1138699) (lf 105563317338136) (lf 1138699) (lf 1138699)) (node (lf 101166211170440) (lf 1004400584444756004) (lf 101166211170440) (lf 101166211170440)) (node (lf 1108007568553853078) (lf 6936804511016068513804) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 139104664395965)) (node (node (lf 114909770817677) (lf 105565330604086) (lf 114909770817677) (lf 114909770817677)) (node (lf 9076653869361651925142) (lf 122606955724842) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1013431976714698912) (lf 747687701318516772) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3227925)) (node (node (lf 101715094462613) (lf 1117024664016584800) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115557171361) (lf 105015977803836) (lf 106115557171361) (lf 106115557171361)) (node (lf 16712016103) (lf 7305757421183091310630) (lf 16712016103) (lf 16712016103)) (lf 3162443))) (node (node (node (lf 2483134469) (lf 1008913529384468508) (lf 2483134469) (lf 2483134469)) (node (lf 12953329821) (lf 1044940126306500620) (lf 12953329821) (lf 12953329821)) (node (lf 53331750412305) (lf 6936714436824497684488) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577781943) (lf 936849883469054008) (lf 16577781943) (lf 16577781943))) (node (node (lf 7453250302387237781643) (lf 8265123213309972791320) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816082649227) (lf 105014367027236) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410684874907) (lf 1098955282677858316) (lf 120410684874907) (lf 120410684874907)) (lf 2056439)) (node (node (lf 12013723795) (lf 123159127523406) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184537) (lf 12818513968) (lf 136902151184537) (lf 136902151184537)) (node (lf 1876163) (lf 1044925280483147812) (lf 1876163) (lf 1876163)) (lf 3522847)) (node (node (lf 6107127819) (lf 1004392885984198664) (lf 6107127819) (lf 6107127819)) (node (lf 47834057990151) (lf 1099000917913403462) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250155) (lf 93465736511530) (lf 16846250155) (lf 16846250155)) (lf 3424599))) (node (node (node (lf 4764852231) (lf 131956429316192) (lf 4764852231) (lf 4764852231)) (node (lf 1351717) (lf 122605479002132) (lf 1351717) (lf 1351717)) (node (lf 1522279351986053138) (lf 1098953083654111240) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 136905641238713) (lf 8117513251714218213436) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1286285) (lf 9297996768450533867548) (lf 1286285) (lf 1286285)) (node (lf 91277957943850287122169870) (lf 1004396186532397094) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101305051) (lf 846758097833033748) (lf 15101305051) (lf 15101305051)) (lf 8657838145)) (node (node (lf 10537345173) (lf 1080981570527608886) (lf 10537345173) (lf 10537345173)) (node (lf 9224227824150620029082) (lf 122607492595762) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 893029) (lf 7674737337554715590692) (lf 893029) (lf 893029)) (lf 3162419)) (node (node (lf 51131384569869) (lf 909801897895477256) (lf 51131384569869) (lf 51131384569869)) (node (lf 15638077577) (lf 990906273606893648) (lf 15638077577) (lf 15638077577)) (node (lf 16040714415) (lf 846777889042399280) (lf 16040714415) (lf 16040714415)) (lf 3408225))) (node (node (node (lf 9739988966106397196292) (lf 8265006115321614434320) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 105013293285396) (lf 12282355879) (lf 12282355879)) (node (lf 16376365266) (lf 846751503984590856) (lf 16376365266) (lf 16376365266)) (node (lf 16846315739) (lf 1099005860212703320) (lf 16846315739) (lf 16846315739))) (node (node (lf 1187857) (lf 6863008546213539004462) (lf 1187857) (lf 1187857)) (node (lf 133603213631667) (lf 1044940128051331110) (lf 133603213631667) (lf 133603213631667)) (node (lf 1826911) (lf 846758099712180244) (lf 1826911) (lf 1826911)) (lf 3318163)) (node (node (lf 12282159239) (lf 8265123242996786741326) (lf 12282159239) (lf 12282159239)) (node (lf 16980091037) (lf 122607895248952) (lf 16980091037) (lf 16980091037)) (node (lf 16577798375) (lf 801731996492890150) (lf 16577798375) (lf 16577798375)) (lf 3440961)) (node (node (lf 270359) (lf 860268902083624972) (lf 270359) (lf 270359)) (node (lf 15772377291) (lf 122610311200856) (lf 15772377291) (lf 15772377291)) (node (lf 16443662547) (lf 111057922768944) (lf 16443662547) (lf 16443662547)) (lf 3244397)))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 2214830105) (lf 1004411577950584844) (lf 2214830105) (lf 2214830105)) (node (lf 100949364644900102929465358) (lf 134148204101727) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135043461982863588) (lf 8560280139982768406578) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5033271307) (lf 16107372568) (lf 5033271307) (lf 5033271307)) (node (lf 127555698213000) (lf 860290893927120932) (lf 127555698213000) (lf 127555698213000)) (node (lf 66526426882073) (lf 828739304498331660) (lf 66526426882073) (lf 66526426882073)) (lf 1153060609606779068)) (node (node (lf 936836693155233928) (lf 136351656640566) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35737953558553) (lf 105014769844266) (lf 35737953558553) (lf 35737953558553)) (node (lf 843877) (lf 6789167521225479897124) (lf 843877) (lf 843877)) (lf 3375385)) (node (node (lf 101715094446217) (lf 122606552866852) (lf 101715094446217) (lf 101715094446217)) (node (lf 9445602264933595545760) (lf 936857580520210502) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1908965) (lf 846767996659007526) (lf 1908965) (lf 1908965)) (lf 3359055))) (node (node (node (lf 303109) (lf 14362894422) (lf 303109) (lf 303109)) (node (lf 15100813465) (lf 76973062479884) (lf 15100813465) (lf 15100813465)) (node (lf 1712335) (lf 6567788562548890320904) (lf 1712335) (lf 1712335)) (node (lf 70926621122649) (lf 990893079266000952) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1206980094170578948) (lf 9298167903037351002136) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11476967565) (lf 990882084351082532) (lf 11476967565) (lf 11476967565)) (node (lf 9224371956933029609626) (lf 738671708655091732) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2023663)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064487979) (lf 12818677808) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 801730899531415588) (lf 1892547) (lf 1892547)) (lf 3260709)) (node (node (lf 14698127515) (lf 765686709819359240) (lf 14698127515) (lf 14698127515)) (node (lf 1468229559387742214) (lf 111057050468426) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 200118431989860) (lf 828755795830571050) (lf 200118431989860) (lf 200118431989860)) (lf 3277145))) (node (node (node (lf 10134560903) (lf 83572547584016) (lf 10134560903) (lf 10134560903)) (node (lf 1315106069256880132) (lf 860288693830090772) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16309215443) (lf 7453313342881852227592) (lf 16309215443) (lf 16309215443)) (node (lf 1153058410315284664) (lf 103361341489212) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5301739535) (lf 9298122869240100470812) (lf 5301739535) (lf 5301739535)) (node (lf 855780147877691534) (lf 860288695038050342) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832853149) (lf 81371108605972) (lf 14832853149) (lf 14832853149)) (lf 17249018081)) (node (node (lf 1237015) (lf 1080983769819332666) (lf 1237015) (lf 1237015)) (node (lf 35738222026781) (lf 1044957721042681906) (lf 35738222026781) (lf 35738222026781)) (node (lf 827429) (lf 936838888352776228) (lf 827429) (lf 827429)) (lf 3326259)) (node (node (lf 85837127663781805736230924) (lf 105012487979016) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15570960520) (lf 114356457824336) (lf 15570960520) (lf 15570960520)) (node (lf 132507124957392) (lf 1044936275599491120) (lf 132507124957392) (lf 132507124957392)) (lf 3514795))) (node (node (node (lf 1188963496839159812) (lf 1117024658647875600) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 15503646887) (lf 1004423673115541524) (lf 15503646887) (lf 15503646887)) (node (lf 16376365204) (lf 6936642381429482881036) (lf 16376365204) (lf 16376365204)) (lf 16846119099)) (node (node (lf 44531361898505) (lf 9297978763947629002798) (lf 44531361898505) (lf 44531361898505)) (node (lf 1089973376620322978) (lf 122606687453222) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 778319) (lf 9002902902068126203924) (lf 778319) (lf 778319)) (lf 3211529)) (node (node (lf 48929945346069) (lf 8265123247394833252438) (lf 48929945346069) (lf 48929945346069)) (node (lf 516155) (lf 105015709368376) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 936839987327270950) (lf 16040911015) (lf 16040911015)) (lf 3178821)) (node (node (lf 1319067) (lf 738667311078342668) (lf 1319067) (lf 1319067)) (node (lf 120410416439435) (lf 12818677848) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846315731) (lf 1098992666072973360) (lf 16846315731) (lf 16846315731)) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (node (lf 1269911) (lf 860280996711710732) (lf 1269911) (lf 1269911)) (node (lf 14832722061) (lf 1044957723861254236) (lf 14832722061) (lf 14832722061)) (node (lf 13724936103172250681444) (lf 1044956066809086000) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731907717) (lf 8043483061248158040088) (lf 9731907717) (lf 9731907717)) (node (lf 12416508041) (lf 860278799299035172) (lf 12416508041) (lf 12416508041)) (node (lf 47834326425623) (lf 8560027917512914272268) (lf 47834326425623) (lf 47834326425623)) (lf 68727329366077)) (node (node (lf 44533509398537) (lf 8265105211006091182126) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339772796967) (lf 860288695306485802) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843297) (lf 9002956945263654748180) (lf 1843297) (lf 1843297)) (lf 3244301)) (node (node (lf 48932092846089) (lf 9298167937122211463254) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564855) (lf 936852082962071612) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 8560090982201348735014) (lf 1908841) (lf 1908841)) (lf 3342661))) (node (node (node (lf 7158066364012550996100) (lf 13087473688) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362346521) (lf 945832893937762316) (lf 4362346521) (lf 4362346521)) (node (lf 131405532717199) (lf 6789068426640514777096) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130803) (lf 7748479288848530505784) (lf 16712130803) (lf 16712130803))) (node (node (lf 11476770955) (lf 8265006119719660945432) (lf 11476770955) (lf 11476770955)) (node (lf 10994736881380117200906) (lf 1004413778584485924) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1794139) (lf 936825695555420172) (lf 1794139) (lf 1794139)) (lf 1007727)) (node (node (lf 5570224147) (lf 138550948364346) (lf 5570224147) (lf 5570224147)) (node (lf 12953526455) (lf 122607894986800) (lf 12953526455) (lf 12953526455)) (node (lf 942187) (lf 801730896981262372) (lf 942187) (lf 942187)) (lf 3440925)) (node (node (lf 828750302635278472) (lf 127558314950719) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1728707) (lf 122608834773062) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 801734195516145706) (lf 8255283307) (lf 8255283307)) (lf 3244369))) (node (node (node (lf 11074117765) (lf 963883580894396494) (lf 11074117765) (lf 11074117765)) (node (lf 319523) (lf 860277698713649172) (lf 319523) (lf 319523)) (node (lf 1712273) (lf 765686710691774472) (lf 1712273) (lf 1712273)) (node (lf 66527500640313) (lf 1098979471933669432) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1155211) (lf 102265050841116) (lf 1155211) (lf 1155211)) (node (lf 11409850508) (lf 105014367191076) (lf 11409850508) (lf 11409850508)) (node (lf 68725718605853) (lf 9002758786880050085908) (lf 68725718605853) (lf 68725718605853)) (lf 9445859000902036996286)) (node (node (lf 1243006692703223812) (lf 16107962464) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 94905178124558541550665754) (lf 860290894866645042) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8929278100447367282850) (lf 7748461263454904713252) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309863)) (node (node (lf 8043618171440365453450) (lf 828737104602660872) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15503909063) (lf 1044957722653294666) (lf 15503909063) (lf 15503909063)) (node (lf 7449927727) (lf 1044928579286925354) (lf 7449927727) (lf 7449927727)) (lf 3490139))) (node (node (node (lf 11208417415) (lf 1080949682139791376) (lf 11208417415) (lf 11208417415)) (node (lf 56628540203047) (lf 891794096455729172) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410953375891) (lf 9002839845076273135624) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389615675) (lf 1044946171204403274) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956871) (lf 1135039057962696732) (lf 9731956871) (lf 9731956871)) (node (lf 167130062790702) (lf 1004413778718703654) (lf 167130062790702) (lf 167130062790702)) (node (lf 16980386013) (lf 7453313349478921994260) (lf 16980386013) (lf 16980386013)) (lf 3162371)) (node (node (lf 5838921751) (lf 1080981571198697536) (lf 5838921751) (lf 5838921751)) (node (lf 106115557187741) (lf 891813887665029176) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892455) (lf 1044925280483475492) (lf 1892455) (lf 1892455)) (lf 3211577)) (node (node (lf 121508719730829) (lf 1044957718224109576) (lf 121508719730829) (lf 121508719730829)) (node (lf 1486237360290619402) (lf 122609640079442) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 7852679251) (lf 945859281344233520) (lf 7852679251) (lf 7852679251)) (lf 3309923)))) (node (node (node (node (lf 286731) (lf 3506553) (lf 286731) (lf 286731)) (node (lf 1237135) (lf 801717705861644300) (lf 1237135) (lf 1237135)) (node (lf 14765605004) (lf 127556167499880) (lf 14765605004) (lf 14765605004)) (node (lf 139104933028083) (lf 6936804531906789441586) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10268844169) (lf 1080959578281459736) (lf 10268844169) (lf 10268844169)) (node (lf 15637880997) (lf 105014366699556) (lf 15637880997) (lf 15637880997)) (node (lf 1108007568553951430) (lf 846753699786522636) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 114852675792889672121417788)) (node (node (lf 82209907429036952849072136) (lf 1117024660661141550) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135802102669479) (lf 1004411579963850794) (lf 135802102669479) (lf 135802102669479)) (node (lf 106390194929471083827036192) (lf 9003001981259928535060) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3490065)) (node (node (lf 84628054252200188107210760) (lf 9150593986731289870426) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 96718788228421268288241696) (lf 1004423675799896124) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 197920146923622) (lf 8560118003799113007142) (lf 197920146923622) (lf 197920146923622)) (lf 3260743))) (node (node (node (lf 2483101701) (lf 131954482806808) (lf 2483101701) (lf 2483101701)) (node (lf 6510092321) (lf 122604942458892) (lf 6510092321) (lf 6510092321)) (node (lf 8781650092566125297806) (lf 9002677715489687502856) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880279) (lf 9002857885863061717048) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476885643) (lf 8265105198911463276568) (lf 11476885643) (lf 11476885643)) (node (lf 12550758539) (lf 945860936114782244) (lf 12550758539) (lf 12550758539)) (node (lf 104576584825608357357961242) (lf 8560280119092047478796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105583)) (node (node (lf 10403094675) (lf 136352327729216) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 114355585286192) (lf 16711622839) (lf 16711622839)) (node (lf 1892581) (lf 936838887815643172) (lf 1892581) (lf 1892581)) (lf 3408159)) (node (node (lf 3959660571) (lf 1004384089891045384) (lf 3959660571) (lf 3959660571)) (node (lf 21744091140) (lf 108858899685446) (lf 21744091140) (lf 21744091140)) (node (lf 16040943819) (lf 93464394334250) (lf 16040943819) (lf 16040943819)) (lf 3277139))) (node (node (node (lf 2617319431) (lf 1117010368419266646) (lf 2617319431) (lf 2617319431)) (node (lf 1368227) (lf 1004393986301149204) (lf 1368227) (lf 1368227)) (node (lf 50033618214931) (lf 936823494652854280) (lf 50033618214931) (lf 50033618214931)) (node (lf 113643749955258445145505848) (lf 8560199080687033729084) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537246853) (lf 123155772080156) (lf 10537246853) (lf 10537246853)) (node (lf 1433647) (lf 1098968476817285156) (lf 1433647) (lf 1433647)) (node (lf 12839492374438441861148) (lf 7674611227969055965204) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8658067521)) (node (node (lf 10268876947) (lf 1080969475899523126) (lf 10268876947) (lf 10268876947)) (node (lf 138001260109979) (lf 1004417078058942514) (lf 138001260109979) (lf 138001260109979)) (node (lf 860261) (lf 7674692301558441803812) (lf 860261) (lf 860261)) (lf 3309867)) (node (node (lf 33537050976269) (lf 846751503112175624) (lf 33537050976269) (lf 33537050976269)) (node (lf 15638077639) (lf 1004418179583852624) (lf 15638077639) (lf 15638077639)) (node (lf 16040943791) (lf 990889780730806320) (lf 16040943791) (lf 16040943791)) (lf 3277149))) (node (node (node (lf 1122313) (lf 7084387473004291375120) (lf 1122313) (lf 1122313)) (node (lf 10847144912193109418018) (lf 1004417076045676564) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14832787605) (lf 7748479262460251439112) (lf 14832787605) (lf 14832787605)) (node (lf 16980599019) (lf 1098992666073202768) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745222791) (lf 105564793733166) (lf 11745222791) (lf 11745222791)) (node (lf 11289920813158002606098) (lf 122606687289382) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1810589) (lf 8560117993903508357140) (lf 1810589) (lf 1810589)) (lf 3252619)) (node (node (lf 14429659287) (lf 8043744299713359953998) (lf 14429659287) (lf 14429659287)) (node (lf 139100906021021) (lf 1004417078461595704) (lf 139100906021021) (lf 139100906021021)) (node (lf 7986798631) (lf 1098968476817391652) (lf 7986798631) (lf 7986798631)) (lf 3350935)) (node (node (lf 8117414157133615939724) (lf 1098983321566609416) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14698537163) (lf 122609640243282) (lf 14698537163) (lf 14698537163)) (node (lf 7718199347) (lf 103361341259824) (lf 7718199347) (lf 7718199347)) (lf 3309929)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 1826959) (lf 1004403881369075724) (lf 1826959) (lf 1826959)) (node (lf 61028331806795) (lf 1099005860212703327) (lf 61028331806795) (lf 61028331806795)) (node (lf 16980582645) (lf 8117414167024857743410) (lf 16980582645) (lf 16980582645))) (node (node (lf 1006739467) (lf 117657945423896) (lf 1006739467) (lf 1006739467)) (node (lf 127555698213028) (lf 860288694903832612) (lf 127555698213028) (lf 127555698213028)) (node (lf 9076798001593970114710) (lf 7674674273965792755724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153060609606975708)) (node (node (lf 720655664502898824) (lf 117659958689846) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651826838) (lf 1004423674591936554) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214564941984) (lf 6789149506826970382372) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3277077)) (node (node (lf 101715094462601) (lf 1135039062526099552) (lf 101715094462601) (lf 101715094462601)) (node (lf 141300197728441) (lf 122608163848252) (lf 141300197728441) (lf 141300197728441)) (node (lf 1908967) (lf 7674692302657953431590) (lf 1908967) (lf 1908967)) (lf 3244363))) (node (node (node (lf 106501) (lf 1116999920441557020) (lf 106501) (lf 106501)) (node (lf 15100813469) (lf 1044912086343999500) (lf 15100813469) (lf 15100813469)) (node (lf 184724396580942) (lf 738665111585325064) (lf 184724396580942) (lf 184724396580942)) (node (lf 16577650871) (lf 8560226100085774745656) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155085) (lf 9150566928849641881624) (lf 1155085) (lf 1155085)) (node (lf 129204361715851) (lf 90166329540644) (lf 129204361715851) (lf 129204361715851)) (node (lf 9224371956933029675210) (lf 6789140490831622602772) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056431)) (node (node (lf 14161207443) (lf 16107814990) (lf 14161207443) (lf 14161207443)) (node (lf 16711622809) (lf 120959097602096) (lf 16711622809) (lf 16711622809)) (node (lf 1876131) (lf 90167201628196) (lf 1876131) (lf 1876131)) (lf 3178789)) (node (node (lf 6107389979) (lf 860278797419986952) (lf 6107389979) (lf 6107389979)) (node (lf 1468229559387799623) (lf 936859779543466058) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 15772246187) (lf 1098971775351783466) (lf 15772246187) (lf 15772246187)) (lf 3490135))) (node (node (node (lf 4764917767) (lf 1117015865977405536) (lf 4764917767) (lf 4764917767)) (node (lf 160531180961796) (lf 801722103908155412) (lf 160531180961796) (lf 160531180961796)) (node (lf 1522279352254488594) (lf 6936777487219280986120) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 141303956185273) (lf 8560235109484052758588) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1171471) (lf 8265006121918684200988) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 105014500917286) (lf 96218744414351) (lf 96218744414351)) (node (lf 1810651) (lf 936830091722620948) (lf 1810651) (lf 1810651)) (lf 17249050873)) (node (node (lf 10268876933) (lf 1080987068085829686) (lf 10268876933) (lf 10268876933)) (node (lf 9224227824150619963546) (lf 1004423675128807474) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693605) (lf 891802892078989348) (lf 7315693605) (lf 7315693605)) (lf 3195187)) (node (node (lf 85835946946058649289785356) (lf 936823495659749384) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15570960582) (lf 1004423677142073424) (lf 15570960582) (lf 15570960582)) (node (lf 8855513644349823500462) (lf 936849882931986480) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3440993))) (node (node (node (lf 1188959098322862084) (lf 1080969473349386256) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11745419399) (lf 81370236518420) (lf 11745419399) (lf 11745419399)) (node (lf 14765670548) (lf 9002857859474782650376) (lf 14765670548) (lf 14765670548)) (node (lf 16846315707) (lf 134148204101720) (lf 16846315707) (lf 16846315707))) (node (node (lf 26939175854093) (lf 7084369475098456277038) (lf 26939175854093) (lf 26939175854093)) (node (lf 133602945163411) (lf 1044926379995160614) (lf 133602945163411) (lf 133602945163411)) (node (lf 794719) (lf 8560136008302017871892) (lf 794719) (lf 794719)) (lf 3326211)) (node (node (lf 14429642887) (lf 1080983771161509966) (lf 14429642887) (lf 14429642887)) (node (lf 1135012671898730652) (lf 1004423675531460664) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15638257863) (lf 828753594659766310) (lf 15638257863) (lf 15638257863)) (lf 3506497)) (node (node (lf 221199) (lf 666609717040283660) (lf 221199) (lf 221199)) (node (lf 14698504331) (lf 127556167467096) (lf 14698504331) (lf 14698504331)) (node (lf 16443662515) (lf 114355115524144) (lf 16443662515) (lf 16443662515)) (lf 3260781)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (node (lf 2214830097) (lf 909804096918732812) (lf 2214830097) (lf 2214830097)) (node (lf 100949364644900102929432590) (lf 134155384815724) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147479) (lf 1044932977333436466) (lf 8121147479) (lf 8121147479))) (node (node (lf 2885804043) (lf 136349643374616) (lf 2885804043) (lf 2885804043)) (node (lf 127555698196616) (lf 891817740586237988) (lf 127555698196616) (lf 127555698196616)) (node (lf 66526963769369) (lf 9002839847275296391180) (lf 66526963769369) (lf 66526963769369)) (lf 1139548161054572732)) (node (node (lf 936836693155217544) (lf 138550679928886) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 66524816023607) (lf 122606955888682) (lf 66524816023607) (lf 66524816023607)) (node (lf 876645) (lf 7453250307880231714852) (lf 876645) (lf 876645)) (lf 3424537)) (node (node (lf 6789122479188201341064) (lf 122606687084582) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1153027620231151776) (lf 1004417079401119814) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1974505) (lf 91266713583654) (lf 1974505) (lf 1974505)) (lf 3457359))) (node (node (node (lf 9463472261) (lf 15033983072) (lf 9463472261) (lf 9463472261)) (node (lf 12953329809) (lf 122604942622732) (lf 12953329809) (lf 12953329809)) (node (lf 15101206735) (lf 6936723444023752441864) (lf 15101206735) (lf 15101206735)) (node (lf 66528306077785) (lf 1044936275599753272) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1206980094371930116) (lf 1117024659184746520) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 12684976269) (lf 1004423674189283364) (lf 12684976269) (lf 12684976269)) (node (lf 9224371956382669815962) (lf 8560027921910960783380) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2023647)) (node (node (lf 1220629) (lf 16107880534) (lf 1220629) (lf 1220629)) (node (lf 33539064487963) (lf 14966161456) (lf 33539064487963) (lf 33539064487963)) (node (lf 1990891) (lf 6936804524210208047140) (lf 1990891) (lf 1990891)) (lf 3309861)) (node (node (lf 12550627475) (lf 105012487651336) (lf 12550627475) (lf 12550627475)) (node (lf 12027736550504854511622) (lf 122609103208522) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 200119438647402) (lf 8560118005998136262698) (lf 200119438647402) (lf 200119438647402)) (lf 3342681))) (node (node (node (lf 11208302727) (lf 7084234350616960499728) (lf 11208302727) (lf 11208302727)) (node (lf 1351813) (lf 828743701672427540) (lf 1351813) (lf 1351813)) (node (lf 14430134419) (lf 7674674271766769500168) (lf 14430134419) (lf 14430134419)) (node (lf 1121531563521933496) (lf 1098981670956761148) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5301723147) (lf 1080983767806066716) (lf 5301723147) (lf 5301723147)) (node (lf 1071961176664260774) (lf 1004403883113906214) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 139103053766813) (lf 1098959680723877908) (lf 139103053766813) (lf 139103053766813)) (lf 17249018049)) (node (node (lf 1677910035) (lf 9298140900131284402234) (lf 1677910035) (lf 1677910035)) (node (lf 68723839311931) (lf 122607492759602) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443580645) (lf 8560226089090658467876) (lf 16443580645) (lf 16443580645)) (lf 3359031)) (node (node (lf 86322065875085) (lf 122604674023432) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 122609506025552) (lf 1663051) (lf 1663051)) (node (lf 140753663541456) (lf 101162317971504) (lf 140753663541456) (lf 140753663541456)) (lf 3539297))) (node (node (node (lf 9731907719) (lf 1135039057157390352) (lf 9731907719) (lf 9731907719)) (node (lf 8486322024707295297670) (lf 1044916484390510612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1761367) (lf 666609716570521612) (lf 1761367) (lf 1761367)) (lf 2072701)) (node (node (lf 44533509398543) (lf 8043618181331607306286) (lf 44533509398543) (lf 44533509398543)) (node (lf 1089971177395601554) (lf 1098983323579875366) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1843423) (lf 9002920916466635718676) (lf 1843423) (lf 1843423)) (lf 3260681)) (node (node (lf 48930482233365) (lf 1080983771698380886) (lf 48930482233365) (lf 48930482233365)) (node (lf 516151) (lf 101162318291000) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 990883183661023270) (lf 16577781959) (lf 16577781959)) (lf 3195205)) (node (node (lf 1319063) (lf 1004392886252634124) (lf 1319063) (lf 1319063)) (node (lf 129206509461643) (lf 7248535640) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846315699) (lf 115455969345584) (lf 16846315699) (lf 16846315699)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p25193 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f9c29641fb8e6607ea398c73503f51cb639881fa8def1cb40fd40118dee0042379c6f300211bb637680108dcf1b9c008434386fa0d0a1a3c37d068d0d261be8348895f13e4257448b89f6122a246c4fb0919108627e8420883f13f420f450b89ee142a755c22f1e8919ce1c2867287431404755424184820e82798c2511e693c4e1c28f309dcb1b547724eff8b5a3c4a776c6011dfd09762ab825c9d73094c75c4e898a023bb226fc4df1d110b7e1c482de896f140425b4401874a1002043c253010d10b6282842c8857141421544318a0a10c2189c38706250c5e1c3831686330e1c18c4359870a0d621a9c38506a50d461c2835084ff093c13f42fb84a60bea17fc25305fd11ae1d3846a892f140c24b44958a061252249c50309250c461c38310862b0e1c18a430384a60c0a17ec25305f90c0612983008573094415c43cd87460f32247c503091d1246281849087370e0c1cd439d87060e721ccc3830731145e27f8516897f140425f44bb8a0212ea25cc501097112f628084bc8a2b13fc28a451389fe144a28cc4ff0a313d261d18f489d6b140c75a41f384a607ca760c3871d81160627f84e10b013d9e2af861c9ecb062c7b1c7d70e3f203438f4f6182aa06827afc44702310ebe1d781489ebb04947854f5b8a7618723dbc7dd0f6d1d8640687609eb30aa41a84f57837607a27aac60b07623d4e3c288049ea3048c7854f4f846a0e7a7a6c23b073d3d2e38c88049e9301ac2c183cc9e8f03bc07580269e8b13dc36a850a89c7138c28b4e7d838639f27a1c16f1e711cae3bd872a9e6f08bc79b46738ce60d4a287c4f70a1d3d061c3816d06213cfe3eb880b901a202a79ec11f0ef93c2e01d8147075f3c2c1d74f3b874e11e20dcc1b9018607a279cc5030c660f1c24a4f3789ee1b542858ee907213cd61d285b70a8d0d561c283548b0308f428b457d8b0215f43634f3385520d4a177c24b05dd3cc633983549e5f15a4028858d00f21c063f787d10e010d5e1c283569e5b0e14339835685c70e241714f2b870608d41cc4f298a9e1632793c2df1e4b174c2e785469e47120425246e387ba3a141ed43a18dc60e82790c54f075d3c7e78f8c4b0206323278fc105020e3082497ccd31896060c6ec491d9e3e24bc48a8323123924be18e8321125d3c7e44f8891063e225278ec04902b53c6e35a86ab0cc13c6601b83ac9e2f07f410381a09e2b0e142f985f706a53c4e12480a1054d3c462fa84768dd315542d58249013600dc37447858fa21e12787c1fd040e069a786c5630c391cf639e81468e331f4438c4f0b8f0e1c6e3b7871a9e131b6c34e4f078dc609041cf4f058d9e0e3a1d6c55507591fb62a987ec9e073bd436b86c69e030e8c28285030799146e371851a9cdf194c32b86c68eab0284152411f90221d5208cc11f0402046228dc4ff0482146a0d4c5550ab239ba0d2c1a503fe06a277fc13b08d50c261bf83088cc7198c3bf4ee586f63b9277ec03107593bee1d1806501e60f3277cc0271d1a0bdc18a4751903a1d4277bc7d50e4b205c3924ef58cde19b42a34ef38b5e175a778c38307413bbe0d884b08d43141407986a0885f0e8c171842f00d60f32776c67508c212ea775c4f7045e3b942868ee98eee1f6e3ee87da9dcf0dcc34c4ee5845e0e4a194c16d04760ca40d341f38c0204ec17f41f183e207f40f94ed78a5a3b5c2e04ee382460522770c57100b20ef237ec7390cc7204c37e465f8cc61ab432f473b9d8e1cea76fc40507b93b763d9881d0e393b6e34285c08feb1e243be46f587521e1437a873f04b51bbe3fa86ef0f020ea276cc52d1daf1fc440887e084bb091401a825c9dab16a42de4ed38b5616f2768c6870b7d3b3e2b5858a9d9b0eb4765c5c11d931e04763c8070fe91d2e343860c8dd30a9c3a586e90efa0ec2762c73f1d871bd43c283b09d8318dc0bc83148f2b1e54408877c9d7f31840808dd8832706640c982189d7b156475dc03b07613ae62ff867d06013ade2ad825c9d6b18dc0bc84929d67088c0fd850b0e5a20743e94eb18bce049422b473d8e7a1c5e3fe87168e5f07ec3e188170e5d3abe39087dd101d3ab610081ff05c61af418b480986fe058c310830b0c9e1d7c40e88089d5719c425d45c389fe146a2dfc5c30a3e16fa2f1cea1043206540ad45dd8bba1abc2f14ea98b521702753c007000a3a9a750c12f025a08623a1c56b1d46163475087428d43175421742e187120b8234fc69f0d561a82741c2531d053a9e2f482ee8e93141421746f98df21d223c8c7d10f213a5674a874a9d4b20443ca47898dd21e22751c007000215ac1384ea190221faa68fc5ab0b52347a74fc8110e953a662d58e989d3b001c00185ab05491fb634385c08f5f12a4240896e8de31bc43d746eb8dd61fb274dc58d0a4a181a3c5c6eb0f153a663f885c08f371e6c3a74e978f2a3a5640887f08e8b204c3a242dd87120b723cdc6f50f353a4e40887428e9b201c3a64e918fb21c363ff870c9d1f05cc0bb80269d1b05d40b880269d1705ac0b48026873f0e0c1cf4e898ce206f425d4e8781b60b94087439186f60e42043c13105fd01fe03f8087004d3a1621e83cc9d0704c42fb82fe9d03080410481ee84b7091412d4e7f849e14ec17a827e9cfb1acc35582af06ad019e35986ab03760d52031c06300ce086273dc22f071d) (q (ReplayFast.packedGroup 6 0x39607280e7004d1396272903f8dba40fa821c36d1e59410636684c30a1940fe11b8516a0730ccc81c503d8992076a81dc1650c3e122a81cc6df1de11d963b287de9efb088c0d884c51efa142a817c321205d40de0d584bc86170c840b18621061540d60bc82189ec708a47b1488d89862232819c229031d40c630f864aa05f058c815502d88b6123a815c6d10452127c7b1495d8cce19944ae5029870a06ec10c502783760d5a812c3f509793d8611880c51ec1408e4ca887d086a25e2079c5d501e610c27e8cfe707610dbe1b78fd09eff08bc7bf4f938cd63e4a748c4ed0e4f0fbc205410d9d220432391c14f02ae009a0ebc45b092503de0d7837d043e1c8c0eb80f702021cb438f81888e471c9c391871f0dee03ec0c45021809e09ca80fc46308ed403e2ea900ea03b05c4188479f8f3e1f6280dc4430a29406606a81e8a02f04c417d501582f212527b6c50b1eda1a32809cf4705c5402e805845b0d6a12ea808c3a7074a12e2807c0f305c54036277815506e205a606a81f0818b13bc103816b02d23e2c06880c4821f07e4087500b88b612e424983f71d1d40261b8839ea00b110c8025007803e056a802c4e10a29400e1f786ab0d5e12f410487489fef0c9c77886ad0d5e3fda800c4d709793ffe1ef80b708193e1e26b8f869ffb0aac1704ffb82de3c127fcc20909791f8e79486eb0fc53fd613a82df05ba1af47fa4ff784ea0b8c7fac20f062d3fce22d8eb49f6b0d947da4f7381e63dca7f8c0371fdf0ec47f6c0b91fd71c2c3c34f759eea0ec27f4c78707613f9e2c68fe58dd61dfa7f1c06f04c6161c14e4fe18cf60ac41ab405b8082016c0134fdf841204727eec44b08f13f6e1f785150a2607f435584bc89071dbc0d8866503f6120c2574f7b845e3dea7eac2af1fa93ed67da82a9073e07f41008fb29fb31adc7cd4fd784020e7a7eac2f3004d3ebe0d78fae9fa7098c14e4faf86c23eba0f7c1bd03dd3f460dd8f2c9f9f1ab435a869c9f9b1c2c3fd470f8d9e0d7c3874fcb8c5e1b1a2fdc5fb0d8d0b562e482d48e731bac39c4fc98d5e0b8a7e3c7771f8b1f6c2874fc38cf60d5a7e0c1af06ba076a7dfc3630d9e0e42273c6d909cd3ef610f8fb7068f0d841a34fbb855a151a7dcc0db05ca04327dbc4c90d9a14327a6c6db1e993ed615486ab0d5e0d5c1048f9a89cf139c34e4fb39f361adc1ab4fb1835e3ebe33383488ee7200c3b941538ede12ba0a6c153029a009a275c6d9088613aa7b1c50f1ec6063a068c0d102b207aa7d6c6eb0fe53eae2ae8fa9807a1bd27d3c2ad0b713e9674683169f47038c20f4ead8db2139c2218512929719f425f481984760cc477847e59d1a0c42347c94b0c47111440c45c782ce12321a3c667035e0df426486cd044613dc3e987d50ed21c944018349068e07640ed868f0d1a3ab404d85ab0bd2048c2de87f11d3e047c3f082a505de188c2e387e49f4308e408b4f9f8886146a387c3910e1e04327cec677037e0be41ac4f9b85520b827ccc1f306b13e5e27085129033167c2ee472b8e5620627cac4ef08e93e4e0db84b09f23080410781a08a3305b418b44eb846e13ac28c4f8f8362131c33284b09f1b097439d85c09f1708c40aa81ea9f130fbc3504f8787de3e160e2867d09793e0e1e084310d7a12527c0c0cd02351c3e38787769eff1b541c84f7d9dee076a7bdc6d507223de6774850c9ea73d4c1d44f778ce212f27bac6e70ef93dce2ea82e09ee31bc43c14f6f841e069a7b6c8030fa909061c182409ed70ec47b4c7850e653d666ef8da90dd2323202ec6f70fa5016e02d805d04313d560a880269e8b07ec3f34f3581b63a1a799c5591ea93c9e260847c818b03140134f058782125277cc6cd1ddf132428545cb8b960b7a775c4430b853b6e3b687de9d6f04ec30083009d671c7c0c74ead8d1a154c347442f871210ba74dc3871df13a1e27b8eb29d0b153474d4e7b87123c9a404c3211011208e2a98eda90430dec775481f870a3d62271c4ff09c520760188f2090370e24799481786f63c123aac5ad0ea9205627c8eee9027080c756481180723ada406c55b04b5201e01d8ee28fff154412d42ed84960bb212bc24504ad0e4e1bd839285ab0e0416a42a384920a8a153c249054d0a9612482a48fbb08ac743450d89ee1432185c37f061509ce123827284df091c1374271848e09c2136c24704d90b4e1c082d2868b0df41a24259848a0962178c24b05e11f461bd8e7a871f0dec1c747c787463a123bdc03b075512c627c84b0883b13f420e47318ef61cc23bcc77b0ef11db63bd876c8ecb1dec3b247118ef61c420fdc7dd03f51ca63ee87288f431f743d0476f8fba1f1a387c7dd0e1d1c863ee872080231dbc00847538ede1d4a3a0c76f0e811c2e3b7870a8e071dbc381475d8ede1d72379c7d10de51c263e887088f3f1ffc3cf47b5901a1ed2401c81710291f0e40b87c28fcb20743f246f7903a1bda3e0c81d0f811ece40e87b28f3b20743ce4769903a1da23afc81d0ebd1ff63fe88028f9f1ff43e747bd8ffa1ef23e6c8070f991e9e40387a68f2f201c3cb4707900e1c1a3ddc8130f751e9640987a48ecf204c3b347e190221f82373c8110dcd1ea640887a88d53208c35447e9903e1aa23f3c8210d511f9640d86a88a5b1f9429647e38fc614b23f0c7e10a591cd63f4852c8e67) (ReplayFast.packedGroup 6 0x23ca4d4c08d048e284c503828d051e16ac4d488051469249e04682470d761acc34c871916c62c2c146828f0b5627345c88805903a1d2e2b58f688e3300ec1c283830d0e1d2c4938931100a0d7438c49e9947627a45be808d070a0e1c1c4838305fa14fc84d82c1163a2e548588b3c93d302341c2838705fa14fc146828f213627a46078b3d163a013c40e856b05a21df47498270a1630b44857c38d11dd306e2ac8385070e15545788c1aa15b0ec4855cec90b7942a61d88f7108a9429e3c28ebca14b013c84c509f870a0e1c578474b8bce1d2a84ec385070e405a84dc38507124202849c04f00f142463c387ff8e821ffa411c5ab104541ee04e84a907d51cee12c873b0b792a96323858c823b06140a3408d823a00f4046411d811a095c39f878507620474046825521212a7e2d585a9163241ec5e2408d953e02341418aa5023a2b042a583870712017c13f8567211b162c83ec7ef208b1e141d44aa5954a2b1c0468283006227a27e2c5690b152aa655487f89a3f41f43f94aa98e1241fa552c11d011a2a7c141909115820ec43bf86eb05060a1c8468a96953f2a7c046811d21252a7e08e808d15c242445608a9f136215a4437cefd0dff41f43bf411d811a0e1c1c482850af20a2c144827f009a047443789b1152e291c7e28181213a1bd603c86ff0e2e051a2adc125028d0476046828b050a0474552855b0de92a9608e808d070e0e242bc827f009a0a2c1428aa5153a26c4547855921420ec43c3870300ee426c0838aa9080a102415f8ac71576347c3428ecc954b26c4547855921420ec43c3870300ee426c08390a5155121ce32e891c823b0474437c55d011a0a1414586f5a1421bd208ec387011a0e24142828b214215e413f804d13622b3408e909b208a01da08ec387011a0e241428e83152215e413f801f00260a24145811d153a078484f411d811a0a2c14289b115c22a7c1448a97151e42841c286c5042a080c1c1838d214a10c4554811d020e21bc439833d082a2a2c83d8aa4a14b10142048aa515762b1c2d490a38aaa1a2c76650a1807a00c44d8509f8422080c0d3815aa13b048c0928a9114022aba84dca8f020227ea84cc0310762198c03b509780621e1c3bf87030dd601e41908f28a12b1c0c03c509385062b841ed50918a9e1574560508f9d5e062a846cae1153e419c3238ab4a117014403c50898c821a3a843c53f0c3941ae0bd906aa10b11c4557508380a2060403c5081814e0ae283fc09b017141f6375858aa0f70e141c490798b6e02cc15c50778f6e1f9a83ac02f0ffd41ce39c858aa0b716ac3f047198e3205227e2c02f005a291a3b1cfc50ec5415e24f897c9f9b04942f3845495eb153457a4f4b8de21e3a57fc4fd01c607ea57ac5e914951bce379873e95c30e1c1c48add8b0601ac13f4ad9830e01e256bc569076d2a1e05085ad07d5292e31f860a94030e141c389b78276180418147f7863e0c740a38f4b0c15023656b87f715ea2a1c0468291006226da046c6c50d660e2483a86c50d660e0c04685db125902361c38385011a405c56c8af5150e1b1435985db124a280457f82bd0582415a500c38712362b7482d829c811b1fdc57a8a870d8a1acc1c38383149600b42ed89b712360a34046892d15ba0c7444e47f7870a1b1435983830fee3f345708a0120e6176c83b892d124a032c1ae88d0a0e72b5c3fb8a4b1f9a2b8457a8a87051e0a4456e9073136d41de56b86c50d660e2483ac3830bb62322839c21104060e0c18d838d0302067c44a4fcd8fee2bd454382c11403280456b8af5150e1b14359838907063f3408089b70522176c838c92d05ca23c27e6caff15ba2bd454386c50d660e1c1c18fcd0522176c48d892d10d6416e18e808d11393f3657f8add1496084410a8203136e067c08b818110b92bfe5008ad715ea2a1c36282150d66080c146828f136e045c2ed810110d52bee2a585bc95e317dc17e47f795f62bc482d8aff070a1aec35983830fee2b8434c86871262234c569c35d124d1fde82d8aff15e20e1c1c2901715b20e0c1bb907115a619fc2a985ab0b821fdc3fe85e90c192bc657d8387070a405c56c905b20e22b4c57a8a8703922bfc2d59073058207945008af10136208c7e680bca0e72bfc35d83850d662b8434c8687067a249a838caff15ea2a1c35d86c50d660e0c15d8ad715f61a64570868712620e3456e894d051e176a82ec09b0179416e57d905d15ea2a1c2aa83ad0f023b1c83882c105762804569809b0b56416a838cae108e62bc4837c68b0b7d417657d870b0f0e0eb2829c3850706414a57ad05d15ea0a4c4db802f0aba1bd257acaf51d8b154401e8ec50ffd232649688f105ca21aa463c8c9118e0d7c469506d8c7e1a3a835c63b067141a602883bca0cf15a47945063863e248282ed06320b94196321868ea0c708441018093034d41862f7812b08a9417656e8387070624742d0905ca0bf226c44c84c31141417612a8296a0b70e141c185c1017a416633f81c906ed415e570833d15a5415635986c10cb1414e30b8376a077127481d50198402082480c505184a2093c16f449788d2125a2fdc5ff0bf53ff60138f471ff9413e01c8256a09b0b8417182ad04f2151a825c2010e9114b6378852ca09308ec1cc5047809e00c403c90458cc60eaa7b6c1c50cfa12ea073c6cd1ed9))) (q (q (ReplayFast.packedGroup 6 0x2f1c2d485030a0a00c477e877d1d4a0fa420a8bad1e922be4123804f0dcd227e091814687c31414281870709022eb47a48af9048e1ea42f381d5178e226422b86e7009a013c78089e70ace06743f08b7b07c2190c49c41d58a0614042828ea7163607545f6889f150204cc237847108d6301c60c853f0ab210040548a39006e0ec43c08ec71046304a469c53f08d5227e2818501074a07545f68eed16ba048c44f8c1283ab1c1c282850103aa28e420280a9080214e445ac5030a0a2fec4b08b2083ab3a9c44c88b51502304c7618c0720be2c6c0aa908517261a2c0ea88d2a10b055435888190dd20cec1bb505f98263a9c58d85ab0cfe00dc829c5551d993b0e45a8a8118263b0c3834f3d8ff23b663c28f189d873a9c58d85ab0492140c282847308062fec60c85551e3212042f3877d175a1f842b389609d4f14042828c1b816616dc2004c1582622e262fb8300916b22d460947178e2e2bfe3c183aa916b049444fc5551e1522665fd87070d621afc44c8c19113e19642ac88b5093220c41d487830ffa182c2818501089a17a45f68eed16b922d627f889a91332bfc44c40e18e2e1e0c3bd40df81be0384373489f89fe140445a87070d621afc5fd8659113d22f62818501152122e6010801f02623c045ae8539118610042548bc6916f155c7d4489f893222da44cc8990d721ac434b8c0709fe140482f4887910e227c45a84c91171227e26284c711792266603870709fe140444d88990986228430b889f09322fea5c1c13106d60c02590c48117592c762ac8f0a95ff11cc2368a8117da00ec4d4c12513071dec16ac9a90f0d038e07182d491bb236428185011306131446e48d98a06140426184c911b11c1e57f87069623128c585c7bb0efd2bfe36186b10bb51c1e281893e8ddb1c1c3764acd89fe140c49e4ac78a0614042f285e714522aee099846a955f127c54ec49d12792a5e0988f1c95230e9c7764a8b943a3d245024a638cfa07141ab4a5d8b5229462aa90ac8bdb17b433382f0866b08ec19a8ef0911b093c1268296910f221c4468888948f0cb418b4a418a9e2a9251dc49d08a9284e02c8270940f1ea438949fb88aa002c1de49f58ce212da4f7c12901321b9a4f4c09d0b520fa24d8c56b204126a638d814692c30f3403083dc8e6f0abc0e1835084b704ac178873704b5257e1c2838303ca2352493c1a10526068a48ac2d1166923ce7d5809e8e6f047c39b48c38256230a477c55d04b1235634a8376918717bc22b487395fe1f9a402c18300f11d5e00682f08e8b157401e83b084cf16ac2e0409f83ce2a444fd809f04ce291c54e808d070a0e243ab8a8b067a1d123abca9d02461d5a3b3c95f12c2131446a426da0fa3ca2133c385013e2a740f38a9113f609b454b826715160cf404683890e8b20144764267a136168c13385e90bde42145664267958e155454e808d048e0e1c1c18267159a1d1419c8655158215ac76c85bc84cf023412386bb0d660e1c1c486050d0e1a644798ed704ce247a3aec52107611cd6178875d0e691d6e2aa803b1d991d5e84d8ac70b461554461409f83ce09b454b89fb0eae027c5234757958e15541c3838303c21d5c3a2905306711d5e56385550d660e1c36083830e8a0ce42d086588e8b02340bd819d136242840278324813f27ec04f87f9070a0e0c15f8ac7151615542d580d506ee198e33f85c0813f00ec3c283ad158d014e123809f00a60042304c385070e0e0c489891506ba2312136c26d0aaa2b1a136ca910eb6291c136817b06361acc1c386c1070621cc046830708e22abc09588ee84db291c18d86b30d8209b40958aaf08e22b3455a865d20c90c961d8866300f109b6523808d060e27ec136832511de2b32192c08d060e17a4304426d811a0c1c00088ef159a3a9c3ab87450ece2a3c136832505a20e3454582bf153923be2388aaf0bde0bbc79e83a88e1f08ac387475b9522048c7858185156918261778ec30eb5079e7d58c1b0c12079c4fd48c380760e141c183b10f0e1e0438d8ec7029217041b1836112411fde373871283cf28041c2838707120e0c17d901705fa0084523853f0bee0ae45668a8b0fee23bc1bb81e711862aec3428ac691df2b34523867f11872b1c2d590a70ff217023fbc3850a7e0e2415c8a8b011a2a743fb880585a22a3a3fbc38507120e0c47688ef08f60d7c1ae88f309e2230a304cc1b011a091c1c283870712427c4f482fb05fa00842f2853f057218245208b21058216ac5cc8b4105a21c645c1828d051e27bc4028c148e330e241c190ae8c130e141c382fb05fa14fc1c480210572179409089e9213e427460d808d124e26a430482c1140e282c16887f68c13427484f89e9070e0e1417e853f07120bec01082b9124e26a42f281211836280435d86b30d32182458887191615182604685ab0c121a1c3fb82d116511fde01d838707120e0c47587f711dd18260468247070e0e241c188f31262247c133831f0fc2200430449a9811a1aec359838913ea2944160869914c6284c5294927870a0e1c17d82fd0a7e0e2401082b913d2427c84e808d0d761b14359892713ea297452882c1051e1a645318a530bb61a1c1688910924f0e141c382fb05fa14fc1c480210572179409089e9213e306c500808d0d761acc1c489a905821a644938b3317122c44509c2d10d0e) (ReplayFast.packedGroup 6 0x61c823495391ba254c3e249879fca3ca24a9c0071d4e261c4a980370a96140c28283b10efe1bac7e890670ad62c3c7a48ad48c0f1a1430348239e7a208a4c3cea7000e261c4998b14930f001c323854b1d4e254c58483a905021dfc56a86eb1d9d254e0038933806e16ac2a590ac91bb001c2a78037000e1f1401a83b10efe1bac56588dd0b1a3a9c58f809b1802191c5c0828d167e24cc4f648dd8a0614142b5856911b91ffe4c884c5132d00d601a80070aa23fa401a87ff000d241e098815a8f8b00dc00389070f8a15341d8877f0dd6300428185050c7e3ca4833856b11b924e620a83ba8f8b037c3e2890708e6307a499c54f02023fba483c7c501be241c2398a5d1795241e00389070a96148c2d48bbf1e3218fc7f34907800e152c8558f1891bb2ec47a48afc917315ac2b488b595123d24551489f845e1b541c98ee91d551f165428a6b0f6700dc52e47958a0614142b58569149e3d24534476d8eda190431f8b748edb30143238b848e5f149c29189fa889f113c1da86e68e5b1c743d9848c8e0f3d241ed466b8a0614145778f49174d17b6281850516023d245da45d98a06140455d452b8a0614147a48af307a2013c4f144af806e113605e870b1fd105fe25488c282fb18ec79440df816e103a06cc0352121001e06c800709fe140c2808bfb1276126c4a140d981be28e401b84af000e0eac3c3874101b2301c2398a8117f606140c18b7b13ce23bc38340d981be28e401b80d907561e1c385809d095e12a45f684711502074405e40d981be28e401b84af178e3a9c58d809b01b22fb4238846d1502301c0e883ab0f0e1c2c05e40d981be28e45e38ea71636026c1248037095e001c4d384f5089a301c2398a8117f605fc0be812518260eb43be87870dce1c2c04d80370dd202f405c81b70cd6205406c872e889b037c51c8ea71636026c01b83ab0f0e1c2c60985550b5602f42638ecc882f074482e40df81be2fea132c6f115fd037e1328c0709da12bc0038265180e105c3be8c130aaa11b45f686c30d6213fc28185010a0a101c2048bc70bb216a406f849b090222d45d685671e922be412387e1089a250a06fc4ff082e1df43d484af08e62a042368bed024a00ec00389a70a06114c2f684d101be24f2268c5030a0a24ca06fc1250f52115429584530a0613d406f898a882f12bc239877b15010996257800702f61404282905f0efa1ea4132841709a211c40228bed09022eb445c815a89a3001c132849b093a417c3c3871b0982140c2808a8108ee0e9c77684d116b91aa60e9814889a312bc27f8501100e1a3c30b8943098e252220bc00704ca126c82f87830f9e1e1c38d84c10a0614040e484d1082e2a0423b803b074e3bb47718b5c882f07845c9868b1825099682f877d0f52001c0bd8265008a105c0ad81e10d51105e257847117da048409884168d53304c26086b90d6213fc2818b930d3a1a2c4c380d511b90f8e34585ab0aaa1702132c0071502060c4f3818516f61e2413283d1050e2eb47708af884cb140426084770a0612bc2fa846b00422a041d38eed16ba048c125803b0d86085c10984ff0d7e14145ed850912e225f41eb8f4912c22be418c853912a610045e383e30dce09941718906877701642b883ba882f2d742f7845481bf1994366849b04521ea4092817d08aa037c2f587310fbe1aa420b9040895f2fec2578c190d621afc32c872d20ca2dea396c03113ce00f4383c28d158917b625681b7178e3a9c2038b1b18261ba451c44af800e13fc28184af155e2fea257cc19095e179c79944af983215641d887830ffa140c2808bed074e3bb45ae85e917f6182c003849d093e2b320eac5e90e36156440381230c1a182c10e81b10bda0bc417784c7095e0d840b187c50f921d843b687310616014c7d841438f6a1cb2007c4ff0a06140424e9056800f07545e38c130b52001c603800f17da12a444c81431832179c22b800d000a0fac1f0c7950759050e0078bed000e301c0ea8bc70952304c44c88c316ba050c5408e830e0e0f8456248998b521eb437887970f060fac00183ac8e0f226410982050d7e0cb45238283034d0f860a18a81000e301c0078bed03aa2f1c2548c130aaa16a401e83ad0efa1e0475287a91d8e0fac46180a116ba2c6c2fb813106020d2c5c982d58d1617020a1c007180e003c5f681d5178e12a460985a9007604941d6877d0f0e3a9438d907b07d6050c51c80a103a62c6c15f8b92801f304c2818501074e3bb45ae800f150200ec09182d50759003e0038c07182615540ea8bc70b5211c460c86851d960ea2003c00717da11bc44f8a80800f07545e38007013a28e4007905f0efa304c2aa85a90e0e0f8454084731832179c3f08567081222d21f0c007001a000c16a905e800f417c3be8ea5182607545e385a91132084c10283eb000e2a0444f8bed17f60f840d0489f8076417c3c3871b0a0614041d38eed113e2d721f0c707127212045ed83d11759001e0ea8bc7182616a482f877d1d4a0fac2aa87070d621afc237847317da2fec32c8c19089e113424083e1175a001c01887e113ce159c842c0611e01417e6098b218aaa0ea249ccc130aaa1c1c227844d1272279c5908ec38efa0ea2590cc130aaa07545e385a90a06141475283e9082a2eb47a4806115f23c0412385670fc124e6609855503aa)) (q (ReplayFast.packedGroup 6 0x1541d985ed07b62604125803d07621df43bf87a90dd60a1c23885ed1e52191c2398b7116d62d140bf8b7684972a545598acb154e092c24085ef025616a429646698f521152322c48120c117ae2c3891111ba09bc01a80551d060c342f586450cd11cbe29a861c8cd3153c2f689ff142e00f449946458cd60ecc2c3891104de237402a8e83061a11c42f5854f0bda26043228a9b16e22e045b5803d090216a41d8877d0f123a941de800907d612a42398b768c8b19ac1d98587122209bc46e847100aa3a0c18689810bd61afc35886610c8a2acc5538903095211cc55f46458c8e153c2f6803d1fa117ae2a78fa9157116263be8789077a002c78544ad8bea11aa20cc5f70c39105e3688f7c80ab2bbc28080550a060e9c7768adb0cd6153c2c3841907621e0c3fe84170efe1bac25688dd15ea2c0409185ed15ce11b42c48f0b0a9e12747e8458995e60ec43c08ec70f0e1c6c3be8ea50f120ef4004800b0b1207240a4458989fe140c57e8ea90b5223641f584c711b512b62f6847110623ca220cc03b007a09bc54440558a9e19ac2f68aed090201543d586f10f161e0c1de805780020ec202ac66b15da12042a78587082e2b9c4cf85ed09ea1cbc5028035006602741d881250efa1e1c3bf845508a61e2438586eb0bd619a425683bd076e015c02a8419017a07340fd87e70c8a1622397c66b0766161c1eb84810a9e105c57385ed07521df43c48ea5077a1cbc00483eb0952102457944178cd60ecc2c389a7082d14b62968454934f100c1eb44178b0e19ac1d98981140a105c01a4981880a0f5a20bcaf31d4e2b5433583b30b0e0f5c2a7803b076210143c38a050e16105a418cb010c7e2bba3cac02d210519ae2a7883112b6260445a858704de1e543358f0a9323168c20048b58a06141445a49819062256c4a9c02f21222072335c1830cd51e560928123130225843008794906320c44a98ec51545254e41889529303140c2808121024a11ac4b048318b0e20c446e89118a9e00ec1d8877f0dd617b42c548318a0a140c7a488310a72161c09f803504de24445448afd120200f452e8ae692a70a0c5724831a10a2b944188283154520c641889530bda154401e866b1267191c7e8411d824a0472418d085106122e623584788f2b140c28289908bdb15a42b5866b0ad215ac3ca89330bd920c61438ae48f2b20c42b4856b0a3a159c28185011172258423885f50f2a11ac090801f1e163c040c18ae5050e274a45cc5690ad614744c084730f2a0494785818312b620c428e8fa9051a22e24c0c44b0a3a161c23b813f04de3ea445c48318b0e20c413788b90a3a3ea2418c56b0ad2254c33586470d7e161c35886610426140c10285010a0a04fc0c281a310622604092812312c23bb44c8cb4b1e922b6a4c0c5690ad619ac4a981850a3a3c2a4b0c5030a0a2bb47a48ba292b7140c28289d31e9226ea499c6050ad215ac35886bf0b0e24ca4a9c5030a0a2da47a48ade92671964836866a9223140c2828a8a9173140c28288b89217242c54e889a9217126424f88969207140c280864709022602480c5010a0a02a420048dd84de29242ddcec5000d09be003826f0b7621343ca854f150a101c5358d1f1da921361378473000e16ec13784090a9e213446e85030a0a159c47fc96107ad23761d4877f0dd61db42c4484d84de16ec20487c5851a0f722ddc26f006a001c35886bf13f228fc2a585bb143a11cc5228ac70cb228bc31f87c48b7728fc00385030a0a3d24502854b08e629145638ec30ad6091c2a587e10b7616a45048ea714411fce3c48ee08f8b15a42378a290a0628bc2408589109a1fac3c487a90e5e1f822ddc2490a96416a137c035000e1ae43588503041a14143e288dd0cfe1a5c34e82bb0582410c5048a3f141a30542d5854b142216ec3f887f31d261bac47f8a1704de28147a48fc5143909be2b582d1060e09ba47fc54b05820a047678a0491bb1f1401a86c30d72085c35884ff041a140446e893312b60b0415e85db05c20d5c4888953182a0a044818c0b15fa2cfc5cb8b1f16be0b4419e88ff09862402481c20d0d720d5c10b86c305c2242c59c8b57171e2c5c579833d05a2240a485c2170d860b8427f85010d162cac571890b1619256e36182170d6213fc2808a33147e1a2c50c82bb05020b8450485db141a2814485c2d11216130c48649338d86085c10986b10d7e24cc18b895b146628fc50b8a050d0a1a2c5228a191d060aec50882e11412176c506830705a223ea4adc6bf0d62198410986bf12660c5c00386c30d721ac4102820d05820af42ed8ef106ae24444a98e8313222cfc5c08b5f18022e5c58f838d067a191c4ad4991840a1ac477889910d162ce45bb8bf5071a191c4b5499184261afc18b8b6516922b8c5c683070c8e25624a9cc1f181a1a2c5cd49338d620814499856305063bc44b68953142e2e045bb82c10d162d924b6c6b10d7e19824a9c213040a1afc30e85f7062a069c48e49339222291460f8c0d0d160b045cd491192221a143448a3f05822e5a488ca3318161a1c1608b8e91cf12a45b548dd8d861ac42ed894c8fff1ffc47347c594fa2a1401a89f90d861ae410b86b1040a0b0415e80cd14ca1a7452a82e10bb60e7c345896d12220b9443f4735825617bc39a403591ba00d43e2800712a63a9c4998a8c9317) (ReplayFast.packedGroup 6 0x142e357850b134e3ec2285c6af0a163ec4193839b1de209041b2837304362274468868f129a251c4928841068e1716365849f1ddd142e82f850b1f620d941b9886b0d1e227448d85c502c60dfc46888f1124a253406d81af10e61b2c4a38b1509923a1a404c49f2121142e77186af0a160c6c1cd891c8a17251c44e880f045a1a3c82f86b71f6220241168c070fae202c3b087d30d5e0e7c0fe849f0da213dc35b891b11a223c41bf862102c640bc5df80db0c962b9c08082eb0dee18141aa81cb12ce142a407d05f10d5202607f81070da2127c4a7472191f621b205fc163101202fc131880f0e420a62431c227043a218a439c873087e146a848cbc7128d423e117850ea06f098414f494f8a0e13dc478891b16ba23441c08163031e3edc38e89450dee135c1f7903691f723ec4a74fb1a0be2322773c37309da3c22285c6d1113a127c4a689250a1623425bbcb770b851c863908fb0877f01641df48fb85ca23ea4b3c6b70d5e3b9a439c87302c6246a484c87912120b944b3496b90fa25ac172890ea10722a443082e5111d22e626b88b88ba31af42e885cca0f704cc23a4e6b9d6e305423b4d01878a01b263ccc791a0238d245bce6b116e3572833c5f51e191ce639c8258a0bf02447f3487391e2234449b891b129a24941c0821d035e1b2c439505b851a0a0c18b50579712413675b847890e7199c31084fd10e540f6369838e96bf2d7c81e88bb093222c281ec49f093a261281dc57b07993f9e2238fe6a06317dc17f50159fbe24b2285c1af0a1540262aa90a497072e0c54b4abb8aaa2aea7fec45f09253fde11782230452220a680c1811a012b360ff8acc948f240c52346519d8619427f7c83b0d1e0c8c41348a7914e087446b456584c215927f4c251049a0b1a7f3c0cd0231077611181dc9fc7155484c4fdf91a20d744924fdd8bee3c327edc0a5014608627e3c49902ce3eda7e0c1fd1fbd3efe23b847d0bea187259fc3a7167d3ee626b84b6823707fc08d4fb7898a06c47434fb180de063a285c4c90a1628fa327c61f02ca423c32746a586421a923d0c7a10eed3e5e29d853f0bad3cfe0ff84929dbb3b7481d411b841e046a352c229180e3cfc24f86d10d493de60fe839e9ed7112c81d4f658782123a7a2c04502b53cf627781f09ddb093c12983128c9b3cfc32645d187823a822e6c5d10b993b8e3578bc69d9b09dc0364ecb88ba124a764c3370ec53b0e1d383a3091d3aae30885469d53094c1d386010a8d3a8e1938ff7102709d440947638d5e1af42d086608d4b1d8c8178fe3017d194674784948c9b1944352864c9d4311742474e9b827e3f72395c22310c5076633281b10d1a1cac0ec43458cce0d1268fc4ef08212b961918ae498331b347b146ed8dda02f2609c31b053d301e24f86d10a1d2fee0bc83188a173bdc2854bf5928e40bc48d4bed89aa144a5edc1fd09752f2e76e818e978f110c7cb4bbf82c60c225dac6d51ef21f425d8c6d10ec5123630f848c8ec708a43b1418b82c6062a3b1c30b093e1d8a5d6c6210642193a5cdc3c10bad2e5e09c8218877f15c41df4b9382f20c5a5bdce9f13d9284e2b88a1296ef07fc24a41f584420d8c40b419189de3e2a0c6c19103ea06320eec4c913f63bdc0ee4b5f932a22fc24d898896bb24dc4358435128d2d26347891b0642227259fc45f004d2cae26d8696963f110c1ee4aef893e21824b4c0eb15dd25964b2843512d12c6e4968701128d2c564a3849f11392c3e26b845b08e9105e24f8416961b1b2c31081631e892c063688229093e143a57ec7870e06422a57dcec907591e463a387911dc12be601890528e0308bc3804af3820e4262572c22715c92bbe05382dc95cf3d942874ae5893e1c02571cea102b52b560809098959b083c08b47018daa3f1c3e840778e0201da563c037158b15ac39d4abb80a24262557c275062d282613a8a08817f188432740bb817e000c05d4a9d9e7e143a3fbc7f702912a2e2918afa950b15ac2c587eb0fde3a4c3c28ea307612a0601b86ff8dfe0ec253ec56b10dd29ae091817e885f3bec217473b8a9e3f422abc5570e75096e2f7825a94cb41447fe4a559e4a4132523c5431d35274e31789d28c0f154c3034a418a96162a51fc223207903160ff80c49057088c4154831898a20c251cc54f1d7528862b58a40943300dc1d840d189de0342506c22b1f71240e0ba8902941305b452344978c5e125a502c2211f7d27ee1118fb689c71b64271475584921d52408c24510211f4636a87d091b710fc46d484d827e213226fc50109bd27b604d85ab0549279e2ac83b093a715142a18e8f004e0f2424a49bb8c6e40524d3c23520110c263108308933f0a542b0829c8f3f14343cf841e930306f425d49338b5e1002488c0650431240e13d831684e315ac138482b898a142a414c8291056151a42dc2210456089c42d452d893214b23d6c7cd0f5917362e6854691b713547ed48218daa208246cc6d70cb10cd636f8334906306c411181da8bd708847e0452d8da240c2125c7df0ef23b920bfc5e905dd01562f685870a9e244401a826f11ba11c42f58055145e2ae46008be716aa091401e85ef1ed6168c2d48901177d01562f5858712222374238826f006a153c3358055142228a44ff85ef0256120401e90a880ab17ac2c3891111ba11c4335826f0a9e)))) (q (q (ReplayFast.packedGroup 6 0x37e06f84950d861ac421985e11f562afc42686b9040a083429582bd05822e3c1ab839f03da4052295c0df0866104225ecfeb075512566058555092a28cc25e87811d8e3eac55f82bd1da62c5a25ec5551f562afc77e829113c5125606f843308cf02dc20840df97ae12f4003854f1f562afc137803b07621e04763877d16722f0c06f8a33092a2c5c0508466892b3eac15e8abe81bf12f4003854f1f562afc137803b07621e047638b3901bd119e7d58abf097a09bc01d8467000e17b42a782490b5a1b9c3f0852b092a2ea4606805900a92ce625e80070a9e3a9c58b8ed3181512f660584bd17863eac55f829113c615542d489779dfa1e0476385550b7912f67d58abf0522278c0188ea7080a2c5c5198c0b0136155425e88479fda3bf225ec1011671119e092812308cd12562f485e708cf2d5c45e8be8885707fc77843ef8c323aaa02dcff900b6138427e83ef09f210cc7fc89770a25016e2198ff900b6211c29a85370abe40040fe81ff204a144c80186ad0d5612f42158467092a10441ee83c91e09409626a8ff8a00310cc8008ff8908f10cc7fc8847200207fc79c842b88663fe41f784fd09f610aa423c4331ff2016c42385f30bea134c5ed8514908f10cc7fc83ef09fa13ec827902508b6211a812c4331ff2413c1d3900103fa19d42a384d32049413e80081fd09a6400e25d86ab0a25400626985149ff30fbc27b84fd12693c1601f90de92ff18ac36f866090a7429426646e18f120eda1f7c6e107de10cc26b900290a31384866423f847e0e62370c3ef09f213ec27b84330dc212d44be46e189f60fbc37084f912fe0fbc21984b48ee71a343b9903c87df0fbc800805b08663fe21f7d001078240047508f0520020fbc27c84f7209e10b4428885308661734218820f07e2432c2a3504f80b610cc2af83d6885b10cc20543efa00210cc1f783c1085940068008f0509ee13ec27c897d08661c9a39ec6750a8e0fec25e4039a09e00e4091873ca0033c1427d84f709f2135c4be4f0589c23c127fcc46d0a913c16219851297db17cc2fa898091b7071433e8354909318ac7824549878243ca1fec3a51ff1016e21990ed00b62fb41fe805b21da10cc35684d303ae07fc28a44b58d5e1ab485e43fd8866016c87684fd09f60ff4215c4d30a261b844b943fd80b6236c876405b80b643bc876405ba1ea43b42a484f509f613dc21983a720020f6422d884908c611842e6842b08620ff425a84b30402085402d847ca0030e9c87a90ed0a9213ec27b843307820f0c424867508c217342a383fb0e9208248004ffb87823fec35e842aa1ef13dc27e84fb161e25c287ac4fd09ee13ec4b88b0f21d943be26b847489b70fd426d840a9f730fd47dc50ed89fa13e427d84f7086643b4877897d12ea43a4879c491091e083c35e8430a1e31b745e350efa1da138423a50eda1da13ec27c90ef178e1b844bf50ef89fa43b487783c109f22f1c4bbc6e112ed43be80281ff092a1ab45e350ed89ee13e442884fd12ea13ec4be83a70a9210cc87485d10862083c8658f050d7a18bc2158ff987e2151a216c42b085a1adc7fc494b838a252a33ac6750cf2151a873c4fd09f2439a875c6dd0a2543a627e84f909f613dc4be83c112e9439e3c687890f2e1df41f390e580060ec2871c46f144d15262a484fd09ee0ea43bf87a5086d438627c84fb0bce11423d6c4f909f6179c26587ad08a1132e27c84f70995437e0548026a1bb029c01350db89f213ec2f390db0759132e34284caa1b73dc422850d989fa13e42d483e495af13f427d8ad6a1af1ef425150d589f213ec0928452a1a704cc01350d180a20ee2177c5ef05dd1a7e279869ea12f1b6c1cd50218ad6013c3be90971d2640825dac22f1769433e1c3862d0d8d433611e851480c7018c13f50cb8c6612522fec5fb05f917e62fe85f90d8d432621d87a78f4e1e02863c5f30be21b1a862c67b0b6e0d5a5bac15102b23d1a5b9cb7516e60862861c6290c4e151a860c62b0cb142fe31590bd87823c1485dc20f086128263168a08891b059424e848ca173164c2cc8ef4a16f1b5c34b4ee586463b9203ec60f11b101ee03e800100f542d636e85169d9b020476644ad88fa12b423b498d84560e420b6c16d033d08de274823720351a7e1ba869e8de713b434f405580aa001a0a5c6dd0b8505160a580050289095e379825691c726344cb84c711c542ce2a78a18a137157484d4863844a218a765c62f1d952efe1908bbe9d4318bc7504fa38b923e8a808c03113cd2e4e31b8b92892f05cc24b448389f2120a805d01120153a4621e8e908dc73a1c37150b19c02190c3238e0aa15f15cc2eb4d2f9f5634ba855c3c1137542a610384baa14f132c852c7cd0f011fce3f9877ca14300ec01e8cba959b2b340d0509b8aaa153c6b6509180623cca44cc89911853fde2f3860c9f5f3eac69a4ef3884a3bca777c03b1e651cd6124833d0e69229e2d885d6911322247fb88a69c0b3eac6994e019bb238043208e049dc708bc36a850f1dd23dfa76dc18319c53a1e1d183da91133fdc11382211111325e09d8478980f04cc3014b9b93f63b6c7d749a78af62e6a296c6d109322a74296450b8c46142a4b3c6af0b01142e28586af10323ec24a7c6210e4123ee049829486870bac1a1450b8c46142a439cc970202317a436c05904e5) (q (ReplayFast.packedGroup 6 0x28aa3f2c24d07462fa20a1c5dd10d6227428d8021049a17741d983a3128e13dc5e18b4917263a8c3f28fa505e61ab47788235044a23443478925127e23c41be81af02ca123406d8142978709341d1865f1e361b7c5f985630736198423f82bb0d7a15fc5e14bf78c5a3e925f9c6df0cc218ac49f4be98cbe3c6c36f85630736198415d86bd0afe18ac5e1d0c3079a0fc42dc472d8e5a063a5d2c45f08f11f960118021002e1f925c5c30704e52a1601b83b10efe1bac2c585910ad623f45d28d9e81730ea43bf86eb0b1615ac47e8d1a807f02e42a78bc301722e2c2a78be91a3615ac2c587ef0f0a2864644803f1a4a0b445424be99d8a02e25f2c57f0c560f325c5cb8b01722f5e2a78bc391fa0ea25ddc54f07512e2e05c854f1716367c5d2907d0b212e96323828d1b212e2e05c8b7b8a9e2d4e2b5908c807f094403083a3007e4372138c2d10b5609c400482a491eb07847a240b99f5602e459a43ff86e63d3205cc3d307a20e8c030824d0086009c04880b901260a3406383a3049a009c04a83ff1c6e326c08287639e3200dc7f643ff8bba21ac47a889d07fe1a3c5a4849d172624fa1ffc3a3049a009c1ff876314ca41c247ac8f51cd10ffe130824d074640e436f81fd04020e6c33082bb0afe18ac86180b507fe0f3205cc0950bba39b45a98cb1020a02e25a9cda3014e25a46e382d111e12cd61e98d6d21360ea43c08ec707a601841d185bd1da616a46918d5b04a202cc045802696270f3429c8400961b04140e780ba95df0e8c16f8f7305ba0fac35e903b08d23d1a56ac037156b041483f43eb8a7e0faa552c20105c529d6577887a945736341688dbc88d30e8c1e3817308d1028e051874893db38fc6c689e98a9e2a12234c49308d2151a4eec54f134b15ac37f48b9917211f24c3c4e10821257e3568f3e922b0b3405382c491fb1dfc3c086eb1d8e23e6545858a91ef00ec0918185130523d60828ca891db0adc1704757867a1d5c15344bd87fe1d22070c03b01c2047205cc037097a02e244cc7870ef50ebe01d83ae904712740b28bcb09191a06311892c8c3f1274347460987a20f4c2ee892c8b8303a4171456f8c56124a2b6c09307b1155e11184c50a1912ae1f790c0889f18dc5fd444d930e20721f5c2ad1cf50de62b58aa48683061c84542f1809e2b62135d0d70f1d09a613a82e284b7083c100808902ae068212ac331209106ce2e08e951dfd05fe0d7836103b5054e788861c81370b444f6401180222ff2029c2d111d900461c283870022300c0298af116a5014e0298b130136054c55a82c117160cf40468385071224544764153813602dc12a88f2813728ac01b80531626155404d81c9059202341c2838306ee19fc1338b350fe20b445bd409b811a41743828e9f122a27b2029c555070a0e2483c8bbb0136014c0e480e714560274226409b806e00f451582bd1569014e0298b8b07120e1483c8bbb0022300c2aa808d04220854101820b0136054c515817f156a2cd40d98b7303d70c1c30441b3811a0a344ee804f15a905fe04e85a904ba3e3439f8709017a0d84238825b17c9054e1c4838520f22eec2d482bd0aae2ad204dc05317160e241c29079177629d404d80e7816e0af4479409b8aaa28ac04e81cf0899014e1c4838520f2004460182bf00a6026c34a840e80a700446018389070a41e45dd808d048e0afc0298a750b5215540738bc317ca080c105846d03d5039e1c4838520f2014c53a8123057e28ac1ad80111806023420786950136054c135826901cd054e1c4838520f22eec04e80370aaa02341238f7481cf13041c2838707120e0c47a88fd11ee13a433388f9045e039a04dc38507060dda029cbbb0022300c4af8bf308e22f942548898802315541c2838900a62c4c83c8bbb0b52026c51580371e3202743be87870f063a9438d87fd07d627a40088a750f5216a40468247134a0de40a98b5314022f942f3812508aa3fdc255844f0fc2182c0a3861f091a1a0c2b6907682a7047c12385e902461f84373826b02fd00460468247134a0de484e8b530bd21f842b8856b0ade15b45d28bf707a627740278011025606cc305860d0d961a0434281530fcd026e15e8fab1569014e029882301362f92029c5ab0aaa2694046837914ea0bc478c805317ae2d4a178ca750b5615544d2808d06f2079c5a98ebd00a7048c2f4803b048e1df43c38783023e1f8438d80530ffa05fc178856d100e051c305860d035e0d0410e8b0c9047208c5f48a2a9047208c2378bf297d33eac55a8555011a2fa43f887f9166a3a7c3c282d11d3a0ec204dcfab156a2f5c5a985e90aaa0234095809b07623c645158b3505a23a7474f87f117d1026e2d58555011a091c3be87811d3e1f847638be91456026c4f68269006e1b9a5f4c5ab0fda0b045c54bd78b5615540468247213a28040f38a7517ca00dc04d8f19024a179c3be86e71d3e1f8413489ec89730dcc1cf44638a063f2a0e0c1c108c612e25e1cebb0bde3da25d4cda91b920cf46ea45eb816e17aa5cbc04121a5252e1bf81630e6119f610182110341071633e894b038a3e625c7c6d11f8d2d5e1b9909696730cac58bc62d0cc10bbe09582ee957f16542cd8546946715542a785591cf105c61c38171172e278e316831491d7024c0d245e1860e23aa295c021002a056a24ac33d11d9) (ReplayFast.packedGroup 6 0x19e0338f4e86bb08a42e28765177d0d363e9876906890c2e118902885d30d8c46342e795a6231a15bcf7108ad090e3d38438831341e4207417986d63d5a058c0b10801050e2da834d0571042626b900a817f127c0b18321206502e6355860281470b64163403f812204241e880a3017202fc143803f025e04cc01084e1201e102c801851512662a92084c3d307a2050c05180bf056e02e409f819d050e00fc09882e7025e403c18d85dd00de090c08481790e3e1dd44b28189017e028c143803f026204bc1ad881f02860b3406a83d307a2177480a418986361f444a3417985d210d445d818902ca058c4c2817912ad0ba6455818902ca058c4b9817912a1090e43b887b10c20ba43e887750e3e063453a824320450ba61ad82cd103e0354438835d10cd0b9e80785dd10d6146c2ee8947086a24da05cc0a3050e0adc05f82cf01460c6c1e9814321360ecc7d480b92136359c6b68cbf00760eb452e87870efe1e046ad87530f4a3b1c17482e70b7a16fc084810501fe16943678c87080e35ac284868b086e0e3c3d08420856f028c14383d30286426c7d483d30286426c1e880b91abd09662989086848721ec430849b180621e205fc09301460f441e985dd076601bc04882b7017e22c4447908310c20f0406d851b066622ac45d88bf0b9210d411686d1083e1e7c3d184c10e22119c08540bf814610bc19983d10a360adc12183d30bba15fc051833307a2146c14383d30bba251c12c83c1131202fc4aa425987a20f4c2ee891b07a20f4c2ee809104b2028c143831b076601bc0b1818f0e3a1e7405f890f12f2408c7d140bf81460c6c1e883d30bba024412c806f02c6063c38e875f0286426c368830b017e15ac05c87390b1510be051809107a20f4c2ee82b71212090c19c80a3050e300c01f42b78122090c051831b07a20f4c2ee83b300de11fc15b833321061c8412c842f21e22f0a217c62502ca2f2c2e342b78122090c051831b07a60f442ee83b300de227423f816504b2208c4b589590a3618945af872c84b3089c114822510f6146c43b424381460a1c01f831b07a20f4c2ee83b300de05e40488327065e24244b590831046089c112887682f3113c0a5c13b1d69028e1e983d10bba096404888c907a6050c14b82750126028c12c891d07a6050c0a5417184021abc170414ba1363ea41d48d4d11fa352a09bc45f08ed028e12183d107a60e8c32f8b35056e098c2c18055011605e44468f490146052c09d813713c610bc56e414b84860f4c15b888d1e92197c0a5858307460fc41f7414b87a20f4c59a82b7111a3d2425e87490402052c23b84ef02e1028e03083a3004e3c14051488d87a618ac33086dd02e203540bc456f855a0b120bcc3a300c2022c1218179004e0f4c0a1865f056e160c16382b307dd05e61e983d101220adc12c824302f204ec09b89e308be15bc56e442f885e26547b9431d9236227418e892c82f3177446481790adf197c13180550b062cd41d18efb162912f61e9865f08e2022c15b83d3166a3c6c32f824307a2018425e856f02e21b742398512897b160c1d183ef097a2ce41e68eb511da2b722b7c3a31ea90ade1e98143052d090e1278023007d05e60b9856e82e30f4c59a8f1b0cbe09640a183d10746024c048888d052e090c1318ae10b0601541f78171097a3d2459c817905c216e456e80b1206905e657080af056e05e410c4b39815602b42dc417187a6050c14b85830cbe22341d186190c22096404980910486022c1e885dd00c2009c0b8820f17fa3bec46441718746018404583d3111a009c32f826300aa05c452a8adc966b1af43578660897b03b425e460f8c1e18542a3417982f22b7212cc14307a20f4c03083a3111a0a5c2c18f0104b2197c81c86df04022ce43308add0d7a18ac58ac42f05c226562db83ee84b3024c1e8851b02860f4c12c909b132a3ea46ae49ed86e23caa4cad09b0bba26547d48d450c8e357a4cac8bf13da265212cc3d302862c5412c83d321360ea212cd09b0f0e1d0412c909b1ace23f46b44b1587a6050c84d83d10a360244049808b052e22341c585dd00c20e8c5af83c1204629d47d583a9020a1e1c3a982e7059e2b7475a845f004e2cd4063864719052bbe36f8b3890133eac6a446098d5a124a2bfcb150d1d050e0488143050600fc010828d008609341e883d30bba01841d1860917263e942bf83cd201e2322304c60901260f441e985dd16922fcc04983d107a617743048143050600fc021806107462bbc1e38bf70d5a1af4317880905be09341308fba901318240a1809307a20f4c2ee896b1012420a577c24d16be09845fd8aef21052fee5af868f049a12744848aef95de0af44c34bf782e63ff2304c143050600fc0108093051a010c12683d107a6177403083a317ee18245f98bfb180705cc5fec45f0add182648d889d063a18225f9c28d07a62fca5fdc65f0ac609342ee83a317d2052c36e82010cc21af42bf90c3079a0fc43a44be9927e251c24d889c9787251c841849b1211050e146824d07a601841d18be902851f961f883cc82870a0c146806107a60f440218093007e050c3f2851b0bba2f0c5f9ce4117ae38fa5e1c94713db127c34747e58a36177443088bb0fca22fc4f68b5f078205cc76588ab086a38dc31f8e390ac62d5c30e49ed9c6a04144f68c99057a))) (q (q (ReplayFast.packedGroup 6 0x2a4423b4a659f562ae252acb7313be060453c4a478b2e151a511c183030a2722502d0211039275e0418026932b2d442408b4a93132a9c2548ab2930b11f42ec84748aa3250c4a4454d8a9a15445684801916225523abc5e90aa61a1c2d5860d10023a7c08f875681e303b4078872292f3157c32a841892ef18fc1d487830efe1ff43758e849287233c2638942832303540c8482384623e2c0aa8822847b08f48024973950e3a9474c48438c46210a488c879034101a6034891092b303c401343e98002002c0a34257986e00c41f44245848a095a4abc4d30a2e07fc0eb479186ea07c22c8c79106cd163e2c8851d0b1d201601688048c1f11942fb813c8037006c30749558036404a1f5c01b07d512ae00d84aa92a3006c5cb493180362afa1f7c01b07dd1cf600d873c8ceb006c33a492180362dd2487c01b218523f600d8fa491db006c7ea45d1803617422e6c01b0b99236600d8a6481cb006c07248bf8036295245dc01b1ec1053600d814c8e47006c39148b180363c92062c01b018922ae00d8e7a911f006c781488d80363bd243dc01b1d1921e600d8e8a90eb006c747407f803601fa013c01b004d151e00d854690e308f480d47af92161a3a20ac501116a2ae45538aad156610543d7411b888e046a29ac6cf0a690b9e1c582e690db19c4595486781de3b323e8c5450fa1216636a908e8c4f156450c407d8c4e01f202dc05b14d9215e02d8b2e90ab016c4eb484f80b62f62425c05b17a9211602d8ae8907f016c5a6483d80b62db241dc05b155520e602d8a22906f016c5ee483580b62eda419c05b179920be02d8be0905b016c5ce482980b62f42413c01b059e15047a341d589f2075240fc31b21611f463188a468b8b08742e2472f81e23402314c5450a6e195430e416982aa05a2312c05b170d0436086850c8b9708c40aa81ec873b0c4c18886ad03fe0e722e3c3330f4107be11a81ee859702dc165456d8d5e3f5a2a1d0a50751150641c8843049e09442e5453d89923dea29ac35f131913c61268251058910ae18983110d5a10aa1cfc35103fa0e7c1a944eb8036185c35a90b911b113a62ae854f1a69139635e86af0cb1138e3148584897b16ac57c449b92420d8449844378446088410f8874885f06040c28c50876b006c308861914a9006e00d83b484971b54125434d86be0d321d3c62d062d0e8e36f836507350c9601883248497092c847426984522b9a012c0e904d1006e01285c70d1e006c012842f093e209a00dc3a3074e009424881ff00363b0c3568517107d009621b8025093620fa21bc83d093210dc34741d9898a088c36681d8886f10dc01244b98db612e224dc3a7003611d42a18535047a42d4271861c804b006c24d8025109612f4275903f0c4912f600d84bc804b006c25e801b004a13a42758624804b139441f401b804a006c1d184090ad9009601287d089d320b424e8856804b00940e4842f0b8e13a42a043a59f5634a2012c3a7085e171c00d8543004a14d4276861d1e8a11e200dc72f074a207c24c84f1003620ca278c72f103e126431d83a50a0e13c429e4825846207a4411c2070345207e1d2872f0d1e126c21bc093086d1f46397849b907a126c41347a796160eaa397c4e1107d1c4619b88ea8b030b341638365057115062a087a7093e13bc41a454189de20da1d2c42f0b8e1c441d2854110b2127c42a4541874611142cf83d6874b0e942068445105d14f642585430a6a150429e884f093e20a40aa8580803713b431d81c9074e1cbc00d84788e5f150c397448386f6120c3bb8a048f4f13bc41247119d861ab41d183a70f4e12422c0c3a70c3a11e20adc6dd0b01006e012801b0e22056a3d3c1ff1dd51e8e31683128f3f3a4c1b347398cbe1a3a22cc65f21110ed61d2879f076a1ce41488e670a9e0a0c54284588f3f0ed439c879f0aaa153c1488e728f3f1e8c22c80370f3d1e8e22c83b50e720a441418a851ce51b9e0dd83508b5b3d4c3054459876a1ce404984590b5a1b9c06a8ca28dcf1ce414882c119522f5c65545ad8e720a440128f1d0b5a0b046548c7f1956153c47e8a388b5b1ce41488e5b19ea153c51c88fd1cb9116622c83b50e720a441d183d701260a342a1802506b616b43d18fef212e3cac7868f1d1e7516b601283a71922102406a8f1d08ed11661da8739051a32641da873905220a3471f854f074638c415e8e411b7a3f147d68ed285d313ec27c845885cf0ba417343b59f560ed437385ac8f3f16a485646e79aa21ce4012801b006e00ec6428cbd1a6603540ad819d033235241cc879e876b0ed469085ad006e0afc64245ad874a0fa66ac8a5d1ad10ed61d18d57074e358c1d28d590a86009412480a10b5a1e9c3a78eff06760c0469e833d1aa21f4409583ab0efa3a943d486e707d20ed483047d18e72009400d80370076321465e81e10126056a3d3c785075215546b447a386b60e3441d87a18dbe0e6a3cfc38d10751d9623c869508ed1d7e2aa8efc8ea71fd41d8473987460f6c2cf88448e5b15544bb43678ae221b2033c36700cd1c7635e82de8e2310bc41e46258a8614d41d3861d08e912f6012801b074e12f21cfc6ab073d17261a389fa86d31b6c1b48f791e25171e3158ec2897b056c23b446789da102a21cc4ed081d10de2d08e86885f0e8c1d3842182de124220fc23d09c5) (ReplayFast.packedGroup 6 0x74c1e88415171916ee13285ba8cc7099446e800702fa130428185010a9e12b409086631f522a6a331c265000e05f451c87870e1600ec26086630582285c20781d11d4e4174584466382fa09940038a390f0e1c6c01d86a916c91916323868e8bbf09940038ec50bbe00ec132826f000e153c32283a88bbf0994003854f07621dfc3758663109a1ae42ef86f914421e4e2608477117a2d5237cc265109a05f426085030a0229b45a245df84ca09bc2ef80068d73099442684c100aa11f2331c265000e153c1d8864582fa2a6c3bf86eb04ca001c3228a21157119160be8a9b0efe1bac13280070bda015456886411e511836132817d12d9177e2a78f508bb3250c26484c31199156e01d8031135d1496559855b1491105626082c1082109960be82130a061afc282852504ca10542ec8f4907a60dbc18b804d0bbe191423887930c1a1ae401e87450efa047c37c89db138a198c4ad46f995b2299235cc7030f0e1d12331c30705dd19162ec836f098211d43318a8c8c1b2ae445a898b1369177e26085030a0226122ecc2650a4a05f47d587931545105613285250982140c28084ad0242007c1b78a690bb22e9a1b7c5030a0a1b0a132c4150a061304280836f095a048413288bd0a4a177c2ec8a588bbf105428184c10a020dbc256812102fa081410981a30d7e099445e83150a4a3eac2ec8a49050a293c1838891030e0a444d745d9830a16b601d8982882b140c260850106de12b40908a79097207440e98a2f171a0b04532436f84ca11c42ec85e506de30142ac83a90f061ff4306868518010dbe1b784c1082a0f54205441584ca17642f284710a4a10544f98c1f030e00c457e83ac882b190c2ac85ac86df099445e84710bb214fc48086bf02fa1ac432e8213062a1494260820508220f540d3817d0d62081437c42658a4a05f43c98a651f561ae4260847708ea14942ef817d0f261e7c127857904261afc13283150bee151c60a81310a061414559848106de017c1ea8041004e0fe420a436f82fa084c27f8503040a14040d389b5030e22bc45684c3098a262445988851d4e0dba132c4c108ee11d429285df02fa1e4c3cf8e8305163eac5598a95136a191401882648f3f05f410986bf062e2bb45448e830e8a2b6c3be87a90c891e4e10986b1040a1afc14285a105220c5c0d386f99de224722efc4c108ea11dc1d9817d04261afc13183171d06177c77086f9154a265418383670e8e1e141d4855517dd1be6260847708ea05f435f821304c60c5c7418b55060e1ba41d4879f0ef9177e260847508ee1e243be85df07521ba62aa8c008bbf1e243be878f0de205f435f821304c60c5c74183b30bbe26545a883a90756148400284548bbf1e4c37c830706cd14960be8217042608141068b73121a14945a286e915be177c4bb8b708bbf05f43748adf121a177c23885d9170a14fc2ac83a90efa1e1c3c4870b101a2dbc49c8b6b1d4e24045848a1715aa2c9a406c17d0bbe11c435f86b10cba083410b8213040a2dcc27f8503088a0f540d38b5e8dd305f42928b45042624342ef820d042e08145b9828b139200c41d5877d0f0e1ea43a0864516e211c45c28285101a2a6a292c90d0766177c0be820d042e084c1028b730d72130428186bf0a02094c548813108ea2dc47418c150bee120418b833b0af20a142a38a9b0e8a1df43c487a911ce0f544e48051077a149422884a916d63a9c2028b09142e1ba45c048e782fa083410b8213040a2dcc27f85030a020f645b7805f00821424013897d07f2239a4c2ca911d0611d2486c17d16d20f4c4e483cf16de15dc780804d02fa2e042aa8af3164d177e0be84c10a06140428284ad003e177c5b486c38aee0f322efc17d041a085c109820516e629843bd87870e061df43c4803b0d861ac427f898507aa0a2c5b78adf0a1224e41718b2716d63a9c58485df05a224324c2c17d041a085c109820516e6288c84589c892ef12045528f4b20c1234e16682c705620dda38bc217042608141068a548d73157c35c417d9f5605f235cc4c10a662612303c28f109905f60be84c10d7226141408ab915a215641d487830ffa179438b80070c7e181a38bc28902f9181e3038aca8d7305f4131828900a9198e28185010a0a007400f88d3080109b62a7826c82fb05f400385ed0a9e423225cc03b0e2e05220bec6bf042613040be8477117a0c6425c86550abe1ae40a98ee70426081419c8293034105f64bb84b908e219540be8fab15122b2c5598ab9150a15541d4877d0f021e247638aa515462a34480866304b12a962408ee092ef12e4238817d12ee3eac3f9ca8915962a8c4ff8ab315723c6424087f292ef13041e784108e673eac56844b99f562aac25c817d15a22a245658a490aa625dc1238a85157e2a948228732951b13045464abf95a22b2c34289770aa6130455f8aa3079e10444c2853f12012afe54282470ae23b5a555c13f1e4d15362f385e90a9a2aca552c4c10ae22a8c546c3cf08152a162d485ab154e3a9c54649778bca179c2ec8ab28a9b22f454a44b9800e05f425c854d1f562b2c3428977157129d67d58aac8973001c2a68fa915a105f60be828f109a3c9a0bec28f04de213400384b90ac6130451c877f0dd617b40be81528973081425c828f0c2e0814146884d0982084c28186bf0a02068419c831914db)) (q (ReplayFast.packedGroup 6 0x1282268c6c10d661972225ce890801106e07082fe86df16cc20041b38b5606ca195ceb71f0a2a42185c1c304df06fc01342298c46253210ccb011dd23b9210bcf310819084e22d8fb8841b0ad40e18fb2840b108c7a441f599f231d472687950e061e1c40e8c74817f127c3688bad1d5e02fa034c0af0069001e003806883bf001c2fe41d5800e2b8a0c9c0070615063e0038fda82fb001c2fc4149800e431a031c00700c504a600390ce824f001c0c940e1800e17ea06fc0070af903660038e6e80c3001c447405d800e178a02ac0070d8d00d60038218805f243c32e400f800e077c57140078292037c017800f000e02dc01a83d31f560154524846f05161fca02ac02f001e001c1488034800f03647d580550a9e1554003802f05222b2a02ac055000e003c13783a90f061ff409488dd0292037c55c847315a2179c5254055805e0a2c01783d300ba01540308aa280bb0184544405580ba018402a8aa707521fd449c40d9801e00bc4fc8fab13fe0a44426400f8ef600bc00780d90efe1bac00385ed0a9e162a06cc2910efa1e247d5814901be2b442368ab3157200bc1e98aa3154a0a2c5444061852200ba007c02f01b20a4406c8fab0efe1bac030800f0ab21df4017854d15962a141458a89048e038206cc77f0dd6018400785591f8a001a030c559005e4214030836f0ace162c003400f934218143c187fd0f0e1df408f803b174e3a6c5d188bd169617a403a81d5001e3bba02ac0d9005e085c1098205041a2f4c1e883d5174e001c2f6854f024e2f9c0be8f5d14721df43bf8e930dd63a6c02a8ec515720a345b98f2906420d9a0bec14901be00d42048a2e824f00bc06c8bd307aa001c4d1806f0292037c27f85030a02112c236846f117a301453c8b55007628e409385e90efa1e1c3c18eef023e1c6c3fe864103aa29ac403902f02c608744be8edd031d049e0a480df08da22f4602807516a9036601780d907aa07d40be8481179e07d40be814901be11b423788bd17c62d3c53785e900ea127477740d98292037c06c840903ea0ecc1eb40d983ea05f4240814901be036446e803508de28a206cc1f502fa1204195841b000e28e43c187fd04520364568863f024d036606c8a388837001c0a480df08da3b14559432b800e07d40be8481005e052406f826f14721e1c3bf871b0dd60cac2368055051a28845b8432b84de00ec00386b10d7e19648368bf1117a2d84091861f028d08a60a480df145211b445e8a4515ea28420fac14901be07d41148b9f08122872114c02f07a200fc59841f583ea001c335854f005e00dc1d8877f0dd62884762822907a22dbc1468aac8453001c7628aa3000e19ac2a7803707621dfc3758a2116d20a3401741f5805e0f4c5cf83d5005d05f626881f5045205f4003802f1f562a9c137828d065606145b5417d876608a40be83d6845308a4017432b8a9e17b42c48a3884530a2c1ea84d103ea2ee4575805d1dc22f7c51287890efa3c620fac1f5045109961b18bb4845300bc27f85030d1e024c48541f5883600bc1328093005e052406f86b109fe140c27a86bf127a225c27784ed0452232c4a081b113f61f7c3bc894b122e07d4330829107aa29d20fac50306360cac0fa892884cb140c280893a82fb052420180de81c315c43f0402f9f5603840a480df02fa292423980e1136a2ae40178ad10a9a190c848417d81c226d455c814901be04fc132846d117a05f4568426581c226d40178ab9030e00b409f8ab30a4a04947ae898b0e2614841328668824f1534777405d8292101c06f402f805e0384532402f805e03847d589b4805f049c017805d01c2052406f821309fe140c102868f12160684239873280bb049c017868f0a0613fc4858213040a06847d5814901be11bc09f80e100ba04a20beca951492060c03a41298292037c559846f149100be31d802f0caa3eac0708ad10a9a4242017c0e10d621afc32c85df0306052406f846d000e00bc55985df0a9e3d72017c00700aa00bc83a412782fa038609486bf024e1ac407086068253049c2ad850309fe04a41068217042608144858b728c0f1974347455b824e1ac41028ef10252038409382130d621afc32e868f123a1db418b8285000d04a60938213040a069a070c14901be11b40938473025227244d789db01c2277a094c14901be11cc2ad846d024e085c1098205041a04a45b88b7314c2288c4d441298292037c239855b08da04a45398be70a0a0bc43ca89608a0b1c0c44c41298292037c239855b024e04a4027898b14f21c5c09286f48253049c0a480df08e604a453c8717024a1ba47854129840a084c0a480df08e6068c2818505030e03845278f4914d2120444b4127842613fc28182050c0e0a3c003826f0bda00ec2a7886f0342277c4858fd080eb15647a8402f8dfa00bc849405d936a40443c187bd0f0e1c0c3be87a90f1200c40bd9093133a179c0a484f5116a09940288f2308aa0ee425180750c7a049c09480dd086a08b402e850c8bbf052406f847311b916ee0099006882b19fc82942659566120445a417d9f562a6a0a4c14904ca2134003817d082a3b1454d441584ca0524306884d000e19145324149898211f43318265000e015446e85df030a05f426085030a021c5c2dd8ab9095a1e4c51c803b02420c1c3be87871d261c6c1b38149174e) (ReplayFast.packedGroup 6 0x231633c84651509220646288811762233a542c82705b926667d58c349257127c495498f931e2662491c277004d224e48988931762248a325c6d10c952a0623e847502663c7253cc49d121129d60638a7381a6009a423c009108d177e128827905b2177a537c299065e2b72536c0451e8a241c097835094d73eac69c4a6980920a045274a658e6e26024adcded189a256c6bc4a6184ea0a6252cca971e3a04b418c471d84b208ec19c413d85ba0824107813c85ef1c7417b4a558ba60b7a527c2df0cf20b7435e86b7104e04c460340e581ca3e82319cd79208e3132075c2dd0402083c075863285ef19e416e820f05ee209a525ce8303e611da4acc60108e91c5e38b86cd133503b60768958949319cc82181bf206129163578584945f18fc5c84a299f56353a4c0c87b063122860e78cae912b3ae44c044638d5a118a406c89311420d7c44a44638d6a1af423141df901a0bf47cb81de901b0d5c20d82091f2e2032512c6b50d7a1b04231436191a225341b089249447190c3238cb2943b375462d8101192919263688a9d0da2192250bc03b006230a2508c88d0d31181e3038105020e308a4ffcc8f1bca040c626406d90f201b228cc6450a3127e67d58a8e81572bec2df4069815601a24f9cebf193127a67d58d4c93bf00dc52849db8b562942064c20f0191274e0c090469393035468f498f898e263a30dc6130c3512ce2598a90938b0d6415f8354936b0ac42a349af80d621ba4c2c0d3009524be62f818319d110be4978985085d203640682fe935310f420646c38d860f624d1c2011edd26861e4806c933b345c6a08aa51a8d265e1a385fe932b3eac618442f9bb210bc66c479b89521e6a439cf1f10e6375a4c5c56b20e5262623c847d09ae2a42189c645062512963d384a4930b061c0c28c249307153c2aa8e4292f700c401d8c2692db33bc72280751c2513d63c1863f09e9196e32d8c9e92c315dc1ec495b8ad611324aac43d217d25264068300896711e4259847c8b2312042c845758aea34ea4a1ceb51283175481d43fd87860ff2459c207116519c63388ee691bf34b468a88df1a4d24f61c3880d20391bd635e86f4927714bc7ad487f8d5a0e6a21ac87f132e10d44bd480d826a203249cc6dd162d24ae45088811736224a47ec2c711fa0b32494c3730599247e40f868e8a030e0c1ca83650a01245e3d78e04921b0b1c166836d20f1242e2c983ee8fc31b6c3f045b39f2e05222d7c5af0b65240626b901e85ef0bdc18c48fd85520dda476c131192d239e1a5830091bf25dc69847e586962e22335c3870cd5085e29c8531042d18de31a86370fca191246ec3f111fd196635a86ab0cb119a6206866908212336157802691973eac6b2481f903e38046ee863f1bc1231e2e68430917f22c417148bd8c8a21ba1a7c5a9069d22d63d488c28f371d543cd8a86916707fc0f446fd8a0e1bf2031c28b00c50ed642183b4915741444aa43eb8a620faa433c843117d19e642188aa8bff088c77c42138cf2084a106c0eb041905ae0b58866860717fc18148af81160214456c843004d037e13180de8907131c24148478062211a396c5ab0e5922661bf8b8e8937094c47640a7814e0afc840802705f306fc17c41278b560d3a057c0ab015e049a173c2e70936231a44bd0790819085e29f821691231034200888f89ae1042442c94912560d8c4674315862a3bb443d4875858e0ae41a5c2c706960b323b9cfab1a891b2e365877290df3bb447e476586da3adc3b2486d86da0ae217cc4f105f20d5a426c3c9167d203609c8034900f0ccc1bb42f985620be41aa47ff90ea124a231c46300a91fce20384ba8897112c2a347e18ce201523cfc6b70d391e565548ed2869f155437785bc81bf023406f40c9840e02d443d40c1818203243ca4303869e04e4181441b86ae06fc20d83528f2b0e1c43d8027006a04e418c47938afa156c248c03d190505ce0b98490803713c400d86988edb432450c4733807a2772121c243075918e61e480268bd301440278d948aeb17a46b044978aea18e2194c40d0822135460d423b8c8a0c62031c23b07060ca478780628923117c248446993a611a424b47178da21b2c4cb47138abe052430e40638af2018a37fc2d905291bf63ff84c90986237a32ec6bd0d5e197233dc6770cf624c20a5c14b1d811be62bb90ca86b319dc1ac46f58d6a16e432246e987e61d2208bc203042a045a363c4ed08211afe6548641195919ae32280548c6703bc335446388c618cc2a346b991360c8448c46b1923e0c8445046a98dae21b2335c723034119a62598c1a8cc713b423a465b993218fc64d46458c6a18c42a3463d88e610422e9c2cf0a82174c2e783ef09c916ce2d980548c37186c2a3413d827a209a2fec5fd0bf7061c2fd460d8c1a18f473286431cb518f632086471cbd07d60fa8e2c8c3f0e641cd82011f9118367178e2b0c7e38a2303c6071941178e2b585e28c0f04140808c6c8bfb30a40c28c708bf7060467a45f998b63b6c71441f583ea398a0f6c209040207b22f6c6b50d56196a2f1c03b0af90be617c85468bbf243c030458b807a15a42be458985a227a22bec54f0dfd156e2a78a808a9b037c13f45258262009a1b7c67506dd140e18f868e896f19d425b4501838e00d222bc5270b46115c253840089ff21d424844f58f7a))))) (q (q (q (ReplayFast.packedGroup 6 0x27c56686f30c2619e456582850e0d027e29d86891e3a04cc54b809e8d133c740978133025a16ec2958a97057a3dcc1678261058201141418a4f0cf20b7c23986131d123b2c499903b1536388c4c78dbb0f36389a29dcf1d057a3fd44218045123a300c29d868905062952344cf730e0d14ee13082850b2a293c12983ee813f3c7409682bd05822a6c1308689050a19e416e809f0a763b2c77d4689953638ac716873518b5145e5448633208e2b52268c0d505cd11260a7882681df09bc077881a848f011404080c70465085606a8f1c810f0d5c4f78677010d01867e7879f00c1069e78e8339025a257204fce291c1e362c71389771c41004605b838307121b0436283850d76069c31181e70d363eac04f824d057a0b0428b8689042a101c34c85b9089211bc301801109a209842a3896b05ce165c123444996522d045918b03167a2cb42ac833d0d0e06ca10ac69b042a080c2248f808a2f080c34d86b303c6145a34dc0b70d361bfe16088f28d371a2431181a704221b041c483830d361bfc23780110926134424ccb5f011e251c484849912d51346268828f20a91a6e05b81e71f56027c15e869b16462ca4581875716791a6e0d38b408d1302dc47980b703ce188c0d3838907060af416080cd11921acc35d869b070a2d045918b3716062ca4344833d12c5170e19e8904848f28bc5cc41a78c46033437f8247051e0a4410882030d8200440d38471092616841c38389070629e457442478dfe091c15e82c101220e1c74184710fc602341c4838311922cec5918b03167a2ccc2a7856b0b851f8e1c4838311922ca2123c0cd011a098c37f829d057a0e1c741824707062bd459d8b2316062cf4579856b0a9616ac0bd847106722ccc31d85ef0fc52bd61c4838311912bce0468b3b137e2cf4027854b06492a7e54f8c0e942316ac16a46ff816e23ca16cc2ab05b21af437f825f10dd27be1a88fe105ea151c474c27d0a310f8e0e983ae83470b0415e8dd51b520f8c6ef419782aa08c4421836b02f206e40678878818b08c40aa81970346210c062419782aa27bc0cb88e9032527be42188ba91d30dac80c481b9fb2206a247c0b70599118e231848e8193032437a83168f6f074c0a2448b8f6e07ec4f7848a8f2300dc4ee47358062152c474852321591a7e323826c8cdf00ec01b8c808c9b103c21e8c1a8b3719bc7d344f389e21b5c2ca859b1421137e34f837501aa0b24279879108e2137c3268c1b0d2f10f4208464d81aa10e231ccb01093e19322f6c6510bcf2b2c31c45c38b561cd20fbc69703ee19bc3368930856f42941d841f78bda1a5a07cc1f701f2076a001c5e7001a000c15b83b088632bcc21844418eee0e3a218c441078212d42e1843095e711041e086af0d7a2dda361c6c307b92bb602280411ebd0a9e2d582a695d70b1c48a82af06ed2ba648e8b248f3f1abc3cf44ab8b3212aa4abc4d308b6255c28b86b517b52b6656c8e7281731ab405c4ae786e20b322a6c055061e15324aec6f506311b2e8298d368af715ec779458d92ba1b2a254c4a912e509ce2b5827280ef01dc2c646998db21a62453c593114e0362571c281057a0b72486c90d081d2b866d98e0b1ba21d5c7044adf93ea071a568c24f00d6009a544cad118a529265248f150c39140e30b86f28073335469580391b95023e066808e87ef2a2434742398a06246a072c4d707ee103a047c08f0472053c0ab8adf049a039256fc239029e055c0728251058d2b3635686b51f9e11cc34c423984722b3256ed07908712b6e43c8723034520864968821128d0c0e18181de95b3371473a87571c352b566ba8d811b061d5c6b84ad385620b122e2c6cd0a1d0d1e1a385c495a331046268c550eae3122565c02108be1ffa556c5a107b9259613a900e90ef259443b467d870619f2441c013003e2ab242dc85b11052afe535906507492ae675087ae92e313dc27d84fd12e1037e06f827e94fb0c1c489422580420be415c410b844a042a522c29707aa0a524e2c6ad14891cde2a78a7c84df0d4439b826e931f396470b8e551c9225dc6cc48bf94d60e948328e04815f02bc391467d8cfa0ce23f0c0c9074d082e2d0865e801f082c00747178cee2712299c843117d1496283871687d70e0c3f0425390860faa119c2530a49029e12880a6818308cc06044698a6611a2007c1fd001d120e110848280371b5c00d48e9806215f2383c70705391ba621e86e891cb22bc1ec46e9955a1ba2470c98f11ca23a426188e08f8b0a3c3e24ab3850a0f72556c3c501d905c61cd81710731264e1cd83990d5e412a0a8c15902a2009a4c7c98f099213144c94a2585120a1c1ee42fd830a061c615413985fe0bf409c8f2c93af3eac64148b184ea2e4a170c82711620b82044c08913ad09ee3568a2482eb021413d81750e5d1cae116872a95570f444dd48c185fe0be417e429b8b2e09f414d48a9925a0c8c44e488b9182222c1b188a88e9317343a448d984ee23621acc67905ba08241ac4aa985522322076c0ed086129e64b58a7921052a9e2858916954b022c4578aa385562a12374c02701da1ba254ecb5d1451170e10085c2953729b41734a95872e1b924ffc6791f3a2a122b6c2dd0ada0b7a303c60713fd299617a8a64951b231409e4a89893224fa543c94712d6127c84148cfa0f611f2036c06d004d) (q (ReplayFast.packedGroup 6 0xa961b88500854713c453242498712177a123ca6f053d08861c2841a842b151423441e38c2e42da0d3c59d148d068e10e821f0442217a096ce7f0a8e09f417f40ef8c32166432f4095859a21b416340879e362cd42dc40818102344404a8c2f010e3b1466040959a2604b4040c081185e337c6898555012a320408080ee812b020461780951a2506662a780ee82633a2439e412f8c8e061c797412d8e6a3442077c847213103ae2aa8794812b155401890ad0b56334415e8fab1981021e66f80811a22153c6898095010e19ba04ac0811a22344c04a8d050a9e0ec485687810b5616a47638cd119fe16fc15d8cfb0d16100c68740959a2602046888cdf0866153c0758c810cde041450c90ad04863fc43be85ab0b52104c00680950f52334467f866908ae341a075c0811a22337c2a78087857a334476987f11d3e3a4c1388283198d02061ea8fab19820f4c67e8d130aaa337c6868081057a33442d58ed3215a1fc474f8e9d05a20a2c66340819a0a344c2aa8c810cde041450c90ad04863fc43be85230b56104c004878919a219a41de84811a0d014e37e88e2809b0e644af839a806b0a34795401b8582006c12a804d006a04cc10a404d808a0b0400d804d0b8e095478382610c460af442181e3080e11cc78e840900c21ebc029406195961ad435e85b904f5014e12a8a9700a60a34148899311fe159c5198061211a2b62030cb491c51014e2dd83dd051e264c361403581aa0b0400d82bd008a013423a8e83073e09542e38f0704c2188c4218f1d024204b40978035051e0a04146856d00c203bc5af8087010203ac0298d9e810f39740438e5a81df04b45658ecb159a3c32029c053188e1cdc6e34053867a014a075c1210aaa021c1d4877d0f023a7c3d48ec701de16ac07582d51b4103be6e18dc50bde115423f8b5e81d716ac168833d0545021e2aa873516a6049c61c4081810230f46c387351b1102060408e1f0e6e3162040c55507521dfc3c086eb1d8e3b3c2aa8e1d142236e2030c06101d602046e98da71b9e021c62440eb987636046b88d7f010f00c42d590a28103021c6ff8e031c12314c2f78bbb0ad6411c0188080810f049c6208daf1b5a36cc82380310bde15541d4856b01031df439d87a9147501866f78dab1bce372c6bc8ded049216ac2f785550e960ea201ac5bb1d060e7c7838171212e24ec30e84bf04fe3b2c03080811bb6373c6bf803514f9020647085d90ece1ac45d4406196922d7c71e8e291c8236f47088a2b0d16170a026c255064e3cac2958a97064e21fc18a40359bd6373c19e8db08037006c14082610c460af44218045006a23245718f7314d20bdc33c82df150a25a406a820908e63a0c3088e891266053c0d34035806a006c1468281051e098431182bd0582210c008804d00c205540ca819b066e053c075818f0e460204077817b163e0f6c39785170dca0c0c003408180221bcc2768a4908e20f741ed840515be001a030c33901aa140c54d404d85020af4160832d01aa29645668a9a806b006c14682c1189a0a3c1408035009a0ce40bd8632809b0b046f68d79060a26c429d8746806b0a3c1608281051a18ec4ad401b84c20b0402280350036018406a804d152e3c7429585bb025a021c6ea81310c76278c2d08ded010209b42b3827e826324743e88315159a1872043c4730a560b0415e8a6d152e01141738617159a0c5448e80871b522ea46ed81a30aaa1fc43fc8e9f0f0a439415340819baa37a46bc8ded0ad61a7a026c843008a01340cc8081018e2b6a026c04d0cfe00d415e82c1026237bc6d584bd189904c602682bd1e1e410c06a80c38c464052043c4491ba5013606380d502f600d415e82c110861c8c02680811e1e030c173808706a103be0bd8f0d0e463c54026808105ce030e6268def013f15541924061806a01841608df11baa37a4321820b0d1d018603082c10de6021e0988045010e405c18082e701861f42043c0d504c20af41608843152e091c787808680c30af41608843008a018413786e714da0d440408f0e80c30b0437984d0803700d413082bd058201141678ff50b9e006c6d48ddf00c2293c6f082770eae0a946e440619b5216ac74184731752376c15185551d2a0b5200dc5cf05820af406a8ff504c2210c022806104ee0a9407782e70036184c04f814f05c1006e02282c1057a3fd4130806104ee0a9414182850b9e00d4570801b15110a96119820d202d006e2cd8045057a09847fa806104f209dc14285cf058203547b982cf006a210c1528db51c1238343aa86411bea1a3c054836f0036009c17c82e6854b011415e82611fea018413b82850b9e035416780350c46210c33a8459013e36cc39185ab012a0a9233acdb70b560a8c19d901488b3011415e82611fea018414284588b9f0b0415e80d51fea0b3c01a8261108601146ea8def1b5616ac0308285050609dc6f68c4d0b360a9404a8723013d166e3a7853b8f0a2072030ca4f0cf22a14308814f1239006e4218011111a018400d84070b9e166a224cddf1b6a0cf43479063122500d6063862311920af44218045089200d4104812f12460b72224c8430c46232429d82bd04020b7413b8722806b210c31188c90a76011443c8011089200d225fc8430cea1fcc25f453b8c46232406a809f857a3dcc13082c11086011478e853b0d12) (ReplayFast.packedGroup 6 0x1d1475e8835006220ec02d80a910aa093400d813300fd0e2608983e3106e0ebc425868507110ebe1f18113106e20a42a9803707620ebc3c1884f0f7a1134231883a889b00dc2a983b10f0e1d042268833102211bc02d446389f613dc2508643051e20f2226c03721b5105622d8970877f13f427d83be87c713f427c84f7088610f487b8974875f13ec27b863f09422c2c5dd43a580ae0ee21a9c4fb09ee0d4a1c4c4f909ee429c313438784f640b21c2c7f515ad0d4e27a89e682273074089882f06a60f444f84353905e044c39a835285ef436474b82f682272ecc1c189f1070a1e243be81131e32290a1c2c387105d044e1c189f11f562b3c4178113003602041c2877d0f120e1e56b83d5182d0e1601d83ac870713f427d805107721e243be875e86a70f3c60b433d89fa13ec8684315862a21cc4eb82fd1f563534191c555108e3f8a18ac3cf074a275c17e81011f56350455d8d4c85fb3eac61941b98462210c0dc891080d33f3c2c282fe8023004403442ef8022118a176c0110a990b6600888a6815f004405742cb80222522161c0110b5d09de00885b284e3004438940078022001a0eac01103a9063e008818e82fb00440be414980220522070c01101c1036600880d880bb004402e4055802201520ebc1d708b642a20bfc4c9044627ec77b817e84cf004403482b8827304e4339421d85fa31e20c5c21d0315099600a80210405083600a820c844b0c8c81e421181d2210c7fa8275127a0aac2e0807f05b108360108aa28407236445541eb899209920f3c62b03ad077e00b82f30629070e15488d4833f0ff43a4414b84a2233203cc0791852067c0a581c307ad052e03c8c2902960a0c65c819f19ee01e4614858b07a233ca0e1c03f19a9052e6628cf90aaa067c67b814b1972262c477414b99aa33e40cf8cf7198a15540a58ccd1d9e1fac0dfce9f1d2609c20a5c19f19ee33142b5855b0295067e0cf8cb9007a23bc39f8785075a33e20d1c4f10a8e0ae433b8224833f01e41488c2880f333e403c873519ed01e67d58cb9051e33e42aa8efd0f0e1c0c0188fab19720a14662804f00f217ec671414b857a31f2092c2a913fd047e022841081eb13c4154820d06ae0b0c0df825f022e009a073c0e705ce0d6c07a82c881cf0b9c1ad80d300221adc07a8357038606fc0fe83530d5e1af42788027022e077c0738902822f09dc54240f585520ac485740e78ae60a3c1628ad30552175a050c14b15a1023604e86ec80ef068c431885a802302341c2838700ee0284592801103ce282c4798b2301ce0c1c58182c116520cf448940118022023403b80a1164a03d450289be81eb01dc01b8011011a0284592856b070e0e0c049891d0c761cea050c0a1051a01dc4fc40a180ee0234008856b0a9e0e1c1c189bf009e1134835832480ef00442c386c50d66176c57a8501016e23cc16086c50d6600442c380a10bb60a340468385070e0e0c07a808f01960ce431d8077202a273205ec6210c950286050809109a1028600885871fa60232008c1250142004405e8b1901ce28d401b8c0f153e105409280a1002202f41c28b9107060b9c09280a1002202f458c8c0f0aaa0e241c29079178a039c51a809d039212ba05ec0bd01ce0e241c29079022e0e241c1840d088a232205ec2c9016e079c47980cd075d0046050812516762c0c1c4838520f22cb4594808d033e00445058037013a07ac0e480bd0e0a1c2c384811f0ff61cfc25f909d051e2c8c5928b3d060e16a43f682ef168211c459941eb833e00440f5828f059907ae594819f011a2c9484e81eb1645067e0cf8211164a294c4df818104050846147848f11e5080e04689bf009e027c59e419f9f560a4454740a181422cf4101819f0142303c04682d1051e1c645be4203814204945ca419f8542049416588f281430a8409280a100220b22050c2a1024a0b141508125011a0e141c480a1051e2cec5c882d104ce02dc0f3849516b102861508125011a0e1c1c480a105a2099c05b81e7033e2d8c2f08b46833f0234168838507121c6424a8b4281430494108838504060e1c1c18b3b14a62ca45928291014226fc0cf8b230302247457884f3101902861508b290aaa023419e830702460bb41f182c90eb22cdc3a6840701422cb2133c2c9024b099c25e8125093a0b04280c11709a3188c57a43af851e2c141d78b06893b23cc05b838507120b1c83c840d011a098c1c383d5148a168433e43af811a0e1c1c48383060e188c3904125897a294c133808d024a2c8c24e89f8824b0e141c18a01213e2ccc5a081250ab23af43c187fd075e41647fb44bf91de2a3a25ec4bf04ce12f44fc44bf84ce12f484e8b23011a12761478b250c460c1c24e44bd8b3e004457a81178122045a133cb3b097a099c7d58ac084cf00dc046838507060aec6078b190aaa026c3a78e9f0e121fc482e905904cd12f637f8a3480ef013c018854f0ad601da24ec387123511a664981031bf5116613d87fe88af023c0658a9688ab033400d44498202041c65342a78aaa0f8a050c33d01420a9a20dc41b03a60744652441b914239821cfc64d08210dbe62681831bd101d624e807486a30cf40d943038dde099a17fc88d0d39085629f82148007156400142f78aaa3b52170c03105e1003e104800e845f08bc2838889011e1caa16ac4190e39))) (q (q (ReplayFast.packedGroup 6 0x13dc23689e10f6e074c38a87cd09990336005803b09f613dc08940cb80ae003400584fb09ee27940c184a30f7e1c6c38183e91009016e0028057001a016c4f283cf10a9016e00581830229015e006800b00763c84065877d030606144e380571d8a26ca02bc07f05020af44dc89c1137a06fc4f5400d8016003402d80571076213c14680cb030a20f2065c00b007613ec27b8b111e41016e00680571d8a213a02bc3d1000900361e98005800a00344e8882d00ae2a841ea8ec51755015e002800d13a2002c01d84fb09ee0a345b3818501990036002800b007613ec27b818309461ef43c183b10aaa2eba005c03d001611c402d8443000a299c874800b082a10f402d400b800a003402d8a6707a200340028a6700b6002c1e78a7e801700344d6846314e20444005818714bd002e01e84f909f620743be8e930f52114c095812114ae40c4182830d0015003606587450efa1ea4752803d00ae157c098817b00fe011400284fd09f213ec42181d1106620b42298451025615dc00681210a4e179441f800f11ea0fb42a38c15218a20d20e8c057026205ec065800509f613dc3a2877d0f063a943d487bd0f9e128431d81d1079e2e820e8c4fd09f213ec2298451001a048429385e507da01fc01e84f909ee11cc7a28f67039219fc267849480af032c02b803d17d6213c23987450efa1ea409582e116b504c6065811589f613dc5888744822313ec27b81150945032e02b807f000a00f427e84f90196213c416883b0abe15dc12682c107a60a3c00d862510aa215c088808f047e3f041c68187114a228c23981308197015c00280cb15860f3c550411589f213ec3dc87bd0f521e0c3ae845080af001402b8ec5022a2a841e8883a822b0ebc03f41119532032c41e4057807a13e427d81d110aa276406589b30e8a1df43d484530256048402b89c2819701fc022801b011e045408880cb03a907462a7807f00620ec43be87a912a6115401e84f909f620ec5588453025604845498057982a0744818400580ae001415b87890efa09ac427881d10a909ae02b800505d20ada002c057000a00f4135833d17d611c453f433d84d6001401e833d106611c402d433d95ae0ba603f8405067909ae02b82e904d62fe2174c05709fa13ec27b826b05d22b0c1468b79030a0e22174c26b00ae15743a283a50efa06143c48b79077e0a1c57b405780fe015c20282e9067b1e243be833d0f1a1e5c27e84f921ce147c1f2433d96422f22174c07f00ae101427e84f909f60cf41dc83b70012000428e83b10efa3a941f383d513a9015e41b855500ae0ea43be8789077e0a2c422405787062152005c9b11499001627e84f909f6015c2298451000a002a02bc4fd09f61eac378878b0f060edc1dc851d00ad002e00585210ea60ee203fc07f087a13dc27e807f088624d20ebc9570d5a075a0e8c03d09fa13e427d84f708e60742170c03d182a3a0c27e84f909f613dc0e8c4711eda3ad44be843f12dd01fe01e807f0c7a016a03fc03d05c220cc236807f006e13e427b884b03a213343e78afe85c301fc86a86f10f063c6441b41d78d56075a15bcad7067a279203fc3e114360ba41a98a2700fe27dc41c803d09fa13e427d82b705c227f43a2877d1d4a1ea4461845108a6283c293800d182a292c1f68f6d1d6a287c211896e85c30f8450d8353144e0e14516807f13ee13e427d84f7152e283c46187b10f561bc438187bb0f060b842508a370c8e207450a828d13550ade1f08a1b107207241f183ab00620ada1f1c2e9146213e427b885287c30f843c4877d0f1e1bc403f89f7007a13e427d8471144e11442298521000a0ec21f0c3bf067a2b5c50189ab051628da1c2ca2d09fa13ec27b817b070a286c1c4c3a50946147437087b8870b28b40bd84fb09ee128c3df87bd0e061e0c3a289fd05c22eec51b42e1945a0f4c142828f1356280c1708a1485d301fc4fb8473007904ae2f7812b05d10d4e03f89f708e200f203fc83909f613dc516803b00fe28dc2a783b104d61e0c50d87bd0946060c15bc3d1135501fe516883907aa0f3c4d5807f143509ae1c28a388227060c066c7a7094501fe27d84f7030609ac19e403d87c611341c480cd07c601fc0898c0906a629ec00d8abd007a0ada1a9c3e3181201fc01d82b787c21252089c07f0226123c01d82b713d61274089803b056e0d4c5ff448f819a0e2424784bd156e006c53b44bd822600f415b8bfe891f01fc089848f150627ac00d8ac9007a0d4c24ec3d51821123e0898559091d0e26089855907c60e2451e8a31091f150c26540cd891e03341c480911355123e1f1844d889a00c403f8113091e0f8415b8495880a2f0215bc559056d1136018811317fe404422683530f0e061c608874116fe0a3c4778ac8891f044c2ac8389147a28c415bc2b70995118e018803b1359113627d84f7162240421d2c4fd09f613dc25187b90f7a1e243c183a487c30f8486c43e380fe0e240898409080628f450f90d90f323a94378877d1d7a27dc87090e280ff01fc08988370aa60e2441c83e3107600f422643e380fe0e2441c883702260f8c42a80310aa6113622683b087c70e2441c807f022620dc1f1805b1d7a11363be8ea521b2101c41a43e3871220e41d7c091003501fe08988370aa60e2441c884b0f5a132c41987cb0f9e3a943c190d90762) (ReplayFast.packedGroup 6 0x714051892902ae2472051c04100920a7c2ce8013052a15e413f8045058e0b5c43380a3038a167c0ac817d0dca27b423780130082012414f82950af209fc02282c705520a8418a81c504c61044219815703f505660208049053e071402282cd062a004c14a857904fe0b1c15482d70b3a219c00b82fb0542167c131821d082210cc0ab815903f508760f2847306ee02e440c8b48838b010402481c481ef058c07b4211855a09220f6c62d10dd02865c980a10ca107666858c2d0e6a3422006c61709da00320ebc433155907162d0829e837f014c72c41b7a1e6174422f80ec83332cd4271414d809e1292000cd2f00020a440a64001829a000466b803b1bee37e42a78d2f051a375c08d82831af905361ee8df70002335c6278183033234ba027c47f117100060008c4f1bf634bc6fb814d1bf20a3c1428dd71afa061c027809e829b0534000cd2f1bee06dc6fc828d1bae06fc1418d7d14421fac74981c5000209cc18283071d0637320e2cdf71a5e0a346eb82831afa06dc6fc8a210fde1e141d68dfa837f34bc1468dd71bee06dc6fc8dfd0c7e0c6c39c41b7852234ba0ccc285208e35f20a6c58707b904d663c821d125d046e1bc8fe51e410446117843711ad040e464808f01d322a434740dd901203a471f8dd91c82152c06e8d8d02063b3c15e87eb037e36f206ec0dd05063182081c0e91c7e36342b5855b193103a640480dd0522318206ece41101200c406e82bd13b636f206ec8091c82037471f806f13e640241428d8c81bb1cd472040c196be090453c407d923a0ce4002405b89a6075a01ec10300fa2532012cea3125a0dec458893f04ea22741138165004a23440a6886b201e00f47fa893705420aa406e89251fbe06bc02d81110d461102012c275059e150409a80e9004a1af455789030182046a09ac03d0269056e26f894c826b3a8c496889d044e09d4167854109be3fd4129894d05420aa4492835f102e1dc43b4834505d640741898aa5133d00f64358965126e0374751892d04563fd41548925116224fc1508275007a137c4a6835f033222a40ad868f036e1e8c1d389451d6e04d426e8894833308dc5ae8198807b21ac4b2893701ba3a8c496822b1fea0aa449288b1127e0a8413a8253108623447ef81af02b600f428c415b925a0dec44e88a902ca1a3c08887a30ed60d0a0a6c813042101f619b80930b42082c4d1807d0c2a219a081c10302b6251a081c103038a2342081c507011e210c081843316ba1a843888ec911060fcc0a64103866e040a0e2c33514120cdc047886b108207640e28fbd1249076619a892d06c6141c19b808f08662d74388820b1f1204fc30281d912890716496836309921b3c047886b13f63dec3e987d515521e744018f73126e03740e2868d0c0a197c32e8f9b05be0a2c4d141c58d4e199420e894507be07120d9c2e51319066618d89ed125a023c4358237128e08b426f894d0366040c347831f123609d44588ff51e820fdc15082a905d617141a68924820703544f6892d09be2534062892506be199c11b89470daa023c435822d03321f5440181030d1a181410541b389be253418d89ed125a023c4358237128e08b447888c901b6031449285350e1e1ddc05b87db033308dc4a386cd0a1a040e2608822819b037406640eb8da61b3c4cd405b835e04443b5834880130d8c29e400599e200240028ce900b6102463d405b8012001467484030f66339a004ccd319e215540048c7b006e0ec43bf87810dd63b1c02d88f919dd016e0028ce907aa0f3c61381ed19c900266768cf10aaa0014674840519ce16a419e82bd0582332c671868b03660d444b9905309520cec67084a712f633ac4db8aab152100160028c7b0012332c15e833c80130cf40048c2719e215542d585bd0fe23a7c669805b19de294474e82d10516330a02dc28306a5002601889db19e100160028c27020606646778fab196e33c48048285198500160cc8cef006e02dc2198a5b19e21554669810501d6332c50c8a510eda090c7f8877d0f0e1e0429185290b4a169c2098009012e1e243858ec707a619a405d85bf19ca33ac11186cd077a121402d8487090200120ccc19919e20d4c85987870e8209741418cb68333309c081819886a7330c2b583530ab631ea1a9ccc30e6632dc15e8cd30b12332a19ecfab196d0c36421852f0a7223a20e3c53f026611bc23081c70896103a16cc14305b10bde297853109550bce33d8f1a85d300744d742e1874224ea15bc2531179095e7d5825683130b34163836b03ca062214bc60f0c3909ae1a58376849b0a24807423f889211a20fdc68f11261ae44408b9b0d6107de7028fab190a30dc6b48d5703db040455d41d180420bcc15c4131873e0b1a095c36d182a1d9208ac99500623eac36540df9f5634da02fc297053e017c06f4005800a122a089c005129503de00280f6822300140fd40cd800a1bda065c0050e6101fe00287e880b700143f340579d0211540f6403d8126267a006c6d703ed002e2b48d7a800b01fc0028829080a2ef417b8bfe800b13ec27b800b0076003402b805b007a00144f28ac303060a042518af70f7e013c84a4005807a0a3c002805b019900f602d8005019600f4066c3cf107500f6005800d007601fc16080cd138e273c0c2803d13b24354503811c807b0034005803d09f2)) (q (ReplayFast.packedGroup 6 0x17d42498f9f12760e5409582c7002a003c0ea800707b210143d78256802b04f45534013872a004c0088a75058d004615f8011004e0054025401386e6096449d83970256004c00e85bb0e5e3efc08184d7151a0b6c15240238caa157c09581c506720a4c144844f04720afc01180c701a6210c0d0898110f6101c20282430c8a0b5400f84db0959008e19c812b057e14ac00c88f50b76008c4c081a1048718dc20283d8847319542cb828905260ce42af812b038a3fa41638243047214ac00c8981081e17c479842399fd219542af8239121a2614129820d0c8a260211ccfe90471090e7f4812b0d2a11cc11cc04b0c3a2bac2f88980838b13bc2af865509be18742fa84770caa137c2af861d051e2fb406a839f0389089e4a3896b0a5a2422112c313123902ae34580aa821b08b4086422382de212210fc5a1066625fa10ec1551049085e09084b883bf1b7c0ef41458e3605120f7c84d03dd001e003842907990856394876f10623ffc7c742058c56179a048c53f05ea0ae2040c20505820a341cc81ff07361ab482d82830126024400d8081052208546c985e31c89085636f8b48840b081410a828d0126082c14182911692364c64f8e450ad6290476c87ee842b0a34049828313da10ac54b821703fe416c35682150735085e049828d050610ac4f68a97073208561b2904c84233fd415582b6840b3eac6b782911f5635bc1028e790122006c65a803713ba0a0c6d242059f5635bc1418da5010239dc01d828d0522391c0248e7883f717f42fc40d984f611645fb845d01b1067e0cf88c683df05cc472410f821e40aa0c5c3210315078622190ea83bf243c33041c781aa07ba0dcc4d70e4d068637a8980819f055411881a10372033c45941c5858a07841634189925a0d7c492417d8a7e125c161417787e626a20acc53705ed05460bb89a0822f004c08b41438c5e0852098c6170d5104ae0958418825b004c174411f8042077a022c2270449003e022800e82370cb4186410384ee151a07cc24f0259018600b806081d7087c07c40e189e209ba06cc843100102e631882a2815f0944057409583fe083c16540498a9e046a017c239125900a607583908033054400ac04500920b340208019002e00540098157005211cc23782c701720f641ee802f01b202540708143112e0d9415883390b3a069c322860281c3005415680e107822242070c577002609341e6409587ba0d2c144809505f6403c75a86c281b300bc020802901720f741ec804500920b1c2378473059a006400b80150026195c06c8931020603841a5809512860bea06cc5b10b6a0362081c653003224c4301866d0cf6201a017c041005202e41ee804500920b1c2378473059a006408184ed042e00ba081c02900c6012423988be817300a423980630172047c08183cf123d040e08f80b9005201242398063157e040a08fc1c5017310f4222802909da011402482c708e60b340208015002602e408f82d9066623f208fc3db0cb213945f280550dbe23f412340b9805201240318e0508e602e4535906d1f5d02e601484ed088a011402482cd08862a540318e05058e11bc00b8013079e02e429f85b1055a16d447382ed014502e61e780290092018c702844308de055c00c859d05de1eba017c599126200bc36f826b0171028e7d588de805301140248041003200a405183db058e11d41cf840f08c216dc0d340a3805201042388157008a01240318019058e028c1cf41038092010402281f681470b1c1ed855f07b201dc2db83870886242c48b40778abe12dc4fa8593127500a60228411008a028c2388049002e1f94163806300520f3c1cf84a709d201da051c0450092028c020811f081e0f3c102829881470114024847508b604c203bc3b11f561df469388b51a61018e03180a3065e01da07bc4eb09da078a03bc0630146012402080450032005403b832714c209d44b285970b3a094c16385470552054447e861b038e198a03bc0411fce018c02280490c460b3400a82c7028603dc28580550d920624051832d064e005c04a8041027e01dc081829904fa012402282c70146010400986e31d6a3fcc237839e82070c9c196908312d60c6c2c38289089e242453c864e81ef0114024806303120b1c051804100320c3c3188635064e0a642ce81a71e6210e4469409591ce14fc43a40638146012402080450032005c00a8295053e09d42cf85a10b3a142c07b82c7012a14fc10b88e7079e3b040fb849900c62d7a04ac2cd058e050c2c0866b012a1b9207bc0a304820104024829f0b42167c14a8275008a040c18a40a38092010402280a302ae03dc0ac8241053e247418a41598146055c07b8f9f067103de05180410b422c7a051c62302ae01140248159014601040be8aed027e03dc7d581fa81ef0b3419c8299058e0d941b98ae705420d6c18d80f70866289207bc29904c61a3c46888931256226c43480f7123107ee6b38c370e6a35a20bec157008a028c024828902fa403c12981590082006400a8891079e069c55c81f682fb0114024859f058e0564020817d042e0f3c0ab857f03ed05f605180450092056400a858102ae0ce20acc5a10092011416380410092056412383da82b3010402482990146011415482d702a20ed416685650422201a0a8c019002a004c0a840a38082012414f8045062a) (ReplayFast.packedGroup 6 0xc63786010cd23aa405285cd0aee42ea03fcc7518ee01e475e87811d8e028450b877d014616fc3418a510b4e16942d18c230c0e1d8c04c83df0f5213047d58c350ac2272c0ae80a518de3f34758848909621f0c03f40a58c0204ec75486f91171028e63a8a5d18d5028663a8fab186a285c20889db057a311202ccb010fb21c3408740419bba2dec6bb40358c0e0464435400f8146003c715828d18e6398c02080ad194a101405480ad006a029c03c40359b8237b40078e2b1cc600ec1d6877d1d3e393c3aa82d11b363eac1408d52801f003c01a80a2801f003c03c8e5b0076398c1d687870e36047472b8185028e048c70c860102420c6c306814c806b003c03c8e630076396c1d687870e3606140a381231c32048408e8e57063602b42788563206200d4652840508120af4023832b0dea031c0504035801e01e4731803b1cb60eb43c3871b030a047472b8145016e11b420d400f801e00d47318c7320be006c65280419bda040419140359826003e731800f01460a0c6cd905f0036329405683d101263c647258a970efa01642b88e191d262e2a007d05f014a0b3418d8ded006a055414184df0c46010482f84f10162158c0078b351192248417140b1863613c432f860d12d60984108891c815b028c82f8e630162329400d8079007602b2058ce5120be37b408285dd10d502b615e89db1b8102a615e80a2814f111c052c01b01473eac6a9403f807e0002048c2910e71023e7708a1308fe0b3c0604077837a079c08481ff01a101b612f826104ea0842032cf191dfa308202ec091136a0c02025c019046500e649288d1129a05fc4a3402785ce049446440239fba2bbc578401d924a3e4c4a24017865e09f40cc40138256425c20c4011800204d4841400f883209641124007802e001c198829300220a242398f910046003c16e84ef0385003e01180070caa167c2af801d052600442398f171ece11b412c897906620a24147850b09de0ddc38b800f079e004a011c0070caa0074149801108e63c5c4bc83310d6e0a24147817b06aa008c807850b0072033c1734023803a1adc00386550b3e0a4c00884731e2e25e41aa802306621304147808f10860c6c30288bb09ae0b9c166891501a610244888a29043621dc811858d0869008e00e8967000d00760038017047a01da00bc4ed0023004478880170022001c0fe8207124d005e003855f0caa187420f80170022167c144828f011e210c18d860507fe00747e782c5122a008c2168f7708ee034c20583cf07aa19447c88911152214cc10d8f13044e012c84040238abe165c798401d800e157c32a861d002e00441448843057e1a4c3488293065a069c33c8f91003a02a40be8151026e29ca00ec2930caa16e4285804a802f0a3c42181a7058e16dc2074015887a067a008c289000e210c0ce8195033605540ab801101e21cbc02e8723014a1a5a008c023002e0054003814f02aa066c0ca819d08e20a3c421802708220b1c16683cf003a05ac0084027800e0cc40ab814f03360654238859f108619540c7802700ca0f3c210816b09310196003814f02ae023c42181950336063c01381550b3e0cc42cb819d0caa0a2414783d90792019424c82dd04a622ac15f861b01ce2a72011c017000e167c047802316ba0002011c017000e055c0a7819b032a06742cf828910860f3c011818f00da012c41390af00ee184c0d340778b3e001c32a827106621b92011c007079e055c0a7815503360674238855f0caa0a24421840f0096008c072806d04120b84225404b851e19542d182590cfe0452011c0b1080202b402e401d881e16dc1338f6d073d005e4388006802b001c4388007011e0a3c0ce86550b3e0a247028157029e055442186050b0e0cc45ae8015116e083441383cf00d900560478b5d128e25ac196822f129e1922003c0150886005480280150abe19540038289002e14445e340179e0e13c428a851303fe1b6416a40158abe19540e28007002e0a3c166859f0512165c00e83cf20be008c48a82c5081200540258076802b195400a825880ef13c42a382b9034617dc1b48f4502a5012e1478017003a001c1668409119610142af8655038a167c1448597079e417c011843309e20c6c30285870ade151c2fa85f300ee3c2444388e10c721542011c433122a13c418d860511120ce44dd80d31c0a21ec113856f0a8e17dc11d401da0be165c14482930b3e001c14780170caa157c162801d1e62119c30e401d916e0f6416682c50a7e17cc5ae83c5201e034c05340178caa005c144828f0672001c00e84f1059a2b4c06980b9034d007632a801705120a3c19c800709e2157c48a82cd01a621ec16a84ed1f9e39ac18c4017800e195400a8f6704b217d42f8828f002e3d9448a8ea1079e050c0698890802f19547cf87ae802b001c278855f09da1b6c2cb82fe802710342bd842506b20ad44484007851e167c003400f81463812003c6550abe008c1b98289052618742fa839704e209643148395038a001c1078013130a003c17789a7041a1162007c65500460dcc2af81c5072a18a41cb827105260a24003820f00263efc26b8f9f122e142c2ea82dd18360afc20683cf001d004e00c81d4800f0dcc7cf861d0be217d412c8365072a124c009801f000e0afc1338941001f1ebc0fb40078026005c1b9861d0be2)))) (q (q (ReplayFast.packedGroup 6 0x38b43968dba81bf1cdc6ce40418c463ec200fc0470582115406380d5003e13842048407008101ee0a8807a8083188c00080df01c21f141ee88eb050604d4020899301d30c740f680e881c3188c000828f0522069421781351326222a06fc00700f2378c01d8a5c803f001c15e82c108aa007c03c80751b55007e06a80c7000e098415e80470582115400f84051f7e188c2e390eb05ce221453186fd1b62336c03ac03b13b5007e23e84770bea419c2e382e714c601d4195846b003e038203ac17d00e902e63118fb104aa15fa047c623128d01ee7ce8fc3015100c60188dda80a302e418840319baa00146e48123054d00b66648555060500ae31180e8803715b41408170800f037c00d8c530506380c6c0801b18a6001c22a8c93006e0a346ef80490522382200dc0df00360a040168dde8037006c6c0800701be1154649802b1c1100b6016801b1c12191c701402d80363824047881c8037161c01683cf003500b6003802d08aa037a016c051047e00c41d587870e06380c0c3807a803705fc6f94007800e006c0ad8e088037060c629801b0e6e360200dc0071f560a0469b40079c06060c6298cdd1bbe00b40038d810a0a0bc2003c0071be6377c00d8fab050a34da00dccdd0306314c2c1806b030200b4704864700361292003c18318a604bc0038e08825f33740c18c531bbe00b42a7812e8307380c66e803b0306377c7d58d3705060a446c080491c11060e14680de82ff382470180078062001c706855907621e1c381834100a3056c6ef400780a200c40038ddf1c06061c1a083250df61c0c28e87890f0e41a43bd848119ba11c46ff415b851e037a015c02b13b9002e2b5800a82770f2c2c2411d8672247406e406581ba060c0328217115d022e3118403130e100c1ee809307ae037409d8be90cbe022c1e3862b08da04741fc81088277024c2bf80dc8157353405587930a46294208cc25f115902ae01b8490813b16b4002406598ca027403282fc813b027422a82fc80cb04ec15d80030aaa01943c08ec7013a41bc7688c6308e6319a04ec2fd015604ec0ad80050aaa308478c81cf0f0e1e042578c4b0e163b1c04e8b0d18ba317c837811881570bf44bd817f0582318c055800282ff101c1a78c5c82b70aec001413b9842310c2d589de8233100c63141178c2e197a08ac11903c503de07b868e820704ec58740558252015411082b10205005e2ca80168223007c08b40a7822a08bc053811081cb196c51186be8143253442088d1132e249203ac62b01c9013e0cc8108807f00fc0038291009e1dcc7d588b7197623dc69d404f807e0a44000855f000e17dc2d0812b11d6055c45b856f014100fe01f804f03520a3485083b10efa1e247d58d5500ea0a2c23f8ee11a3101d602781a9051a42841d887830ffa1df43c48cbb1aba35541458d191dc226246b085751a7601d4305404f9f56056c14890a11ac232ec6ae8185163a190c0908f33094a1794027415b85221dca04bc841201a3ed41ff8096828706240ad901481a72fd444e40a18b3a16842cf80d305920b34060825f111e10340508c1a81a716842cf80d30286031c0d3814f02fe13840cd41a782fe01320a1c1a30a3621440a141a3893209545af41a18702036c065419f878627120cec15106a9029e11580a680d31e7c034419b8a2a433428981ff0c12050a050c84301410226421808880ef210c03b406d908601b202ec84300b9065642185ec8183417c0604027a0be009a008d05f0021063e42181de82ff210c0f7417d9086081207bc84301ed036642180d8801b210c006416b90860bca088d05f0221057682f8aa880d3210c0344015908600520abc843034d054e42182fe82a3210c185406190860182064c8430191053e82f8a86829b210c3f0414790861ba20a2c8430625050e82f8a7881db210c076413d90860ff209dc8430c3504de42184fe826b417c5ae411d90861ffa08cc84309d5045682f8436821f210c4a8410990860fba081c843121d03c682f890881cf210c2e840e590861942068d05f12d5033e42187228177210c44640b9908621ea058d05f10c102b682f885c8153210c2a340a7a0be2192052d05f10f9028e26c81c681430f040db409791a224944cb894c806b207c39c40038006308c63a8f190efe1bac04b8c751f5630d401a800f050230fc04cc56b1481025e62d8003184600dc01a800f18e2191c790808f8efe1bac2c7401b88fe1b8a001c0031f5630d463a844700360af46228a1713b500d64cc828f18b60a1461f800318e200d40478c7708e20f3c6378c690b220c141838e8318ad023e63885a1051e419462d40358b3e168400183cf18d231d414781a518e231341428c3f088e285c2aa83b10efa1e24749808e80073eac61a8035051e00d40018fab186a316c142859f0b42025c7a0839d01d1025e0179049169100d60078c7500fe025c50b40039f5630d40018099006a115c00d40358b3e00d204cc00318ea025e0078fab186a01fc01b84551845000e001800f18ea285c03fc3ad0f023b1c545857c80073eac61a856109e231d450b80030bee29441ec85a30aee151a001ca170142028c2038a1718ee01e463a8c6d1d7a028c1ef87870e1602842608fab186a15844e584f1184631343038ab50ec602ec5288c450132025c0e685a30b4e01fc06587c9102a) (q (ReplayFast.packedGroup 6 0x13405a4017801618ec01a8563051a3f740958093212e00aa005c00b0d1e00d414682910026021414185f70022158c0218b351e36005c164802315e2230407a8055138a067c02086dd07a202c40004023874e126c04a40178576008c01a828305220a3459a82df1e36004c2fb80110ac6010c0a681ed127204a40268017033e0f4405880410001008e01a8291051a004c04980a48027158c5ab80130746008a026c3f90151002e14680930506002c01587a30149002e0268291050600d42b1828d0d1e1e840c782bb010e014c03283d10806002c7034053806a0a345ab8563052209044f6868f031e1e8415d808707ea014a005c00b04d901361418093051a013403d842b00f101ee03d806d123901361488283012600d42b1828d0f4601341e88011081a01f4052818f043e14e41fd88fe80fb01940208253201e08342004065831e087c29c88dc809b0a341488117166a0a0c049804d05760b7c020824113da087c1b28061814e049a026c291050600d414685c70082094c027404b93063aec002403580860184032807d010a00d4483804b055e3adc7ca403580c2019403e8283051a0a4432f82bb006a020401088cf02664074041861f009a0302041c26105060044021811d0106094c06c84e10f5d020e02180c1017604dc21883d106510206141828d1e3a2a944f6804080fb020c05740658126018415d809105220044141828d041600d4347860d01ca02040908021174a4074060861f00fa24740e7806501390306060807901b90206148828d006a0a0c5528041026a0202048c061008623b4042814b20ad018614680610022010c048847903e60a0c1308b9309660322048c12f00c2010c0498907170607944ac406180c20a340484061851a010c030808102720a4440f828304c22a34020413980c202041468291103e0104021828304c2293a030c28d02720a4440f863b00860a0c1308a4f00820a0c130809305220a34008824113da10ac78e8a8100f2037404580610f5d04e6146804308f20a44049828304c2231409ac81f0c760104120842b011e01e406e863f093e25b2097c0110591049e050808e8223188c0a140a18c46028204bc623012d034e31180d2803b188c00e40f18c462c6a060c623018103a631181888103188c04040298c4600a2017c623005d00f6311803c804b188c01240e18c460572029c62300a5037e31183f681a3188c41040bb8c46053a05cc62306c102c63118134814f188c5f440a58c460c7204fc6231fbd01ee31180d080f3188c5a440758c462342035c623123501a631189248093188c47840478c4624da01cc623101d00c6311889c805b188c49f40278c46029200fc6231081006e3118944802b0b14008c015058213b47e786f30c26031c00880070a060af40238455004e22b4016801f051e0a4448181a502720bec00d401f8582011c00a801109da1bcc30980c7115a00b47e78261000e140c15e8455003e240c09c82fb006223ac48e401f89da3f3c3cf86f30c260a04146813b1dbe007a016c26116ae1b6c147828102a60f2c0344027802a0b0415e81210cfe00440038455005a009c276803b20a616ac1538db0804f36ac2d5875a803724740184011802a006c2338015058213b43cf82bd018e1bcc00d802705be3f3c02386130ac6115400880390b0a012404288af032a04f44808b1280930f7401cc29112c1004631184ed1f9e1bcc3098563017602a42738ee707e200e4147829111d604d40084039832a23fa013c2831565006e3118015058213b43cf80470de6184c2b180c7057a1154202801f00360a0413c90971f61006e37985630c2613b43cf801f1f9e140c16f801b0b2e16140ca843d0c46034430284df0886188c0788433128e029c29683d106361c1a00fc0bb0b7202a200dc4ed0f3e0b7c3798fcf0ac6140c7838b570db60fac147828d02a602c42b38623032a068c256812103b2006c01d857d1ce1006e0e984b8802b0af402382c1003e031c06a8049002a188c130801b0222009c17388ad04f201ea00ac62300ea005406a801f057a0b047d8839903fa0e6c35583571e0e02dc3118038809301d400a80d5018e098415e82c108aa01e40248291050a000c0358e2d13a63672035c2c108aa01e415e8261018e035400a807500920a44001828500d638944e98d9680d711541488003050a0f3c2f481fb013d012622a8079008e003c024828300061cd472981f5080a01ac568858300c21f1a024c623001e0a7445780b91ca638b46ce84050812110c01d8049038206fa05cc12716f635ca03ac2c1051e0a0414680750163000c007873501bd01d6311828d0502011c00a80d5003e098415e82c108aa009c783801b04aa171c1938075128e14943118947113a203c48d80b911a223c41bf81630396074c79a407580ea10247df4075999e30ac3968d02802b10cc3e2862301aa031c00f8261057a011c16084550162024c1418015004e01e40748e2d00ea36ea00ac6230162031c457843304c20b0422a8f070b8e0e6409a81fd03fe080400a89928163188c06a80c7003e098415e80470582115405881d701c23c1c0138fb105ce09e4088807b115903863118433008e115409a8f731f62142c1cc8993028e07f40ff8201002b101c14b801508ca11ea058c00301c2188c03c80030302041c47580b081c3) (ReplayFast.packedGroup 6 0x3411480110b8e003c3474011803e0d941b880690b9201d2007c08f00121a0400682550062127c58087d90e1a00740938011001e034a008c08f00121a04006822900320954018849f00720074093807516021f54392806f020201cc038841703ba28fc00d8181028206b446d824505d60d7403583271a7e004450e401d811e0024340800d045209540188b010fae1d843ef849f0d9a00e4116801f039227b418d832700d6034c1bf8163061203ec0398071014609a40658123003606d43fb401980121a041ad85c70d1e006412a803080330d6c005800d00121a040478039045a127c58087d70fbe1c7c3b0801d00de03ec0118075017200647da82b107320e6c35281fd03fe1ab4355806b06aa240c18b811f05ea03e40ab9036804727b418d832700d6058c184811305d60cfc0338068803b023c58087d90e1a1f4c3e087d70e3e127c0bd835b001a08a40048681003e00e4069800f017207244f68235063630640c681f902c2057c09f810b016e00cc0f881e9098206f4046801c801f002c01c8fb50092036c193810b073602dc35682cd1206047c12f814a801b0024340808f007208b45ab800f07fe137c18d868f006201d4368849f16021f5c3ec87df0e3e1c3400680191ec606340fc81cf0215006601c80fb064e01ac0c581cb0225003626f807500121a041ff8031001e1a3c01c808f001a040420b8671003500360048681001e1a3c1ff8b57064e034a004c38b001a00c401580090082006418d802f00da09d447d401987160024011822909be0064061807500561a3c0068031011e1b5401c822d207a03c43bb80df1e861f6c01d401986da0062011c009071600d403a802306b60064074403587160024020802b003e023c0f585c9063600bc03480e11fe9008e1c5802b001a00c404781550462008c5da831b005e024c0b64023898600d400d4009801a00c404786d5071600e40118229001201d401e8f7f0eee1f6c01b403d846205541ad80e9032e06ec0bc81930b9602dc06b84c10219008e015800d0062023c36a838b007208b401e835b007e1f643ef870d0ef20e4c18d802f0236008c0248a0d0fba02dc037821d013e3c3c8218f131fc20abc0e8805d04c20d2a01fc6d5007208b442c850d01be13040b78f3902d200ec03a403d8daa3b8c7bf8f7b01be1ddc260816f0fb63ce401d807506ea05a201dc5570036084c081402b801a00c4047802100563dfc7bd877709821f6c01b8115045100de01c822d208227ec00d8075006b06f40c8402b87160d6c281822906c603a4062807480430e2c01e8040801b023c36a838b007208b40bd802b0d1e003401680a70a1e1f643ef870d006a092c0108700806b1de40b2817b0daa0e2c01c822d063602943168025120601243ee81b3034201bc1ad81ab0a06168411480e91fc2047c1058661021239f408c829a801b00ac347817b0716023c00681311fe608a405281eb00ee01d2006c02b001a1a3a015c38b011e0864572802186b6044400cc0e1001500361c58c03001a01042d085d304ca080c45780630041003600d838b011e006403a8009098a08a4068831b00190066315801b02f60e2c04784df01aa08a426180d11ef60c6c052835b01d226ec7608f3d025a05ac00c849b204d009e368882b1d22006a011c06d04ea2914000402184be261200bc955096a05640734015818e05da009c51b0d01003e1b98502801700541644005800a01e405286df0866082c2d08b3502923c6c00580ef07ae04f4350805e800b3eac0058d4d001e001401d801300fe352a009c00b0026320c0078005007635342aa83b10f023b1c3be878907a60a2c6a08d17018e29741dd88af0b7a350c20989011321004e0058d29012601bc0078005007635342aa83b10efe1e943be8e93016e02ac6a583d507a60a2c01f85a11a82345c0828367004e02b405f843a801f3eac007855507521e04763877d0f12021406e800b069e3b4c5eb8d431a3a352c05983d30516043c4ce400f93d2002e0118b2100460a34005829113060a0c008877f0dd6003c03f8ecf006e322a007c28d0016004c14182910efe1bac00b877d0f523a7c0078021004603740088d8f193638ec04d8977118636fc71984a707a20e7c045840c801f008c01a828d00160a44007847120ce012c33f87811d8e16fa011c28d0016004464e80370522390c1418d9113062692010c2910506002c1468011191a35dc3c88ddc802f38546c280991c25003e009828d0016010c14182910126021478d80170576067401a828d0016185c14182910126005c15d85c7002218ec0108b351306008c007804105ce0b8c27780568047008c01b8c8b0e860b3c02040238e762b142918a511b21005e008863b002e00866ee8d77158e323200bcb3505be03740208241043e029a009c0170016004401a8563051a010c1418af105220cec0928013005600d4011828d05223c6c59a80172062008457882830022158c15d82b100aa0be4027819f07a22242011c035002e3f742768a4a802f00d4146800b0022158c02180170bee0a0c042829100da004c0118fdd02560b2424d8adc804700441d3802303fe083c165833b005701047ac4017806a0a34008856300860a0c015400b802e002c00880350ac60a340218283012600ac31d807880570c440a28051040e083c29c853f0566))) (q (q (ReplayFast.packedGroup 4 0x104083802112ca403c0018287000900260038503045200040588433011e005c7bf4007801203dc04780070d021b541ad8001016200e4116863b00221ddc81e800d13190046004836d00d20dd403a80070d0200040588433011e1f6c39480270a1217ac3634009800e0d6c00080b10866023c01c822d0452002400880178eee06e44e48075042a006a008c68f0d0200a481e800d8082259401740098452001c340835b000202c42198039011e002401082231efe00b43bb87db0e52272403a8377099217fc07584831f0e006a004c00108660024005c9c900e9002604780070d021b541ad8001016210cc01c84c90372005c00d80a71efa041479b4007800202c4219808f06ca0dcc1b880690452028403a80070d1e0cd400b8060800f00040588433003e023c31d834701be00c40b785491ff60f047c1845f084e096c0764001811e0024340800106e600441144001801a0024340808f007208b400c868f0da20954003800b00620a8424f8b010fae1f4c405801d04c6000403a89ed09be0c6c193822900b201ac0378163017a09a4343836e80031d440008039045a008c0248fb51d46403c034806b008e0df40d781630199008e071843d008d007658087d30ea200e45d8806b1d46012406d82d280330024007c5c70d0100360048681011e) (ReplayFast.packedGroup 3 0x8dc000c007000a01ac1bf808f00061b4431d8001016210cc01c81b91392006c03a8015001600b406f889902ce002406d802f012e0122005c3c102e602241ec4009898a00e47db80ff01b6227c02480970d01001e002806b06fe023c00186d10c7600040588433007208b40188079093e058c0dc89c9003601d44158fb70fae03f47594005811e000c368863b000202c42198039045a06e44e490ab003601d400a802d01be06c441587d70fbe1ed40028031065a23ac0ba80ce800b00e40b2848d03420ecc07980488007001c347800f000e1a3c2818229000210cc00183630015000e1c5868f000e000405880390012)) (q (ReplayFast.packedGroup 2 0x4c00480011d5a08a4001807506c61b3c003817b007208ac1c5898d008a0e3c020868f000a0292004c0010886000c03a8ead0452001c01c822b0eea1ed4004801b09aa07843478bc7200a016c35581fd005a3dac25d40098eee1dbc3948363098e06c47c78fff03b5001e000823d0061001619780248007) (ReplayFast.packedGroup 0 0x84430002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25193 : (runProg 6 (evenMask 217) (s25193,get4 s25193 0) p25193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h34 h56 h84 h86 h88 h90 h100 h102 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u98 := (R u34 Z1712 34)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s25193 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3842,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z744 79),Z6038,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1923,(R (R Z6684 u108 108) u118 118),Z1923,Z1923⟩,⟨(R u113 Z2958 113),(R (R Z7558 u88 88) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4907 u26 26) u90 90),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z998 84),Z6160,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2191,Z6900,Z2191,Z2191⟩,Z3182⟩,⟨⟨Z365,Z5450,Z365,Z365⟩,⟨(R Z1286 u90 90),Z6292,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7153 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3357⟩,⟨⟨Z579,Z5855,Z579,Z579⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6488 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),(R (R Z7318 u88 88) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z761 15),Z6072,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2003,Z6719,Z2003,Z2003⟩,⟨(R u63 Z3025 63),Z7634,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4978 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1023,Z6199,Z1023,Z1023⟩,⟨(R (R Z2263 u36 36) u42 42),Z6985,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,(R Z3229 u118 118)⟩,⟨⟨Z406,(R (R Z5521 u26 26) u90 90),Z406,Z406⟩,⟨Z1404,Z6346,Z1404,Z1404⟩,⟨(R u49 Z2511 49),(R Z7197 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3437⟩,⟨⟨(R Z613 u108 108),Z5918,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1657 u88 88),Z6579,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u100 (R u84 Z2693 84) 100),Z7392,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4409 u26 26) u56 56) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z794 79),Z6098,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u100 Z2061 100),(R Z6779 u88 88),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3086,(R (R Z7680 u108 108) u118 118),Z3086,Z3086⟩⟩,⟨⟨Z275,(R Z5055 u56 56),Z275,Z275⟩,⟨(R u86 Z1119 86),Z6222,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2348,Z7052,Z2348,Z2348⟩,(R u127 Z3259 127)⟩,⟨⟨Z460,(R (R Z5576 u26 26) u90 90),Z460,Z460⟩,⟨Z1465,(R Z6398 u88 88),Z1465,Z1465⟩,⟨(R u113 Z2535 113),Z7229,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3496⟩,⟨⟨(R u79 Z657 79),(R Z5975 u88 88),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1796 100),Z6615,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7441,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4748 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 (R u84 Z903 84) 86),Z6124,(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨(R u106 Z2115 106),(R Z6824 u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3122 u108 108),Z7727,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z318 15),Z5185,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1179 u88 88),Z6250,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 (R u102 Z2385 102) 106),Z7095,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z517 15),Z5704,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1510,Z6448,Z1510,Z1510⟩,⟨(R u113 Z2571 113),Z7277,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3575⟩,⟨⟨Z714,Z6015,Z714,Z714⟩,⟨Z1885,Z6651,Z1885,Z1885⟩,⟨(R Z2910 u88 88),(R Z7511 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3858,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z748 79),Z6044,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1965 102),(R Z6695 u118 118),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R Z2987 u26 26),(R (R Z7564 u88 88) u118 118),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u100 Z182 100),Z4917,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u84 Z1005 84),Z6172,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2205,(R Z6915 u118 118),Z2205,Z2205⟩,Z3196⟩,⟨⟨Z373,(R Z5496 u56 56),Z373,Z373⟩,⟨Z1364,Z6304,Z1364,Z1364⟩,⟨Z2465,(R Z7164 u108 108),Z2465,Z2465⟩,Z3378⟩,⟨⟨Z586,(R Z5860 u56 56),Z586,Z586⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6510,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z7330 u118 118),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3642⟩⟩,⟨⟨⟨Z35,Z4098,Z35,Z35⟩,⟨(R u15 Z765 15),Z6080,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2022,Z6737,Z2022,Z2022⟩,⟨(R u127 Z3049 127),(R Z7638 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z5009 u56 56),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1051 86),Z6206,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2300,(R Z7028 u108 108),Z2300,Z2300⟩,(R u63 Z3247 63)⟩,⟨⟨(R u1 Z424 1),(R (R Z5536 u26 26) u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1426,(R Z6358 u88 88),Z1426,Z1426⟩,⟨(R u49 Z2520 49),(R Z7203 u88 88),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3456⟩,⟨⟨(R Z617 u108 108),Z5954,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),Z6588,(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2706 49),(R Z7399 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4678,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z6104,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z2071 102),(R Z6793 u88 88),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3092,Z7701,Z3092,Z3092⟩⟩,⟨⟨Z284,(R (R Z5104 u26 26) u90 90),Z284,Z284⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z6227 u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2364,(R Z7068 u88 88),Z2364,Z2364⟩,Z3264⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z5583 u26 26) u90 90),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1471,Z6408,Z1471,Z1471⟩,⟨Z2541,(R Z7233 u108 108),Z2541,Z2541⟩,Z3506⟩,⟨⟨Z671,Z5984,Z671,Z671⟩,⟨(R u100 Z1800 100),(R Z6623 u118 118),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2826 63),(R Z7489 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4822 u26 26) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z936,Z6136,Z936,Z936⟩,⟨Z2125,Z6830,Z2125,Z2125⟩,⟨(R u63 Z3136 63),(R Z7824 u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z334 79),Z5192,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R (R Z1205 u20 20) u22 22) u56 56),Z6267,(R (R (R Z1205 u20 20) u22 22) u56 56),(R (R (R Z1205 u20 20) u22 22) u56 56)⟩,⟨(R u102 Z2389 102),Z7111,(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3318⟩,⟨⟨(R u79 Z539 79),(R Z5747 u56 56),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1530,Z6460,Z1530,Z1530⟩,⟨(R u49 Z2597 49),(R (R Z7285 u108 108) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3589⟩,⟨⟨Z718,(R Z6022 u118 118),Z718,Z718⟩,⟨(R (R Z1894 u33 33) u38 38),Z6660,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u49 Z2921 49),(R (R Z7517 u88 88) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3866,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u79 Z752 79),Z6052,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u118 118),(R Z6703 u118 118),(R (R u102 (R Z1976 u98 98) 102) u118 118),(R (R u102 (R Z1976 u98 98) 102) u118 118)⟩,⟨(R u106 Z2994 106),(R Z7573 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z4966 u26 26) u90 90),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1012 84),Z6182,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z2237 u108 108),(R (R Z6954 u88 88) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3210⟩,⟨⟨Z383,(R Z5507 u56 56),Z383,Z383⟩,⟨Z1388,Z6326,Z1388,Z1388⟩,⟨Z2496,Z7171,Z2496,Z2496⟩,Z3399⟩,⟨⟨Z591,(R Z5867 u56 56),Z591,Z591⟩,⟨Z1630,Z6522,Z1630,Z1630⟩,⟨(R (R (R Z2673 u20 20) u36 36) u56 56),(R Z7341 u118 118),(R (R (R Z2673 u20 20) u36 36) u56 56),(R (R (R Z2673 u20 20) u36 36) u56 56)⟩,Z3649⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4116,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u79 Z785 79),Z6087,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2028,(R Z6750 u88 88),Z2028,Z2028⟩,⟨(R u127 Z3057 127),(R Z7655 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z5044 u56 56),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u86 Z1058 86),Z6211,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2319,(R Z7034 u118 118),Z2319,Z2319⟩,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z5541 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1437 84),(R Z6376 u88 88),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u113 Z2526 113),(R Z7209 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3463⟩,⟨⟨(R u15 Z622 15),Z5962,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R Z6596 u118 118),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42)⟩,⟨(R u113 Z2739 113),(R Z7407 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4694,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z6110,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2104 u33 33) u42 42),(R (R Z6801 u88 88) u108 108),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨Z3097,Z7715,Z3097,Z3097⟩⟩,⟨⟨(R u102 Z291 102),(R (R (R Z5112 u26 26) u56 56) u90 90),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1130,Z6232,Z1130,Z1130⟩,⟨(R (R Z2374 u38 38) u42 42),Z7081,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u106 Z492 106),(R Z5629 u56 56),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1494,Z6428,Z1494,Z1494⟩,⟨(R u49 Z2545 49),(R Z7243 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3536⟩,⟨⟨Z689,Z5995,Z689,Z689⟩,⟨(R u100 Z1851 100),(R Z6635 u108 108),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u127 Z2849 127),(R Z7498 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3756⟩⟩,⟨⟨⟨Z146,(R Z4846 u56 56),Z146,Z146⟩,⟨(R Z940 u20 20),Z6147,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 Z2172 106),(R Z6834 u108 108),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3153 127),(R Z7843 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5428 u26 26) u56 56) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1260 u26 26),Z6278,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u106 Z2393 106),(R Z7116 u118 118),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3324⟩,⟨⟨(R u79 Z550 79),Z5824,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1540 86),Z6472,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2610 49),(R Z7293 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3614⟩,⟨⟨Z722,Z6027,Z722,Z722⟩,⟨(R u102 Z1900 102),Z6672,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2940 113),(R Z7521 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z757 79),Z6060,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1989,Z6708,Z1989,Z1989⟩,⟨(R u106 Z3005 106),Z7585,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4974 u26 26) u90 90),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R u84 Z1019 84) u88 88),Z6187,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z2248,(R Z6977 u108 108),Z2248,Z2248⟩,(R Z3225 u118 118)⟩,⟨⟨(R Z402 u88 88),(R (R Z5517 u26 26) u90 90),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1393,Z6338,Z1393,Z1393⟩,⟨Z2504,Z7181,Z2504,Z2504⟩,Z3418⟩,⟨⟨Z602,Z5871,Z602,Z602⟩,⟨(R Z1653 u88 88),Z6530,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u100 Z2687 100),Z7349,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4314 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z789 79),Z6092,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R (R Z2053 u36 36) u38 38) u56 56),Z6764,(R (R (R Z2053 u36 36) u38 38) u56 56),(R (R (R Z2053 u36 36) u38 38) u56 56)⟩,⟨Z3068,Z7672,Z3068,Z3068⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z5050,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1075,(R Z6216 u108 108),Z1075,Z1075⟩,⟨Z2343,Z7042,Z2343,Z2343⟩,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z5564 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1443 u90 90),(R Z6388 u88 88),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2530 113),(R Z7214 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3489⟩,⟨⟨(R u79 Z646 79),Z5967,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6604,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R Z2750 u118 118),Z7420,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4724 u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z6120,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R Z2109 u33 33),(R Z6816 u118 118),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R Z3118 u108 108),(R Z7723 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z305 15),Z5178,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1168,Z6242,Z1168,Z1168⟩,⟨(R u106 Z2381 106),(R (R Z7090 u88 88) u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u106 Z503 106),(R Z5650 u56 56),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1499,Z6438,Z1499,Z1499⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z7267 u108 108),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,Z3557⟩,⟨⟨Z694,Z6007,Z694,Z694⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),Z6643,(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,⟨(R Z2906 u118 118),(R (R Z7507 u88 88) u108 108),(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4891 u56 56),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z950 84),(R Z6152 u108 108),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z6864 u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u127 Z3164 127),(R Z7852 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z357,Z5439,Z357,Z357⟩,⟨Z1280,Z6284,Z1280,Z1280⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7126 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3328⟩,⟨⟨(R u79 Z557 79),(R Z5835 u56 56),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1553,Z6483,Z1553,Z1553⟩,⟨(R u113 Z2624 113),(R Z7309 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3619⟩,⟨⟨(R u15 Z735 15),Z6032,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1907 102),(R Z6679 u108 108),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2952 113),(R Z7549 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3847,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z745 79),Z6039,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1952 102),(R Z6686 u108 108),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2961,(R (R (R Z7559 u88 88) u108 108) u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u100 Z176 100),Z4910,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u84 Z999 84),(R Z6163 u118 118),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2193,Z6905,Z2193,Z2193⟩,Z3188⟩,⟨⟨Z366,(R Z5451 u56 56),Z366,Z366⟩,⟨Z1287,(R Z6294 u88 88),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7156 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3359⟩,⟨⟨Z580,Z5856,Z580,Z580⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6490,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2636 113),(R Z7319 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z762 15),Z6075,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2004,Z6720,Z2004,Z2004⟩,⟨(R u63 Z3036 63),Z7635,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z221 65),Z5004,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1045 u22 22),Z6200,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6987 u108 108),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u1 Z414 1),(R (R Z5528 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,(R Z6350 u88 88),Z1413,Z1413⟩,⟨(R u49 Z2514 49),Z7199,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3451⟩,⟨⟨(R Z614 u108 108),(R Z5934 u108 108),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6580,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,(R Z7395 u118 118),Z2700,Z2700⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4410 u26 26) u56 56) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z810,Z6099,Z810,Z810⟩,⟨(R u102 (R u100 Z2067 100) 102),Z6781,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨Z3087,(R Z7685 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z5088 u26 26) u90 90),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R u86 Z1123 86) u88 88),Z6223,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2351,Z7056,Z2351,Z2351⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z481 u42 42),(R (R Z5577 u26 26) u90 90),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1468,Z6402,Z1468,Z1468⟩,⟨(R u113 Z2537 113),Z7230,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3498⟩,⟨⟨(R u79 Z658 79),Z5979,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1797 100),Z6616,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z7476,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4757,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z917,Z6126,Z917,Z917⟩,⟨(R u106 Z2116 106),Z6825,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3123 u108 108),(R Z7730 u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z320 15),(R Z5187 u56 56),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1180 u88 88),Z6252,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2386 106),Z7107,(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z518 15),(R Z5706 u56 56),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1516,Z6450,Z1516,Z1516⟩,⟨(R u113 Z2576 113),(R Z7278 u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3578⟩,⟨⟨Z715,Z6016,Z715,Z715⟩,⟨Z1886,Z6652,Z1886,Z1886⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z7514 u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z749 79),(R Z6046 u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),(R Z6696 u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z7565 u88 88),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4918 u56 56),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1006 84),Z6174,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2212,Z6920,Z2212,Z2212⟩,Z3197⟩,⟨⟨Z375,(R Z5500 u56 56),Z375,Z375⟩,⟨Z1366,Z6306,Z1366,Z1366⟩,⟨Z2477,(R (R Z7165 u108 108) u118 118),Z2477,Z2477⟩,Z3380⟩,⟨⟨Z588,(R Z5861 u56 56),Z588,Z588⟩,⟨Z1606,(R Z6514 u108 108),Z1606,Z1606⟩,⟨(R (R (R Z2670 u20 20) u36 36) u56 56),Z7332,(R (R (R Z2670 u20 20) u36 36) u56 56),(R (R (R Z2670 u20 20) u36 36) u56 56)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4100,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z766 15),(R Z6082 u108 108),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2024,Z6741,Z2024,Z2024⟩,⟨(R u127 Z3050 127),Z7640,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z5033 u56 56),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1052 86),Z6207,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2312,(R (R Z7029 u108 108) u118 118),Z2312,Z2312⟩,(R u127 Z3248 127)⟩,⟨⟨(R u1 Z426 1),(R (R Z5538 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1427,(R Z6360 u88 88),Z1427,Z1427⟩,⟨(R u49 Z2522 49),(R Z7204 u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3458⟩,⟨⟨Z618,Z5955,Z618,Z618⟩,⟨(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),Z6591,(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2707 49),(R Z7400 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3699⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4680,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u49 (R u1 Z831 1) 49),Z6106,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2083,(R Z6794 u88 88),Z2083,Z2083⟩,⟨Z3094,Z7702,Z3094,Z3094⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z5109 u26 26) u90 90),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R u86 Z1127 86) u118 118),(R Z6228 u118 118),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R (R Z2369 u38 38) u42 42),Z7070,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,(R u63 Z3265 63)⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R (R Z5584 u26 26) u56 56) u90 90),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1478,Z6416,Z1478,Z1478⟩,⟨(R u49 Z2542 49),Z7235,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3517⟩,⟨⟨Z677,Z5985,Z677,Z677⟩,⟨(R u100 Z1801 100),Z6628,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u127 Z2841 127),(R Z7490 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4823 u26 26) u56 56) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z937,Z6140,Z937,Z937⟩,⟨Z2135,Z6831,Z2135,Z2135⟩,⟨(R u63 Z3140 63),(R (R Z7825 u108 108) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5418 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1235,Z6268,Z1235,Z1235⟩,⟨Z2390,Z7112,Z2390,Z2390⟩,Z3320⟩,⟨⟨(R u79 Z543 79),(R Z5750 u56 56),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u86 Z1534 86),Z6464,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2598 49),Z7287,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3595⟩,⟨⟨Z719,(R Z6023 u118 118),Z719,Z719⟩,⟨(R (R Z1896 u33 33) u38 38),Z6663,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u49 Z2926 49),(R Z7518 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z753 79),Z6054,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1977,(R Z6704 u118 118),Z1977,Z1977⟩,⟨(R u106 Z2997 106),Z7575,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R (R Z4967 u26 26) u90 90),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1016 84),Z6183,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z2238 u108 108),(R (R Z6957 u88 88) u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3216⟩,⟨⟨Z392,(R (R Z5509 u26 26) u90 90),Z392,Z392⟩,⟨Z1389,(R Z6330 u108 108),Z1389,Z1389⟩,⟨(R Z2501 u108 108),(R Z7172 u118 118),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3412⟩,⟨⟨Z593,Z5868,Z593,Z593⟩,⟨Z1631,Z6524,Z1631,Z1631⟩,⟨(R u100 Z2681 100),Z7342,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4168,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z786 79),Z6088,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2030,Z6752,Z2030,Z2030⟩,⟨(R u127 Z3061 127),Z7657,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z239 65),Z5046,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1059 86),Z6212,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2326,Z7035,Z2326,Z2326⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z5560 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1438 84),(R Z6378 u88 88),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u113 Z2527 113),(R (R Z7210 u88 88) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3465⟩,⟨⟨(R u15 Z631 15),Z5963,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1765,Z6599,Z1765,Z1765⟩,⟨(R u113 Z2743 113),(R Z7408 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4696,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z6114 u88 88),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2105 u33 33) u42 42),(R (R Z6804 u88 88) u118 118),(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨Z3106,(R Z7716 u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z5114 u26 26) u90 90),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1150,Z6234,Z1150,Z1150⟩,⟨(R u106 Z2375 106),(R Z7083 u88 88),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u63 Z3271 63)⟩,⟨⟨Z496,Z5639,Z496,Z496⟩,⟨Z1495,(R Z6430 u108 108),Z1495,Z1495⟩,⟨(R u49 Z2546 49),Z7245,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3551⟩,⟨⟨Z690,Z5996,Z690,Z690⟩,⟨(R u100 Z1854 100),(R Z6636 u108 108),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2850 127),(R (R Z7499 u88 88) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3758⟩⟩,⟨⟨⟨Z152,Z4851,Z152,Z152⟩,⟨(R Z941 u20 20),Z6148,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u106 Z2181 106),Z6836,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3154 127),(R (R Z7846 u108 108) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5430 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1273,Z6280,Z1273,Z1273⟩,⟨(R u102 Z2394 102),Z7119,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3325⟩,⟨⟨(R u79 Z551 79),(R Z5825 u56 56),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u86 Z1541 86),(R Z6474 u108 108),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2621 113),Z7296,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3615⟩,⟨⟨Z723,Z6028,Z723,Z723⟩,⟨(R u102 Z1901 102),(R Z6674 u108 108),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2943 113),(R (R Z7537 u88 88) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z758,Z6067,Z758,Z758⟩,⟨Z1990,(R Z6710 u118 118),Z1990,Z1990⟩,⟨(R u106 Z3008 106),(R Z7624 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4975 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z1020 84),Z6188,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2249,Z6979,Z2249,Z2249⟩,Z3226⟩,⟨⟨(R Z403 u88 88),(R (R (R Z5518 u26 26) u56 56) u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1394,Z6340,Z1394,Z1394⟩,⟨(R Z2505 u108 108),(R Z7186 u118 118),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3420⟩,⟨⟨Z603,(R Z5872 u56 56),Z603,Z603⟩,⟨(R Z1654 u88 88),Z6532,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u84 Z2688 84),Z7350,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3668⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R Z4380 u26 26) u90 90),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u79 Z790 79),(R Z6094 u118 118),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u56 56),(R Z6765 u88 88),(R (R (R Z2056 u36 36) u38 38) u56 56),(R (R (R Z2056 u36 36) u38 38) u56 56)⟩,⟨Z3071,Z7675,Z3071,Z3071⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z5051 u56 56),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u86 Z1107 86),Z6218,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2344,Z7046,Z2344,Z2344⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z5572 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1447,(R Z6390 u88 88),Z1447,Z1447⟩,⟨(R u113 Z2531 113),Z7220,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3491⟩,⟨⟨(R u79 Z647 79),Z5968,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z6610 u108 108),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R (R Z2775 u22 22) u56 56),Z7423,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4733,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z6121,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u106 Z2110 106),Z6818,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3119,(R Z7724 u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z308 15),Z5179,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1171,Z6244,Z1171,Z1171⟩,⟨(R u102 Z2382 102),(R Z7091 u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z506 u90 90),Z5661,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1500,Z6439,Z1500,Z1500⟩,⟨(R u49 Z2550 49),Z7269,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3560⟩,⟨⟨Z695,Z6008,Z695,Z695⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z6644,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7508 u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4898 u56 56),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z951 84),Z6155,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6889,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,(R u127 Z3165 127)⟩,⟨⟨Z359,(R Z5440 u56 56),Z359,Z359⟩,⟨(R Z1282 u90 90),(R Z6286 u118 118),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7127,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3351⟩,⟨⟨Z565,(R Z5836 u56 56),Z565,Z565⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6484,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),(R Z7311 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3620⟩,⟨⟨(R u15 Z741 15),Z6034,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1911,(R Z6680 u108 108),Z1911,Z1911⟩,⟨(R u113 Z2953 113),(R (R Z7550 u88 88) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3848,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z746 79),Z6040,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1954 102),(R Z6688 u108 108),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2965,(R (R Z7560 u88 88) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z4915,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u84 Z1000 84),(R Z6164 u118 118),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2203,(R Z6912 u108 108),Z2203,Z2203⟩,Z3194⟩,⟨⟨Z369,Z5453,Z369,Z369⟩,⟨Z1341,Z6298,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7157,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3372⟩,⟨⟨Z581,(R Z5857 u56 56),Z581,Z581⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6492,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,Z7320,Z2645,Z2645⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4052,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z763 15),Z6076,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2015,(R Z6734 u88 88),Z2015,Z2015⟩,⟨(R u63 Z3037 63),Z7636,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z225 65),Z5007,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1046 u22 22),Z6202,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6989,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5529 u26 26) u56 56) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z6354 u88 88),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u49 Z2515 49),(R Z7200 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3452⟩,⟨⟨(R Z615 u108 108),(R Z5935 u108 108),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6582 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2701 49),(R Z7397 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4412 u26 26) u56 56) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z6100,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 (R u100 Z2068 100) 102),Z6782,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨Z3088,Z7686,Z3088,Z3088⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z5102 u26 26) u90 90),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),Z6224,(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨Z2352,Z7057,Z2352,Z2352⟩,(R u127 Z3261 127)⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R (R Z5578 u26 26) u56 56) u90 90),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1469,Z6404,Z1469,Z1469⟩,⟨(R u113 Z2538 113),Z7231,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3500⟩,⟨⟨(R u79 Z660 79),Z5980,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1798 100),Z6618,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2806,(R Z7480 u108 108),Z2806,Z2806⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4764,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z934,Z6128,Z934,Z934⟩,⟨(R u106 Z2119 106),(R Z6827 u118 118),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3127 63),Z7731,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z328 79),Z5188,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1190,Z6260,Z1190,Z1190⟩,⟨(R u106 Z2387 106),Z7109,(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3316⟩,⟨⟨(R u15 Z519 15),(R Z5729 u56 56),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u86 Z1528 86),Z6452,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z7283 u108 108),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3579⟩,⟨⟨Z716,Z6019,Z716,Z716⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z6654 u108 108),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨Z2912,(R Z7515 u88 88),Z2912,Z2912⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z750 79),(R Z6048 u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),Z6700,(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z7566 u88 88) u118 118),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u84 Z184 84),Z4920,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1010 84),Z6176,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2214,(R Z6947 u88 88),Z2214,Z2214⟩,Z3200⟩,⟨⟨Z377,(R Z5503 u56 56),Z377,Z377⟩,⟨Z1369,Z6308,Z1369,Z1369⟩,⟨Z2478,(R Z7166 u108 108),Z2478,Z2478⟩,Z3395⟩,⟨⟨Z589,(R Z5863 u56 56),Z589,Z589⟩,⟨Z1617,(R Z6516 u108 108),Z1617,Z1617⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z7338 u108 108),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4108,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z767 15),(R Z6083 u108 108),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2025,(R Z6743 u108 108),Z2025,Z2025⟩,⟨(R u127 Z3051 127),(R Z7641 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z233 65),Z5042,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1053 86),Z6208,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2313,(R Z7030 u108 108),Z2313,Z2313⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5539 u26 26) u56 56) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1428 84),(R Z6370 u88 88),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z7206 u88 88),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,Z3460⟩,⟨⟨(R u15 Z620 15),Z5959,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z6592,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R u49 Z2719 49),(R Z7405 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3701⟩⟩,⟨⟨⟨Z88,Z4685,Z88,Z88⟩,⟨(R u113 (R u65 Z847 65) 113),Z6107,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2095,(R Z6795 u88 88),Z2095,Z2095⟩,⟨Z3095,(R Z7703 u118 118),Z3095,Z3095⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R (R Z5110 u26 26) u90 90),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),Z6230,(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨(R (R Z2370 u38 38) u42 42),Z7071,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,(R u63 Z3267 63)⟩,⟨⟨Z486,(R (R (R Z5585 u26 26) u56 56) u90 90),Z486,Z486⟩,⟨Z1482,Z6423,Z1482,Z1482⟩,⟨(R u49 Z2543 49),(R Z7236 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3521⟩,⟨⟨Z682,Z5986,Z682,Z682⟩,⟨Z1817,Z6631,Z1817,Z1817⟩,⟨(R u127 Z2846 127),(R Z7494 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3745⟩⟩,⟨⟨⟨Z139,(R Z4835 u56 56),Z139,Z139⟩,⟨(R Z938 u20 20),Z6143,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u106 Z2168 106),Z6832,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3151 127),(R Z7830 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5419 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1256 u26 26),Z6272,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z7114,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,Z3321⟩,⟨⟨(R u79 Z544 79),(R Z5751 u56 56),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u86 Z1535 86),Z6467,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2607 49),(R Z7290 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3596⟩,⟨⟨Z720,(R Z6024 u118 118),Z720,Z720⟩,⟨(R Z1897 u33 33),Z6664,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u49 Z2930 49),(R Z7519 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z754 79),Z6055,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1978,Z6706,Z1978,Z1978⟩,⟨Z3002,(R Z7576 u118 118),Z3002,Z3002⟩⟩,⟨⟨Z194,(R (R Z4968 u26 26) u90 90),Z194,Z194⟩,⟨(R (R u84 Z1017 84) u88 88),Z6184,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R Z2240 u108 108),Z6971,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3222⟩,⟨⟨Z394,(R (R Z5510 u26 26) u90 90),Z394,Z394⟩,⟨Z1390,(R Z6332 u108 108),Z1390,Z1390⟩,⟨(R Z2502 u108 108),(R Z7174 u88 88),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3415⟩,⟨⟨Z594,(R Z5869 u56 56),Z594,Z594⟩,⟨Z1644,(R Z6526 u118 118),Z1644,Z1644⟩,⟨(R u84 Z2682 84),Z7344,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4176,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z787 79),Z6090,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2039,Z6753,Z2039,Z2039⟩,⟨(R u127 Z3062 127),(R Z7668 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z244,Z5047,Z244,Z244⟩,⟨Z1063,(R Z6214 u108 108),Z1063,Z1063⟩,⟨Z2339,(R Z7036 u118 118),Z2339,Z2339⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5562 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1439,(R (R Z6382 u88 88) u108 108),Z1439,Z1439⟩,⟨(R u113 Z2528 113),(R Z7212 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3467⟩,⟨⟨(R u15 Z633 15),Z5964,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1783,Z6600,Z1783,Z1783⟩,⟨(R u113 Z2744 113),(R (R Z7409 u88 88) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4712 u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z864,(R Z6116 u88 88),Z864,Z864⟩,⟨(R (R Z2107 u33 33) u42 42),(R Z6805 u88 88),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨Z3112,Z7719,Z3112,Z3112⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z5137,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1153,Z6236,Z1153,Z1153⟩,⟨(R u102 Z2376 102),(R Z7084 u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u106 Z498 106),(R Z5640 u56 56),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1496,(R Z6432 u108 108),Z1496,Z1496⟩,⟨(R u49 (R u34 Z2547 34) 49),Z7258,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,Z3553⟩,⟨⟨Z691,Z5999,Z691,Z691⟩,⟨(R u100 Z1863 100),Z6639,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u127 Z2852 127),(R Z7501 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3759⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4855,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z948 84),(R Z6150 u108 108),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z6837 u118 118),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u127 Z3162 127),(R Z7847 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z353,Z5431,Z353,Z353⟩,⟨Z1274,Z6282,Z1274,Z1274⟩,⟨Z2401,(R Z7123 u108 108),Z2401,Z2401⟩,Z3326⟩,⟨⟨(R u79 Z555 79),Z5828,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u86 Z1546 86),(R Z6476 u108 108),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2622 113),(R Z7307 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3616⟩,⟨⟨(R u15 Z727 15),Z6030,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1905 102),(R Z6676 u108 108),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2946 113),(R (R Z7544 u88 88) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z759 15),Z6068,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2001,(R Z6711 u118 118),Z2001,Z2001⟩,⟨(R Z3013 u90 90),Z7627,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4976 u26 26) u56 56) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u84 Z1021 84) u88 88),Z6190,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2252,(R Z6980 u118 118),Z2252,Z2252⟩,(R Z3227 u118 118)⟩,⟨⟨(R Z404 u88 88),(R (R Z5519 u26 26) u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1400,(R Z6342 u118 118),Z1400,Z1400⟩,⟨(R u49 Z2509 49),Z7190,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3432⟩,⟨⟨Z605,Z5886,Z605,Z605⟩,⟨Z1655,Z6575,Z1655,Z1655⟩,⟨(R u100 (R u84 Z2689 84) 100),(R Z7351 u118 118),(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,Z3680⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R Z4400 u26 26) u90 90),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u79 Z791 79),(R Z6095 u118 118),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6766,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨Z3083,(R Z7678 u108 108),Z3083,Z3083⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z5053,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 Z1108 86),Z6219,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2345,(R Z7048 u108 108),Z2345,Z2345⟩,(R u127 Z3257 127)⟩,⟨⟨Z455,(R (R Z5573 u26 26) u90 90),Z455,Z455⟩,⟨Z1452,(R (R Z6394 u88 88) u118 118),Z1452,Z1452⟩,⟨(R u113 Z2532 113),(R Z7222 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3493⟩,⟨⟨(R u79 Z648 79),Z5971,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6611 u108 108),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z7429 u108 108),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4737 u26 26) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z6122,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u106 Z2112 106),Z6821,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3120 u108 108),(R (R Z7725 u108 108) u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z309 15),Z5182,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1176 u88 88),Z6246,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u102 Z2383 102),(R (R Z7093 u88 88) u118 118),(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3296 127)⟩,⟨⟨Z512,(R Z5699 u56 56),Z512,Z512⟩,⟨Z1503,Z6440,Z1503,Z1503⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z7273 u108 108),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,Z3561⟩,⟨⟨Z697,(R Z6010 u108 108),Z697,Z697⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u108 108),(R Z6647 u118 118),(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R u100 (R Z1870 u98 98) 100) u108 108)⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z7509 u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4901 u56 56),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u84 Z952 84),Z6156,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z6890,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,(R u127 Z3166 127)⟩,⟨⟨Z360,Z5442,Z360,Z360⟩,⟨(R Z1283 u90 90),(R Z6288 u118 118),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7144,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3352⟩,⟨⟨Z569,Z5853,Z569,Z569⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6486 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),(R Z7313 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3632⟩,⟨⟨(R u79 Z742 79),Z6035,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1912,(R (R Z6682 u108 108) u118 118),Z1912,Z1912⟩,⟨(R u113 Z2955 113),(R Z7551 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z747 79),Z6042,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1959 102),Z6692,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2986 u42 42),(R Z7561 u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u84 Z179 84),Z4916,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1004 84),Z6170,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2204,Z6914,Z2204,Z2204⟩,Z3195⟩,⟨⟨Z372,Z5495,Z372,Z372⟩,⟨Z1343,Z6302,Z1343,Z1343⟩,⟨Z2454,Z7162,Z2454,Z2454⟩,Z3375⟩,⟨⟨Z585,Z5859,Z585,Z585⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6507,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,Z7329,Z2647,Z2647⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4068 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z764 15),Z6079,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2019,Z6736,Z2019,Z2019⟩,⟨(R u127 Z3045 127),Z7637,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z226 65),Z5008,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1048 u22 22),Z6204,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2295,(R Z7020 u118 118),Z2295,Z2295⟩,(R u63 Z3238 63)⟩,⟨⟨(R u1 Z421 1),(R (R Z5531 u26 26) u90 90),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u84 Z1425 84),(R Z6356 u88 88),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u49 Z2518 49),(R Z7202 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3454⟩,⟨⟨(R Z616 u108 108),Z5942,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6584 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2705 49),(R Z7398 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4626,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z6102,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 (R u100 Z2069 100) 102),(R Z6791 u118 118),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨Z3091,(R Z7687 u118 118),Z3091,Z3091⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R (R Z5103 u26 26) u90 90),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R Z6226 u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨Z2358,Z7067,Z2358,Z2358⟩,(R u127 Z3263 127)⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R (R Z5581 u26 26) u56 56) u90 90),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1470,Z6406,Z1470,Z1470⟩,⟨(R u113 Z2540 113),Z7232,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3505⟩,⟨⟨Z669,Z5983,Z669,Z669⟩,⟨(R u100 Z1799 100),Z6620,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2824 63),(R Z7486 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4765 u56 56),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z935,Z6135,Z935,Z935⟩,⟨Z2122,Z6828,Z2122,Z2122⟩,⟨(R u63 Z3128 63),(R Z7809 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z5191 u56 56),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R (R Z1204 u20 20) u22 22) u56 56),Z6264,(R (R (R Z1204 u20 20) u22 22) u56 56),(R (R (R Z1204 u20 20) u22 22) u56 56)⟩,⟨(R u102 Z2388 102),Z7110,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3317⟩,⟨⟨(R u15 Z531 15),(R Z5740 u56 56),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1529,Z6459,Z1529,Z1529⟩,⟨Z2594,(R Z7284 u108 108),Z2594,Z2594⟩,Z3582⟩,⟨⟨Z717,Z6020,Z717,Z717⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6656 u108 108),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u49 Z2920 49),(R Z7516 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3863,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u79 Z751 79),Z6051,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u118 118),(R Z6702 u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118)⟩,⟨Z2992,Z7567,Z2992,Z2992⟩⟩,⟨⟨(R u100 Z185 100),(R Z4963 u56 56),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z1011 84),(R Z6178 u88 88),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z2236 u108 108),(R Z6948 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3201⟩,⟨⟨Z378,(R Z5506 u56 56),Z378,Z378⟩,⟨Z1376,Z6316,Z1376,Z1376⟩,⟨Z2479,Z7169,Z2479,Z2479⟩,Z3397⟩,⟨⟨Z590,Z5864,Z590,Z590⟩,⟨Z1629,Z6520,Z1629,Z1629⟩,⟨(R (R (R Z2672 u20 20) u36 36) u56 56),Z7340,(R (R (R Z2672 u20 20) u36 36) u56 56),(R (R (R Z2672 u20 20) u36 36) u56 56)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4112 u56 56),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z768 15),(R Z6084 u108 108),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2027,Z6747,Z2027,Z2027⟩,⟨(R u127 Z3056 127),Z7642,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z237 65),Z5043,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1057 86),Z6210,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2318,Z7031,Z2318,Z2318⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z5540 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u84 Z1429 84),(R Z6375 u88 88),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2525 113),(R Z7208 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3462⟩,⟨⟨(R u15 Z621 15),Z5960,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42),(R Z6595 u118 118),(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42),(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42)⟩,⟨(R u113 Z2738 113),(R (R Z7406 u88 88) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4688,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z6108,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2096,(R Z6799 u88 88),Z2096,Z2096⟩,⟨Z3096,Z7709,Z3096,Z3096⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z5111 u26 26) u90 90),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1129,Z6231,Z1129,Z1129⟩,⟨(R Z2371 u42 42),Z7075,(R Z2371 u42 42),(R Z2371 u42 42)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u106 Z489 106),(R Z5605 u56 56),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1492,Z6424,Z1492,Z1492⟩,⟨(R u49 (R u34 Z2544 34) 49),Z7241,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,Z3524⟩,⟨⟨Z688,Z5987,Z688,Z688⟩,⟨(R u100 Z1850 100),Z6632,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u127 Z2847 127),(R Z7497 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3746⟩⟩,⟨⟨⟨Z141,Z4838,Z141,Z141⟩,⟨(R Z939 u20 20),Z6144,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u106 Z2169 106),Z6833,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3152 127),(R Z7832 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5420 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1259 u26 26),(R Z6276 u108 108),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z7115,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,Z3322⟩,⟨⟨(R u79 Z545 79),Z5823,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1536,Z6468,Z1536,Z1536⟩,⟨(R u49 Z2609 49),(R Z7292 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3613⟩,⟨⟨Z721,Z6026,Z721,Z721⟩,⟨(R u102 Z1899 102),(R Z6668 u118 118),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2932 49),(R (R Z7520 u88 88) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z755 79),Z6056,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1980,Z6707,Z1980,Z1980⟩,⟨(R u106 Z3003 106),Z7584,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4973 u26 26) u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u84 Z1018 84) u88 88),Z6186,(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z2241,Z6975,Z2241,Z2241⟩,(R Z3224 u118 118)⟩,⟨⟨(R Z400 u88 88),(R (R Z5515 u26 26) u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1392,Z6336,Z1392,Z1392⟩,⟨(R Z2503 u108 108),Z7176,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3417⟩,⟨⟨Z599,(R Z5870 u56 56),Z599,Z599⟩,⟨Z1645,(R Z6528 u118 118),Z1645,Z1645⟩,⟨(R u100 (R u84 Z2683 84) 100),Z7346,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,Z3665⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4184,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u79 Z788 79),Z6091,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u56 56),(R Z6759 u108 108),(R (R (R Z2051 u36 36) u38 38) u56 56),(R (R (R Z2051 u36 36) u38 38) u56 56)⟩,⟨(R u127 Z3063 127),Z7670,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z247,Z5049,Z247,Z247⟩,⟨Z1065,(R Z6215 u108 108),Z1065,Z1065⟩,⟨Z2342,Z7041,Z2342,Z2342⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5563 u26 26) u56 56) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1440 84),(R Z6386 u88 88),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2529 113),(R (R Z7213 u88 88) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3488⟩,⟨⟨(R u15 Z634 15),Z5966,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6603,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u113 Z2745 113),(R Z7410 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4716,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z6119,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R (R Z2108 u33 33) u42 42),Z6807,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨Z3115,Z7720,Z3115,Z3115⟩⟩,⟨⟨Z300,Z5144,Z300,Z300⟩,⟨Z1167,(R Z6238 u88 88),Z1167,Z1167⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z7088 u88 88),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u106 Z500 106),(R Z5647 u56 56),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1497,Z6436,Z1497,Z1497⟩,⟨(R u49 Z2548 49),(R Z7260 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3555⟩,⟨⟨Z692,Z6003,Z692,Z692⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u108 108),Z6640,(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108)⟩,⟨Z2855,(R Z7505 u88 88),Z2855,Z2855⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4856 u56 56),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z949 84),(R Z6151 u108 108),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z6838,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u127 Z3163 127),(R (R Z7848 u108 108) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z356,Z5432,Z356,Z356⟩,⟨Z1277,Z6283,Z1277,Z1277⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7125,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3327⟩,⟨⟨(R u79 Z556 79),(R Z5829 u56 56),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1549 u90 90),Z6480,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2623 113),(R Z7308 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3618⟩,⟨⟨(R u15 Z732 15),Z6031,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1906 102),(R Z6678 u108 108),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2947 113),(R (R Z7547 u88 88) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z760 15),Z6071,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2002,(R Z6712 u118 118),Z2002,Z2002⟩,⟨(R u63 Z3024 63),(R Z7630 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4977 u26 26) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u84 Z1022 84) u88 88),Z6198,(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨Z2261,Z6981,Z2261,Z2261⟩,(R Z3228 u118 118)⟩,⟨⟨(R Z405 u88 88),(R (R Z5520 u26 26) u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1401,(R Z6344 u118 118),Z1401,Z1401⟩,⟨(R u49 Z2510 49),Z7194,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3434⟩,⟨⟨Z612,Z5890,Z612,Z612⟩,⟨(R Z1656 u88 88),Z6576,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u100 (R u84 Z2692 84) 100),(R (R Z7390 u108 108) u118 118),(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4408 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z792 79),(R Z6096 u118 118),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z2058 102),Z6768,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3085,(R Z7679 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z5054 u56 56),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 Z1110 86),Z6220,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2347,Z7050,Z2347,Z2347⟩,(R u127 Z3258 127)⟩,⟨⟨Z459,(R (R (R Z5574 u26 26) u56 56) u90 90),Z459,Z459⟩,⟨Z1453,(R (R Z6396 u88 88) u118 118),Z1453,Z1453⟩,⟨(R u113 Z2534 113),Z7227,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3495⟩,⟨⟨(R u79 Z656 79),(R Z5974 u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1791 u33 33),(R Z6612 u108 108),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z7431,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4740,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 (R u84 Z902 84) 86),Z6123,(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨(R u106 Z2113 106),Z6822,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3121 u108 108),(R Z7726 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z315 15),(R Z5184 u56 56),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1177 u88 88),Z6248,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2384,(R Z7094 u88 88),Z2384,Z2384⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z513 15),Z5701,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1504,(R Z6444 u118 118),Z1504,Z1504⟩,⟨(R u113 Z2569 113),Z7275,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3572⟩,⟨⟨Z702,(R Z6012 u108 108),Z702,Z702⟩,⟨Z1871,(R Z6648 u118 118),Z1871,Z1871⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z7510 u88 88) u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3764⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z4902 u56 56),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z969,Z6159,Z969,Z969⟩,⟨Z2189,(R Z6896 u108 108),Z2189,Z2189⟩,Z3177⟩,⟨⟨Z363,Z5449,Z363,Z363⟩,⟨(R Z1285 u90 90),Z6290,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7151,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3355⟩,⟨⟨Z578,(R Z5854 u56 56),Z578,Z578⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6487 u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),(R Z7316 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3633⟩,⟨⟨(R u79 Z743 79),Z6036,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1913,(R (R Z6683 u108 108) u118 118),Z1913,Z1913⟩,⟨(R u113 Z2956 113),(R (R Z7555 u88 88) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25193 ok25193)
