import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s33645 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 8560136028093227171896) (lf 57349)) (node (lf 1843361) (lf 138549404860500) (lf 1843361) (lf 1843361)) (node (lf 129206509461643) (lf 918836590779252790) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194343) (lf 14967079004) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033271307) (lf 3506545) (lf 1044956066809086040) (lf 5033271307)) (node (lf 1974447) (lf 7600923328666862616592) (lf 1974447) (lf 1974447)) (node (lf 64327672078421) (lf 9298167921729048674362) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577781943) (lf 127550597431391) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 927831143905607708) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 8043645193033766928412) (lf 12953526455) (lf 12953526455)) (node (lf 53332555767837) (lf 1135039061183922288) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609204125884) (lf 103364025614356) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 15944730714125) (lf 1008908582051905594) (lf 15944730714125) (lf 15944730714125)) (node (lf 96718788228421268288241696) (lf 963875879145439272) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443580645) (lf 74773166751752) (lf 16443580645) (lf 16443580645)) (node (lf 3375377) (lf 127555697705016) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1335431) (lf 3342675) (lf 8117513249515194957880) (lf 1335431)) (node (lf 127005875364007) (lf 1117015865977405536) (lf 127005875364007) (lf 127005875364007)) (node (lf 120960037978252) (lf 1008918478931623990) (lf 120960037978252) (lf 120960037978252)) (node (lf 17248952553) (lf 1004410480452206634) (lf 17248952553) (lf 17248952553))) (node (node (lf 1206980094170578948) (lf 3219847) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12550824083) (lf 7896134284241535614992) (lf 12550824083) (lf 12550824083)) (node (lf 48934106587159) (lf 9150512907644345892928) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775456441) (lf 111059801817096) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1220755) (lf 13691543592) (lf 1220755) (lf 1220755)) (node (lf 138001394393259) (lf 8265069172313467502620) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135030266232520860) (lf 9298140911126400680014) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056415) (lf 7748515297854340235284) (lf 2056415) (lf 2056415))) (node (node (lf 121506840682637) (lf 1008913531800387648) (lf 121506840682637) (lf 121506840682637)) (node (lf 1459221260487139394) (lf 1117005965339246632) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16577781959) (lf 122604942458892) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 134153572876356) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 891816086218522684) (lf 10000375941)) (node (lf 58827831894059) (lf 9297861653864642740240) (lf 58827831894059) (lf 58827831894059)) (node (lf 184724396556304) (lf 8855419040162426601526) (lf 184724396556304) (lf 184724396556304)) (node (lf 16309182643) (lf 1099000917779185732) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301739535) (lf 13691543619) (lf 5301739535) (lf 5301739535)) (node (lf 134152768077972) (lf 9150593946049359642640) (lf 134152768077972) (lf 134152768077972)) (node (lf 66526963769431) (lf 9298140903429819285568) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255266907) (lf 91268860657676) (lf 8255266907) (lf 8255266907))) (node (node (lf 12282159239) (lf 927837191689322542) (lf 12282159239) (lf 12282159239)) (node (lf 12953559227) (lf 8855446047466539712540) (lf 12953559227) (lf 12953559227)) (node (lf 140752589668572) (lf 1117015860944044116) (lf 140752589668572) (lf 140752589668572)) (node (lf 8657969249) (lf 107763280150566) (lf 8657969249) (lf 8657969249))) (node (node (lf 778267) (lf 119860459233370) (lf 778267) (lf 778267)) (node (lf 14430101703) (lf 1135030259721961512) (lf 14430101703) (lf 14430101703)) (node (lf 16712016101) (lf 122605479329812) (lf 16712016101) (lf 16712016101)) (node (lf 3522863) (lf 16375513176) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 945863681135755332) (lf 13355901063)) (node (lf 1433647) (lf 783705505637187600) (lf 1433647) (lf 1433647)) (node (lf 1089990970954113218) (lf 1080976073238118458) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980549861) (lf 1099000918181838922) (lf 16980549861) (lf 16980549861))) (node (node (lf 10035172900632860393480) (lf 79170474893328) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407757334) (lf 9150368772665060474908) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 123158993305684) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 828739303156154380) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269787) (lf 981884785264377910) (lf 1269787) (lf 1269787)) (node (lf 1548445) (lf 112162400288808) (lf 1548445) (lf 1548445)) (node (lf 1925351) (lf 9150666047623862812768) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 101167015591986) (lf 3219847) (lf 3219847))) (node (node (lf 1564815) (lf 1117005968225271886) (lf 1564815) (lf 1564815)) (node (lf 15570878600) (lf 1008918478394753070) (lf 15570878600) (lf 15570878600)) (node (lf 68727060930661) (lf 12617244732) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408193) (lf 828755795830571050) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548869) (lf 3342667) (lf 882806687940509752) (lf 548869)) (node (lf 319523) (lf 1008923975214694486) (lf 319523) (lf 319523)) (node (lf 8634004080183119200394) (lf 9297996782744185028662) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943791) (lf 15571083368) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476770955) (lf 3277173) (lf 1099005860212736104) (lf 11476770955)) (node (lf 131954281660560) (lf 8265006115321614434320) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327403610133) (lf 927853686309896256) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528306077785) (lf 6936606350433440595976) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013756563) (lf 963877533110681628) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184567) (lf 9298023790048298139676) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709890977997) (lf 1008919572671791182) (lf 123709890977997) (lf 123709890977997)) (node (lf 1007727) (lf 120956211920916) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569877) (lf 1135009371618508858) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953526433) (lf 1116998268757737512) (lf 12953526433) (lf 12953526433)) (node (lf 1892455) (lf 1044909887320743944) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 108864268189756) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3490133) (lf 101162318233656) (lf 1597579)) (node (lf 1035927981061849222) (lf 1135039058432458864) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100949364644899552838074382) (lf 7896134305132256542774) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8255348851) (lf 122607895248952) (lf 8255348851) (lf 8255348851))) (node (node (lf 13758472331) (lf 3441021) (lf 13758472331) (lf 13758472331)) (node (lf 12685090995) (lf 981863889644453904) (lf 12685090995) (lf 12685090995)) (node (lf 103367511432038939215151126) (lf 1008911876090396736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956185273) (lf 127552476479496) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1220741) (lf 123156241842216) (lf 1220741) (lf 1220741)) (node (lf 138001260044443) (lf 963856087936303132) (lf 138001260044443) (lf 138001260044443)) (node (lf 1826911) (lf 9150666037728258162766) (lf 1826911) (lf 1826911)) (node (lf 2023615) (lf 945837291514511380) (lf 2023615) (lf 2023615))) (node (node (lf 6936696433977169445004) (lf 1116999922857476160) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11953940565910645915652) (lf 131948912214056) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908841) (lf 9932890132) (lf 1908841) (lf 1908841)) (node (lf 3457321) (lf 134153707094086) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1105927) (lf 3277149) (lf 8117477222917199183932) (lf 1105927)) (node (lf 12550791339) (lf 864770297587630096) (lf 12550791339) (lf 12550791339)) (node (lf 50033618231379) (lf 9298276005921082507318) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306159701) (lf 122608834773062) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731956871) (lf 783715955024183312) (lf 9731956871) (lf 9731956871)) (node (lf 31339772796967) (lf 783712100156768284) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549304248956297302) (lf 9150666030031676768320) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16980599003) (lf 9395961868) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416376981) (lf 1008913530592428078) (lf 12416376981) (lf 12416376981)) (node (lf 1548475) (lf 9298239962830412316700) (lf 1548475) (lf 1548475)) (node (lf 140752589668512) (lf 1135043453861691476) (lf 140752589668512) (lf 140752589668512)) (node (lf 17249050865) (lf 120957419880486) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319067) (lf 131955087138928) (lf 1319067) (lf 1319067)) (node (lf 14430036103) (lf 837765193840148526) (lf 14430036103) (lf 14430036103)) (node (lf 7449976939) (lf 122605479493652) (lf 7449976939) (lf 7449976939)) (node (lf 3309875) (lf 15570141288) (lf 3309875) (lf 3309875)))) (node (node (node (lf 22541129293831) (lf 3211625) (lf 1098986069003272260) (lf 22541129293831)) (node (lf 11142328850567594852366) (lf 918834389205827600) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206034056095482002) (lf 8855364999165921312826) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147495) (lf 1044950569250971730) (lf 8121147495) (lf 8121147495))) (node (node (lf 720655664502898824) (lf 1008913528579162128) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802102669479) (lf 819740899725983772) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191345281055680184474) (lf 1008923977966157910) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 9002839847275296391180) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107389979) (lf 1116992774085738550) (lf 6107389979) (lf 6107389979)) (node (lf 1564735) (lf 1080963973643681832) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 1564767) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 115460666966066) (lf 3285391) (lf 3285391))) (node (node (lf 2214830097) (lf 123151745450019) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519692063694914) (lf 8265069182209072152622) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639378441600868458) (lf 13288333382) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3522881) (lf 990885382684606506) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 891813888537444408) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 1135024766928781398) (lf 1400995) (lf 1400995)) (node (lf 112713566560397) (lf 7896071254737473241142) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855513644349823500462) (lf 1826924) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476885643) (lf 3375481) (lf 11476885643) (lf 11476885643)) (node (lf 63225878437907) (lf 927853683088670736) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327135043605) (lf 1080976073640771648) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950943320) (lf 8117233999950018412552) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1220629) (lf 1080953531236483100) (lf 1220629) (lf 1220629)) (node (lf 2039993) (lf 981896879422521372) (lf 2039993) (lf 2039993)) (node (lf 121510733389981) (lf 8043744299713359953998) (lf 121510733389981) (lf 121510733389981)) (node (lf 115457138689183988937637950) (lf 7231871355800711905300) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280084) (lf 927848738507571264) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 117661435084840) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 9396019212) (lf 6912794663) (lf 6912794663)) (node (lf 3227927) (lf 120958896275516) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 9003002001051137835064) (lf 1409359877)) (node (lf 57727112241161) (lf 6862891436130552741904) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998050958) (lf 981884780365381686) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577896691) (lf 945863680263340100) (lf 16577896691) (lf 16577896691))) (node (node (lf 13758505101) (lf 3383707) (lf 13758505101) (lf 13758505101)) (node (lf 16443220147) (lf 1134986279256752144) (lf 16443220147) (lf 16443220147)) (node (lf 135804116164759) (lf 8043744292016778559552) (lf 135804116164759) (lf 135804116164759)) (node (lf 1121531563521933496) (lf 828737104132898824) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5838921751) (lf 136350381572136) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150619963546) (lf 1116978477548601372) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778319) (lf 1080981565829988436) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 990873288056700948) (lf 2105473) (lf 2105473))) (node (node (lf 8117414155484147122316) (lf 113263388508227) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026932878448541828) (lf 1008923970718318632) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282160193960349040680) (lf 1004410478975811604) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260715) (lf 14093582418) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4765048839) (lf 3440993) (lf 945859283089244220) (lf 4765048839)) (node (lf 15772115115) (lf 963849490866176016) (lf 15772115115) (lf 15772115115)) (node (lf 50033618214931) (lf 7896071256936496496698) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724918087124272316500) (lf 1099000917913403462) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11745222791) (lf 864780748316999696) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508519) (lf 112160655343644) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608357357961290) (lf 963883583645859918) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846250203) (lf 134149814779916) (lf 16846250203) (lf 16846250203))) (node (node (lf 12416360585) (lf 837769597188259894) (lf 12416360585) (lf 12416360585)) (node (lf 16980091067) (lf 95663149137960) (lf 16980091067) (lf 16980091067)) (node (lf 942183) (lf 9298140915524447191126) (lf 942183) (lf 942183)) (node (lf 17249018081) (lf 97867943788586) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826977) (lf 113255335444515) (lf 1826977) (lf 1826977)) (node (lf 15637995717) (lf 864786791604420654) (lf 15637995717) (lf 15637995717)) (node (lf 7181262891) (lf 12819185706) (lf 7181262891) (lf 7181262891)) (node (lf 3522871) (lf 6936804525309719674918) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1188972292462395396) (lf 3195245) (lf 990900775847395398) (lf 1188972292462395396)) (node (lf 16040452267) (lf 7084387473004291375120) (lf 16040452267) (lf 16040452267)) (node (lf 48933972369429) (lf 1008908577555513402) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986667575) (lf 120952655151192) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422724115) (lf 89620666974236) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 837755298235498524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 1008926176989413466) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 990868890010189836) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698127515) (lf 112162669617210) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 102260219002920) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 1004384089891045384) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 134152364916786) (lf 3178761) (lf 3178761))) (node (node (lf 6509830161) (lf 131948912214051) (lf 6509830161) (lf 6509830161)) (node (lf 120410416455883) (lf 1080959575597416494) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211047) (lf 14094426194) (lf 7584211047) (lf 7584211047)) (node (lf 3227973) (lf 7748479285549995622450) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 8560199078488010473528) (lf 1335429)) (node (lf 25841275035655) (lf 1135026963804553306) (lf 25841275035655) (lf 25841275035655)) (node (lf 990904631520952460) (lf 9150449851752004452406) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584194665) (lf 846767995786592294) (lf 7584194665) (lf 7584194665))) (node (node (lf 1155085) (lf 3473785) (lf 1155085) (lf 1155085)) (node (lf 11289920815357025861650) (lf 1080976070419546128) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 102762974726246480931749908) (lf 7896134310629814681664) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 113643749955258445145505848) (lf 97865662087176) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1243039678052057092) (lf 95668450738216) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 32439015923739) (lf 1135019266753396764) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103322218653) (lf 9298122896727891165262) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105567) (lf 7748434233061047418900) (lf 2105567) (lf 2105567))) (node (node (lf 86322065875085) (lf 963877535526600768) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 113255335444520) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 1004413776973873164) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 115461874925636) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3277145) (lf 882808886963765308) (lf 4630683653)) (node (lf 10920940896786378440712) (lf 702640712344371216) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 6510206993) (lf 1135007169977679926) (lf 6510206993) (lf 6510206993)) (node (lf 16577880275) (lf 990899676537126980) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758603405) (lf 3506559) (lf 13758603405) (lf 13758603405)) (node (lf 16443187349) (lf 8855419019271705673744) (lf 16443187349) (lf 16443187349)) (node (lf 1108007568553853078) (lf 9298122889031309770816) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615707) (lf 8117414143935113560072) (lf 8389615707) (lf 8389615707))) (node (node (lf 1499287) (lf 864786796906020910) (lf 1499287) (lf 1499287)) (node (lf 68723839311931) (lf 9150548916650155622428) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827023) (lf 1080983764853276756) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 93469628776486) (lf 8658067521) (lf 8658067521))) (node (node (lf 516129) (lf 13691805780) (lf 516129) (lf 516129)) (node (lf 12027736550504854511682) (lf 1080983764853276712) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175145191) (lf 1004413777510744084) (lf 16175145191) (lf 16175145191)) (node (lf 3408175) (lf 134154512400466) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355786375) (lf 3539297) (lf 990895279363031100) (lf 13355786375)) (node (lf 1548459) (lf 1116971880478474256) (lf 1548459) (lf 1548459)) (node (lf 133605361377491) (lf 9150449853951027707962) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114419) (lf 990902975072010314) (lf 16712114419) (lf 16712114419))) (node (node (lf 1187857) (lf 112163273441296) (lf 1187857) (lf 1187857)) (node (lf 65424633258007) (lf 1116978477548240924) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510733439179) (lf 1117005970976735310) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 6936804511016068513804) (lf 2072701) (lf 2072701))) (node (node (lf 101165808402580) (lf 112163273752630) (lf 101165808402580) (lf 101165808402580)) (node (lf 16980123837) (lf 1080959575597105192) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 8855446081551400173658) (lf 1925349) (lf 1925349)) (node (lf 17248821441) (lf 120957688315946) (lf 17248821441) (lf 17248821441))) (node (node (lf 1826971) (lf 1008919579315667022) (lf 1826971) (lf 1826971)) (node (lf 15570878660) (lf 8855301942174068244526) (lf 15570878660) (lf 15570878660)) (node (lf 16846250155) (lf 14966734898) (lf 16846250155) (lf 16846250155)) (node (lf 3522875) (lf 7748515307749944885286) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122439) (lf 3342701) (lf 1098993765584666706) (lf 1122439)) (node (lf 96218744414351) (lf 8264979093723850162192) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158341) (lf 8043744288718243676218) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 134155384815704) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422773267) (lf 864780749122306076) (lf 3422773267) (lf 3422773267)) (node (lf 35737953558569) (lf 918839887569354780) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605909) (lf 1080987069562355808) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609606975676) (lf 91269397528596) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698111115) (lf 107214866645050) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 1135009369000722472) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 909832137216704520) (lf 7047258181) (lf 7047258181)) (node (lf 3178765) (lf 111063023042616) (lf 3178765) (lf 3178765))) (node (node (lf 12953329821) (lf 136347495596067) (lf 12953329821) (lf 12953329821)) (node (lf 120410282221707) (lf 8265123225404600696878) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449927759) (lf 778328) (lf 7449927759) (lf 7449927759)) (node (lf 3162439) (lf 7305757431078695960632) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90117) (lf 3195211) (lf 846777892263657528) (lf 90117)) (node (lf 15100813457) (lf 138546787287107) (lf 15100813457) (lf 15100813457)) (node (lf 129207314768011) (lf 837769591886659638) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194319) (lf 15570108479) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033517067) (lf 3178869) (lf 1098999263142838360) (lf 5033517067)) (node (lf 1581201) (lf 864770298930003984) (lf 1581201) (lf 1581201)) (node (lf 51133264076821) (lf 9150666026733141884986) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577650871) (lf 134155384815724) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 89620667334684) (lf 14161191059) (lf 14161191059)) (node (lf 1515703) (lf 8265006121918684200988) (lf 1515703) (lf 1515703)) (node (lf 68725987057693) (lf 1135043459230433400) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056887) (lf 107762072190996) (lf 1056887) (lf 1056887))) (node (node (lf 18143888187405) (lf 1008913531397734458) (lf 18143888187405) (lf 18143888187405)) (node (lf 11806492703664705601568) (lf 981890277923356712) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638241477) (lf 122604674023432) (lf 15638241477) (lf 15638241477)) (node (lf 3408145) (lf 12348915768) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1597575) (lf 3375445) (lf 945857084065988664) (lf 1597575)) (node (lf 819750800901554310) (lf 1135030262339436640) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 1080976072969682998) (lf 1695823) (lf 1695823)) (node (lf 140753663541480) (lf 122606955724842) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731940491) (lf 3375485) (lf 9731940491) (lf 9731940491)) (node (lf 16308986035) (lf 9150512881256066826256) (lf 16308986035) (lf 16308986035)) (node (lf 65426915254343) (lf 9298086860234290741312) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303956283625) (lf 115457848393736) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537312403) (lf 113260637044776) (lf 10537312403) (lf 10537312403)) (node (lf 102816351084699) (lf 8855364982673246896156) (lf 102816351084699) (lf 102816351084699)) (node (lf 9298167940976811278492) (lf 8855446074954330406990) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2056383) (lf 882786896731209748) (lf 2056383) (lf 2056383))) (node (node (lf 121506572181645) (lf 1080969474624847936) (lf 121506572181645) (lf 121506572181645)) (node (lf 1459212463387459588) (lf 1135020364117164072) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16577781927) (lf 1044912086343999500) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 13288276038) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3473755) (lf 8117459208518689669180) (lf 13221601413)) (node (lf 10994736881380318601250) (lf 783705503087001616) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 184725470298128) (lf 9150593966940080570422) (lf 184725470298128) (lf 184725470298128)) (node (lf 9224480056519836713138) (lf 1004413780866187334) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301723147) (lf 10939433027) (lf 5301723147) (lf 5301723147)) (node (lf 134153036513428) (lf 9298167898639304491024) (lf 134153036513428) (lf 134153036513428)) (node (lf 66526963769429) (lf 8855446067257749012544) (lf 66526963769429) (lf 66526963769429)) (node (lf 8255135803) (lf 97865930522636) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 95668451049518) (lf 14429642887) (lf 14429642887)) (node (lf 12953559227) (lf 9150593952646429409308) (lf 12953559227) (lf 12953559227)) (node (lf 123709958095008) (lf 1135030259721961556) (lf 123709958095008) (lf 123709958095008)) (node (lf 8657969217) (lf 108862791794726) (lf 8657969217) (lf 8657969217))) (node (node (lf 188431) (lf 123158993854560) (lf 188431) (lf 188431)) (node (lf 15503843527) (lf 1117024657037197352) (lf 15503843527) (lf 15503843527)) (node (lf 16712081641) (lf 990873288258060308) (lf 16712081641) (lf 16712081641)) (node (lf 3162419) (lf 127558113624156) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 9002956971651933814852) (lf 13356032135)) (node (lf 25841409253391) (lf 8264925050528321617936) (lf 25841409253391) (lf 25841409253391)) (node (lf 981902380672499858) (lf 1117004870257147962) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135043461982863588) (lf 115455096979538) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731956877) (lf 107212048072720) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957927) (lf 6863008536317934354460) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 131955086458964) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329235005) (lf 8117396131735627300876) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3959660571) (lf 1008906383028650038) (lf 3959660571) (lf 3959660571)) (node (lf 2072765) (lf 927841584031383592) (lf 2072765) (lf 2072765)) (node (lf 1990887) (lf 9298240000213807661152) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 103366038880306) (lf 3227907) (lf 3227907))) (node (node (lf 1826959) (lf 1135020366734786638) (lf 1826959) (lf 1826959)) (node (lf 15570862216) (lf 1080976072432812078) (lf 15570862216) (lf 15570862216)) (node (lf 13429788193594314408036) (lf 13154902084) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440961) (lf 8117396148228301717546) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 90119) (lf 3457359) (lf 8117450199120411656248) (lf 90119)) (node (lf 352291) (lf 1008923977362178134) (lf 352291) (lf 352291)) (node (lf 8634058123378647646346) (lf 918839889314185270) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911055) (lf 884799) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624254603) (lf 3309941) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 8855301925681393827856) (lf 1466419) (lf 1466419)) (node (lf 64327672045637) (lf 112163071623232) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306077753) (lf 8117197971152999383048) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161240211) (lf 981874339434151964) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 927853683893977116) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218715) (lf 1080977167783460942) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007711) (lf 127553281785876) (lf 1007711) (lf 1007711))) (node (node (lf 51131384569869) (lf 112163072270400) (lf 51131384569869) (lf 51131384569869)) (node (lf 17248559289) (lf 1135012667535654952) (lf 17248559289) (lf 17248559289)) (node (lf 7047274567) (lf 105012488142856) (lf 7047274567) (lf 7047274567)) (node (lf 3277077) (lf 111063291478076) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3359063) (lf 1098979471933505592) (lf 1597587)) (node (lf 8486322024707295297670) (lf 1135043456478969976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813078204559) (lf 8043708257722201391158) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679251) (lf 990895278490615868) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731940485) (lf 3506557) (lf 9731940485) (lf 9731940485)) (node (lf 12416606357) (lf 1008885487811330064) (lf 12416606357) (lf 12416606357)) (node (lf 103367511432038939215052822) (lf 1080969471202066496) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315284712) (lf 9127690248) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1237015) (lf 123158389325864) (lf 1237015) (lf 1237015)) (node (lf 7010609527555859234970) (lf 981870486714220572) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 9298239990318203011150) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 8117513229723985657876) (lf 1958111) (lf 1958111))) (node (node (lf 8117288054694580748428) (lf 1135012670153392192) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15369609413) (lf 136347495596072) (lf 15369609413) (lf 15369609413)) (node (lf 62129454243881) (lf 14966489108) (lf 62129454243881) (lf 62129454243881)) (node (lf 3506473) (lf 13556711498) (lf 3506473) (lf 3506473)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 945859281747066940) (lf 2617319431)) (node (lf 11745452171) (lf 112159850037264) (lf 11745452171) (lf 11745452171)) (node (lf 63228026200147) (lf 918839889582620730) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727597867109) (lf 990900776048754758) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13892722831) (lf 819744752043212816) (lf 13892722831) (lf 13892722831)) (node (lf 31339772796951) (lf 819740897712603164) (lf 31339772796951) (lf 31339772796951)) (node (lf 1549304248956297300) (lf 9298239982621621616704) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 16980598971) (lf 120955675049996) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416376969) (lf 1080959579020197934) (lf 12416376969) (lf 12416376969)) (node (lf 12685107357) (lf 9298275991627431346204) (lf 12685107357) (lf 12685107357)) (node (lf 876645) (lf 8265123247394833252438) (lf 876645) (lf 876645)) (node (lf 17249050849) (lf 127554489745446) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319063) (lf 136353133650040) (lf 1319063) (lf 1319063)) (node (lf 15503777927) (lf 8264979110216524578862) (lf 15503777927) (lf 15503777927)) (node (lf 7315742795) (lf 1099000914557960212) (lf 7315742795) (lf 7315742795)) (node (lf 3326259) (lf 134155988795496) (lf 3326259) (lf 3326259)))) (node (node (node (lf 22541129293829) (lf 3260777) (lf 9003002007648207601732) (lf 22541129293829)) (node (lf 11142328850567594819598) (lf 7896026197850478526480) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133264076883) (lf 9150512904345811009594) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147479) (lf 122609640243282) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 1080953530431176720) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 9150404801462079504412) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675162) (lf 1080981572004216918) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 7748479264659274694668) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361555) (lf 1135007172595253302) (lf 10537361555) (lf 10537361555)) (node (lf 532543) (lf 1135007169977434152) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 120959097626716) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 11946098738) (lf 3293443) (lf 3293443))) (node (node (lf 4362346525) (lf 123156241842260) (lf 4362346525) (lf 4362346525)) (node (lf 12175256455500754599946) (lf 963865983540953134) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1639378441399517284) (lf 14966898758) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3547567) (lf 8117396152626348228658) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 9002902921859335503928) (lf 1106053)) (node (lf 1466531) (lf 1008926174237950042) (lf 1466531) (lf 1466531)) (node (lf 121509793849485) (lf 8043645207327418089526) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 16376127604) (lf 1974385) (lf 1974385))) (node (node (lf 13624369291) (lf 3408249) (lf 13624369291) (lf 13624369291)) (node (lf 11289668611578869858322) (lf 112159850397712) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 102762974726248130400632900) (lf 1117004870659801152) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 113643749955258445950943288) (lf 8559955857719852957704) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1243008891726479364) (lf 1116982328255512604) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16711688377) (lf 1008918477186793500) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766813) (lf 8265105228598277226574) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 7748380189865518874644) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280076) (lf 105564055699520) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 614467) (lf 123158993305640) (lf 614467) (lf 614467)) (node (lf 108203214782563847118569510) (lf 14966423564) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3277079) (lf 127555966140476) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630585349) (lf 3178841) (lf 1098979471933669432) (lf 4630585349)) (node (lf 57728185999369) (lf 7084252365015470014480) (lf 57728185999369) (lf 57728185999369)) (node (lf 1071978770998018190) (lf 1008906378532257846) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846332147) (lf 1004418178778546244) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537246853) (lf 3408255) (lf 10537246853) (lf 10537246853)) (node (lf 16443138197) (lf 8265105194513416765456) (lf 16443138197) (lf 16443138197)) (node (lf 1108007568553951430) (lf 8265105220901695832128) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315186360) (lf 8117396129536604045320) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10256777044238822162438) (lf 138549404860456) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9224227823600260169882) (lf 1134992876326518812) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 1117010363385823316) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 1098959680724205588) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117414157133615890572) (lf 113263389466702) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630279) (lf 1080981565829988392) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004648) (lf 891794096455729172) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309867) (lf 120960372670546) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9597689991) (lf 3473761) (lf 9002956967253887303740) (lf 9597689991)) (node (lf 15771984011) (lf 981863889644093456) (lf 15771984011) (lf 15771984011)) (node (lf 102158438020456222141603906) (lf 8043645209526441345082) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936101522781798484) (lf 1004418179181199434) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892706439) (lf 864770297789153296) (lf 13892706439) (lf 13892706439)) (node (lf 65424767508503) (lf 85767544438812) (lf 65424767508503) (lf 65424767508503)) (node (lf 104575551798932480008470554) (lf 981897982155374670) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250171) (lf 6789167508031340363788) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416458889) (lf 864791194952532022) (lf 12416458889) (lf 12416458889)) (node (lf 139100906021021) (lf 963865983540641832) (lf 139100906021021) (lf 139100906021021)) (node (lf 942187) (lf 8855446079352376918102) (lf 942187) (lf 942187)) (node (lf 17249018049) (lf 101166478721066) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269911) (lf 113260637093966) (lf 1269911) (lf 1269911)) (node (lf 13356277897) (lf 7896071250339426730030) (lf 13356277897) (lf 13356277897)) (node (lf 16040943819) (lf 11409285162) (lf 16040943819) (lf 16040943819)) (node (lf 3359035) (lf 8117396146029278461990) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188972292932182022) (lf 3244397) (lf 990902974870650954) (lf 1188972292932182022)) (node (lf 11745419407) (lf 918836588229115920) (lf 11745419407) (lf 11745419407)) (node (lf 51132995625029) (lf 1080966172667183162) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130803) (lf 122610311200856) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570207763) (lf 783715955829489692) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 8264979100320919928860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817045) (lf 1080983771027472474) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224522429) (lf 1044912086343942156) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12550627475) (lf 112163273785402) (lf 12550627475) (lf 12550627475)) (node (lf 1581247) (lf 1008908577555300392) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 12818907144) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 103366441533496) (lf 3211529) (lf 3211529))) (node (node (lf 6510092321) (lf 131952334995540) (lf 6510092321) (lf 6510092321)) (node (lf 129206509478091) (lf 1116988373153251374) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584211023) (lf 14093639762) (lf 7584211023) (lf 7584211023)) (node (lf 3260741) (lf 7748515314347014651954) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3162451) (lf 909828287046959160) (lf 1597573)) (node (lf 56628540153895) (lf 1080987066810892384) (lf 56628540153895) (lf 56628540153895)) (node (lf 112713499443340) (lf 9298023804341949300790) (lf 112713499443340) (lf 112713499443340)) (node (lf 8657969257) (lf 122606687289382) (lf 8657969257) (lf 8657969257))) (node (node (lf 15944059559941) (lf 3506553) (lf 15944059559941) (lf 15944059559941)) (node (lf 12550856883) (lf 1117004867438575632) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726248130400518164) (lf 8043708263219759530048) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955257345633878072) (lf 101164197019656) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10182981046450943836164) (lf 100066497314856) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 67623924949035) (lf 927827290783072284) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053652125) (lf 8265123242996786741326) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105535) (lf 7231970434992514236436) (lf 2105535) (lf 2105535))) (node (node (lf 121506572230805) (lf 981890282822516800) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663171) (lf 981897974504865832) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 945832893937762316) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 13154058308) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3342681) (lf 8117450201319434911804) (lf 9463472261)) (node (lf 1333122668064743432) (lf 8264843985735028801552) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 7583948817) (lf 8043744286519220420662) (lf 7583948817) (lf 7583948817)) (node (lf 16577880243) (lf 1004423676336767044) (lf 16577880243) (lf 16577880243))) (node (node (lf 7526974222789667537028) (lf 3539327) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16443220117) (lf 9150566924451595370512) (lf 16443220117) (lf 16443220117)) (node (lf 9076798001593970114710) (lf 8265123235300205346880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 9002956938666584981512) (lf 8389615675) (lf 8389615675))) (node (node (lf 1761431) (lf 878307492130979886) (lf 1761431) (lf 1761431)) (node (lf 68723570860061) (lf 8265123215508996046876) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 1117012562409111636) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 97867675353126) (lf 8658034801) (lf 8658034801))) (node (node (lf 778273) (lf 117661435715670) (lf 778273) (lf 778273)) (node (lf 12027664488512300269574) (lf 1117012562409111592) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712016103) (lf 945837291984273428) (lf 16712016103) (lf 16712016103)) (node (lf 3440943) (lf 14764703832) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 9003002003250161090620) (lf 11208351879)) (node (lf 1400973) (lf 1134986279256391696) (lf 1400973) (lf 1400973)) (node (lf 120410953375891) (lf 927853685907243066) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980549875) (lf 1004423676739420234) (lf 16980549875) (lf 16980549875))) (node (node (lf 1140973581) (lf 927831143100301328) (lf 1140973581) (lf 1140973581)) (node (lf 65424633159703) (lf 1134992876326158364) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003542139091) (lf 1135020369486250062) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084845) (lf 7305739392490930634764) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 101165137297544) (lf 927841589735833654) (lf 101165137297544) (lf 101165137297544)) (node (lf 12953559197) (lf 1135002771930857512) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 9150593986731289870426) (lf 1990885) (lf 1990885)) (node (lf 9482761497348356702400) (lf 127554758180906) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1237135) (lf 1080977167783411747) (lf 1237135) (lf 1237135)) (node (lf 13289160840) (lf 9150449847353957941294) (lf 13289160840) (lf 13289160840)) (node (lf 15772246187) (lf 12819300408) (lf 15772246187) (lf 15772246187)) (node (lf 3326269) (lf 882796792335859750) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1122437) (lf 3285391) (lf 9003002015344788996178) (lf 1122437)) (node (lf 8781505959233624260750) (lf 9150422809263519252496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 8265105217603160948794) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 1044956066809110620) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570453523) (lf 878307490923020316) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023607) (lf 7600923335263932383260) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398294557) (lf 1117015866581385312) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345000124) (lf 93468420816916) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698373275) (lf 963872585778118714) (lf 14698373275) (lf 14698373275)) (node (lf 1581121) (lf 112163071459368) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 1004413776705437704) (lf 7852630117) (lf 7852630117)) (node (lf 3260685) (lf 115461069619256) (lf 3260685) (lf 3260685))) (node (node (lf 15100813469) (lf 136350381572180) (lf 15100813469) (lf 15100813469)) (node (lf 129206375243915) (lf 9150593962542034059310) (lf 129206375243915) (lf 129206375243915)) (node (lf 7449927727) (lf 1826904) (lf 7449927727) (lf 7449927727)) (node (lf 3211591) (lf 7453331383668640809016) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 9002857885863061717048) (lf 155653)) (node (lf 15101075617) (lf 138551552344148) (lf 15101075617) (lf 15101075617)) (node (lf 8634058124478226456770) (lf 8855274924974350483510) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194287) (lf 15570821224) (lf 16175194287) (lf 16175194287))) (node (node (lf 9597722763) (lf 3195253) (lf 134148204101720) (lf 9597722763)) (node (lf 1974465) (lf 7896071233846752313360) (lf 1974465) (lf 1974465)) (node (lf 64327403610181) (lf 9298239979323086733370) (lf 64327403610181) (lf 64327403610181)) (node (lf 9150697582724241866934) (lf 5460866824533992112136) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013723795) (lf 107212853379100) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 8855301932278463594524) (lf 16711622839) (lf 16711622839)) (node (lf 68725718556701) (lf 963883575726997582) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056863) (lf 115458653700116) (lf 1056863) (lf 1056863))) (node (node (lf 33537050976269) (lf 1080966176089964602) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705568800) (lf 1008911876090232872) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443547845) (lf 990866691188293640) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 134152767569976) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1204363) (lf 3391829) (lf 9002956965054864048184) (lf 1204363)) (node (lf 1035927981531652258) (lf 1135030264486920288) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5302214727) (lf 1117004869988712502) (lf 5302214727) (lf 5302214727)) (node (lf 1990771) (lf 1004410480989077554) (lf 1990771) (lf 1990771))) (node (node (lf 10537246859) (lf 3391869) (lf 10537246859) (lf 10537246859)) (node (lf 16308920467) (lf 9298086833846011674640) (lf 16308920467) (lf 16308920467)) (node (lf 65426781003799) (lf 963875879145603136) (lf 65426781003799) (lf 65426781003799)) (node (lf 141303956283577) (lf 9127526408) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537312389) (lf 117658683621416) (lf 10537312389) (lf 10537312389)) (node (lf 138001260109995) (lf 9150512887853136592924) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135028616763637916) (lf 9150593980134220103758) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2023663) (lf 8117450179329202356244) (lf 2023663) (lf 2023663))) (node (node (lf 121508719730837) (lf 1080971125838446656) (lf 121508719730837) (lf 121508719730837)) (node (lf 1459221259480481796) (lf 117653516222504) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15503777959) (lf 122604942622732) (lf 15503777959) (lf 15503777959)) (node (lf 3375401) (lf 120959567364166) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 7748542341442337062972) (lf 13221666949)) (node (lf 10994736874783047434250) (lf 819734300642836496) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 184725470445584) (lf 9298167919530025418806) (lf 184725470445584) (lf 184725470445584)) (node (lf 2007157) (lf 1004418178912763974) (lf 2007157) (lf 2007157))) (node (node (lf 5301985295) (lf 734172510832263184) (lf 5301985295) (lf 5301985295)) (node (lf 134153036562580) (lf 9150666003643397701648) (lf 134153036562580) (lf 134153036562580)) (node (lf 1549291054346977364) (lf 9150593972437638709312) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16980599027) (lf 101164465455116) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429905047) (lf 981880387217866798) (lf 14429905047) (lf 14429905047)) (node (lf 106115557187741) (lf 9298167905236374257692) (lf 106115557187741) (lf 106115557187741)) (node (lf 1153045214564941984) (lf 1117024657037197396) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657838145) (lf 111061815083046) (lf 8657838145) (lf 8657838145))) (node (node (lf 516111) (lf 123158994116704) (lf 516111) (lf 516111)) (node (lf 13893165191) (lf 1135039055815114792) (lf 13893165191) (lf 13893165191)) (node (lf 1117024664621465828) (lf 1004423673115541524) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227955) (lf 14764834908) (lf 3227955) (lf 3227955)))) (node (node (node (lf 7305658333200028598407) (lf 3424615) (lf 990899676335767620) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 6863008529720864587792) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089988771729391762) (lf 1135019268766662714) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2023543) (lf 122609640079442) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 963877532305375248) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957911) (lf 7084369465202851627036) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 136353133035604) (lf 120410684874907) (lf 120410684874907)) (node (lf 68726792364093) (lf 8560117989505461846028) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107144219) (lf 1008913531129298998) (lf 6107144219) (lf 6107144219)) (node (lf 16980091037) (lf 100061195714600) (lf 16980091037) (lf 16980091037)) (node (lf 1892547) (lf 9298276029010826690656) (lf 1892547) (lf 1892547)) (node (lf 3252619) (lf 107764085456946) (lf 3252619) (lf 3252619))) (node (node (lf 8191210140627507527822) (lf 117660831105108) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 1135019267961356334) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 13154115652) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473729) (lf 8117414162626811232298) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 155655) (lf 3490127) (lf 9002893914660080746552) (lf 155655)) (node (lf 417827) (lf 1080981571400237142) (lf 417827) (lf 417827)) (node (lf 8634058124478159274122) (lf 7600923349557583544374) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 1564780) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 3342709) (lf 11476787339) (lf 11476787339)) (node (lf 32439284424723) (lf 9150449830861283524624) (lf 32439284424723) (lf 32439284424723)) (node (lf 51132995510293) (lf 963882483328925760) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528305946681) (lf 81372987424776) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161436819) (lf 1008895937198424092) (lf 14161436819) (lf 14161436819)) (node (lf 1581241) (lf 112160655704092) (lf 1581241) (lf 1581241)) (node (lf 123709890977949) (lf 1117005965339295822) (lf 123709890977949) (lf 123709890977949)) (node (lf 974959) (lf 9932996628) (lf 974959) (lf 974959))) (node (node (lf 85835946946058649289785356) (lf 112163273834560) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9445602264933595545760) (lf 113263388508200) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047274535) (lf 666609717040283660) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 115461338054716) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 8560280143281303289912) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 1135043458626453624) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071978770998051014) (lf 8265069186607118663734) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679219) (lf 1004411581708681284) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537279629) (lf 3539325) (lf 10537279629) (lf 10537279629)) (node (lf 16443187379) (lf 1080943082922999824) (lf 16443187379) (lf 16443187379)) (node (lf 103367511432038389123694614) (lf 1116998268757901376) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445854497302812360888) (lf 134149546344456) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3691175943) (lf 131948911853603) (lf 3691175943) (lf 3691175943)) (node (lf 9224227824150620029098) (lf 1008892084881096732) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778331) (lf 981902372551442516) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 8560235087493820203028) (lf 1958079) (lf 1958079))) (node (node (lf 8117414157133615939732) (lf 1135014321366990912) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13758931077) (lf 138546787287080) (lf 13758931077) (lf 13758931077)) (node (lf 66528037642281) (lf 1004393986301149204) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162411) (lf 127556905664586) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 8117513251714218213436) (lf 4764803079)) (node (lf 15772016811) (lf 927820693310341136) (lf 15772016811) (lf 15772016811)) (node (lf 63227623530515) (lf 7600923351756606799930) (lf 63227623530515) (lf 63227623530515)) (node (lf 68727597867093) (lf 1004423676470984774) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745222795) (lf 837759150552727568) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508531) (lf 837755296490520604) (lf 65424767508531) (lf 65424767508531)) (node (lf 1794139) (lf 9298276011418640646208) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 127552744914956) (lf 16846315739) (lf 16846315739))) (node (node (lf 10805747849) (lf 1116988376039227438) (lf 10805747849) (lf 10805747849)) (node (lf 16980091067) (lf 112161863352360) (lf 16980091067) (lf 16980091067)) (node (lf 942181) (lf 8855419057754612645974) (lf 942181) (lf 942181)) (node (lf 17249050817) (lf 11140956198) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319055) (lf 138552156643452) (lf 1319055) (lf 1319055)) (node (lf 127008023109831) (lf 9150422825756193669166) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 12819152934) (lf 7315742763) (lf 7315742763)) (node (lf 3359031) (lf 16375513196) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1188959098322862084) (lf 3309929) (lf 1098986069003436100) (lf 1188959098322862084)) (node (lf 11745452199) (lf 8043600150440423374864) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369477) (lf 9298086856935755857978) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147447) (lf 1098993770618060882) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 1116982327450206224) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 918836589034422300) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 1117010369023246422) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245789) (lf 846753701665669132) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537361547) (lf 864793393975787578) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 864793387331960872) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 860264503768612872) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 127555295051826) (lf 3318163) (lf 3318163))) (node (node (lf 6509830173) (lf 123151745450051) (lf 6509830173) (lf 6509830173)) (node (lf 12175328513094792527882) (lf 981880382318870574) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1639378441600868452) (lf 13556768842) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3178821) (lf 828760195219259442) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 909828285704781880) (lf 1138821)) (node (lf 1368103) (lf 1008926176385433690) (lf 1368103) (lf 1368103)) (node (lf 121509793800333) (lf 8265006136212335362102) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211053) (lf 16375513183) (lf 7584211053) (lf 7584211053))) (node (node (lf 13624500363) (lf 3424633) (lf 13624500363) (lf 13624500363)) (node (lf 11289920815357227327522) (lf 963882480107700240) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 102762089264516544363790356) (lf 1135019269169315904) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 113643749955258445950812216) (lf 91268592222216) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10182981046450943836164) (lf 1116999920441557020) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1531963) (lf 1080976071224852508) (lf 1531963) (lf 1531963)) (node (lf 139103322218701) (lf 8855401038958056620110) (lf 139103322218701) (lf 139103322218701)) (node (lf 2105591) (lf 747678907909849108) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663780156267462668) (lf 107215269298240) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 680003) (lf 131955086458920) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 1004410478438940684) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 12617351228) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3211609) (lf 7305793462074738245692) (lf 1409392645)) (node (lf 1333096278779019272) (lf 918820095554453520) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 8781650092016033906830) (lf 1080963973643927606) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 107758515585092) (lf 16443662547) (lf 16443662547))) (node (node (lf 112710479093893) (lf 3441023) (lf 112710479093893) (lf 112710479093893)) (node (lf 12685090965) (lf 8855401004873196158992) (lf 12685090965) (lf 12685090965)) (node (lf 999917328870719638) (lf 8855401031261475225664) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410180968632) (lf 828737105475076104) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1237139) (lf 819750800632234030) (lf 1237139) (lf 1237139)) (node (lf 1548349) (lf 8043744272225569259548) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 1135024762163740756) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 9003001981259928535060) (lf 8658067569) (lf 8658067569))) (node (node (lf 270363) (lf 13690896419) (lf 270363) (lf 270363)) (node (lf 56630687948871) (lf 1117010363385823272) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196226605860028456) (lf 1004411578487455764) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326251) (lf 127557442535506) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10134560903) (lf 3490145) (lf 990895278289256508) (lf 10134560903)) (node (lf 102816082649227) (lf 1008885487810969616) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438002440724053245970) (lf 8265006138411358617658) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936103172250566740) (lf 111057050468426) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13892968591) (lf 878307490117713936) (lf 13892968591) (lf 13892968591)) (node (lf 30239992635415) (lf 1008892084880736284) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 1008919579919646798) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 6789203536828359393292) (lf 16846119099) (lf 16846119099))) (node (node (lf 828750302433935496) (lf 878307492667850806) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1581245) (lf 981880382318559272) (lf 1581245) (lf 1581245)) (node (lf 106994141370981130044981282) (lf 9150593984532266614870) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952545) (lf 103365502009386) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269903) (lf 963883583041880142) (lf 1269903) (lf 1269903)) (node (lf 15637995657) (lf 8043645202929371578414) (lf 15637995657) (lf 15637995657)) (node (lf 16040943787) (lf 14966669354) (lf 16040943787) (lf 16040943787)) (node (lf 3391803) (lf 7453331373773036159014) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1188972292932182020) (lf 3260781) (lf 990907372917162066) (lf 1188972292932182020)) (node (lf 16040452263) (lf 837748701165731856) (lf 16040452263) (lf 16040452263)) (node (lf 64327672045651) (lf 1116994970223018042) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 127550328922200) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422740499) (lf 819744752848519196) (lf 3422740499) (lf 3422740499)) (node (lf 9076653868811560468630) (lf 8855274910680699322396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 1117012568046501978) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664395965) (lf 1098955282677694476) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698111123) (lf 927843788759089210) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 1080966172666970152) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 14966390792) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 107764488110136) (lf 3293449) (lf 3293449))) (node (node (lf 1319069) (lf 131948912214083) (lf 1319069) (lf 1319069)) (node (lf 113813212455051) (lf 1135002771931168814) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584210991) (lf 14966997074) (lf 7584210991) (lf 7584210991)) (node (lf 3293509) (lf 9002893911361545863218) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3195219) (lf 9002920936257845018680) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 1080987068958376032) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120960038027404) (lf 927853685638807606) (lf 120960038027404) (lf 120960038027404)) (node (lf 13577380161132323242088) (lf 1004423674323501094) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887580933094851559428) (lf 3539321) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12282388627) (lf 1135019265948090384) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 8265069192104676802624) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 103363220307976) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1243039678521843716) (lf 102265520603176) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 94905178124558541550665754) (lf 7896134290838605381660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520908) (lf 8855419053356566134862) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2056439) (lf 7748479269057321205780) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230797) (lf 981891934036115520) (lf 121506572230797) (lf 121506572230797)) (node (lf 1728707) (lf 1008919572671741992) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 1004418175020449804) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 127556503011396) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 9002893916859104002108) (lf 10000343173)) (node (lf 1400875) (lf 8855139796094808195088) (lf 1400875) (lf 1400875)) (node (lf 7584096273) (lf 8265105215404137693238) (lf 7584096273) (lf 7584096273)) (node (lf 16846315731) (lf 1044942872669577284) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 95668450910254) (lf 1171471) (lf 1171471)) (node (lf 103366442500244) (lf 9298140877041540218896) (lf 103366442500244) (lf 103366442500244)) (node (lf 53332287348821) (lf 8855419045659984740416) (lf 53332287348821) (lf 53332287348821)) (node (lf 8255332443) (lf 81373255860236) (lf 8255332443) (lf 8255332443))) (node (node (lf 12282159251) (lf 112161864310830) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311901) (lf 9150566931048665137180) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510321753) (lf 1135026961187029076) (lf 6510321753) (lf 6510321753)) (node (lf 8658034785) (lf 101166210285606) (lf 8658034785) (lf 8658034785))) (node (node (lf 221207) (lf 117661435977814) (lf 221207) (lf 221207)) (node (lf 12027736546106338197510) (lf 1080987063388209192) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803301) (lf 1004418175557320724) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457327) (lf 15570108504) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355835527) (lf 3228003) (lf 945863679793578052) (lf 13355835527)) (node (lf 1548429) (lf 7084333429808762830864) (lf 1548429) (lf 1548429)) (node (lf 133605092909203) (lf 112162668970042) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980582645) (lf 1044946171204460618) (lf 16980582645) (lf 16980582645))) (node (node (lf 1140957193) (lf 927848735286345744) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855654) (lf 783712102706954268) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439131) (lf 117661435084884) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926889558125) (lf 7453313345080875483148) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 101165808402568) (lf 100066497560630) (lf 101165808402568) (lf 101165808402568)) (node (lf 16980123837) (lf 837769590141796392) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 9298167939321234718810) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 11409391658) (lf 3162371) (lf 3162371))) (node (node (lf 1564823) (lf 1080977171206242382) (lf 1564823) (lf 1564823)) (node (lf 127556637982856) (lf 927853685101936686) (lf 127556637982856) (lf 127556637982856)) (node (lf 1126030764498567338) (lf 14966784056) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3350935) (lf 990883183661350950) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1187977) (lf 3457393) (lf 9003056058540317540434) (lf 1187977)) (node (lf 1581231) (lf 9297996761853464100880) (lf 1581231) (lf 1581231)) (node (lf 64327135158293) (lf 8855446063959214129210) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 122610311331932) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659219) (lf 112161126055964) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136297) (lf 864776895999770652) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605853) (lf 1135030265090900064) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606779068) (lf 97866467393556) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8043618171440365453450) (lf 963877535123947578) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806208975238779568160) (lf 927847081589604392) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693637) (lf 945830694914506760) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 12348751928) (lf 3293453) (lf 3293453))) (node (node (lf 1319057) (lf 136352529055828) (lf 1319057) (lf 1319057)) (node (lf 129207314800843) (lf 9298167915131978907694) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 14765514844) (lf 7449731119) (lf 7449731119)) (node (lf 3227975) (lf 7748479288848530505784) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286725) (lf 3293515) (lf 7748515317645549535288) (lf 286725)) (node (lf 1335331) (lf 981902379597906006) (lf 1335331) (lf 1335331)) (node (lf 8043708269824413548682) (lf 9150422830154240180278) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943823) (lf 15570108511) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403029131) (lf 3228021) (lf 9003056064037875679324) (lf 10403029131)) (node (lf 1974417) (lf 8043645186436697161744) (lf 1974417) (lf 1974417)) (node (lf 48933972254741) (lf 9298276008120105762874) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 76974940848136) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 963859940924637212) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 9150449837458353291292) (lf 12953526455) (lf 12953526455)) (node (lf 12839492374438441861204) (lf 981897974504915022) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1007735) (lf 9932832788) (lf 1007735) (lf 1007735))) (node (node (lf 51129237020685) (lf 1116994973108994106) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953559225) (lf 1080969471201902632) (lf 12953559225) (lf 12953559225)) (node (lf 134155989721284) (lf 1004423672310235144) (lf 134155989721284) (lf 134155989721284)) (node (lf 3490065) (lf 107764756545596) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335435) (lf 3424597) (lf 990893079266000952) (lf 1335435)) (node (lf 1035923583015338118) (lf 1117024659922944112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 1135019268498227254) (lf 7449731147) (lf 7449731147)) (node (lf 7986913395) (lf 1004410481391730744) (lf 7986913395) (lf 7986913395))) (node (node (lf 112710479093899) (lf 3416479) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929061901273685835922) (lf 963849490866536464) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038939215151174) (lf 981890277923520576) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641238713) (lf 120955406614536) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1286293) (lf 119857706909736) (lf 1286293) (lf 1286293)) (node (lf 138001260109979) (lf 9298086840443081441308) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135030266232406172) (lf 9298167932724164952142) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2023647) (lf 9002893894868871446548) (lf 2023647) (lf 2023647))) (node (node (lf 121508719730829) (lf 1116998271643877440) (lf 121508719730829) (lf 121508719730829)) (node (lf 11953940565910645915652) (lf 123151745450024) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266164902) (lf 12819005460) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424553) (lf 13288439878) (lf 3424553) (lf 3424553)))) (node (node (node (lf 882786900221427845) (lf 3539291) (lf 909830484728037436) (lf 882786900221427845)) (node (lf 10994736881380117200906) (lf 837748699420753936) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1728595) (lf 9150666024534118629430) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 108858027212870) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956875) (lf 89619861667856) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 9298239956233342550032) (lf 1499191) (lf 1499191)) (node (lf 1549304248486510676) (lf 9298167925027583557696) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16980599019) (lf 103363488743436) (lf 16980599019) (lf 16980599019))) (node (node (lf 10134659209) (lf 1008901984982138926) (lf 10134659209) (lf 10134659209)) (node (lf 139101174472891) (lf 9150666010240467468316) (lf 139101174472891) (lf 139101174472891)) (node (lf 1153045214564941984) (lf 1135039055815114836) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050873) (lf 11140792358) (lf 17249050873) (lf 17249050873))) (node (node (lf 86441664369572614215221262) (lf 131955086876784) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15503909063) (lf 1135043453861691432) (lf 15503909063) (lf 15503909063)) (node (lf 1925227) (lf 1044916484390510612) (lf 1925227) (lf 1925227)) (node (lf 3277107) (lf 134155183489116) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1122313) (lf 3178857) (lf 107759388000324) (lf 1122313)) (node (lf 11142112669538808283150) (lf 7084369458605781860368) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089990970752647314) (lf 8265069188806141919290) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147507) (lf 1004423677276291154) (lf 8121147507) (lf 8121147507))) (node (node (lf 10805715085) (lf 1008895936393117712) (lf 10805715085) (lf 10805715085)) (node (lf 101717107859607) (lf 918834390011133980) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 138552156323924) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 828739304498331660) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3959644179) (lf 1080963977066709046) (lf 3959644179) (lf 3959644179)) (node (lf 16980091037) (lf 1008906378532012072) (lf 16980091037) (lf 16980091037)) (node (lf 1892515) (lf 9298276037806919712880) (lf 1892515) (lf 1892515)) (node (lf 3260675) (lf 108863597101106) (lf 3260675) (lf 3260675))) (node (node (lf 1318945) (lf 119857706909780) (lf 1318945) (lf 1318945)) (node (lf 58829979639883) (lf 927837186387722286) (lf 58829979639883) (lf 58829979639883)) (node (lf 1639371844329750628) (lf 14966882372) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3506497) (lf 9002920928561263624234) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155659) (lf 3178833) (lf 8117459206319666413624) (lf 155659)) (node (lf 1368227) (lf 1117010368419266646) (lf 1368227) (lf 1368227)) (node (lf 121509793849541) (lf 864791189650931766) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040714415) (lf 884831) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 63225878470707) (lf 9298023783451228373008) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327672045589) (lf 1008918479602712640) (lf 64327672045589) (lf 64327672045589)) (node (lf 66527500640313) (lf 6936642379230459625480) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7748434236364146507923) (lf 1008913529384468508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 963882480913006620) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766861) (lf 1135020364117213262) (lf 139103053766861) (lf 139103053766861)) (node (lf 974943) (lf 134150351650836) (lf 974943) (lf 974943))) (node (node (lf 85837127537679366701088780) (lf 927847087293972544) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 565315) (lf 13690896424) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 12818939916) (lf 7986798631) (lf 7986798631)) (node (lf 3326229) (lf 12617187388) (lf 3326229) (lf 3326229)))) (node (node (node (lf 872488965) (lf 3424599) (lf 990893080339775544) (lf 872488965)) (node (lf 57728185999399) (lf 702640709391581200) (lf 57728185999399) (lf 57728185999399)) (node (lf 999912930287337614) (lf 9150512902146787754038) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7718199347) (lf 1004413780731969604) (lf 7718199347) (lf 7718199347))) (node (node (lf 112710479126669) (lf 3359103) (lf 112710479126669) (lf 112710479126669)) (node (lf 12685041813) (lf 1116971880478834704) (lf 12685041813) (lf 12685041813)) (node (lf 135804116164807) (lf 1135012667535818816) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315284664) (lf 7231952413996934955016) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5838659591) (lf 131948912074792) (lf 5838659591) (lf 5838659591)) (node (lf 9224227824150620029082) (lf 1080949679992766492) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778327) (lf 1008923970718318676) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 9002956945263654748180) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117414157133615939724) (lf 113263389204558) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15369543813) (lf 981902372551442472) (lf 15369543813) (lf 15369543813)) (node (lf 13282196226605860044900) (lf 882786897200971796) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3244331) (lf 134153975529546) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617434119) (lf 3408225) (lf 8560235109484052758588) (lf 2617434119)) (node (lf 12550758539) (lf 79170474672144) (lf 12550758539) (lf 12550758539)) (node (lf 63228026216531) (lf 864793388674187322) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936103172250681428) (lf 1044943972181205062) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 13892706443) (lf 864770297587589136) (lf 13892706443) (lf 13892706443)) (node (lf 31339772698647) (lf 864776894657396764) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398278219) (lf 113263388557390) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 9396125708) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416458901) (lf 1135002774548742190) (lf 12416458901) (lf 12416458901)) (node (lf 12685107357) (lf 927837185984806952) (lf 12685107357) (lf 12685107357)) (node (lf 876647) (lf 9150566962934502342742) (lf 876647) (lf 876647)) (node (lf 17249018097) (lf 134151559610406) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564833) (lf 138552156905596) (lf 1564833) (lf 1564833)) (node (lf 8486466157489704943750) (lf 918839888777314350) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960491) (lf 14966636582) (lf 7449960491) (lf 7449960491)) (node (lf 3424567) (lf 6936741474914936373286) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740061023700435124228) (lf 3178861) (lf 8117513257211776352326) (lf 9740061023700435124228)) (node (lf 11745452175) (lf 9150404794865009737744) (lf 11745452175) (lf 11745452175)) (node (lf 64327403610195) (lf 981886979388637242) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986798647) (lf 1099000918718709842) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 1134996725959720976) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 7600896313666168111132) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 1135024767532761174) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245757) (lf 8117414146134136815628) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550643867) (lf 878307492936286266) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 112162668757032) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 666607518017028104) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 11946262578) (lf 3326211) (lf 3326211))) (node (node (lf 4362346513) (lf 123158389325908) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519691862294538) (lf 1008901980485746734) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1957999) (lf 14966931530) (lf 1957999) (lf 1957999)) (node (lf 3195205) (lf 7231970451485188653106) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 8117477220718175928376) (lf 1204357)) (node (lf 30239724216359) (lf 1117012565295038554) (lf 30239724216359) (lf 30239724216359)) (node (lf 120960038027460) (lf 8855301946572114755638) (lf 120960038027460) (lf 120960038027460)) (node (lf 7584211049) (lf 16376389748) (lf 7584211049) (lf 7584211049))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11289920813158002606098) (lf 1008918476381487120) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 102762974726248130400632852) (lf 927847081992372288) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643491687329514818043960) (lf 93467615510536) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1243039678521843730) (lf 1134996726765027356) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 33539064487979) (lf 1117004868243882012) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890863261) (lf 9150548944137946316878) (lf 123709890863261) (lf 123709890863261)) (node (lf 2105583) (lf 7231925398996240449556) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736230924) (lf 963875884313002048) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 136353133035560) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 1004411577950584844) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 134153036005436) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3227993) (lf 7748515319844572790844) (lf 4630618117)) (node (lf 1333122668064743462) (lf 7600761199080276983824) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 7584096335) (lf 1116992771199762486) (lf 7584096335) (lf 7584096335)) (node (lf 16443662515) (lf 122608700555332) (lf 16443662515) (lf 16443662515))) (node (node (lf 13758472325) (lf 3473791) (lf 13758472325) (lf 13758472325)) (node (lf 16443220153) (lf 9150548910053085855760) (lf 16443220153) (lf 16443220153)) (node (lf 1108007568553951382) (lf 9150548936441364922432) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056315) (lf 7748479262460251439112) (lf 2056315) (lf 2056315))) (node (node (lf 1237127) (lf 837765199141748782) (lf 1237127) (lf 1237127)) (node (lf 35738222026781) (lf 8265105201110486532124) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827031) (lf 1008926169741606996) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 9003056024455457079316) (lf 8658067553) (lf 8658067553))) (node (node (lf 270359) (lf 13691543636) (lf 270359) (lf 270359)) (node (lf 47834057990151) (lf 1008926169741606952) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803303) (lf 909808494965243924) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359023) (lf 14093746258) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 1098981670956761148) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 1080943082922639376) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020455122562727954) (lf 8855301948771138011194) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028083) (lf 122609103208522) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7600842263877932630150) (lf 112161125957648) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424633258023) (lf 1080949679992406044) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 1080977173957705806) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 8117369110137863028748) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 87970997764232) (lf 112162401181750) (lf 87970997764232) (lf 87970997764232)) (node (lf 12953559197) (lf 1008901980485435432) (lf 12953559197) (lf 12953559197)) (node (lf 1892581) (lf 9298167937122211463254) (lf 1892581) (lf 1892581)) (node (lf 17248952513) (lf 11409227818) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564827) (lf 1008919577168183374) (lf 1564827) (lf 1564827)) (node (lf 15637979273) (lf 8265006131814288850990) (lf 15637979273) (lf 15637979273)) (node (lf 16846250187) (lf 12819251250) (lf 16846250187) (lf 16846250187)) (node (lf 3506491) (lf 8117414160427787976742) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9731907719) (lf 3309933) (lf 115455969394770) (lf 9731907719)) (node (lf 16040452239) (lf 7896044212248988041232) (lf 16040452239) (lf 16040452239)) (node (lf 51132995624981) (lf 1135009369000935482) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 14966161496) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570224147) (lf 837759151358033948) (lf 5570224147) (lf 5570224147)) (node (lf 1515577) (lf 9150422815860589019164) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 1135026966556016730) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975708) (lf 9003056020057410568204) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550627467) (lf 102265520816186) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 1116994970222805032) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 891817738707189768) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 108863999754296) (lf 3326217) (lf 3326217))) (node (node (lf 10805813393) (lf 131954482479188) (lf 10805813393) (lf 10805813393)) (node (lf 129207314784459) (lf 8265105211006091182126) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960527) (lf 1564760) (lf 7449960527) (lf 7449960527)) (node (lf 3342661) (lf 9002956961756329164850) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3293523) (lf 945857082723811384) (lf 1204359)) (node (lf 100617059360903) (lf 1117015863829921888) (lf 100617059360903) (lf 100617059360903)) (node (lf 990904631520952460) (lf 112162400534582) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194345) (lf 1044926379995160614) (lf 16175194345) (lf 16175194345))) (node (node (lf 1206973497100812292) (lf 3187075) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16308953267) (lf 927820693713305616) (lf 16308953267) (lf 16308953267)) (node (lf 48934106587207) (lf 8855365002464456196160) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554745) (lf 107761266884616) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537312403) (lf 105564055535656) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550600218) (lf 8043708243428550230044) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1008927827197264028) (lf 9150566958536455831630) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2056431) (lf 846758099712180244) (lf 2056431) (lf 2056431))) (node (node (lf 121506840682645) (lf 1008911880586788928) (lf 121506840682645) (lf 121506840682645)) (node (lf 1613893) (lf 1080977167783411752) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 76972190007308) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 13154222148) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 7748524327043827548220) (lf 13221568645)) (node (lf 32438747488267) (lf 9150287701274697891856) (lf 32438747488267) (lf 32438747488267)) (node (lf 184725470445646) (lf 8265123229802647207990) (lf 184725470445646) (lf 184725470445646)) (node (lf 16846315699) (lf 122608700719172) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154255887) (lf 100066497421366) (lf 3154255887) (lf 3154255887)) (node (lf 134153036562610) (lf 8855446040869469945872) (lf 134153036562610) (lf 134153036562610)) (node (lf 66526426882133) (lf 9150566950839874437184) (lf 66526426882133) (lf 66526426882133)) (node (lf 8255332411) (lf 666609716570521612) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429642899) (lf 112163273687086) (lf 14429642899) (lf 14429642899)) (node (lf 1423205656265465914) (lf 9298140883638609985564) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 106390194929471084095537184) (lf 1080987063388209236) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034753) (lf 103365233573926) (lf 8658034753) (lf 8658034753))) (node (node (lf 221199) (lf 119860458971226) (lf 221199) (lf 221199)) (node (lf 12027736550504384708614) (lf 1117015860944044072) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145189) (lf 81370236518420) (lf 16175145189) (lf 16175145189)) (node (lf 3506479) (lf 884824) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208417415) (lf 3260771) (lf 8117513256112264724548) (lf 11208417415)) (node (lf 12617859212) (lf 918829991159250960) (lf 12617859212) (lf 12617859212)) (node (lf 133605361344659) (lf 1008918479200059450) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712114405) (lf 122609103372362) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214731789) (lf 89619862028304) (lf 2214731789) (lf 2214731789)) (node (lf 93696104730989123407855638) (lf 8264925057125391384604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 119860458373204) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 7748461250260765179916) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 101165808386184) (lf 107214598209590) (lf 101165808386184) (lf 101165808386184)) (node (lf 139101174472861) (lf 864791188308672552) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876131) (lf 9298276025712291807322) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 134151828045866) (lf 3187075) (lf 3187075))) (node (node (lf 1826967) (lf 1080977173353726030) (lf 1826967) (lf 1826967)) (node (lf 127556637982856) (lf 112161863663662) (lf 127556637982856) (lf 127556637982856)) (node (lf 68727060930667) (lf 12819333180) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375425) (lf 7453313361573549899818) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2885787659) (lf 3482023) (lf 1098993765584830546) (lf 2885787659)) (node (lf 1433745) (lf 918839886764048400) (lf 1433745) (lf 1433745)) (node (lf 51133264076869) (lf 9150593969139103825978) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577781975) (lf 1099000919389798492) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 112163273539612) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023593) (lf 7896071240443822080028) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057749) (lf 1117024662674407536) (lf 68725987057749) (lf 68725987057749)) (node (lf 1139548161054572732) (lf 101165002326036) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1286173) (lf 981886984287633466) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601592) (lf 105558753935400) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564549) (lf 1004418174752014344) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 120958627840056) (lf 3326221) (lf 3326221))) (node (node (lf 1581217) (lf 138546787287075) (lf 1581217) (lf 1581217)) (node (lf 120410416439435) (lf 7084387493895012302902) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194347) (lf 14764728412) (lf 16175194347) (lf 16175194347)) (node (lf 3342663) (lf 8117414170323392626744) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p33645 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11bc7c651d180c616941e740d181a2033401643a7871e0e9a8e7c5650046089a8e6c3770cf204e417850998a561d1429f4fdb82ee42627ecd1b90c453c5678a846f091212147904f29866e472a78acf1508fa11e47914f159e52124482e4465873a1192788cf111fb6124478a4f11891212147884f13a39a3c4c2488fd8a39b11f423c8f10a39714048d151c9827646aa8e3c1eb066e20b60b18190836f1cf429791c1089220f441f88b1114e213441681b722ad47160b1852f2382112441e883f1162229c3ca882d032206de0db84a8a3871cf426185011d1207b442c81910f371fac3cd51a383e6468a8e0c1690d86112426a51bf8d960cb28dec4c3097e32ca8ddc4c3097e2ec28dcc6010bfe15c28dbc37702720bb275cc1ed0a023a46295873d22ae1a44745c851112b225c44a4e898a5607b4280853e9d0b3a24745818903163a12745ce91030a3a2a747c59b0b893a267478e89030e3ae28dacf2720d211c483151b38e2a1c7437b51b1871e00e408c9159074d11963208464a35f05b405281a8a35b1d2437c51ab8a6e19fc1e384b8a35314dc855918d0cfe12e28d3c20102b111960868464a34b13ec2808d5aa34714ac3a2853f220e0e0a8d0c1650892134a8cfc39b0bb615c22a2c53304021d2c2a250db8086436a197c375065d46760e481d302a9466e2338461027e12e23dac7dd0f690ec620783b0a33346148cbc1f503a606b28cac10308cd464e8c4918ca32311c46fd518f9c0237d42358dfa84ab0a9c016825502ee0cc28c6c0570451462e29a853708c146262d1859f0e5d461e124832c852f083414b518583ea055263acb3118ea0cdc6565181873a040c232517fa2fe46028c1c6cb065d4606826847120a945fe24184770312412a8becc93162e0cdc63150f98e9243e28bdc74d071921b61ce84648eeb21b44258774a2f304e41795177841e166c112435986e607fc1ac838ca2eb02fc135433186ea0cc28b9c3750d960cc28b8c16f035d183630686090ae145be24f84c687470e3c1d1516d841601fc12345498eaa15228b5d0c50ef145a638e87130d65459e39a86e8a2cb04ec25b50bb8726174485d915ea2c700dc1d451618392074c0ab515f8416020c12343a98afa0ea23fac84b0fe945760e481d302b91e36425878ca2b7188430f872ea2b31fdc3c7c7dd0f1d42ae2d290aaa2af130c29f515586e61d64102838ca2a71d642a351518e9a1bf28a7c5f506e202fc134514d8e720e028a5c38f0afa0e928a4c07f10e5451e2bd86e10bd54516316848901e2046414b87c30f11450e88c87470e5d45061cc85390a6e0f3a89cc75922711a8635086a90e5d44fe2448118a27b09ec04780d5081144ee04182448f87227c3e151398a6608142a4513783fa44d606580e8a2673dd41168f4082bf3e7c2bd8fa082b7056c0e5815ea263043423442df86de0b7a3b9c7730fdd440e1b59102a25f00cc1d2512d8732017406a83cea2570b8c85551298116101a893c17102da101a892c43d086e2a42891c7df0f6f22c43db5121839e0784074511f909e1e5e4538796a23b07fc88dc13b02b944063369100a2331b1c3628570844f083c113511781161022855c20f215544562c086a70b89444e36485130df944460b284d6a21f17d410b826a886314e406a8430a21b022c205510b8a2644261b386fea20f1f9c42ac85710a944161b782f9220707cc1c2510186de085c2fa826b03860b8287fc13903fe0c1c0ae50fd8d8605a418e50fb86ea1b4c87cc5ff0e5d06ce29a83750daa1cba0d8c1b1039206ca879c55521e617aa87bc59100a20efa3b9c8a10ee51ad630c85e48d631ad438a86b090e700bc06e809e8ecb1fc430c876510e6179a87ac55521e721bc44f885aa1e31864877c5cb0bcd43b62e685e6a1d707d40ac50e9874a17ac873c7f121c7223c43947ada1c61eb23b4c7691112194a872c683028a0bc2400c80121c7227c3f650e1829a051c0f250df8afe00e424883a8a1bb15b42ad90db882a0ec286cc47d01e6046a86bc683028a12da3c5c87b0f154356400889f0ef1434e34e86a30e5d434634c87cd11622242867c5330a91432e1cd90ca8bdb166c173805f045117a62f6854b0bd143362e585eaa197176c04a8408a17b1b4c19640fd81fe03f40f244318c1e10c2380c5390c1e10d237fc6ff0e261c02004c009000642f2864c5390861431e44f88008ff30e5c1d8475f8ebe1fe2403c397100d431644f87aca1871fec4014007800e000c2e68244a18304ec0f250bf80120004434c58b07791d863b088688f8f1da43e347fb8ec21fea85ec5cb07d942ee1f690b98eda1eca85bc5eb1002227c43748078b0a0ec23b6c76d100d1e8e44f87a28f8b1f143d7c88f0f5d42d62c685b290a7214c3c2c87f0f0942ce09f8143005942c60a0813d005942be09b8135005942b6364817109d542ae0318228a15314d41f8843087070dac1c150a7811a09bc12b50a5955e2aac2608aa6a147072c0e981aea14307d409c815ca13f05b40b8840aa13b1c6c38c819b033e079284dc1cd03aa06ba84cc71b0e26093c19850978e361c4c0b7832ea12b016c02f81e4a127424c26184bf1a95424e6ad84bd1a9d4236021908c9e5711b423f8f2aa1230e3c24383a2a11f423c848802f1d794246746908f806200d4743508d88220ec2845c1f30701) (ReplayFast.packedGroup 6 0x6bc37e816d0d8e497612b825ea4b719ec39752598d9e0cbc92bc63b0e5d49562fe8268a4a700dc05052518da60cc2927c163066e064a90fc33d243d19be19d866ea49b08f48a7524b8d760c7a924c7550a8d430629b90c0a48f1ce4922c3830dd6490e43d87e0a4570494915524182e2483a91fc76110e147de3a5851523ed48f612685dca47742c417952398daa13ba91bc0ab014600b291ac52709d912ae3388131095519be35d816306da140c39b81ed0a56213442787d30f2e21ec18f831d0322064c37586e9227601fc2e6862d01e2179c43790c50f861e8412282970cde17ec42e523382720bc2918c041017548be3cd88aca45b05a426b522b823e00b2914c1cd03b6055a913c59b244b015c11352238c0a188a910c59b044d487e39c8382a43b1d548d4521b8a2e48660fd8542a42f075407452158402150a909c16509fa484635c84d6a41f0fc4276513780fa44da906c5150a81482e1fa8096a4130fc4218520787e205ec36a84eca40b0f0421992038e4a12e2900c1eb23ff1d0c1c151fd8f0e1f9a28cc51923e947ee3a28382a23f447c0c951f984ba10828fbc2030a8d47d60fd8546a3e7059435c91f1889213528f2c5fd04d5478e2cd918ca3bb1ae426a51c590f6218a8e0c1db02b946d643d884ea353080486751a183f6433a8cdc4210836464e1f88520a30f014c02a81e4a2f31dac3ce5175838e21828abc6030865454e2bf91dca29b180c3115145878212e289fc6b910d144f639b85030a7d44ee374857b0dd509561098254a25f13ec8e25111873a466a874c38f21d1441610791e4836f19ac0db4e9189863a42880c37722f143e61079192841b08348a250bb873644f2848c2fd22013ae62618eb8a117083c8d448bb9e2a46d245cc52d234122de018913e916b1cf48ab48b386ea478a458c52d238122be36390f8914f020c85d43b187360ec2452c37122e922861bc9186913f14cc8a9489786d645321d4c38f0751223e1c7912e90ff174489d48698a5a444242bc39110d1212e3a2910485270834149438586d60e12134c37104d1090e1058242848f082c1234245841609121dcc39107710efe1c883be85c30dbc170421d84120872135c37104d5099e1b8826687db0e4c1f642dd86de0b7214cc20d05310a561068294908b0dac845438186d60e021bfc36b06fd0df61b5837c874b0e3c1d247eb807242421d0c38f074111561ca845487770e441dd43bd87220ef2229c39508a5134e29684d289af14b426b44d18a5a13423c9c7eb0f251fa63f587e88fb31fac3ec47d18fd61f423e0c7eb0f81071e42b81c69053215c414479990ae1e62406c85710191f7642b88448f0f215c3c340118fba00423edc7dd0fb51dfe3ee877e8eef1f743bb47cb8fba1f2a3b5c84b0ed5205e42588168efb212c3be481f9096207a43ec87f10f9202e43f880a8f7b21fc3de47a990fe1ea22c9c8970b25209e44b8826905f225c417487b914e229241fc8a7107d209645388248fab229c3ea485d916221723c8c8b10f2120f6458883c905722c441547d391621f4a3e6c8b10f991dbe43d876e911321ec444484990f6212241cc87b1071204e4478812900b223c4024835914220d2408c8a110211e8644f87a08ebb227c3ae481b913e206a388c8b70e21219645d871090c722cc388486191721c4242fc8b50e21217645787108b2721942c9455590be155242dc85d0aa91e8642d85548f3f218c2aa479d90c215520e3c79f038d1e4e3d081c68f231e740e341338f2204ca3b7c793026500463b780108ed71dac00847678ece00423b1c76300211d763ae8010a3df01143fc431d86da0c7218fc36d063d135629684d4894f14bc25344a98a5e12a2256c52f095912ae29784aa885314c421443eb87260faa1f7c39307dd0fa61c983e888af0e5422b453f8a5614fa795c4871e5542660f99098a37f0dd48df45498a6615228bdc37322f54636107918ca1b70e5c86d51658a6e45928cfc211233d460e1ba9182a32b0e748ca4359861a0d62895c5a52255440e3a29102a2bf17448af51278736449a894c39b225144c63209130a21b0e6c88650df871e437a87ec36d21f9445e1cd9116a1ef0e4487b50dd8086437285ec375217942b628990ac84f70de413d44358a7210d2846c39b2119139e29a84e6881b0e6c20644078736101a202c39b080910be29c842e885b14e421644338a7210ca177c37705dd0bce1bb82f285eb0ddc17a4461873a1182199c37506650cb61ba832c86570dd41954229841e08a2112c20f044908ae107822aa14f08448534469873a11a2231c39d08c5088e1078222897714dc25d44b98a6e12e225bc537096d0bb61bb82ec85e30ddc17842a784260a9a12bc21104ad0f3e1cc83ce88130e6c204440b8736102a233c39d08cd12ce29b84b2896b14dc25a438d86e60e328f6c603215113be29a84ee89d714d427544e98a6a13a2276c53509d9427e1cd909e8a8714cc2a145418a6615022a3c5330a8d47461cc91d0a39b0c2c8e6518b873a462a86bc53721ad43961bb90e48bdb083c2f651eb808a201a8f4c05b044d479e8ac83a68f4f225c3d351e183ea47828f2c13b2352055a418c85710611f3e44b87cea3c7092419551e182de06a28efc15107c5477632883a723b71fd444551d981e246c28ebc78d11154756100815ca3a7)) (q (ReplayFast.packedGroup 6 0x98c0f5831106d137f61ba83730dc637f40d18af1067a313a6f8c3170c5a0a643e188831be14c2e2428df69be3194c3708e0c9807300c6eb4c3788264c6a601cc03090e37da60cc73f0d2a2274604c7e907090da66e6836905aa085c0e387e706ea0dcc5b68b77180f1cfc1c24c0381e2300c2a9854d1c1a4dac6ef4c039bbe03c46038dd1062e00e414c87cb1805301e9a28e0d0b8e15f49b54c038fee0ea47064ae984ba363a571cd8f15d209746018dd71b9a0b2417b837506ee377c15e825b1ba20c5c6048ae3034637f43728e0c9807300c6eb8dcd05920bdc1ba837706e609746ef82bd057e30dc32e8df1180e306423983371bfa068c5754c379bae0af415f865d186d300e3438c031bae373416482f72616097415f530b986e37c42368df69c0b15642b4866295c70dd41bb837317fe302419e8ae2986f3834391871b03ae040c31a8467186e37f4276933f1ba238148a3c2bb0df938161ba83770576377c3728317181130de31a810308ce38341ba872d0e360ddc0d182bb1bbe300428786630ab216049a28e050c46374430c8317180930061ba837706e62b9e5738c0b066e3002601c2f704ba0af2574d3671bae451c6d38dcd05920bdc38d83770e522ba470986af1bee1a3461b4ae986ea0ddc1b98c0f18060aec0938ddf066e2ba28a3d1d91bad39b698593691bc6363c6f891471c260acc1588da71cda11ec6d38ddf04b6374470685cd26d700e41ba8373074e1fdc3f8878f21c6046c2f5833d269f0cec62751479c1a4c2c6f893691b1e378c8a3934f26d6369a8a3ce0d0ad24d146e885cd261637c423c862b26da369c1578ddf110f1b84329888721c6451a9b6d30b1be24dae23c862b26d6222c32986e104ba377a9b5c7f521bd4da66f193678afa38329b2c017004a02ea9b1c3a721ce179a736c0eb1cd94d161ba837926894d463458650a6730de41b98288a64f01349a84dcda64e3734396871b2672188c1bc837326b94d8605084fd21994d7e03787750b614d760588288a17f109400490c3217d4d6e86183ec9b9b373499c92f90e5a1c6c9acc37906e644843118288a6af0de41b9912105114d5631a886ca65703cc08c53279b9a4c9c9954e6d81e60dd41bb930b054e18dc736477380660e9c3b9806ea6a71274436532d8f5a0e92995d32d265637329a8c42507794d3e1ba8377269b0404153534b85f230da9a4c49123b14d1e1ba837706f2088c00f82a70ac608929a2c08904ad4d0e03f809ea6831fb41d2532ba6564be46b9532b80ce4cac1ee533f86ea0de499ec5db012a095a996cdcd06ee0de4996855704494cee2e687a0a6734c9c6e653378ba20fb299ac0130ff14cb69968dcca66703c499791d7116d4cbe2bb932ea66314c406281c6a65f18b498a532d86ee0de43fc801304454cae1bb83790b4a018c1155329893e1094550532786ee0de48bb53258b861aaa991c01d01754c8690f931fa4d2064298ec58323dd4c6e26c910ca633020c2e883eea62f0cdc19e8c76a62b1a242448650a62718642f353118b0a436a987c3d702ad4c3631a8662a6170dd41bb9309821a1904153530784ba0b12982c5832607010c3fc53018f321efa97fc07f014145b62e6916ca5fb18b432852fb8c6a465297cc37706f24bde02b8222a5eb0db435d885ca55f07340ea92aea5e7117425d52578c7e495a978c6bb0dd54bbe152810f0c6a0b02976c1d309dd4bae09d8156a5d3023c042841aa5cf1dcc1d152e582f61b5427551b58e6e46d2064c7510d5d031e06380c9005947d63a891f4a3fb47f41c252e382c61aec18e489f86a245ca102c205113d4b8610190cea5bf19c409882e0a5bb140c0c952db8a062eb23e8c7d110b14b66858802d053a0bc296bc2a1065d447e27e84fb1a853afe0f6816509ee447c29f41898312062c75f52d5853a48ca969c14509754b463358694a59f05ac0d452cd8216041c0f252cba46604e41578158a59305bc1a581a8a58f1ae427c9166a58b0dd40b781e4a4e3034c3019270a58705bc19852c182e20fdc27652bf9a1a10e45574d2988723282562cd1f08722aea551caa31ac22b1421c8d2895472a8c21e843b1a492a8e560843715454af630780d50865482e067920aa54704c495152bb8faa1f8295cd12304d147ee0f991faa45b1b0c91652b5a56a2a6a95bc16f23054ad667d843d19fd4ace1248330a5631ae43755293a5260642957c0b903514ab60a284b8a55704ec25c51b58a7e46d437452a98fa22192953c39d073613a2952c16f03594a8e33882dea5430fe40bc84eca5370fc494d529f826219c48ba529d82ea079294dc7130e2e4a66276929783aa432294ad22f03254a4e3cc87d6a5231f543dc528f842a2292946c13b22894a2e0ea84ec82cf059c18e52898efe1fda3d9c76b0f654a1e3b087ee80ef06c484d81af00ee03a2924c1fb249101de01e807724c94a163698251066149661ba9258a50700f48c3802ca5030f04216520f8d92483a93fc7dd02ca1ae40e384a109a949f68bb927ba1560f8293cc13902b149de0bd832ea4eb1d2c8d45273905e2142938c3c5086549be1e083d8a4db20fc427526b8706064c934c7990fcd48363a5920ca4cf092412f45198e961462925c163249549960b5816d0059492e19d924aa4c718d48c052618e2a1c7437e525f8efe21e28b8c0b922e2) (ReplayFast.packedGroup 6 0x35d41e990bf1bd5107e2c6858b0833373c8e88dea87cf07cc3a28385220e42620f1d289074902767048db9013a078c6d88579006e0e943f690c7084a4c6c6e441e387263824228872b0e3214dc29a8539084a078c6e486230aea172c30c931b13b6347468a8803218e1db41d5876110de1e7468585af0bc6189422786490d0e1b648c586631e5d078e29985370a72334466a8dc1097a333a04ec1df03a236d404e8db107a6055a04ecdb903c614e429b8db523a236b410483931c1211442bc8037074a1fd46e485cb07ce1e7436c8625231636f4225809c87cf1fc487185790b961ad204ec06f1b72382401b8579074e1fb4863808107da1fdc3bf839f01321cac38c85330a6a188c20d86190a46027467c41e39b6a0f9c6d883d31ae20264704872b03c61c640e8853501d2372431180dd0c322ae21f3ce09010215e401b83a50fda431c20c83ee80df02640e881d907ce01bc6e281ab083d114629b85390b1a162c6d691d11b69107e6e58e090e3214cc3938dc10d561a2424084511a8213dc59844198b963722037c3e700de106467989b526fe1c6439385350d56107c6c384cf08d634ea6c3c5331cde120429e8d409b0735fc1e98e44883f14d473c8e6508ea107a4dac06f07ce1064679937f0a6614dc29a8d831cf239bc23589b49b07026470486891cca11d49d04cf3a6fe390a04ec17f0872027220cc06f07ce382438c87270d5610647178e411c6e1a242408451099e1dce9bf8e3288a314d469d44198e4e0f9c38c86ab00de38242bc803708a20e9c3f6875f1c2e106434586891c5233cc0a88d830462012c06e877299e738246798e5702a24c2c6c14cf38a6e14e470d91d11c9126d62678d37098234b2228c48b08fe39e220cc4191cc239e423f937f0a6a39bc20fc4cf1a75106601b85790a6614d424583a70fe6222469d8d4109ea1952037c3e700de4dfc7338e090e561c6429b85351cfa188c30c8cf319d61124671406f9cfe38249bf8e671cb6106471d8e7308de01ba20cc099073e10621f3c0991c1236ac6c3841f1c9a38ec20c80371c1215e49be8e6701020e4c29b85350a724d0466e8cdf199e26d41d3844f08a20f9c3f6875d0f4201241db9140a68300dc704937d1cce020439587190a6e39f49a084490c32188c67553418b9615e41f790c72681393620f80810e4238747268579006e4dc49b083a50fee1dfc050938b8a6614d427d850119e14d869be93611cd54dc623993709c9b4df404c87210a6607440ec85351c66133c9b88cf109fe140467b8b1106ce06ba70ec0990831107e9be8e531cb638bc23980990e421c642998535083e337c67084f509ee339c9c58b0c9b0f47ac04c841c80df02041c985370a724ecc03793ad1c9901be04c81e30a6e074429a853923a20f4c70e80e91b0e08240258231272200bc06e806f15521dc4228875ca76702640f185330a6e0744697849f1c9a0f4c07493b31b0d4e8626781e30a66074429a85391a0e34dc29e8425087239249d08aa89c8702640f185330a6e07447298e571cb611ac29e8d2f093e390c1e980e9276635ea9dac7610b5d4d8601b83a70fda1fdc3f890c70efe438c9b051418b12450472653618102172c1f7808126c1217e44a885ea767037455553b1893e4ebe29e8d2ea75b127c2128d04a757104c89443bd80a216441de51d78c56475c86c53a9a316156c3fc53a78ec64e96402931aa7473a2c34c53a187a603a29cfc157057205723b4c7690fe54e7600b8462880f14dc29a8539080e101401284698ad211a285bd0b70fed4e6e2998535166634f427b8d42a73314d429c9397812a176c2065255881e49529c4c6f50a414e1e36c8520a4ab14d429c8407080a00542ac87f8a26314dc29a9130a3af475c3294ab5818a4952550c5370a724e245508d15270e2ad29cac72b0e32188a9c9c8350fdd4e4629b85391a0a4e3e21c8aa6a71b10dc6684ab588722ad29c3c1e303a24e1a9c5c3670df92a860f1853703a214e421b843d270e2a829c4c1e30a6614dc0e885391a26354c21d8ab3270f01f407453858e860dfa9c1d2430dd14e060818468a6ff14dc29a937aa6fb18d48c5537b8206118a898c39d22614de6599937789ea2caa9b1c6d502f60cc2922c7390d72491298ac5cb0afa4d8a943c52b09fe193445a8e8b0d29460e1a69182a42f1d3c35945b1a50e16c22d9c68f045e16ca40fc1c9242d1e2e2bb93148ef71e2c3bd47c9903e1f229bac7250c454dc622384f126e14dce36484e6a6e3139c2678cdea6df1a242d7536d8bb6102a9b5c26d044d4da63bf887921e14d9e040809ea68b1474293932782e213ba439c00b10e54c6e04085cb07d94c2e2c59326a5a70b8c114526b8d961be285bc78f023139b609d84b49c271c7438a8dfd8cc21be26f8c68325a5375e1e7805907c5369e04085cb216e0fb26b4c24f02ee0caa627c4d92329300e39f838106d21a525e4d21f0f221f7a574c1eb24d5115e07d862f08ad2b8e0788112910f003c14c46fb8b9a17aa1b4c7e9113903e67368de31b1e2b8c5748ddf1bb6375c6018da70572384c2bf862d261603e46e893451c1a171c4434295911221d207ccddb0572384c985862d0afe377c39183750e360c5c6f880f91bfa194c44187c3052a0da40d186fb18ed0da66ef83171bb635a46e6837506f20dcc5e48c4f15e2))) (q (q (ReplayFast.packedGroup 6 0x509e8c4822a908b14044225425935a26444cc899511f625bc399864d0a6219aca09542383a60bc2a10c68b2105507e0f893b2a7530d2c15193a8a83b375c1ec54018606500244bc1eb067a225c1b49408a83705841995419839612da93bc2a324ed050617882ef0282089aa0bc7d7063948be282922ea82b083c10982eea8274bd435d833b2823228c374540f8a5e47cc35c883f10c550362ca85c4a5274b8c19d8163252539fe3058e7ea8170a8c19754098e66193434a5407873a0e64259540584260e743208570a8070a7c17853ad85f64eb2a00c29f24654ffe38b87250cb20c1435753fd8d8605a426a4703a16612e234dc28b0c851a5e34d87030d2d1dbe0b884668ecf1dbc3b353fb86721aec9fcc64d0dd14fde06b81e4a7eb07b451953f3888e13ba9edc4b927b612ca9f8c86d09dd4fbe27781d309754fb635c8165245f1ba49178190a5531aec9544bdd97c210e45ee53eb804a007c06b53e98d7646d29f3c29b21c94f960a282f4a6e314ec9b853e3826212a29f0c2a705814aa61b7867125524b7a9efc73709fe14fa9eec503067a21129edc13f08cd4f660e982f4a7af13b4273817510d94f568ca91648dcb1b943709030a7a705ec0b98466a7a3051417950d1a1a24b7a9e7c1eb036b0cf444b4197907e1f820cac195036a065a6fec71f0e2e37f28e1c16323854f362778520a7972e1c17d8b68a793295c52693c7886e29529e2c05f04514f0e02a84baa783143c37b53bf99fe1304675517981e245e29dec17b06654eee0318226a773327c21c8cc2a76f0e049dac3690d314ece3369286a75f42ac1ed510780623a7a422d099220e21129d6c66d0d314ea60b7832ea743217c34c45b18b620e92050c11b001e02829cec0f11b4d4e462ad855705c64b4c00f82a6a3af05ac087518b88fa475a888d18b222143a62be90e8a68319ec9a053518aee4d42891c1ef22454c4e01b83a4a50f1ccc94352f98aea4c4a96ec1ed25b94b2e18192ca836f13040db50f9a5f243e285dc379217543362be90cca1e315d4878533186e24cc288fc4f7223d47ce27d91f2917313ec45c48b58a5622d2887c371221d4bce33d92f2a5c70cec97152c18a224b0290fc1eb243d483e287920ea70f080488d52418a2249028b1c38f22c521fe105887e908b1d1442243598e9a0d62856c53521594de69bc938713120cdc48b538786720cf447b537992da26ac19d88f8a6e32e3421c8b92a6d701fc2e68244a6d315fc1d3536189b2102a9a0c56f0ada42cc01683c9097101de0fb8076a6770fd4067842ea55b1a0c956530b8b2a165c397529d8b364daa943c4c3250d4a261249362a4931434924525582e213aa927c1d3039606aa8c8c5d30819017602e81e4a31f03142fe8428a2470df489188a4a31b083c1cc85a52231386e2608e1aa28314ac2978d54a17f2fec05f8ac09d7f176c04a851b0a26102a73fc6070ae139f628483f12536151c0e481cd09da1c7c8644e738c6e198a733c7170e3e1bda72fc5352539396e0fc838c9c5311c424484871c523902726c1ed032139160f681929c8707ac9274e1b8e7a4b426dac42519ad369e31682969a3b14dc29a939d2751113e20c81d103b216a470d844f1a3a368403781111afe369c0d585a900de39cc0c3872b0e3214cc29c8b2d1636188c21b8b2e9b4f1cac38c85390b52495472b8db51ced34762278e1b26fa106439587190a7216a468e8da71b3a399c03792551afe394c7358db58c46109430c8d0a9b4f106422785a9093e4e545504d1d88323474235849f0a6614dc9d74d1d89e2113c9be853303a207642d48d9d00de061c0888d7f0356369a227ce1b26fa347420c9311089d36b62c29302889f276c39587190a6e14e42d48623089e399c72d8e7d1ab31864212849f1a29113e39587190b52188c29985391ab2113c6d68db51ca536b629b849f08d636b26acce430e561c642d486230a6614d473586190a7a3562721c5370a6a127c2358d2c9a3b386c98889db26fa106429a85390b52395c7398e65099e4e5473b8619084a347271dc30702b12e965d284c1174d38a69be8e329c3710641d985a907b137269bc8b2c9b8b1cf475f4db99a1634fc21c8aac9b6b14f430c84251a4536b630c8d309b4f14f45964d878492227a6bfd1911bf637d4244937d1c2d35ee24184771cc935d619b811a883314dc29c84189ae314cc29c8d4100fa4afa679c0f308e20462668c47d0ca12ae6181918c8f474dfc6d547718f461dc220fc5370a72107a4edc5350a72104489449b58ebe43da3bec20b0aea4cea227ce5f099e39aa037cdab1c2201bc704872b0e3214cc2278e0126fe37ec8c786230c3214f469f476589fa19262818d36889f4e646ea92551bce00dc2ba83a50b9a01fc01b844e8bc71d941d243bd884a0ef2227c5330a6a178a225d3b50fdd0276212886f218e4c6a037c06f013a38446f785cb0102112c704857526fe026439587190a6614d432486d91b4e17ac43b877d26ce02840bf851f0c46106c06e8425089e1ad61e98dea8c9301bc7088e090aea112c6f780810a6614d4290817f26d202822f1c7f70fe21dfc87180a10bd611460bf9386843b163402582310439113e2ba85330a6e35ec6bf80810b961864878886f10ee431c3be931b07de4d9c21c8d3f0892354a225cdef005e00dc7088e091bce) (ReplayFast.packedGroup 6 0x1564298852b1bda37cc6d4849121be00e43fb87f30fde1e3c3bf8849102210fc2838dff186e3644a958dd31bc206140504dd3807243a412c85cd1ba554ae30990c50dc2378412c8dd326d609841aa82888a0f14b4295850688831104409c4851bf1110606c85730881114e296852f0c56114a220c5310a56110440983a0aa53022c0165527811200b2283c6df0a0d5496042808b2191548e298852f171a0f045c855218a6214b42e583e887d702041f5551f90de43c2a8ec1030059516e1cb83ab28b5546e3aa8540852f18bc14b45b58d1e16d2884c51b2211546626e846708c6545e33d92aa87df172c1f7551587a2103ca1b45e58dc215ec2f2551386ee19e4397536d812a4db284ad0950455544633f84b8aa1f18f431c872eaa1b19ec397863d0975204e40987f0aa1718cc318872e9b4f18b407d8da70f921152a84d10d0da6176c19855078d7213e437355058b86188aa81cd57067231ea8f2c0c523c951ee19e947aaa0317f410b88a48ceb19d43398570a0571d4c1878356a03f407c8158479201153fe1859100a9fb0f048a294fb83b610ca86ac5c3242d396e9b390d526351aa635386a90df10d5e1ab8e5aa9f316ec2e09118a9ef0f0495e54f5804e102aa79c677097101d619e8ae880e701d40008072a9e31d442a054ef8b421cbaa76c125023e0de406881e502da48aaa75c20f04f553a62379020a9cf07bc1c1528f8f6e4a3aa72d38307054bbe2b6856f25de00b2a71c637054d4ed69da8384a9c30d5c1868e5aa8cb1f8c3ef87cf0fa6519416f54df83fe0e32404c71f0e26188a1aec1ff06ba45ea3b6c3630dfd16de2db85b9223116f608882c28b6f1c7c38985bf0c45113e2de85b7223111362278e08823b080408bc751219d001608e8005022d00461ca83ed10121db4008844d0f392b3619c8acca9b30e64a6c52d7812a4cf496b802ca9932bec626833b194550ee5678b8b06762db25a4c33916913206640943aa88315f498941b789e606da127c24f299150d639e9440a80f1ceca1a46c58d8a501aa01c67d280549de36a9276a9bb1d4497054018cfa50029d4c6cf27514f4634193d0a77716949dd52f3827e4bca960c6d125814ade1a992b6a4ff14b493f51718a3645c29e1c05927852d865b08c2529ba324a612c2f905fe3092a6ec2fd1815536e01c9314a9b316742b854d78e7a14faa6ad0e70741534e1178f48a9a3084412f4b6f96de2b42630cc9118c20cdc58a4b6f96de0cdc5bd4611829607922cac5950c21533e3db910ea99b0f049564f2f91763c54243846d1e5d532e02b9492936b26d43f654c982ee515aa5ad4b51729531e1b191ac96cb0bec5b254c59d0a062ca5454c3830a3c2aa58d4b129830be417f8c42a97f0cdc62f54a7a94e3a9a2cfc59f044952f61249456a9772d7419b8acaa8ff51fc5c354b995a60cdc5b84fdf8b9617347ef4b61972e2dec17d8b60a96f3e0c755822d1e9952d65c98437171945ae8a4916b26d552cea518eaaa963331417e8c14a95f2e145b382fb177d52b60f981ed159d4cde0419336a95708b47a754a99d9a08c476054a79f8608c47a44fb39f663c2423e8fc6a94b3eb41188f44a9473d341188fc8a94303cc23d91b0a93f1c7c38b86f88f6322243d8549d858a0b8c161549b8df24c4437e5499a92e3aa474a822f1d35525ea4b8233045a3d2aa4bcf3d04623e02a4ac57d0af23f22a49c59f044d5246287817c9d3f3e747a082311d3d523e444948d8c56194aa45ce9d1f2608c479f547f96ea0cdc56b53cb8cc24f2a6fec71f0e2e1be46fe93cb8cb646e2842c33728fd41fe9e58bc2a0ef2e1456a833716e541b67ad82311e71419e857815c9d7711b42428ebaa0c341dc833906d08de418283bd07708da121483f5077a10a11e483b5153807212448a954518c825142a44c2bd0dea0b02a43c57d02bd52163308586a907064493491fea90313dc66f547f82c62ba2a30c73f28c20e12a3ed2cd08c551ee0b284f71c9951e63a18384a8ef19b416e46ad8cba1ab2a3ac65d0d5d51ce0e581db01d1129e33584a6a8e30e641cb83da9903320419c833d15e532066408337168951be058841aa8db1ae40b284fd09a9321e1b1871f0e2e1be4a26865b0c192bde6438339067a2bda643cb4b066e321a9f0d3e1058951ae1b39112a7e705849f9546994622a3aa33c1d303b6025c857543f8e5a1cac2ea8257287e02340f25465837a0c72a31c64d098613fc8da546186d21a5aa2fc7d525c551761b3871f0e2e146c37e4a31946228cc19d8a70a8b746ac2b854418e7e51025f4c0c1017e2fa2a2cc03b017528c619c833d1461515e1a48330a8ab29cc19c8a9ca8a71c7ca03944d237151460868466a89f049c8c253e186924f82a11c29b28460cbaa26c3631bf9512e21e8c90a8930d748a84a6b8cd629aaa23c019004e02eaa22c3c500c94c8e0099322a8871734874412386c2048c0d453ef8e3e1c949f754418e66331a5e6c337179950fe0489432a87b1cfc1c0543b9606315419d8cc695db0ce45764c6d866e31b2a1cc59d079d4aa629792a8a86f032c21754358e7a1cfc66153b78e7e4edaa19c5d504ad50c66658b050676315aa03c3630cb646b2381d4070e0550be00e8256a85b324464784371911509e396871f0e561c5ca13542b8ba61022a14c087010a07929b8d3711495)) (q (ReplayFast.packedGroup 6 0x2124050852f0a560fac2298589072e14bc295881d9a5e11644f592ec88a714bc295804d09920fac70a8453103a0f446b7cdf91a5d2076297852b07c216261e08d2e88a714c429783d307ae4af47278e6908a620743fd83b921ee16249128e1e87d7132470a83eb1ade0f5c99a43eb9c2a0284424804d186e0fac2648d851b120f44216842f0e4a076c06780d3228a01341cb8849014214bc2958a091cfe117c01683ad19d1362673a84891b8d361661b83970a5e14ac02281030ff2361494583c1078a282401686cd25413616081852f0a56143c6be886d1aae18e4326914106221ac435783d11b031c5c2164d7d87824a34392842c9adf38540508849009a30dc264852f0a56361494b90db23de35bc6c0846f1cd236246be4d81809a1324297852b1cea36046c4c3d12a2a03746fc8ab2986f0fc43fc8045186e364426c8d859b0a122423e8e629b0b36fc2378dba9adf366c2378d9e87d70e5c0268849014214bc29585630ace0f0c30592ed085a0fa61f88ce8809b54e471a8d8907a214c429580a1099221242978d1313ae27648d58e391a12385429686cd2a7e11642b885c707d2391c6c0804d1ca90fa6298852b0142212470a8e35235634246c4848107d235bc6d18d8487d314c429580a1099221242978d1313ae276471a8e391a12385424484810d9a54fc22c85710b8e36241e8852d07d63964725804d809a0eec3fe880507d10fae29880a10a5e212470a8e351c7246ac6c483d121b6368c6c68db31b6e0fac02690c30775368e295853123de143ca418d269b1314c429580a1099246ac71a8e391a12385473a8d891cba120473d90db1b463a0406e802f1cb554fe27781d3096a0f4499ace7508de39a271cc5310a5638e46844e7182ea00b271cce35235614c429589d913ae14bc68988490992028470a8e711cea0f8423783c9078e38e47344e71814238d4298852b13b2275c2978d131092385473884592a7215c471c83f7266954e6297852b0a6247246894e719c6a0f44298852b0a5e39b46894e3988b6116426c8571080600b40228c371b2138d629585311092385468495391c6338d4242848108de38e426c8e309c6b38d423c848b1cc6136473855398a6214ac70a91ab1a1254e4a9f8d270c9a3494aa5c31102b554fe298852b014221248d583e307b616642978d1313b2275ca9f84590ae25516a7d8cd4aa7314c429589d923560f6c1f1859913ae02842978d13109254fc2578e150d9a55140bc84ed2906349ca9c95498e8e551e18886aea90713c408885310a5634242978d13038206ec3268d250b86348c09383111642447464e833d29055516298852b13b246ac1ed89d70a5e344c424953f08b60f24a0c553f8a6214ac70a80a1109246ac1f183db0b3214bc68983c91a12275c4ec86cd1b5e13bc0bc8175283304a401651ab9c2a02842648849283214c42958d09284e0f548d55427a84e39d28d5c5310a5634242978d130276385405084c9109250641ec852f0a5614c468984b929e646ac38e8d250c9a349ca9cd4c70b8953ee1fb850f082d5066298852b0a5e344c1e983d7007e39d468487f9090239ec2878d27027653cc3268d24a5db39fc216843307fa076ca8885709bcb4bb425b4c3f83aa10ac27748498a6214b4297852b187e37946a58d1b109237e625a84b303b61c942194de58a5a14bc6f28df90a5e14b493a8de51aa2551470a4de5a4ea30fc70a953929f650641e08de4a833045c33b9418aa7349d461f8e152a7212dc25981cb022e0f04a9f55398a6214b438a8725219e0734a9c90c91a0d54e661f8715219e072c25a83990a82468433f86770cf649d405095391c29550e9348380a9eb53d42b855398a5a54fc29289e72a7130fe296852f187e550caa392751aa1551e61f852f0a5a550c70a91a90ea2353caa2c64d1a59550e61f8e1529f60f04aa1811d2a7d550e93a8c3ea9f7080408b90cf0e2a1c5c3a584b929f654faaa0c3c30c1610caa9fc5310a5a37946835427890a38f261fc52b0a5a34dc295852d01423854678852b0a5a14c468d8849257a2fe42978d4b255a30fc509839d267654ec0ed90b3028610cc1d6942707b600f45db953d842e3c42a9dd511228a1c9433d842d2a730fcc2b84daf9b5e38c42488dba9b5f11e46d75537885a10bc392953583b612eaa99c42d085e1c7c0ea84eeaa6314bc295928b2a5f143c6744daf88fa36ba945c42d085e1c7c945529789ce13a438f9296a47305ec91c552d8a5a14ac69b552b8a5e14ac697552199da33bc3268cdc9bcb14c42968de4a7df4fbc21646cd8d9a1b442b84dff8c0643226fcc11d1a9d37ce2cb867b0ae137b666d864d19b1379668f864d1a41378613693ba9ba709fc9dd4dc38dbe17a26d4c03f0ff135be6c084891add36466e184891ce130de240848f1b7d2126298852d0a5e14ac6a583c11a35206e3a592e0902b204440144c989923852050ce1509920282409c74f0c45141e2a885ae899314c42958e0f0c3210fc40a88390a5e14ac2648df8814302842c18e06814302846f244c98d121322220c52f19b90fae298852d07d5028670a857301421fb440983a08143206c050847908a5028670790c72a42156c2b980a108820e8428387f28883121424584408a0f212441c852f0a56131428384419ce2398c6278e548143383c86395210882) (q (ReplayFast.packedGroup 6 0x354459a8c8d19de4854278850d0cc62c3c2c28581175f0cf46d983d905fe548a59acd5107d239f406587510a5e33b21f4c0cb18f21d645d78b35061214b429783e905ee30ea63cc0cb0a5a14ac2978c78975f032c296852f0a562ebc63cc30f1a952ebe59a852f01961d542968d511a9a1d646588d4f009a31e42c08e810b5a2eba6a8c30f0195353e02686450e1e06ec38286191b0931e6065874b166a1a1c1848663009930ee38a813b04024f540ac4b3581960c3c296852f0a56352c3a88d4e8407080c2a1430981960c243ac874b0ea236bc02686370e2a1914385852d03761c142978da91aa232c46a7921509e22cd46d982f705f648cc61d4b358a5a14bc19a833d06722cd484b8c789b671ba4921943c861314ac6d7852d01961c5438b804d0c6a14bc6a583c1061136be6d980cb0e261c5c0268635187e0fc46d784eb03aa10cc297852b078233a26d9c0cb0e26013431a8daf09d607242a14daf8196013438987170c6a30fc1f8852f0a5636a46d78ce8987f10b461f90c89b5f36a4065804d0de213c429787550eb239f42868cef19d60134322870b03761c142978b0f191a0cf41c1924322cd36a6065804d0c6a367e38a9164861354d421940cb809a367c184863501960f04a9b40cba352032c296852b1b5234da40ec25b26c50c266cf804d061216142c0926e8613367c6d7881d2352032c294852b13d60c2240ec39d07360e649f743099cfe0c2497686cd0ae20ff486481e1103a1cba6d7d1a9019654b26d4c3f12352032c2958ce09b3f46a4065952a9ad71b342b883fd09d930f6285854087d332c417f8bae879b0bec44b40cba352032c34383cd009a14b4297852b1a960fa461e8d6b166e18cc331858519d20fc420b46338c6618d492a4d6b8a5e14ac6ab85290a0a35ac6cf86032a1612ec3314d9f8a5e14ac2968d4b0e1607040dd8d5319d2355c32283f1240e4a5c63d86350676198c6cf85851c3930f61e6852f0a560fa46ab852d1a960134322870b038206ec61e85850b0245346a98ce91b4713c41f8851108362cdc04c8d9f066a0cec63d8d9182f648e42328d909b3f4a548b34c3d89e2032c343804d07d20f34297852b1aae14b46a586450e16198c319863519d20fc4904851109de48e45fb8b3703aa31ec8f6833b1aa6459c45488a328021f3c3db8c3d21222ec21f4c52d0a5614bc1e68d4b07d254bc296852b0a5e352c36486fc87d314b4295852f1a961b2402686f507d24f5c31a92969b3705ec6c8c6d5065d0fae18994de819746a429783cd0a560fac59b9141009a19741888d570a0a3644065833d29be32ca065c3cd23524504295852f07d62cdc026865d1aae14146c88a0b0cb2282432f8e7f062214b46a586450e161c143748e2b115a149c3f483f121920734065838d1566539c6594d918a5e14ac026865d1aae19143858705066a1ba445687e9243e0d5465943eba35214ac1e6852f22822824505852d1a96013432f86591cfe0faa6c6c8ad08831fa41c143eb9412282c67483f1248210b41e186cc879b11040e681db079a0fac867852d0a56356c6c4c67722890fae1e6844103b6073402686450e1e14b40dd87050a561a1c1f58a1514260f046c491452a7637e4318884925f6198c2d4815906b20bdc6c28cba90930f646d483e08977160431143eb8882073486743cd88820f3435484bb1092207421683fd0cfe013429583eb1b1316142c083d89b0b0e1461bc3690d2521261e68441097637e440ec71d095e30fa25dc1e103b614a439783c10976138c21646a9879a0fc4940469b90de43b22c4c55f0ade198a264c5810cc5114e31a916488830f341e0843287d70e6c31a84d90ae215044e143cd8e4a4a32050c459096d013602691a9009a4854424804d014214c42848ccf1092013428480a10e961d4470a85311bd90286050830f8e2e1c54a7e43098ac6159c1e692ec8143013442485310a5e028418487511a2e39f46764309a3520132050c04d1092028470a85310a5e0c24187864d08821504867850b039a34641f590c888833854187864d009a2124298852f0e96346473e8cee87d730dc718430f8a6214bc6828849009a39f422043098d0e01344248e150a5e1c5c2a085090a165482026c8490992028470a852f0a5601341f58453284e38c42c4839d0d360f041e18a0908ca1b3440e90c91cfe117c1848d550c9a355c674850f1ccd0c261e0852f0a56180c38b87251c6210c45fb8a0907aa0f143578bb127760c3c7888217187a0bd418481cb051248dc89a430f8a5e14ac5fb8bb127fe0c3c15a8c3d196649dc10b86a92a0638626b7c3130511207640e804d019e14bc295869b078228242c4839d078a040ca0c481d83b60734229869b1c2a13241f5942707aa055a34dc589073a013470a884907d6114c71884310992509c05085290a5e14ac1ed928b085a10bc26e87250e5a07340ed80cf228a54c45048bf71aae39fc326845f22824a0c9ff8bb123c654f461e45899c2a21241f584531c620134a998e1510920fac2298e31009a4a5c2788daf02220284297852b07320f041e18a090d9a30fc9938b370d3654bc6ab4453809a14bc295858908a51a6e297852b141206ec91c90c918f61c9473f869b2525114e229804d0a5e14ac6b74453809a2124050852f0a560e7440e804d0a5e14ac2c443eb809a) (ReplayFast.packedGroup 6 0x2e40d74e0f882a47ba703c56908cd37e629b925a9bdb495c1534de984e6089a6f2c349251100f601e951c9b8f14fc24d8825109d36fe39c816509fa2ba26ddc6cf281536de365915086af1d4c1ab4daf83a606a26d4c7a70475368e17f91029b0b26344c5802c852f03ec14b4d518e4a532c1794d4f8b120afa6a6d45125f60afa6a5c57d0af215fc8444d218ac215642e24d1fa08210948234d198aca15742e24d118ace157c2e24c7986c2097a61ec21129d530b686b90aa98134ab49dd93d0975f0a741764b1fa4ca06a258ec33b1895203e32e95488ef72c34673850319c11d761d091db26a11c2e92f92fe8e0b082c03f875c8c631dec08c4543887a2e7225dc0391df90fa6208804301750eee0ba810e83f7140c0f691b4838305c40fd850d035906ee15d82b702b1032e15890e4809b0eec02681c1101e06ec28480ca837714a42c285430a8207243a8930d0975032e1dd880f187a14a402681c10b0a44e4065870b0a6206ec382852f07d2326458e8c2d0c610fa602681c10b0a0eec40787f9002a032c60490cf07d21c5438985690c6a10246f2480f877649d40e0804d0b0a2ebc296853101960eec2978d11101e1fe401f91eb18761492407c5150402433c08b871508a6198a0e0c3bb2272032c02686450e1614c429681c103761c14297880f1a22326c5d784f118f2348410081171a3e341c68c8517163e0cf49178db31a47044417b8d1b8276469a68cc0cb0a6214b46694c798776032c298852d0a2a334a5d7d2150775203e1dd820118f201344078581077614a489c80cb0c8a1c2c29881bb0e0a150c08b84f10a12322466d8baf19b131e61dd8c3d019614c460485430a122c2a604c2010775203e1dd8c3d0a5244e4065804d0e1614c40dd87050a5e203c6048c99185a2c7261ec50d243130b668c8d050c8a141419e811d1a2e50046d982fb18513026691804c901f0eec026863184020fa2294c74b187912ee27587130a810fa68678543022e1bc433143bb819614c4296852f0a56346c68989d713b218c41e483e907aa0eec0bc812922c10eee298852b01960eec2978d130c620f1c1f4813b097612dc4eb89d91be614b468d86cd185a13ba25dc52f0a5614c40658d13009a0eec31883c707d20f444ec89d70a5a346c31a85710976551433144bb8a5e14ac29880cb1a2601341dd880f0c620f1c1f483d116420f542968d1b13b2275c366852903821c14353911d223632740e790d319aa174ca7d84170836349c278809900e90fa6297852b0a62032c68984bb0cee013422985310a56032c684852f1a2612ec33b83bb0a5a346c4ec89d70c620f1c36683c9101e2c8402686450e1607040dd87051812044463c83e3008a05e432e831105660aec693911d07d131e60888d09164227644eb8645007a05440bc86b30cba0acc15d875307d2349a604c52f0a5614c40658d130a5a346c25d867722ca116c4eb8631078e0eec4ec85710d9a0f244078b21009a191438587051812552c03d802d080613b4278865d0622349c3598753193a487c19e9382981305e403d9160897718c4297852b0a62032c68983c913b2275c2968d1b097607240bc807b02524baa25dc5310a56032c1dd852d1a3627644eb852f1a2618c41e386cd009a302427584bb0a1e31e43314c098a6214ac06583bb0a5a346c4ec89d70a5e344c31883c70d9a013431a8571181213b4616c3f719a9302602683bb0c6a198c2958531019614b468d850f19a905e60bc8e708e1f00eca9446318a56032c298852f1a260134387863125551c3e29580cb0a620eec2978d130a5a346c026870f02764aaca7987150cc6302438e87f90a1e0d8c37e4c098a5614c41d68cd48e1f14ac0658531077614bc689804d0c8a1c3c0dd870507b24ab42d48c2d027653cc5ce8d250cc60bf43498359113a302464e4d238c6a31e63189164901f14ac06585310a5a346c407851119a930fe33b92aa987704ec59ac1f502ad203e02680cb0a6214b42958d1b0a5e344c1dd880f13ae18cc4ec92c1239215c2407c80f07764c0c026880f23d614c429580cb0a5a346c40ec1711039203e06585310a5633544078420903b07d40d5480f817212ee298852b019633521ddce0f009a16041dd86191c0d0eee40e80cb0a6214b42958d1b009a161459a8cd507f210844ec89d70a5e344c691843f101e20443af8871187602d425d925508b600b402483c9077637a225dc7130e3e12ea61dc5310a56348c61d8285193930ee29585311642161466a8421013217a4295853103821c1419e8ae90a0a342259ac04d019614c4296852b1a36191438581bb0e0a13c466a85110a1e2c8459a8d27193a0cf4a724b35819614c4295804d0b02161440e82851a4614b468d84d91a12383c30c8e691c7a11b473a481d809a161406585310a5a14ac68d86450e1607040dd870519aa105c20d851109e2143c04c8b211a4e0c2419a833b103a319a184d2950dd1032e065830f06110fa6917832f19010c261f4830901961c5c389804d18762cd494d83f10de2432461f8663039a076c93186a502b12cd62978b350a5633a261dcb350a5e14ac065804d0b0a1c140dd81c10e160fa467487130c8a4a6c1f8924109e21bc420d8b371aae02646d18d530eae01d46594b3587d239f406587590e961d44184804d0c8a1c2c0dd87050a5e))))) (q (q (q (ReplayFast.packedGroup 6 0xe644fe89ef07b20f6c2e1807d13ee10f44714d859c9a27f470c8023066e0cf44bc8d851409393625e8a211c32008c19b833d130636145124df1941e277c5054d858d9634663a3865d0df1277e1cb8399136726944ea843707b2170c50649ad872e0e742388487206d26a61cb8399073a40dc24f9034934b0e641cd89a5286e23924d2c43d2a5a28324d0d31f29cd26761b5927f0fce487a4cac1eb02ca06424afc7df06f912ee35c87390dd100ae4ca802b07320e7415794fd13ca3d9c24f8f68805712ec015895f0581266695d92e292bf265419a82f707320e7418683110606008c4fe895f0e7e19b41bf87e30f9e0b7c951812b096a2792015c99506c60aa42b6802b13320e641cd839d1be204e44f28159039207f410081f511c627bc290843d098213bc4fb89fd0b8645a24ccc349054d12ee4ca82bb05620e5c7b2899909763bf46799159074526661ce8f68932b0e744ca846d090e266415d82b11e3126664ca848508da0e5c1ce8f2f055e3fda4cac397073a265479782af072e0e747f9846f1fe926561cb839d05760ac478b84711fe526460ec872e931b19e417747c581f60c5c14c87c522bd237621d90ee90eb1094989880126351a6ea4788748a9705bc19543eba18a1a6a115c51b137100261cb839907b20e647d1839b1f5610944c6800901b208ac4d980b11d9200dc040809f0ef21dfc86387f70a960fb2004c3991f460e6c7d58425131a0fac46e89910c263efc2be85cb0bce21bc43b90c70fea00241d2499187323e8c1cd8fab084a277c4ec811d1a310fae1cc839b086a54b42168717051234641aa83ea931b0e5c7cd496f8b860f624aac2311e8d24ee2be888e91f717d42f988d5927e10d44d9484f8afa179c873888e8fab1c7438986ae8f271d1ca3a45ef9e6611ec83c45658e3a1be2057c0af0841008e01182c980fa51c2115c399073650da011c8d5045626b4011801b005600a46c285650a2a0b222b2c023003600ac01494ff1b090b264d0843d08722694a968990845726342b289a50592268411588fb072e0e6ca96899108722354057841a8acb0b244d0856507320e6c21b952a8acb10f446a42c9845623ec90d898c84570e5c1cd898d045607a4a3788d48457159411589a90e6639344c685ef29f624ec1b89515109e26844b788630faa4b8c145886502c60b241cd839d0f2604ac8038999026225544ca899d0a12139c38e91cf05e92656a7d893b06e208ac4d495150e6639344c685ef109e26844b788650aca058c1648793132a401c18a817f0db213f4a124995909e268480389990aca0cec11589a9131a39f44ce84fd282226524b7c52d0a62267473e89908acb159411589a90e6617bca7d893b06e254541ce839b12de48e44ce940f1329401e09595269e27229c8a74e4d87360e7435d94de909f17bc11589a90e665454a7d893b06e20e6c1ce852b03da140c427853f109a215443092f529bd17bea7d893b07320e6c2f785fd085a2642427c4c10acb53f44cc42c9a9f624ec1cc839b017e0314a9588d4845704744d0850303da1cdca7d8023072e15941cd839d132a54bc91c896f02c60cec35d9531133212f429f91b5109a213c3e9879725c63934145811108fa12448e68311200e08ac4aa82c91e2554c61ce8e74aa5f265408e89a1073a26749368e75133149b628181ed0e6e12f48f9926d0a7d54b61cc839b290554aea1b8990a9f709fca7d552985d208a2a93c399073a12d2a91c1c907190d7e0fc835f22f553ee13e94fa93bf10e421e89deaa430e6c1ce9372aa3b5474282850313dd547648284ff121d54561cc839d0cda19ac4aa8df11331540e14d82bea9f70a04a7d54ff872e0e6c20b450d8a1a5252a7ec399073a39b2a7dc4351322269421d88d4a9e70cec97854eb872e0e64a72cd1907b110d63078434a9bf25bc35c9239133910d61cc839b01aa10d283ad07520ca11e4841549582e24a9aa41c60308591c0606a8700a87b07d409381aca8231ae48f987330c9a20f4a0854318c7a1182185c30b24f14b160fa92c4a84f141458954198672518aa05c65f0d614ffe18391b6a7ef0ce497853efa7ba28ba9f2d42927ed4f565c48b7706722f1a99ac36103614bfe5978cab1a7e4f746a352ed8e26190a642c4d90a412d262188c2c95eb50c45a48af5067a32125a4c33716914b5e5cf843917794b061b082c2a52f043486b52959f363ec423d8f06a5274cf41a492d6a50718d42335281811a023c2ee526f8e4a1c5c3594401819e1002935d4951f3e15d47ce525b9f7a1a2c7e04bb5898612f45da5241827e12da917c74d24d54036803846f20193c9e79384811e4948661088059073200eca93520789b2148a3e4c7c90531479e64784c3191546ae64784c11919454673982bc88bb0e641e3813f08b94506316829888bb12dc22e85708b6315e42c685b0a26b3e043448f84a12f292417d8a44a11309849dd4887862e221c123440188024322820d337217221fa2a5c54b07493a06855827a9cf7180ca1c4e75827639c633b84b69cd3092413d4e6782724f12731d1e70009397634193e49cb31364a284c2d985a474272ac26126d5393e2eb84df0815392ea8784669c8f18d471ec4d908cd38e633c94fe9c6b12fc34c4e3185364732715c337240138760b1833b032538663a983ea9c2b06b498881a8835f) (ReplayFast.packedGroup 6 0x1d0c47489370d76273c1644a05915a1fa490f454b89fa12ea1a7c21304220d3c2a549cb86c6084450289cb04bd281e05c94d0940b0d2c14449fd842227de056825e93df084412f80b912790d2e109820f06964ffc49a434b8d2a0c3448c894d06960bf4142894b1a2216b41aa900086970c3419a834b126e084c15f8359129e0cec479902b0b110d2e109821106820cac0e4832d0e260d2a474c17b11d1279628181ed0222084415a830d127206d43f38799005251ec49b93631289277e1098211069a46fa4ecc3f1253127568fb894f139f14144a149cb816209fc49e49c992a238ac47a49bd8c1209ea4dcc71d0e2a0d04a91832e9367183ca1549a999f6336421b8cfe9307296452884c114a925f6004874f0b863f624bcc1a312cb022c91848bba3762e920d5c1cd03aa0ec484681aa8bdf3c5445d8f2f0bdd252639c938306fd24fe12e81ac925702ec918803b25d5245601990e8921f1214237905e9213120423f846b20c5241627d85050a02357247fc1ed03d607a454448e98426084436a833291c707ac0f488d091b3180c46ac74f2a0920b6a2394d0904b13bc27486c90a4d207e00481db019e034c0ae803d02b11ee6187914c8d5b207c0d4469586aa386200dcf77084a3de2004c01b001115b63a79324872f19c41cb455d8e8e1ab2286c33d234512a61b581651791128e41287b8888311240dec4a9037a477221ac66d05f61a521cec1a305850e6e35d81f328310e6639f88b10882211a1cbc44927c50d2e186838c85934e0c90f422b86920a6c15e41a785fe4f72015c34b254900a619d882c803753f400d81a729e200ac01489ef04562894a8e8397143a23541cc873503920b249538a14872f3d940d3422b8056006c0d394f113de00a4487822b072e0e74a908a15089213ec82f84850cba41ea1ccc01b034e53c401588d513de00a4487822b07360e74a8e88ff0e6a0c441648a15254e139c0e987d5037626a4236904c859300ac00d81a729e22364014890f04560e641ce8449281e128c83741a780364854015893f045500ae11584bd0a762412014c01b072e0e74a4a802923ea00ac50389e5141613cc09380af9e563c94238905e8057049c00d91f5292a0e5c1ce802b097a3cac50a84491e42120c82f402b803647d44f783971eca27dc4dc843d015e238a014c01b005225f4093802b242a27ba015c97d003615b42ae8397073a12fc7978a210a8a198a014c9791416486c4de402388d63c8200dc90929fa006c01589150a1a287449f8099072e0e641cd892b059223a4011890f03d20f6c033843b13b210d42178949239e02f471c80e112ca533c3c0402391aa2364297839b073a069c0ce80291c32259401186710e8607bc17c83850fc61f7c3e7885d25461adc1459327065e285436189828a1b2454a7e801b097a27dca7e850d003525be12e8e18922b0e5c1cc896f121253f400d893f29fa25f400d4909a43a0474a7548e5867a36fa00dc01b14162424472843d141a54b421c89d4921300ac1cb839901ca0f6a00dc01b1b0900a60d181a10615006e48a802b0052006c4e482c91212146428a80ba921300ac04c8029003626cc508890901760cf42848dbf140d272608e8915922a282a4e2d00d090a11b481247c58c5e1f124e0c1f5035226960e9815892fb12f426089fc92f327942618a0e92e7132c4acd393074524fe78d8a2091ff0cd419e8df091f704c43c848d986d60dc4a7d8948805725e401548d58be617d44ec843512911436164843d097a238a015c02b12fa271425e89b8805725e449f8979137249d44be8979243a273c015828b059223644e488fb0e6a14344e086b90a5e13c425f852513963ccc8e68daf12b20cd433891c522cd143646a852f07360e7491c850d12e626e447f836d02c61aec25f81e91396473494f895891ab030405f88d4927f0dac1b894fb127d25f6a7e822b8456282c1cc839b243a283416488e5087627546c091a892f30e5c1cd841a922b26944ea947100fa10e4472422b93ca130c4ef8a0e805700aca7e8a2d0456242448a8a1112f226cc815802306723bf44be49b393ca283c2618a0b0a2e26f24bcc9e5122a28442b6855d072e0e744bc8a0f0cc619344d6d05308da40f24bcc397073226f428b89b3141524564f281270a32282c2618a0f072e0e7432e8f2e845728b40158915045628144bc89ad120b3d9c726422b9ed212f411589049ed3243c28d89c492f325e47b484bd097e28827b4c9791ece27f2502ca25097a28124bcce1900460ce47b484bd12f224127b4c90f13063bf60fa8efc92f307d44bc4f67898227ba7b2c397073225ba48ac915097e241428b89b8922b047448a4daf84020c440938daf234d3cce1cb839d024e3c5248ac9150a2e272a4bcce1900460ce44bc8efd824e4b22516cefd145a1a1c1cb8399243a539277eca2d1dfa130478dc4bf13dd3bf651694fd00563bf450584c313c93bf677e927514213bf64f289ad067a361689c8022945b53f46c28a2d023a283a6f8ce19004526b61cb839d135a37c481b8fef1e3611bc159903c945b36140158efd1e2e080408e8023067a28b43a590ce9e3b1f7ca3c4f1984920a2278bc30d22a93bf66c2802b135237c408e89fc9be30e7477e4d85a9fa00ac1ce8df11b0a26a47268efd935a11b42428ff11e3a0acc8294e4d872e)) (q (ReplayFast.packedGroup 6 0x97c001820f05ae254c10b8fd51fae104c4c548df8f320c6c03a817f26f215244a282111296237c4cf494b8f3208444a5898111bf237c96e494b91ba140c28289ea928f19ac42e4945863601d40bf9379243a25144a18920928b20b44a1c00304c208449ae825e905b157c1078567042220b412f80e5291624e6a6e85c4926f14144c948e98c9a3e5a2a0c75511ba13c42a048dd8e72058c10888dc8a930c6c03a817f26f226242a48163063626ac10888e914461d1446e48e98a9224d41438163063626ac10888e8926b000c18d891984c223ce90e828887d70fac20448efa43a28a2474ca290e86237646f8ae88a9313c490a8a2309ee28644e6854913c61ade21c843711de0a1c514454987e214f482340758636084c10888e9065a0cac47986b70e2605840e4816f00ea26ac499896b1432245c17c81eb1232152446e84d68a93211c3f4910328f2288c2a48a289233000c03a893311e625ac10b821304220cac0b7891711d228640e4832d0e260c542af820f07ca097c46e89411e92250c862886f219a3d0470793110585237627884f70a8e288a2b5c20f1e7d01d61098211065605bc0e48161065a1c4c479831b000601d449b8939042e237447c82f929a215ac1098211065a1c7c195816f063623e439c83e511d2075448c8945000624d41c287df0f6e47948648900926b07bc49a88c4928b083c7a4456b800623a44858217128e15ac4a24947841e3d124a2c547121a13d442581972421246648c890a9287083c1088f3922be3d1246ec0030636084c108832b02de01d449b88f31272085c46e8941841e3d3246ec8e906360cf44cd84fd0dc2237449ec20f04223ce246ec31b0422097c4748315041e3d247a793111e8215f42b58f4522be262c45390c528de21bc46e88d08ad700242b7855f0ad6159c20994f49273254c19e88f4926f247c19e88f080eb0c6c001893700ea085c49c493784260844195816f11e623a44a98961126e23d203ac31b00ea24e61098211065605bc474891f124e23c449bc8df1b7d01d618d831511d2084c108832b02de083c7e78161000601d447c890b0e720be41bf87e70fbe1f743db91e51232229c908491989f2240a03ac8e900ea141427e89e680eb0c6c474821304220cac12f809902c224644cd873900e924661078fd7063623a41098211065605bc12f8919013205840c988e3126b02c42924919813236fc108821306560754196871f00061e543db883d23ca44fc4c783e5219123ce109820f04220cb4195871d27b123ae0e5838c91bf026412f48db8426083c9ff48c984223d5218dce19063522f60ff917a91630be48db89628f3f08b47a3431b84260c341ac8d4e85af0c0c16ac213041e46da0dac31b05aa0b5c8ba400380060a040da47598e92188a2f8c90d066e2602146c8d1119a0cdc46241b58be206d4001828d0eb21e7c4eb843b11cd1e7e21e843711b51d660da8003051a23ac4ee8439143517c613f80028a2f17c45098517121917c62f8890b09e6240a2f8c4f70a02279a28bc4fb13d506d6001827f03690b260f79478836b0b2428b80b9042646a43898211041e000c38b827b03aa0ccc3ac874b0369145e2f8821323521c4c108820f00061c5c13d81d506661d643a582c90a2e06d69bc81b48a2f145c84d45f18592486c19a81b5842646a43898211041e000c38b827b03aa0ccc3a887590e961cc4140828d0b1217c43cf81b513e610ec4e9479f920210ec48841b580060a0414681b5145210ec4f141b580060b241468505036a1e7c21d898e8f3f141490087e110f61e7c21d89e08f3f4fec3268fc7097614244bf45f191d6234446288ef11be23b446692010a0a490c9fd45cf89f622c20dad37900060a044d18911145206d44c243eb8a1210321a7d4a91d0d0d2e19c94e68593000c13f88d7059248744e342c980060a3421d89ae851b03543078c3c80070a344a3921d00050a3614689ef11e6000c1a5893904221d14164894f13be1d2449b825f0132421427884f70dfa1b244a242c9869624e43a2828d13de23cc19e8503059224dc47489451b7e0264a6842c9851a0d2c49c89ef11e6534404c9084851b0a341b1894e836b1aec0b1873903d6487c84292470fbe1f843e9887b036a0c7a146c9ef069224dc35d88f302c60d2c49c873900060cd40f58613243e1f9c3ef87e10f321f4c43d831f139e390c92381b5a2760fac9b540039396253c1a58939069e23cc19e81eb0592252c1098943036a1f9c3cc800305860afc08889e5128e0a3449b88e9128a13f44ca428d869624e48e384fd127a251473e8941087627544644003929e0d2c49c834f11e607ac4a181b50fca21f43ef87d30fce1e643f18895067a0b244a58743117a081c1078349126e058c971924b14160c0c18889191a2224d44a685ad051a0a3c33686930c9a192c2e780030be2086c70f92f480071e743cf878d0f6a0914001807f023206322e7c5cf0bbe1872505c34b127207ac0da87e70f32084c1608111139e471a4a1c34f11e6253c164821305ee0afc1608349126e058c088834b12720cf40f589430a0a4c821a7c2c904260d8409382c285930d2c49c89cb129e0b2419e833911e60d3c49b42c9859223cc4f7c36113dd281609382bc8593272c4a78645069624e41648945140a152a164c34b1272252c4e5894f0c8a) (q (ReplayFast.packedGroup 6 0x1d48df8003050a0a1c12f828d288e15ac2f882d911ee23c418b821705f2212c3f187df0f9e1edc16e870d11490b660018337123a085c17c884b0fc61f9c3ef87cf0fba1edc96f8439114a25ec4ba88a70e1235f42a082d88ad7084403a8285073a06d41848213237e000c107896d123e0c5c10b8f3a873b0e742b5828512a60c0c16ac2d512a515ae1ce831b0a91145e21e88fd01620a321cec39d042201d40da8213237e0cdc2de41b58426084403a91bf0a2e1adc0da895111ea15ac4a987450f061d2412f8099210a13c427b86fd0d9225823c1c94312ad15ae1418285119610f44b341b5836a084c1088075237e000c2b5821712390b661f8897e836b083c0da8f3e84cb1efc3de81c705b21c420dac3090d6e1e5c1098f630006085c13182650a560dc418c81b50e8a1e0c142891e8f2f07cc0f881ed11f20a0c46247838e8a1cf43a089a31c32289a35bc51712c6000c1078929042e3cfa28bc8db0a2e267c48689c30426083c72e8a090a5e07ac1088075237e26040b1800304be026405888e7017e1adc3f394e706fa1cfc17b898d143d1ade03a800306e2084c1078799038e064c09586b68a2f084c1088075237e145c0b0878304be02c43cb88f7118a05a421c890b241e24023cbc1610426084403a91bf02c60594466897f0872483c4ba47838426084403a91bf12e2058c47e451780060c2428b82630ad51d8e87187628a2f236c109821100ea46fc3c188f712da1d144b8825f0132250c57487490a2d1e0e29588db0426083c72e807500060dc413082110f0621a4144874904be0264a238517105a23240f681930f221e5c09587e105ea47ec9308679132e143c4d3899b036e264a464c213041e397447c89072346130471c8912905b1e543ef8e451059145e03a84f10dfa1b2428b4869850e157c10785670422097c072948b1c721712416d1fb11f11e0e48f8745295a23c4295807500060dc4109820f042247ec3f3825f038e026409590850d6f0bd427892608a8313dc434430986360c242a045499286262a2a0c2110006247c10782d712a6085c79c43098612084c1088075237e000c4648337121a23c42a08749050e0a3405f84391202180ca8289131b461f7c3db8267042e0e722a0c30911920cdc4a188fc873b0b5c47a43098426084403a91bf1302084c1088075237e0c244b6800304c20a24109821100ea46fc48e8003119a02fc47b81ed0e92097c04c843912ea180c1ce8267042e25442a087e70f0e038411683031ea51506109820f2206368c17b898d130d0e7648e87b70fbe368ca8289868613084c1088075237e0a1c4a1897085b71f7c3db87e706e202fc0f788a505b6071a0cac73929ce487c462418d85ea246a03ac39d00ea0c6c143894280eb0e740ca83e500ea0c6c0018261041e08441448a0726f2097c04c8549031a23e448b88c50e7202fc0f783830fce21543c380e100ce522c2e1921d122624344a794d7087213044808d7d120d063603a818d0006098418d8289073a281c9bc8613032a23247ca85e910de48748638a230d6e4cda0c6c31b11c601d4001826105120e7450385490422097c04c9379032a0f94107818d12da234435d81630a82019c184948b0b8648744d3899f1b8a10e4260898f1afa265a2a0c00311a202fc4b688e30422097c04c80e10f061e5c49b8e1c8613184c107806711923e54a4593190c42170c86391a9134e21bc4cf873321da140c3258308831b0c6c03a800304c20a241ce8a070a92084412f809926f206546df818d1192174404193192172091a0c6d21f0fbe1f4c3f387870f3236fc18d88e30726000c10388dd02c61504971924b0a060634041931911ce03c440280bf01c201ac03487628a930c6c9bc891f1266247447888dd0a82140c494439d92420e740ca807511d20a1c2a4882c91d3273418d88e9139e262a474c00304c20a241f289711316235c4df816911d248744e148e9800602fc02681ef06e21ce4a7387e7038e1f7421c84f5135e468c301842d23ba0f0425089ba873b0e74416c31b13150e7603a839d1242152618d800304c20a24108825f015a4de4416831b26f227344b889c311fa140c46e439d939a01d414382110e72097ca23817f2492252c19c88b10fc221ec4e186bb06721ce44e3839d0dd1065603a81950a9223a418d937913fa2462474c8e90636000c130891713fa23ca474c935042227dca6e89130b1223a44814939850e157c2b3893892332464001454980ea15244a249cf939a0ce44b84549939e0c6c9bc8211140e097c4e683390a91275616b896a939f0c6c4e7937893a710dc89b898e928b065418d894511f2273e18d89cb8422097c05c898a928b06544a2891729a202e44e64945832a1ce445887e110f62514a68894f0172270c4e3c4ff136d253e48684ff1205253650389209163084c107837f23f60bdc4588928928b1ce40ca8075128a1ba4108825f073a253405888fc929b511c7c884131f150e76108825f1f221914109839c9297152447b494584221aec46fc8f704be152605c8970832b01d418d800302fe4de42a4894511be06fc0b1896d123a260490f85030fce1f7c3f087990f6e21ec0ca870904d6085c2dec2d712a1065639c821304221ba4322825f013216f40ca48df863601d40bf93790a92251410888df0fce487c48f899f0a06) (ReplayFast.packedGroup 6 0x184604881530c21231e21c843b1a7d14c632f865901bd0ea69dd92ac85b715fc24586df0ed20ea207ac2a705624d8a00cc0190006231c05f80f500d20d841b18355069223c4499891f123a238c90f81630fce1f7c3ee892105b6000c1b882d71afa246c492852f11f50b6e1f283f12426249a0cac6c92781063627e88ca81eb01a41b1806906c203d40c68019118d0636034834900d20cd400183710426083c00c88f911ee2474478892303de1ce40ca81630d7614c42fe87e70fbe4cc442e812b0cca0b6c0c648f98032247a47bc019126523d60e1815680bb018402e48f38b8216ec06f48ef82f61b549728465065d23b60fa919d035123a6174868491cf034c01648df860649e246ec36502e2144ca1e48db83e2518a46bc34d04a2384c06f48d18666079413c91e8919b02cc052812c919705948ee8197279d232621d93c6800300040068118918b0a0499e45678ace166c2cc88c380ca00b2460c6c90df122fe1b381b0806300c4038459d8b3a53ba004c009252522c60048c86807b002401e470f80121c3a43ac0091ad51b3600486cc90d300246f94179801205e2425c009163d20b600492648f3b0024a7c444f8012113a33ac0090ce91dae00494ec8ecf002491d45b7801216da3b1c00920cd192e00493ca8c8f00246fe460d8012519a2f8c00928a515c60048e7e80ef002403b40c78012031a2afc00925b1152e004922a863b00243064319801248da182c009237109560048254848300248a1423f80124462103c0092161070e00490ae825b0024859402d801200b206fc0090ae101d618791a8803301a406f82b700ea083c7a7830501be01a41c3831906920d841b182f704ba01d419a8003040e083c2f88019132627ec50089771186240c39f837f0cda192c32386bb0fc61f7ca3287cf0f6e1f4c07882e12496070c096823f048209ac2fd879d0ed600d476040198be201a406f8387060a0c6415a834906c20d8c17b8075066a122423e848f003219b432689171356262479481eb276e288c2d688ee8033000c2af820f0032269c5158913130e0c741f381630fce1f7c50f87dd0f6e47748f28a170a9627822f8c06901be0ad403a820f1df116f633b928c8a9739f43fc8f1086330c4406f430581be0c441828318863b01a419a938506fa289c0f7828711d90c1603480df00ea083c16b8363056e25ac7a7864d12b90b568a4925f0bcd037e06f8075041e3cf4182806906320bfc1aa82d486330b5c4b4430580d20bf417c8355134d09962d4875881bf084c107898d01be0c74132806904ba01d400182870506259c4a98361069227243ef87b723ca44dc4ad42658006098407a8305051103d61aa806881bf01d41078f3d01be01a412e82f901ea0a1c14189a3023a274c4cf40f580d20d5446840df8d0e01a412e8075041e3b040268003017e01d41b88213041e084406e80df01ea00dc4a0857d1e723cec2e6931321d21fb43f890c521c645b487686bb063217d439a8265221d03d603a820f127a3d3403a820f0b9a3a547a083d307ae3d0c7a586190aea03d218ec075041e3cf207ac58b25f248fc2d7407580d20d24001821700ea01a41b189d480eb03d4001821700d20a1c03a8355060b0b5c90e895305fe25a446c85f080eb03d414280f500ea08662e18311041b49bc46a407580d203d4143800306c2085c034833505ae48744a988f512a2232c4b4896300ea1ce447f86bb02c6069c28187df1b66268484287d3006a083497140f58d6e000c10c821704c201a41b1836106aa0d241448305056a0c4468882d700fa254c4b588f512a2259c2de873903d6487c0b185f504c608fc3f380f50fbd0c16001826100d20d5414486b7042e157c2b3831d0b8a24e4182854a863b000c130806906aa1d8c14440f58d7601a419a87d3063a0b5c45f800306e2081c1079499211e0c44026896925ea071c33580f50ecd0c16109820f060a26323cbc71523511e0e08881610321152e89b854a8ec7083c03e94988d6f097403445f192c6232c21c895a8b7b083c108856ba0da3a5a2a5c96312b610dc4b345498b8619dc90b454183ae2642295c1ef07090d2e39c834a8a2f0cf42a544018902243a1f4c73927ed0e762be8874863f022c1f4413d827a2eba18dc6070801034600482610006034218bc4fd27d90b761b3917085b31ce49fd412382d6048a146c0d3288906d639f93ac80eb01a419a8739116101ae2438e6280d3150416c839d05ba150403a828d0e9206d48898287050a084412f8099137e1b0c0b4852b0c261b640018371040e235c4c588c1124202fc0f891fb0fce1f7c3c381c70fa6038487e831f00d601a47ca80f5047e1d8c2f4428d862e0a3216ec2dd062f08444fb81b485bb06d44a6831b036a272c16e82f7036a084c50242dd873a145c001854922061f8c3ef87cf0f6e0b742a082d712ad0b7605f821704ce229418b870d05b9152616c8541940e06d216cc2d91385145e0da8a0711ad0e760da817f0426084403a91bf11bd0c6e142828d80ea06d4146874d29c10c261ac828885b349d403a41b580ea49d40da428d8006098414441b586360b642a4821104be084c1088075237e06d42f882d906120cdc4c2839d087a0a321cec213042201d48df80b112e10c26109821100ea46fc0da85f105b2145c48842d9873a06d418482130422)))) (q (q (ReplayFast.packedGroup 6 0x5cc01641998082051c0a6877d127a02ec0cc853692af024c2054953842e0bf48684951818e03a24a7c377027207924a6d36328a1252e090812901a12516434870292870c0ca2748cb85360d044654941a33e106a49ec0190efa01042a580ba898b11fc26249398e96142c2a349238a0a074248cc31d122f034413d491380be016c0f2460783aa449c84f86070865243e94e825e921715dc85a48eba7a2119233bc6770d5d238e04881e483f71aec19d81fa91a32e6c27a8ba280230044468405d802201722cec0110b3918460088610915f00449f248ab8022392a3ffc01125891fae0088dec8f470044a3e47a1802254323b5c0110ed51df600894288ee70044a87472f8022542a395c01121291c9e00895128e430044870471980224c2a350c01122b516ce00892568b23004496645398022496229bc011230d14d600888ae8a6700448c44451802243e2226c0110d4109060088240883f00448694419802243ea07ec01101f90e76008872e83cb00440f2429992322eaa0e8c73327f106be0f583372a86471a08dc1f5249e0562077c2ff09860f9a037c0ef0302046a008c1d100220e7c0d78299013200dc03783d51c2236ac6f5937f073a10648a58def11561fb49cc9227218a39546ea4299853210660d780110f4611b46fd42999b26004449c8721035e004414c8e091b56107c9bf8def07421fb43af844d083210941dc89171bf5113600882991c1206bc1d087ef0ec2107c6d581d11bf616cc0a88ddc853307441ea8721002237ac6f783a1084a0a62203d0b7074506be0d7801100720e8c3f590df08f639e49be8e64835f06bc3fb878f002200e40888e1726fa37d423d8912835f00442bf87f311121fdc3c781af1bea44c449141af8022124401c81af1c0214cc29a90d908a252321dac2ff19650e3e66c8a9b087233ea008cdfb071e07441eb8407076a11bc00881d10e321c9c70486ab0d1235c21dac407071e06bc70083b5081e07441e980110e561c6429b85391ca23a0c730849f084a0f5c70486230c323452203c38f035e38041da840f03a20f4c00884071ca23984737842526fe11346bf8dca880f0e3c00881d10e321c9c6fa937f07ae38246d586ab0d1212246b843b5876a0e3c0e883d70e32004439386ab0e56188c70485330a72101c30c8e830d1226a2203c3b5071e07441eb871900221c9c355872b0c4638241e9853919fe1a247288db51cc2276c2038aa1093e39ba1dac38f03a20f5c704841f0e561c6431183d3002214d429c8d1d1cf239247328e77072218ac30c8db51cae4e642028e230b8e0ed21c7c38f1c6d0ed63be886f25f10e3e00887731c8223ac0e887190a6614dc393838f1c121aac2bb86890ca23504442807d0ec2429421e890e871f07441ea838f07690ede2c887a0876b00443b98e4103a21c643938e270d5e1a346b8438f802239047168773089a10947178e3f0af61c846ca93991c4201fc2e6820b03a214cc29b81511b6201f401a838f271e34ba1c7ce2d071e004472088eb093e0ed41db917911c511360e887190a6614dc39385391a0a342426095471ae100466f381af1c024df40e8853907a600fc988858507620f5c704844d272a107c104893d00de00d448587ff1c9239dc72b80510b9615d430c8081084a0044685490b83a2019c6c18e531cd61ff61de8425274a1ff23ffc1d107a637ac0e881af1c020f5c9be83d3262200fc2c283b11c124e5449e806f006a113448587ff0f1e33ca49ec5370a7236846d28d991b3a35646cb49398afa3842491c9271bb11c860d78e010a6a14e49d542998fda431c99b825b1ba9077e317829883a3248c0d78e010e42077c38c853303a214d40ab8127056a0ae437c8520926f0f6c2cc85c4926b09b412f49338ab617123d1c7a31be91dce71487731c82372c236937f1cdd1dce714848508de1dcc6d84929850245da493c57f2691249621c8b7c9247077c0e8815c92430bfc57b491f8c561df248ed22105023a3a1c7c38f072238b248dc6190b5d24665da8bbe922f37d424f8418922737d49958daa922316641e7490f883e4dba234c4690819242e24f90f69157373c7088deb1bce364c6fa8dfb22c6127c4da476584b209ea35ac2ff269506be35a81af115613c4390871923f21bf235ac1df03a2243c0ab876512164df429985371bea1ad49d88dfa918f231c684490f8eca06bc27887210e32451a486cb2d16521304598490b8eca06bc27887210e321bf4485847708d60aec6e0490b8eca4df40d7890b0e421c6427886fd057636f2485c76526fa35ea3b2c7190e4213c437b81af835e242c3b2939a921714cc29a8905121613cc27c8b44921714d42998905167e13fc59d4907906212b23b2c1af0a6614d43b2937716591d9629985350ec9240e21c8c96835f0d840d741d9898235220d7c8ab09e207440ec81ae9203133c69b48fb955213fc55e48ab8e4222ac38c84f10dfa23ea455c8ab06ce23ea47eccd5087633e247dc5330a6a23e647b8cf119fa13e467048f791ee13fc2798cf691ef339c27a8cde915714d445588f191e21404a4048f1962213cc58648eb8c5618b4471ce3322623892455c533162614cc9c58ce09153130c744460b8e4a1c5c30586070a621aba065c2b70195110645587dd115220bc22046718ce24f8a465c3011372508c178871311d5) (ReplayFast.packedGroup 6 0xea2730cb151a020cf46484e5d8b5a2a6a72bd17d18c216b45b74e559e0e00d47644e25839606a2395d2270e55110627c8440903f073440f44a983d612a2425c06910951dae0fa876a9bdb1c546f649db8912276a037c03500dd10d639f843481eb18dc07a48b19ca222c21f5c5db07d51b3e3678e2492f307b489e49438272250a454c73d115118fe2098978864f18fc1934e53850e0062728c27f0031119e26c840f0ab2102c012855b08cd14ce10a85328a5f14bc94f49a183d226824cec4fd13391d762bf875c895314b4254484f8b9a213a726c4fb282116d611985b49c97042ca8c407780d201da2afd4150abd191e03486469c9329fc3b88c8e9c8b4dc45c94c0b979e2dec10b8c0a9c873fa48388fdd010641ca720cc93192a19346454221a1ca0884a024aa188fe2a8271bcce1199e10e454940098bb6255c00449d79c6e275c7934e3f83ea46bc4bd44078072101a71bd06520d2123c7914e35a6120944a024e01850e006470046b58d6a303c17e8cac9c6746ac6494611811a1842717c30322012a862428aa087d702541f54def8c6e37ba103c2f1282a081a61ecc3d041e0bb26d9c7331b6538b68c084ee8ecf50543b34e2b8cf612ca5b2cbab16ca2dfa714c3631a31389e08481e49c4b0a8c1964e23a6ce497c8774e21898233825bcd2b90701031e03480c695cb2c1c17e8ae496db04840ac4adb82764aac3948d80959b2b6c5664b5d96da2d7417d8b7695b750ec19e833716f12b3656d8acd159d387e150832a9c3b1bfc460851e9c2f15a42ec8cf70739384699e8dbb233d382609684b69bd737ac8b24e01860a2eba6fec6cd2469113e22791ac9bf7024412b4df98cd638d26f9c53b1be537d62c888aa9be71dec27f850116312806500839c8ba31d241a686cb235a1bf415685d1230537c63a486fc9bdf18d40874ded841e1c744ea84509bd71c745004de78b7e037a6eec1272a95376e36591ac9bb31b241ce4dd58e3e1bf24aacea512aa3ef26e7ce9d045a3cfa6e5cf731f2608cc74e4dc59ee63cfc1178f9294531c745144dc3825235ce090802c911f37346ed822d1ae521e62be94d50bcd1f2e3e588788feb21dc3fa888f1d3537068998eae9b7f4b942328a228a67373429943a9875239726dec3e11b6b35c40ab4db1842e4aa26d7c6cd0d4136ae113801d12d136961e383c9139d368696d8ad29b3b11942f74327864e04241534d998daa4fc24abc17912ad365e10b91e49b2b0a6c5064cf18a0213fc56d48f191e233c467084fb1625364e5c28bbf16e62b546c2c73f2109360e39786629b031e84a8880de889715e422583a093ef19fc4fb4b6396c60bec5be4d7f8e92188c38f949a95972b6456582fb159d35ee38d872d0c452cfe2798b3e9ae3018409d83ce9ad71c549ba498f8462263a6aed4a51d4135662ab85630cc5353e049817908192c7e58f87628ba305ec28f42979ec20a5c7bd43bd879200b2041c5d1010610949ad83bc9a3b070c01680fd02b120561bb80df13aa16cc0a044439f563b247d18425263620542214d158422052407e804503ca0194048802c96d72dac5c582fb178d33de2cb868499e71cbc2d982c2990f18fc15f4c8597a22ad464b4c3d93aa0bc260ec1db039a05625e4c5ed02ad2ed66108c1d087229a2395c1ff06e643fc8ae872a975f177406f445da68211749794ba58da61b3c4794ba38e3244525cdcb730d762f0258fc04102b52c4639d869893df15fca438fcc86670ccc36789ee957b44a42ee4aa193ae3cd2395c59b0e5528b639287170d5d281694b90e488330dd41ce8419140928ae39481dd097128a62ee8868944f1b3c1994a258e3a17744ea4a238daa4ef2510c5a701bd287e0b981e5020a0cca50ec77310d9286e1fa90c894333bcc3458ef4853322ec14c4a179226088a1e6c66d079928569eb8460942727541ce401185360042035c03900d528463a38726941f04dc0324925924a2922506c3032465282e2998228819742ac06591d0941312342488fc6940f043c0164a058d9e037a500cdf90cfe037a4fec1c325dd27ee51c8a8315564f7455849f7878e169a3b8c439191101c63b8807091f723ec27984f5156127be36980de93d72a7c21b8aaa93cf164443649e59dc21a2477249e38a4e321420d49e19a8235242818b3093bb2d2c27f8b4293b71244247906493af121c244848320d52756340867d01bd274e0e181e4939f1b344e6c17909d9272e2eb839c8d3f1a7c352839c93933e6c4e3cf07091a3eea0aac1cd03b6252c0aa49c383ea06a22aecd190e3a15724dfc0690e9216dc37c49bb8b4654a24dcc7470df126d60ea89af839a06b24d5c1a1033a07924d3c45b0a41268e150802c933f42ac1ee499b85460afa4cbcf8b084a3e224c9c15302961df24c8c153029607924c7c04b0b1a4d7a4c6c82d03c9262e080802c81cf039c07181e4931312f445a9273094d261e0ea81db021d26163a38981847e1bda4b4c6cd12d125fe1ba82a10efa00b24bdc1c321d525de0bc84ea92eb4c241604971825a12d24b6c7290e361aba4b5c093011e1c824a9c66d12a51de69a187050ef125a62eb840c92cf07bc51d49638d9a13b234dc57b0dbe1a6c6e143298652095a4b0c5cb072615ec31590f521dd18c601a863126cd25760bc83f9012d256e7628f7f030e3bfa0bbc177127b)) (q (ReplayFast.packedGroup 6 0x127c3278da69b4b4afc21c84c11a0931c66d291b720ce34bc6548d0917de350c6388c330e7217f46d84e07a14a2cb46978d371952036c4ce4dc195b639b41fb83fb1c0d223e12c8e10909f0f6c21093bb04b621e23fac6130c42187c2df85b90a464574143801912c6171c836907921920f6c6b8815d03ea42140ad8121115623c4817900b1d66409c80b9021006611b498a45c78b72457414380190b7e258c842907902b6187c31082850502107420b80b704ba096c05c80a907a23df414380190386106430981211a9a00b40329177102a28940a0853505661fd42e390028feb320473f864f167e40c22e3cffd1ffe1a6c802452382b616e42e185bf0c3e188414082870c26148c31f85c7263a3f841ed8d83277637043fa94b704be3d4c36c81a5109e173444792071d7641922e3c15b050e148c31f915d0b7216fc30f862105020064309840f07b64eec6e08ec5296e00dc2be914b0fe2438c2f390ed0b8e3d4c06f82590a722312461c5b90b8616fc30f8621050e00640948121077a406c5004523a0f2056c8ae85b90b7e187c14090c911864c741ed8d71277605740fa85229bfb147c50e88248a474c7414380190c261fd436c8dfd0a45230e30f90792192056c8ae85b90b8616fc3108281050e00643098fdf07a2383c7be88c3058e302440a90a10ad2460480d85dd20c6096436c91ad1d6a0acc14b501b8b7216fc14380190b6e1b342904eb59d6a3b9c811901b2022037499442978bd221bc3e182969187056c02283d1210a41e48ae85b90b8616fc30f862105020a1c00c8225203a048446182591c2e037c2d9872f057d230e04b860d1185407609d8adb255639b40328a290206094c0164fdf87b6106c9dd8fdf0db21fd2221cea51f7e110c06e8ec88d3711d434d500988863efa7fac6e123153f868cf88c526da4cfc2d98ff485ab173416a4061944a0bcc0ed806120f921e6a5b90471ea637043fa85cd10f21b6423f8485111e40c2758c25f066a24923b3c0b704b602a42098a250ecd360e8048eb12052213c7f04af7850a097412d80b9082610645668f7288330a1c00c837508321c7470085b306591fd6a5b8dc10bd215f43fa43bd8ad20fec1de90728d572bdc355488f911e360a7efc25b082652dc44790471b823f7c43c84851b063e1280cd0190d124072859c5d90dad12c625889e688a704ec5008d810e4a114ca6c50b1808a1d8a857c1ff0ec5427e2c2930ca12f04ec956951104514256108900d0a6142160e781dd02b941f68648910a0f307348e0507381be33dc4e55071a12e2962492d1a3124941be1e48064a0db47bc0ad50679f0a11bc7bd466f8cde25e2832d4b710f23702831d3cd0839417e38c80dea08f1e7c7be503d8b063a3a81bc60f206d0a4e0788292a06f035413d5035a4a2037a6d7c61f0c420a1c00c88ab095e36ba4acc959098d08b629e8ea7045a3d22815c03300d9404e479900d8baa176420f48eb91d64c22803c1d504f5400608282a69fef4eec1ed4da58a7a3dfa32acda52329193e24094e88a9b19542a6864e9fdf404c24f902493cb27947744fe9922648827a2d0f71e7912ce86b90ab096612d42d193c49e57302411193bb044a050ca88479f8f3e3a92793c57108593be65df843d14b138a676081851df135865668af51fde16b43554c65965a32a419b8c7098b351e41c294071ac12cfe48284ff167d1aae7938c5906763332057c65d0d5638a2011cf2b015e120c01146a58d4a1cbc7a24aa19542275a58ccc65192a0cdc58c4e7f9fd239fc9a78cae9feb288c12c8d9a9fe734248c78bee9fe3515c9844fef959a2bd42d68af6975f1074290865b0dda2eba7f4d3171cfd3f762db94c69fb3323c62f833919f93cde23784891e093cb6796907d08e23cda796c46f09123cb2510c31d04f609344ea8a209fab29fc21d8c889f9f17c43114bdd97ba297a563cc8115ea10f451849039506240c6544aa5958e2a94561843b1a4d2a9621b843d15493da638f827a99eb31c49168d3698c7318c9168cf49ecf3ec4783847d1f813d960c68bb698db0cf46364f4b9cf6188a7a2c6d70d3d3d0e30c8f9c8f634cbc3d8936a9e833e847cd846f1f313ce6242846f206d3cd608282549e673c042438f869e5f16b463a4f2795ee2c1a792c27b0c1e50e2791d36d08613c860b284d29e37366c2904f1187860fcc06f4e2583a63892713c17909dd358e36684ea96932d249dd4d2b8e4a2892563cac71ac610e46954105820a389a779c6010b4d38f69b085691c79174e4e5840a889b174c2eb844d1a4137663a68dd89397174c4e54e079c0e103247ecef311f939c622d8e709dfb2e9c5d4843d149d3bd620788069de7449454c843919ad3bc65c68b950876292a505c72714153b96217842d257a07340ed943e9b03480c6c04a1386ee284a770cef1030a3cc2757c513036125062b085590ad22502750c6812449112e2a8844a91fb23f454b46ab8e3a1c4c3554e899d124cf274ad36d1b364cf2744cd9b272d24ce2b1893288e711cc83c4e8399c22a4c21e8ce29cff2bc4599833915f939e654183e715552d060e781a8964710f421d8c6691932c8c51e84391681150e9e492d7279223242a14e2b8cc64c347154e778ae210ca737cb95149610f45c94e6b961610dc5894e65962a16b458b4e6385fe2a8a1d4d0d728a2) (q (ReplayFast.packedGroup 6 0x159e6b4832b03aa159a57bc0b3014a070c8c24adb92422712471c08d11c505560aa827a8dcb14e481a40b595a62eac5b88d8516fd029e05a80a703851b8e37290330dc640ba192c32521652ade64382c69567068c9184a27949229549f78a5a944b439c1d24a1d850e00643a48fce938b10e4a6447ad8f5a4c4a4d1c8910d21259627e8d5a924b00cc74d48fb9eee3d4c79e80831ef1093e12789a3065923460ea806491870a049dd484f854e4c24920406180c20f8a40ac77d01751e861438019047e531a030d21d00c11e7e5868c8b066e317234dc9c5203d193e3fc80171155175e39784c88b9342943278ab3097e2b022e3d057207211e4825452384a2515a20cc29701750ef673f8c8109861aaa1ccc25101bd0b1e15f934d05890a5e04582530bb908b62e48b7880c3187c3108281050e16fc2dc815b052e208c030822d1fc225948f783db2776170c1428b61236e0abc12f422d80c20a142e182971046056c088908520f245742dc85bf0c3e1884140828700320ef41e8841122ae0b1c447822d05320e6440a85d713960fdca2b866504be0cd41b18419174e2ec456a8bb7225e2dca20cc92511a210e447d43998502223c30f8621050a0a1c00c9073159652bc2d986c5144e2dac5668503124908b614380190c42187c2df815b210a01841de83d1058e41e48ab8411081e0a142e18297104645742dc82810c2604844478a1d045a0e621dac2ff12050e667df825f05761a6a116c88f0032097c1b18349045a253c40a81e707ee0e641da87f51686331485f8d5b133a3592116c225045a148a1dec0610b860a5c411908502b645742dc85bf05020f6c9dd83bd111e106414c861f0c420a1414082870032171c40a91b70bae0abc14d82b31f1e46b456645c78532187c3108285050e00648398acb295e16cc39786c5057e2dac12e91f90a06464c75844198502056c842829700c20f6c1de93bb104645743cf82810b7e16e444781210252170c3108285050e1064210825f055e0d8c8db85210d6a0fc42218523876a53043fa8cc488871d9c32744198502223c14282870032097405484131b9e00b4116927112d2515c37e8c80877b16e42e185bf0c3e18841438019181204a409083bd1b5e37aa030c15b0b7e10648f785bf0b8616e414b84190886187c83c90c9050a208c842815b22ba1884140828700320f6c9dd8911003e2d8440a8061280217647168dfd11e23eec719829905fe0e3a221c285050230245b044198b86208c0ad85b90b7e187c3108281050e00642e387a108860f44022841d0a46097412d80a905320a1c00c81c30c42187c20c908520f2056c1428281024200b40329177102a289429a8acd1f1d208e093815a888716fc2e3815b1c1e1e8414380190502188430f83d1008a148c2e182990c26110a3d0c28700320a04310861f0b7e171c1e8815b008a148c83c90c9052e45742dc85c3050a184c3d08963083a097412d80b901522c7c0f388230f3e3efc6a69177144a0504159869b9f763ec434d8fc09047106441183b50fea2d0c6628c7f1ab635048d28337089235348264823850e0e6629e876707311e8614380190502188430f85bf0b8e0f440ad80450a460e7c14b8111210a41e48ae82850c2613c470787a10242049c4278a1d2036418c36c83631fba1914159879f1f7e0cbc10a85e910ee205c21f8d1f18ca126c41187b723ca21e656f8bcb066e2f5a427c4f10c3e432408885c30c420a142d482870032184c0908127143a406c83186a11fba1b14332864519ee253c0f390090872213c65092bf0e8a371a427c2ff1d22240a3d0c4f10c3e432408885b90b8616fc310828505020a1c00c8121024e287480d84ef20c61a841b191ad0d8a0acc5d78cf7065e08f44a7813905da079c10a87a107311fd617f84bf19511e863b38be9076a1e845a18cc517f631fc1339301238d1e8617f84bf12050ed61da8d548ecf10e46d284c3097a345a1ccd0a52126193c51d8a7915122b0455983370731193e26184bd156d148e83c852302b5171e842815b0b7216fc30f862105020a1c00c83db0836105c9dd825d04b602e43b3841902421fac80d87a1057d0a5e0ad85c30b7e0a142d482970b8e47bc14383db17262e5c5bd8a4b0e7e440c3f1889508722e341e08b910cd6130434c45c78b8e0a5c842815b0b8616fc30f8621050e006432783d11efa0b1c14c464f8c9e0a5c0ad85c307b6108405b80a91efa0a641438019079235ca327c5c7081e0f6c14b908502b645742dc85c30b7e0a043098127111e360c14c8c091185171e14b90790c3e43242e382871c89171e14b908520f2056c2e185bf0c3e188414082870032171c3fa83d1008a193a3fac5b90b7e187c31082870032106c12e825b15ee16dc8d687a18e5e3802327cf7d0532148e795901c852f056c2dc85c30b7e187c31082810c26148c3fa82971fc247bc1ed93bb10f10b1e09d8adb1cda1e841fb9194852f41e430982810c42187c2df85c30b72148c3fa884f07a2455c842815b22ba0a1c00c81211efa370430f862102422874140888f024e104414282870032184c12f82af06c60d2415d8c7122ee36ac7f482c709d6079c3278e07052e408c80890331fda127c2358da69c0f0a1c7088ee7204614f42358e069c2314f436f8fef204a36c62358d2e8c9f403c81090311fd6) (ReplayFast.packedGroup 6 0x1f1475a90651fd633820c7cd9d058103fe1768ea12465028e03e80a281cf149490a40e39f7a18647df40a383fa028c05ac5d902b9028e0fe83e307c20a0c13f93bb0bb2055c088906b0132039c05880a304ba038c12d80ff23de47ac03483110ab60c64155828d0792279c05a817b237e1494101832911e2529a05ac161050e05f40c780b512aa522c73f8d611ae611bc7da40b5850e2b34a5a8f8f242a13c405a91d31f2d063e17b828710361bfc46084f10e620ca44aa942d031e1da2835c3e303fa17640ab86b7808a048415a806912a1176609a81370d6e51ca2a0ce071e81063e0f5818f24d20e12194c2872969024604885410bb20ca2815c08107dd209622d882493df119416044dd89ba105a0afc9ef02bd39ae10780630059334e37f91bf292108ce1198f7e99131b249eb44038806147a3b4ce6b1d691b3e85e86ce8aff3e1c2bf8e9c80e71dd4039457f80664b9c815418d99a632240c68cda89cb15fc3b444698216024c27284689a5734ac50646b78d6e0c62834c68f2841419e8338fc90af63f2a833c5770aea3f32832c4c127191b3e36780dea0c71c8c37c4a6b8cda29aa82ec1db021e239a82bc4fd0a062eda468c4ef11a2389a7fbd2271fed36d66da83daa0a716dc404504d8c42272a825ca7f07ce2a5a824ca69042e297a4fbc60113ed3ac65409156968b0f047934437886e4ee421e8eb094832c9c5a284391481411e093852699e3004c00f8a64812f457483c809695d733c45758bc0a08700b463ec07911e92c8e5918c7ca0731964479446d88da3c12708c7151c211b9e39986e6940f20b45034d699ab24c34572493d83de47f4070432b865635a449e5035829e01040a48127102940ce8b089c2a05324441ed5027916209ea811d057209611f478f5021839a076c4a581589ce32bd4640843d146138b659e85429c2f4544162423384663a9a6eccae50a41261e13d8987122d37261e18e769b73023c73b4b37898612fc59b4d999a1a2abc21d8d4495134c8c544427980b609e2291c6d30a45347e1b98dd89a2b0d1c917413f827e39c24c5c213131527ce00c828713e50dde0a88d1480230ddc00849fd8ade27f2602c6cd1c5911762ad845c94531c945144b4b8baa385a4bfc21312fd277e24391b091af277c46b452f86de14ba4cec1eb1339088611093d0967f52c4a5749eb82f6366227ccdc9167e13e2463cdb9118e27aa59eca65143525964b28b43169613d459e4a65878a3b9251bcc0516462992096c1d303b604b2464c8c91a3e10f44648a371a3d24661518918918f10f44634d5fa932150a4b2c9650a0613dc6af501f816e011a791cf23206d19f6a258a7e8283158c33e8140a03b01e4425476b828e01e43b58288a03701ec80cc0790059345e38a8d16926f24dc1f15015849218f2808c1f127e9402680c90149ffb40c4813868920593fbe06882889fcb0bfc17e8a6694fb04e48d34a31a8d228c453e833714813ade75b80dd1dd5151e216842f0e2e151a7ebd12d23a209ea7eacfd51921336621d8cd89e6f3cdc7dc84711e1d020e82190491fca020c7eb4fed89863fae25f8ce881a710c49dd80d29fd315c48644fe188e212248294fdf8402055a13cc27904453f7608189709f9f07542198d4e9dcb239c2194a1b805a239c50d4437886e2a2a544c01926ca1c3a2a3c1cd0a8d21a643492aa935f4cf47724437886e2a22303c4330c0e26ba75ad3bf19f1359675a81c305192e365c6802c98d310f421c8c6899e333c4500496592ca35924f0cbc7177e140c56c49dd93c2277428085051ac93db623085ee935b3ce44d64f698556366a08bc1cd022d3cee01980391d193bde2328473058538866728e2119b93aee05280b31d6b07d42a588f481a710bc21680d329253ace8c0937b0ac6258a540c1d5039a06a225bd1650e5212da474ca811f2512ce25988e895033e3c3448f96886f10dc21e8a80958f2b1c5524eb1887632722b3c32b03a6159a719c5f510c1239e06788e69c231c5c2d347c58f8a3e3a51bc437146d381e23684851f7137f67d884791f81067e7b68f3b04623a620cdc19f0336079253aca8314720cdc53a4dc79b8e14926f5ca8315620cf451c4dc7a6c639fa096c0970259252619c89489b8331fc6628337168536be161894d0bdd36ae36494309b4f10ec6514da5a98a529a638c9170511242606e8ec688e71dcc8c0440188e61002380c701051111ce4848473091631c2239c90908e641a26d0c27b051128066d08ba6896f04ec25b87151401360e6548b2d067a350a31ed36328a218f2200d075080241ac236907a8c7b0cb4195863d27a513e65a284f916750c9e9a3832692330a8448c4a018e3a1c945004327844a285c19385329ae73ab47e582311e9d35560688f688f8b3ec47ab8fab0f8a3daa6a6c43d1625347e4648a3b08762c8268bc71d0e4a1ca45004c87a57a42ac81b4701a06e42ac3804c7188ea41724a6c94d2611076669a81d91a852f2e8f190ab07b128fe53d8337147d2ebe14d8d950e3a0cb25c8cc8f297e2c4a512ca250bcd08ce1198fc295ef2bdc4764b6586823862572c6cd09dd2b2e5728aca8d6b1ad45b24aeb8a0a2b52572cae505fe0be45754b6396c62e82372c68d0d1e3bda29ccdf3284e33f21ccc53907321b92046c05d03ca02340164b8d838601925b8c9d52201)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e7c03a8df9161d02be2ff80ae9697130c3cf4b4180fa10f451a4b1d8e8e3872576ca0b1632197419a8943015d289621e8b909417282c5768af894170cf458e49d3a2d249bc50549b9871e392417f8e448f5b1eb49b548ed84ba0b0a466c15124651ffe2cd830704491dae18382888633037418c41f98afa28920fbc5cd0b963f9a0cdc6c72479031e03488cd1c4902b605680c70b0a1e02063c0c7015a16141b380690f8a06c45408e250ff2097c00a803f1d7e066c3ff836703ee075c0d886f104be07e43e2807700d21464319875911f918ce18e943283f318dc39792b704e250ca0cdc585219210c42b894330c6e4ada063c0ad0b0a01dc1b3806923d6011405c851b28ba498484d90a305664adc20e825f0bb6025499e826d018e0f4c0cd8d65272d066e8f5851b215a18cca2d9262818f10cc2d393970c66467a056c3670dfe44240fc91ef0ab20114056825f293e01dc3ac819b03b6078485392b70202031c476419b86ce1bfc88481f923de155c056825f1d7e527c03b90c90336051c6b883e083371bfc0cd909d20c507e61b3949f015a442412f8a810dfe3afc03b851921921d640d0c07d11f902b61b386ff0346442405680771afe1464a4f910b0f02156488688fd02df10b486483d32451047e08f91d680ef049c1b3816f01661dac052806900ee1a9c4bd407786ce068403b816f015a1dac99c858100d23484a068e8f113207e449b46078c0e445a0fcc0b306ce01a40fc81ad00f220b20fcc0ad039a07e44a2c25b1b411dae1b381a102de02b405986ff034601a405281c3128602e48858d21221a527c28c8b3507aa1daa2b2c7150ac91dae21688fc82df01f40b783670ed6160437f825f0ab20684034933911da066c4a2824b024a070a4a2c16f06ce1dac2c086ff03424ce42ac825f11da066c144814906bd23b613789b882df0d9c0b781f500f640720b7c3670ed61564712825f0aae01dc02389c302de01a40e4882d1bf609b41468db48ed723b44a2815103422514476807d06ce01a41af876a928b06844a285c50b3201dc1ed49b9a14e34541444945834201f499c836700d226e41b3825f00d2195c809494380d226e2476c3670362075c7128a811d5e1f1403b81a100d214643ce89430b8a3a3c4768599008e019441689c292870d9c0d081b103ae1e7418882c491db0f5403e85c51266165c6ce8e828f5710f467041d783ae2d023cec6f10dda197438c85c48bff01a43ce8d1880ef160c3c083d70bfe0d7c0d0836707a2097c03b8289049a092c95e87ab11d9226637886ed0e5e417a3d5c5830f020d9c03491ef008a146c884841d128a4e5c93190ac80ef01dc0fb851b263917fe2c1878106ce17fc12f4781817202cc3fc45ff83420f5c1b3825b26ae17fc356931d206517fe15c81b10de21bb45d141a186ce01a43a485b70dfa46b468881a126220f5c81941a1834201840d085c306ce01a42db85b90b7e22642ff85691a221d245a583030f560e720d0c7810502068244cc36700d21b1406f47819a221d241b380690b6e1bf48d6878126220f4475847818a320d9c3a4828528d6274c03485b7235a1bf42788d1105021e0430185c316961a8439789430f5730ec67b47818c8a170c14385a900ce0f548ab9483017a07540e681e115020f94a8486a10132199446f8c1d05ee1e023c2c73f0d251e063d587810f0a08e23c0cb7b0f02292a3d5c7ab0f521f7444c8c630d2e1a4c39f91e68f0b302c824878183de03843c08785107a1f946038c629a231d241b3806913a616dc37e91ad0b7e51ac8f781a304be187c140936d1a2206841ea842c93a7146c4e94d9da7b63db2688c2b900c1274e1b380690be31d242f841a18e920d9c03481a10be316dc37e41a186ce0a1c3a4946b00d217c44e983d7024e2d2c0d089c093a70f5c1ea8311060607d4093814b235e1c8c4e98b4b83ae03e404c89c293a71ffc0fa89ab1bea097c7368b4b04ad068614381a1033a02cc05280610e46274a0dfc1bf01b6064a258c4b103c933be7bf94d31f85247e89a868f0d1a3f2a236c91f090e11b248fcf9908e23c0a1cac395123d2db61248c86906305948f841bd8d22226c41887dd03790d2e3f4834a95d740a41f14a018c1610ca4dcc79d1371091e2e6824683c700dc0f1925293532f045b98ad51333266490f498f8e2e37524a8caeb140123060ad82012161041e4369181020e05623e2c51b03611da615a8f688e47014c06b470783aa4172174c2e904491ade5c383e717791ab628d86fe8bb31c54976457f8afe0624770457f9e3e3bb40c390548a83105437f41f783ee1ab2194c1d1064b1c1ca0443198c32263a0fecd25156a2fea0d2c5b3064a0e72074c25304bd01f603e80e8818f0694063819a81d301240938049015a01240fe80e906c22a02024c07d03fa012438d90cf03ba0784074825d273e1c6c39186f9210a37dc188837506e60ef46ef40a38a8237f47a0404984fe028c02483d703fa17640ae80a30092160c1eb81fd0bb2055c8f780b10d6d012603e8048816b04d45b6404983fa02d4141831101460f6c2cc8287222a3fdc0fe80d91a2224cc69085d902ae048415a82ab02522544058825b0632012414683c9222e4604194881b25c24854389832d0f8a15fc6e386ab20c2381c25f8fa10dc233ba2bfcf971e7215fa194c2871352) (ReplayFast.packedGroup 6 0x13404d8bf317ce2f4403a833d243e49145f587df0c2a251a04dc6b902ca07a405f85f5013639fc19e8d95192e303c03a852f1949026e05f816503d203dc68689f9195a01d490088e5248a26842548d330fce026c076812f0fba020490840f78bea02fc35c816503d2080407b87950fbe064490f8111192e01d446f8ca5026714bc60740f78bea02fc35c87b7107a1e4442e914f114a484426a866b0cda4cdc02780f7100a04ca233d20d00fa2a7c5588e7d15521ae42338075154d119e03e8aad14c217d41b8920d156204745578733243628e4026866b10ba1f7c89c8393a43e2a0a1bcc28517a10dce1b88e328657247c92d8f7c83c301f405d41dd80d2096c05b832a839f28147354081872602049d340f986e6078407c81dd039e4c3c233437580fa25121b9cd8f06ea019c9ab837501ba0dd4033912106e603e40ee872d0e361ca431183d10b8637dc25c85c886eb03e4396871b06ea0f441e9935886eb03e41ba8c691ad90dd639680f906ea1c6c1bc8cd1267a34041eb86230dc534066e68d771af21ff46c54cd199a207740e7908502ae0ad412f4cd181f231a61eb84679af61b8a1b9c71b2351075e207846681f331a46ef8c6901f20dd41bc837304be4cf420d81d7024e1572634cde301f2363c01b837906e601f414482590c2637447068c638b9a07e20ebc373066a075c2ae490b886623223bac8e7085d00c602580310d121dd44854c6186de19b49d0490b8462242a593c4c129ad153e2a785ae9647527c3ac4aef8c3203747114a9998d22c8a19ccb2706722bba532c52108390a5614a854c93b707ac603488793ae276c550848d21051fee2ba87fa90e72a6472e8a4a8eef054c867456782e6159a272c4e526d1194e2bd865323b6458a036c0dd005e1ddc3bf887300d91bee370857b0b9a1bec43790c50f8618b444343b787220eda173c2e7142d27563db87cd212125762fa826a925701a482994c69063158ca00822888cf119c3fc8015002e38f20ccc07d0331012609d877d009118ce1a4895c804f009c495445d8ad211722eac06913a916562ea85948423084431944fb89f620c250fc375143d00860108a64833307840cc411f826a047a62cc05b1bd10d1e1a38db682e705cc70f49f78b7227da624c1f300fa404261dcda52915302e1bc8f349457440c62c4a219ca22882004c21100110dde0a783769233084c48c44b38b4612ca046c21101191fd626087f48ecf03643b3439980d20e624aec069049d24ae00e895c8adf28ac6c0445d8ade1172024c049125529960098a64980335f494683f31a2e16fc6b5485f82f61b54a2b471181be0fdc700448f8c8a1e8223bc36f0e6619b4388440b90be1a4a202c40b1b72101223acfb308ea3c3c23b8fb888eb11d42478f048ef7373c7b9474f8e9e3d2a29cc5390ef52e465c887430e7234025c8cc910e6a32520f1c28516c104561d287f70f1e078c007811496df0c0c16047fb8c32109487883b910e11136826844c8773162c3fd876110220ee42d784c1087d24ee2c190da80bf08546e6932300b6017c4d542efa3a20bba400c8011275066e304819a96970bfc17c8c4883c30784371c37906e61afa0f0cd7b01f20a1c1eb85830032373410a81dd03c20f440328dc3015247ba07cc09901f11afe03e828885231b8c8028fff0dbe400a0b3c6bf0522059a576c07d00323aea236cf2d1f790d5e03e8d6e83b70c44052416b83ea01f400c89c3259e406c8b0408783ea01f400c81ad03624584043816b00764062053c46d2529029603e801903ea05640ad807b038646bc0fa815902b60d5c358926f061601f400c807b0386076c1ad80a504b22dbc3068bcb014e201a4b6c0191c5a39ba1abc3570d4e25b41b089c092db01f400c81f506ae1a9c0ac815b00f602940e143579bba2bb40fa830b23c62d2c03e801912da07d403c807b1a3a28b41ab8b6f80fa0a24125827a969701f400c807b00f220b40fa814b2672079258cc0d505112bb61888c1c814f01f400c80a7081e493a573c217186529ce12d83308b2b09c42ca4a258b9a43d48764a0b8c323e024eac17722e5100e1fd84028f3f384c4ea4533853e0502174c71d0e2a14cc17445ff8c5633422aec5ff0aba0cdc03e8a7f14162c643cf8c61087a49d4647479f8f3e282c58c8335235a282c58c833500d2414a3cfc5ff0aba0cdc03e8a7f15da45f43cf8a73144a48745c88b4b11520a04332870d109a2f3c9478e2e944b282c58c927518c217fc2ae833700fa289453f4a7394162c642ff855d066e01f453f8ae718c229cc3a58a2494e729cc573caed22fa2b9c336921d1697282c58c879f0c8a17fc576917d17223ae42d48a1c94e717fc2ae833715da45f4573866d0f3e191472b8eb92352323a2aec55d18c201f45398a0b163210f493a8b9092871cfc17f93b48abb250c2d4833514162c642ae917d0bfe312c0f5921d137e2e445b7864505fe2d2ca3049439416287458c455d8622113c2ae47938cba250c2ae45ff8bfe19e603e8a348bff2be40f78a0b16320cd403485ff143a2dbc227917d0e7e0bfc1c287e3112a414c2d48335235a191434986650cda3004350444f80d2197422745ff96de2be45058b190bfe0bdc17f82f9162e2b9c33c87928bff2be4630874314162c6419a82c90fc62254057917d1682395c589843b1616)) (q (ReplayFast.packedGroup 6 0xd1e016845b12ed05a6353858307a20eb432285a9241a0d1c278851b0dea143c20786ed0de201a437188e12906196c32580df1c0205a41ce44d594722c6c21c8b2c82d3199411e828700d20bdc142828104a2094c0b484d514722cb40f886c689ab13545a1873d160d13560fe8b3b16422b7c5818af30a5a0dc42fe873f0d86102a0fecc491d2105a647f86c703fa3ae43e28bd71976315464e8ab502d21b0c3dd87bf112a1f7434b84d5237a111c73647c58e7e30dc4ed41fd91fe1f140fe8c7f198a1edc19b895e8f8b01a439e8d2915191cf61f3910308862b143f389710fba111c9fe8c6b087229ea363c6c70ddf4afc6a046c78d8e2aac6848bef19522fa463285fd0e7e2de2363c73d0d26224444e87b70fd2440c64243478b060f441d683d7241a0adc9308069083a1a9c4c782b904be025438187c50cb6113406f85b9068e01f49149161051237246c386c70b92242c7428437118e2a6455180dd066e36142418f008d8f15fc377434784fa51241a386c68ddf01f4914890a8d8f1b1c377925c93b3180c4ec49d193a23b124e9cfc9045e3d324e8cecd045e3b024e5cf0b00723e724d5ca35161610ec58a49939d9a530c7c940f98c8a1bfa024c0f900910b9e07c82e6932303e44c8498d81f24002226c0f9089925ae07c8992928f03e44b544b181f212c2471c0f911c5226607c88988f3b03e43ce493781f2274a327c0f90c9d244e07c9034834b03e40d2481581f22052239c0f908e5241607c8ef691c303e45d145d781f2175a457c0f91355023607c808c88a703e422946a581f21a92455c0f92129229e07c900c8ba703e42e9410581f20412416c0f913cd201607c89ca86ef03e41bb47eb81f233ca3e4c0f91a391a7e07c869e8f5b03e450b47a381f2244a02ec0f900b9167607c859c8c2303e4308477d81f222ba3bcc0f911551dce07c87ea8e5f03e43d1472d81f21df2394c0f90ee51c8607c872e8e3703e472f471981f24302375c0f90e411b8e07c87188d4303e435045b381f216ca2c8c0f90b2114de07c85368a6b03e429a424181f2090220fc0f9083d03f607c80fc873b03e41ce41e581f20792360c2752995192608e852089f314842098e26891b13e488f89050c9234f2058c48d0161095e07c88e304ad1af67178b608c6303e44c994588c5f12040d7459383d207ac2b9c07d14fd135e32d866101bd128607c88e31a39122e07c81f51319119e5578d45087a350222bcf111fd1109e03e80191c7d0e4e24284871e1d0b7e4168e1484d707d442541338afa4cb443f412f8afa1eb2058c48b1e1d02ae2c180ab01621fe207bc5830ff1026e13a922081034874027c08104fa013a040c09b009e0474906921b01022cc45978afd16661ccc21d81ef163648548d48e7d086213c43898b2b07ca03dc1c282ff15a503de59987e70fba48449168161297a2bc2040c09b009e01f400c811d0402483490d81e9010232bc6a389ff1a92280c3a1843b1a1e48548d494f7257a39f421880d50c1e13c420787150e2634d41d98d3d07ca19ac0b280f70fc61f9c3f287dd10fa135c91687090d821af463b8249143e40dc59e8215175a01ec2d689370c3a164c2b990f281ef32bc3a1838524020bdc17d83351cfe508c61c4081810203dc90f8caa81ef020404d843b243e325c04d8081243e46a438a80f709fa1ae40b2804f0402483490d843107ca484c423883d0f36228ca7b8ca5025e39fc1248d95190d04be39a81e9037e064437581110c2a237c09940f78102026c07b843b025e39f490f8ca68103026c0f4804f00fa006408e8201009a1f8c3f387df105e1f3c3cc808101ee10ec09792bd1cfa10c430783b3194e34ec1fa921529ee33c41b5833d09e234b40df866b1b86237c61882fb02620b7c3c884ad0c5e115c07d81630f9104be0958d0681ef04ac69c40818fc221ec3f387dd0f321f7c08e807d009a059435c84fd242251b41f284311b321ccc04089f11956342c1b5833d0a2e109c958885d0cd22582040c44709fa07a421d89d1192e46a419e89950e2a239492281bf006a03cc8b284a9010204bc682409ba41a486c03e8a39156204ac5549139150637ac04d807d156203dc51c412b8a12485207bc07d0725026e27e86b902ca07ac3f387990fba26540c9921109aa03cc318404fa41a486c03e809b14722ac455688e114c2119c2fa80c5227248545418deb09e2142490f8aa90fce1f7c25488e50f321edc4ca826904d600d4076804f0ef1026e08e920d2436013489c9215235213c4284873101ee026c5988b2f15fa2b745998b2b087607bc2fa86b9163601d4594866b15a6217417f8f1c813703dc8d487150e62047402681e9013632bc6a38bf51a9234f421d812b24020e1473f82fb1b2a30e2095cd0f00ea34d433581650bea02fc0f487e70fbe1f740e387b710ba453c36188a71e422eb425085ad1285026e0f480f723521c4c38a8731023a013404d8d39194e2fb469d843b243e02fc2fa8d070fc61f7c03a87cf0f6e34b48a7866b047a4bd46378d9518620bec09882df0f220a2ca0d409b83d203dc8d487310402059435c809b13e22fc465580bf067a239490f9245134212a406e87e30fce1f84088812b0f4e1f7443d81592422135428b82f712c22ea411a858d047503de1b5837117a1026e21d86b903d246a438a8731023a) (ReplayFast.packedGroup 6 0x22f470b4a9f9b8a35ac95582991f1d2a2601f83d707a629fc403858500f201f403490970d8220c43318359241a1d64144826d257a02b412f8411082a02a49308c891503370c8888f0100fa23248bf88c694ff01e403482c50bcb370c0a681470bc9027604e8eea94df0fcc793409da0a2413c81f809d208929a644e86b089eb005427a4a6182b601a44e0803b12f528d603492af0915287e03c807b02ed285e62488ff1605284e73391d4940b1d4449b4319805e15d418c4a038a620c446e186b113ff0f540ad49e78072441a4bfd0c307dd250e39f87391acd24a601d897e8edf139c92a831e8acf042c3b742e5858a0b0c08282e5054d13a638b90c8815741c47f2894280cb02ac00c83d10b06423403292ab04b628a2032c04307ae00642c19303015213a43c090db242a09742a0908d00ca170c2dd8311051245743ea8963297a12347388f9089d30c3485740658032010c2c193030152070c12d878121b6485412e8541211a0f5c1e889ff11ea2c7c6e182ab0606159c4fc84e903aa279c494806489d33acc27445678ace1b3a4ffc5830f024c0c86d921504ba15048468019039207344f385b90c3e18841cc896313f312347dd83bd1f21279e2c1903d281a25124d7d2bd135d276e15282c293570dbc1b5836d17fd269612682889287296454682f914dd09ae20d82c8824b0494135470b8e1643b2471c627138522761eb815a8e1b501461e436586ca149a170c217114a1c3417046798d3a201443942efa1ca0f3c2d082ee873b1bb4378839c85930b244d5867915a22694587866b050e28d44ff8af9113a2c4c4f384391616180c1f381f1128616a43ac8df2913b487416446798592269458789ab0982238a164c9a5161e26ac4fc89ab0d0e2b447328b1513ce2694587866b162222743f482c915f2276c58a89e713562694587866b0d0e2b447328b11113a1fa4164828315f10b264f382c90cf127e625f8b0c93cf280c58a89e713f22be2501ca0313cf279c4d54a03850a2be24d2c9ff134926ae4d58a0316822c52501ca031616236458b4a03850e28d421c89ab962e047458949a595f201f451a813b13562b444d28b0b00ea36245898b1701de2c324ffc285162a27e603e89db946a44e46a649ab95a226ac17b82ff162e15244ed49ab80fa28d40f7813b134a2c2c03a8d89251a26ac5898b170cca0e143f18895087a14f458a86990b5235aa4f3c2ff15a1276e58a811d00fa353451a49ab8e861d144718b14934b108c06c89ab0872238e90e8b1290eb07244d247739c423fb467684bd19f5027604e90f08c8f096481b45e591c614de396825e846307fc09c8e3a806308c401844b18562253214ac6e1052a1792227cf0709223f02201c2870032286a1b9d4350d310d968f6852086bf1b34275845910e90c76471817c842308044a741b1980a4e02074c0e902b626fc32381b124c21c742c080691132487403d8079005a01dc12984030bb906c632381b081d303a42b291ad1bb638bc55b40e9889e191c03485810cb606c493088990b2e0acc8db8685027601a4108907900c241bc98880e91b85084638e83d500f205347368dc31c964a0425841b18e9201a42db839c80570d9c330802b00ee28720cec2eb0b4608a400f87728057146431b82130056146c37886ed05660ab41b2835f03ea46bc0d8819d0166096c29b802d053a0a2464388fc836307d48d7821315024b2412f898d04220a241268a12805700ac15981b0805718dc156802a860b0a1c00c830480070984001831c86cb01a457b402b824e07d41b29261232e26d401591990e5a263401d855f00ae0bca026c04d06e511de026847693af0134630440b809a102a4e1c04d22e925c6026941292bf013497a41c7809a071a432c04d10c9218e026886290c30134430485d809a2172470c65b0cc215c2443c03f100d081e4c582068f47478c5e447918f4608a2058caa113ae221c0588f308ce30134098836f10a22134417879127e619c2439c5810e42037a39ec0e51511152e03d80790a9625ea264ca69184210f4611446d84da4cf2213cf011fc2408a0e0c1ef128505ae1b0816a8027004c00e8c7c835307d403e8019235e23d20b5c1f5024e06a439e8f17010e01ec0b5842705ee07040fa81270e7a06a403d807d0032070c4578099243a486c05e806723421cc449e8b191fa9070609381a900fa070478b921d03b6486c264846d0ae513261ea84c9152511b603e921b152601f490d8127035207d439e816b003201ec03c802d0a3211b41e988d704b605cca2a446d80fa486c90e812703b6021c0e081f50e7a05ac8d08715033a0f6470a90dd222221cc23644c98a320f5c49991a109921c546ce48d79e663e3a361c07d0032034412586c282db270c0b6816a8e7b0d848d7412580fa0064092814709151b0e0e181e48a5b049c0d4cb35026e45840fa836115da06a227ac03b163d0de61bc811d17de13d45f8807d087a298227ad21d17de0de403e8a6111b210e45f343798d860de436184f5243a2fba27acbdf0a5a01f488187e710aa2d4453081ef0d862fcc001843917ce180c6008beb0cd61304593894309e216a4311875925362fd427a8bec8a5b1b0c29683788d871b0c35f452d8a5a2fca363c36328022ebc46b8d948d8744e45f8807d14c210f45f7464b928e00f2296c2ff16a1))) (q (q (ReplayFast.packedGroup 6 0x14345c34b41977a2ea409d807d098609446c4854296770d241248bae8237049c08d40a5824e029259ccde505111f5e0e387d6966f350417f8ba6966b2e3c17f8ce496672e6417f8d0c96632abc54182ff149d2cb630986b505ee01f409c820100f601e48d491a70e2a23341038289055e14da2f2c0790bc9266e1a4899a96571e5c95549a9a34626a2594c127166929fe03e85c90ece29fc68949ad966e2d0c25e8b388b8f26b42e3403d80f601e403e8019038600f40ac4b1fa6aa27ba58dd1e3126d2c66862951e81ff03fc97b4b178d7644048db86650516517c4314b1582c61aec4e14b13875a1174a2d4b0f82fa01723a6c6210de61d3403e8949926a0a223e8c6bb1291115e22b8e768e8f4a8c3e88b268cef1d1c32e8676835b0d9c0d64211a2ba41e41084197a43e065c9094af7824e2bda29bc24b0a6d2c36181822a9617459473683d11ad52b6603e8019038601e4391848a956f0c0c2af4a5982d6287c05c8c8e9457076c512c5c30419287e1b0816c9383049c4e0416d824e05b2505c3db00ca0f824f0c0251fb927661b08086932b01ec296494389824b447458b26802701f400c801286b701f473741a9861a049c0fa835b02af46bc53040b3824e07d40ab81a901663892429c6df03b11a061fa841a8a7f14fc42980e08c631a046ca44038c06100a0cec7150339076e09381da8287050c83740e581ca18c2173c1d305cd0ede10483b6904b155c4ca4027802a009a22ec67b08b90d4e1a98b0a8da71b4c55b47438e86250a2cac61f0b29008600f802089430a1c250471180fa0062356c6ad19a5178e72987108417082c51245798af2178a0bac17510490b5e16b8d2a8b1316246b449d386f628aa3cfc0690f3d26864e98f829133160444c41bf83d206fa07fc13901fd1b3e03486ce932b158c6e4491380fa244a176c29b05d906160c289d09063123467744e789ce123228bc8310cc511f64c682c285bb282c7c1428383fe35c40ae425184a22efc89c8251177e05ac1418251177e49d423e428384a248745df425185ba14ec12889e1178e2b645cb8283171211f44ca851717750a0e1418a59087a0a145e1425184a22c345e1425185ba2b645d58501050a2e2429d8251172d24c61cc86c7943e4572340c6810d8d0b7616e8bc70a7601f477c8bc3172e0a145c48bab09fe24c44d042dd85ba14ec1408bc304fe3be216ec07d03ea2764144874905b927663a682dd85ba2e5a4d0d21d17562efc27f89a0926309445e3837b066a0cf49ea8ad90172049c8f04251977e276419a8749050e296449884391742414c301914d0dfa46b4371851b10e62b641f983370bba09445bb49d9977e26868d1828714b22efc21c8ba11262300414c499582ca1d141438a5903e20cf416f91a3134212245d54517977e0a1c52c8517178e0cf48d184391742180c1f8842d07820a6228bc28714b2143c36489d908722e8223ecb0f17862f1c5c48ad9067a01f452c921f0fce1f845cb87990fba21ec90a8b1309e22eac5dd946d132a11f428b4b139cfa10ec5d04b0f97862efc586c43d00fa2962585d2b7050e00ac6ed4af9a43a2c2c1e88d6b15f2230c14286bd1efa2be458583d107a6230c143877329320f047224b0b850e078c2c183d720d92bf683c915683c70f841e98af915fa35ac955877315f200fc1e98d6b00323df40f186c10c461d5c4dc8b6125aa3b920f1cf7d15f244040f14afd95f24ad4443832a95f32c2c57e91eb0b0a2be40ad4b0b95fa47ac44e4afd94d2011407b86b08aff15fc1644af987a62122579cf7d090e3bfa578d36d04bd2b761c191ff1285229e453825e95a716e46f34ad18c761a8255bc251065918ae30f887288ab18ac237849f08a92aae8e690aa8eeb50dc00c8774917b239c01688bd21912a9e4a38dc295433b2c01a8f08942b18d450a4a9f8cca35ac2d487c495134884a49862295034ba445ec09303c91e061b187928e0752f41249006839f4f440e7870289771f9c3ee93fc81cf05ac07344a18c0a180c9f543eb90ba213216fc7391b1a12ea082d3bb0b3e10ca04ecf27085e18d431b8706809f128418883d300fa0f5c01f8069020a44e40a887770296054c03c921502d6487438a8289255622f4016804f082a2052027d2bd243a05ac90a927504be0fac137871b0e5e14947c7809d1e0211c4027410580f204141eb803f00d205440a982c30b0a0b7c3c081510586052c0348a1d117a4c3401683bb091a14847c84781820a01f40a882c31e020c347c783d300d20a2495e88c7154612fc26184831f221e0468985c914ff10ec6a947818b0a39b495581d7261a066c68b41059f1e0f5c1e9803f00fa0c0c03c87811cda0ab415584270b923e247cb8105257a1d9c3778d2f0d12127c8274105807e0f5c03e8303055a01e418682ab0f02109c1e98e6d00d23e5c0a98289143a3e540ec86df1f2222f40168a7f27d6041253fd483081e1dca45ec61112d6097a3c0c069129a0434308802c894301e41e9807d07ae00fc0348a7f0b0a201c250865924de45a446a8c3f1c32047414492bd117a24dc136871504be104420a80a90f024f5c54048bd9b8a150a250c03f07ae0f4c53f88070b0a01e403e8069151222f489c91a924ea487410082890e2e385c05a9021122e051c25048bd9b8a16140348a9f0a864cec95e8dc30512) (ReplayFast.packedGroup 6 0x4ec6be94cd29ee0c3c1e0920507ca307c1bc8e6d03aa033c10b88a5088e1ee4a3b870909a2370c2df85d70516337c1af92c10a4d089e0da84f10a7223e409381f502e224fc40e41b580fa3a0c1138c1f0426339403e8a9303de2cd460387df0f6e1f8c44a8b8f036a333ca80826585020de20dac66d0e7e06d43b991c9251a35ac2d485bf091e1a4a0dac60304ca06d2113c21300fa2a4c59a87ab19c601f471b874919c2339454981ef180e1f8c44a89b7299a1dcc66e83e71c3613c432290530ded088603e8e368427047403e8e3711b23a0a092c07900f604920edc3110f0105fe30a86db10c9055e10092ea821f09cc4a78790820b04d4087405b8446016c0824113983207ac4b340f581521072044c22121ad00363c7800500722b8c00684871ed501663888ad2801b1e3c002847b090e3ec4006817f00721e3c08980eb001e001494184cd090e04444e38e471d4a3eac0ab8fbe801b05fc01c878f022603ac006800f000a121c3bf87b502220e7c0ed89c900b2494c76440599c8e4d54109803b00b2015c01691c90112089c1308fab10fe3d5a02cd35505b200ec7239283099a084c7d58f471f7a163417692ab00b2486401680f512d64f42176c49d095e3e8c7df897f077d0b662c083d5255a4aac258867f1c69076e3c7800508f6121c7d841998b9a15e20bfc0390f1e044c007800502220e7c2f79451099a12447e68039141239647d783ef218e1fb48a5415790020fba08bc12703ea055a066c1db019a045c89c807d02d646a40cc80e50e2e30744a24117807601f42cd816b0402399c40a40cd83b644e403e8289022e092c066820123521c5438b827b23c64b2c4a4411785b2076c89c807d0512006408b805704e601ec10087c8822f076c08b817f02d60b2208bc3d503b644e403e8289257a26cc20490cb04f6045c690417f82fe0b640ed913900fa0a241ea82ed068223ec12c8ec71ff23fec80187fd1fa10d0689c811d0f2e1af2189c2490692097a176c33524ce157216cc3d503b644e403e8289257a0f5c03385a90eee04740b587311a4210241358ef10b260bdc7ea8385047336a43f141db80fa23f41ea92bd244e01ec73781db00fa39bc16c84c911fa0f5495e82ed042e006403385a904721e943e692df06260d04736813b103e48121a0cceb152a10f4674431380fa23f41ea92bd06ae01f473782d9099223f41ea92bd05da085c91392b51e8e275467c84c31d050bb65f08be3087a297a16cc07d11fa0f5495e82d90ed64af49138e39255a1dcc7be42d980fa39bc03e83d711fa0f5495e8ff700f6076e47e92bd05ee006414481db099204e48db82311aa2040477241db85fa1a5495a41ad882210b2008c01115ae0b640d68367178906b616c8335035a2ee40088ad702d62ef45d4807d14ae1ae446d81db04a10b665d4801115ae05ac5de81ad177213cc03e8a5703e2049c16c8b8705da2f141898251116a130c1cd864d10a22dd444a8435161a2da2189c01103b62b5a176c07d00222b5c0b582ed04a219748848e6e85db004456b82d903ea049c8d78ba902d62ef40d68bb909e6130c35b82f714c10b6600881a915ad06b603e801115ae05ac0b881ad287a144473741ad80222b5c09381f5035a2f1419a82ed05b22e1a176c3351752004456b816b177a01f452b834516ea1aec46d82510626029216ccba900222b5c0b58bbd00fa049c0fa81ad178a13fc8d184bd172a150c3548bb2835b05c428981ac80232ea4497892d09262ecc2d88251097e00445ba82d9092e2ef216cc01116ea124c5d985b104a219ac5d484bf02fe44e4a3f82ed05ee41fc09c82d9177244bc08891a685b316c489c8251170e00445ba807d14ae2ea42948bc50a0a0b641a588ac85db16c41289139170e1cfc0bf801128fe2dd42498bb30cd62ea425f807d14ae07a41c088970fce2f143ee85290b9e2ee2008c493176616c41288ba9097e01f452b817f069a2f140088bbd24da2ee4286834111de19dc6c84011869a2f142498bb30b6209443358ba9097e080489c8b87112e0cf417b907f1c9a04e46ca82ed17721c742d1817b00210d3642c8bbd0e960d645c3834d0d96124c5d985b104a219ac5d484bf00fa295c0f4863120fe306432286f890b30d645d48493176616c412884bf0a761404318907f0d6d16c62498bb3175201f408e8bbd0a0212f42d88b651c622e1c5b4909910a220bc1cb8b39177119de29383f108722e7a2d8cb751752124c5d9811d177a12f4497892d092f19bc5e283591e522e1a249c493023a094403e8a5703d2124c89c8b87092e2f145d485050c9a16c45dc812b172916c619e87390d720c5c6918db2892f49d4249c493178a2ef45d48497098609441888676892f124c5e28359170e2ea45de850100fa295c0f4909910b21fa424b86770b6241fc4e945b189262f145de8359170e2ea43188f2916e9125e1ac8b87177a2ea4280909910b21fa403e8a5703d20bdc18889d289272ef45a0897910b21fa424982f7061a4f3c5c34493977a01f452b8b41125a07a4497866f16ea2ea49f38b690926111c73a8251276641fc0ff83411b3e0e32249d3e716d225e4426883d0f6e21444138ba90a0201f452b81e928da2ee40bd850d03fe2d941a0871904a24d8c05e864d0cda08f41378493092e3a445ac80390b62099a286cba90a02)) (q (ReplayFast.packedGroup 6 0x4c3c066807b1f9e105a05dc0ef00fa1a9c18685811d1e50344a285c51ab216644c880bb02d20f6a05dc0ef00fa1a9c4998581281a17146ac85450b32165c69080ba821326b448640bb803202ea077c0ef00fa006423640ef80ee196c03e8019055a0adc56986d30d4e16e432d830300fa006456985350d0a0adc084921d05720a1417b85810c8a16a40778113198a2a340fe851f035e34a20fec2850b5219142c082f70d4e0adc15c865b00fa006456985b9060614d434280ef02262a3490e8cc5180234a2089c07d050a48742d486450b020bdc35382b70572196c00c8ad30b720c0c29a868501de199408484f10226147c600836903fa240a1b4c2f7170a327460a828117ae085c6cb87bb0f4e08da089c0190a1e06bc72440ef8a6a1994084921d00fa0064077850f035e0e3c54f81131892259a0d7c3fd168903be33284f1243a01f400c851f180203bc0f7811306d21f9c42a81af213237047c74369a20637041be41af8f321f740d78d41168631fc6ad8369238d06be3a28ac50dde10e45928c6b035e0da623893fc82271e141b48c0681df1994089847d153e28e451d80ef145d11f651f8aaf158229ec55d8f0123f611c425d411387ce044c560447b8e0e455a236c6a706811016499879d0cc50d062c08d591c0a0d042e243e983de07ac51e43b58cda19ac614439b93ce3c0a1c0c07d15450d9e1c081fd06ce2f6a1c0cbf717f221e453184491d6d0d9e0fe91a3179a2b821a8c35106ce07f48d18b25066e31aa1b3cb9d05fe34921a8cc99189a327465081b719350c764818439166d0c3e5998c9684ff0ed4377420f85d65222102c2050dea4552084d2610a6902ee47e92bd051210b468f840480bf0d8c084805f0b0602ec18e80b704fe156c10782bf058e0b1414e8381061d0c7612f846d08350c3e0208e6b07b509fe00e80a9121d04262cd8c590dfe02ec03b85ed27220b0c02f850f029e079407e831d04be02a4356405f82120afc02f827d0ffd017e08482bf05861bfc05d855900fa017c136891304bd017e1b3801d00be4972084c0bb27220d7405d93910ab60b1c187807d01761564084894904be0a04a17929c8213527c2c1807724624c8ca92922105020334575938711f902ee1a8859b07361b2c37f874d04b6227c0e4832d02123f6c2c180771fee09fc05d80b70baa39ac02b83da8177083c99180bb25a613d21cdc6cb06a21be21a6c30108f90c3e1b1949c8093080402442e18622182c01092bd08620f0c1fa83f31405086e5d29168805300a423d8d3102620e6c6a2801105fa0c3c6a38491091e2cbc655921f0fc61f3c03e8aad0fbe1edc170837925be086c95187e110f61f4c249833d0e6627d41a68de518e61aec92583e9051f0a3c89d820a869b0044014839b1a8a0bf423d8d31061e351c248848f165e32ac90f87e30f9e4b7c10d87e70fba01f4249833d155a07a44f88d39242651b41a6896105bd124689c847b1a620e6c6a2801100520bf41878d470e6601f4556848f165e07a44f889f51a7e140c26089430e8e4bfc337864505160c341aa8c731e360a4223dc9f3027611ec18681ff06aa446c2f2815888f7123c597830f1a8e12c41cd8d451956487c3f3847b092234e2258c081021d00a661a8029119631cc0ff8303061e351c1cd8d45091e2cbc4f889f506aa44e413e838d1a7e1c54337910109823cac6984029861e351c249848f165e32ac008839b1a8a0bfc61a873300fa2ab40f4802918e60d2478c8bae8053487c3f0887b0fbe1f4c3f38799067a1aec4cc87d1249600a4a79913b273a1f2c8764493891e2cbc2788503242a34fa187c30f07370e6c34a8caa8737047469f848f165e0e6c32e810f0926125e8d9880e861f0c3c08744919a7e01f4556848f165e07a427b81650922231a23dc47b021d123e08783ef86c202e40b6439b9a8e1cdc03e8aad067a0e6c3f394e68737140c03e8aad021e14ec46389f30b7a0c44698860b07de008469c839b019e370c60e43ef867a21543cc9099037e2672187d20d1a7e10d4597830f09ee0fba187cd4500fa483446384931a7e10d4597835919562ab40f4848f0fce215484c8b27061e35f4698448f9a8a0d64655920d091e34fa249c435165e0d64655920d1a7e01f455681e909e2143c69c8165118e076c6a284910fce123a248c8550fba2c9c69883c11afa39b41f2844709a5123e6d18010886b146c21a43ef87de34e223dc07d0d52231a21ac127017222fa1f7c3ef021d0c3e1f983f513e61304698813b07822c4c8a2830f0ade0f6438e85810ded0fbe29d807d07de0fc446343ef8a1e4dcc364807d155a10e468586a9253628540ca439b80fa42a416c438180ae370c2cd91e300ae2ae42af82eb16dd0d9e144922129261d621afc0b1021d0d360cb946d099e49121a5c4bf14fd0d165178a550a06296a1a0c6210c550bb61a888a085b304744634227849240da109c1d5039203f408482c2836b04ec594410f836a043c645807d050a3a0a0dac10f2272322a087c07d152626dc1bd81ef0426339459a8c070fbe1f4c0da921d02d608046718289059210ec667860f01aa49d490a80e70862209467384e107fa043c85d823d0492492c62e41b58426339403e8a9303de2cd460387df0f6e1f9c3ee87e30f9e2e3c4db8ce1036a3a0c71b92710c06089c1f387732392) (q (ReplayFast.packedGroup 6 0x7240fa87d50b0600642dd8985039a28b42198a0b008a03dc20e8c3f022207fc0e5809509d60fdc0b484730e1a0d2439888c90a862a9416c850503d5025602a814f029a0da435883d100fa53c40e481f50faa160c00c85bb130a073451684331416011407b841d187e04440ff848d272e515c12f82af1192150c21b8aa5239a1ce40f540558622015410d815b007e004c1b483d700fa00643588c1d0f9203d440340558436056c01f801306d20f5c8b4807d0032056409d81350d624d544bb8c1d07a649bc21987c9014a01548e694f107ca0c7c04a825f06c60d542468f7f12da242c552843705f2065c5368c2b0876310210dc0a5008a086c03e831f06161ac41c9801900f22a9a1c9c07d00321d8c04a82bb04bd0c2e03e821b008a015400c85830b760f5c83c911b0ec603dc1fc83fb0e5e19d447985310bb21aba10dc04506d201f400c821b07ae1d8c07a80f6812f094c04b421b8d62011415d807d003247ac1b4815d01ea1d8a0aec07d0032179202ac055008a0abc159831106d201f400c86b1145a0f5c2c180f700ca16ec0ae876322ba097c20e8139278a03a4447405586220e4c31b830b00fa00640ac815b183a015401f898d05622d9410d8c0b05110e4e1888a6880b74af402d40e9804a00540744369862201f400c83690b86160c1e885bb07ae029408e8c3f02b6457402283b100ee28b43ea8393239a28442328dd887270da41e883d720f2056c2c18045076210bc088915d00fa170c2dd8c3f023a0294278801902421e0429086cd09de301420f816908e6266c1aa873112da23240f5c43703d60cd414483830eca1f8c3f382150f9e1e648e383be86d31ac41c985850566473493788d5008a0ec408e836900fa41e41f090c92156357a1b4c3930d62161402283b1024e04748b4807d003201e41e98c3f24c6389c1b443938d62161408e864522d249bc278807d10ea056c60e83d3007e221c61f84330762204c1c9850f09de18d42328107239a0af40f381ff066a0a241a48765042a11443988aa5086e150c1c187e30fc21f3c43d86e90d760efe51b8a9905f24b7c53b4393a4de1ac440980a5023a0da69c487930a410d9e336886086a33cdc7b341fd83fa113c7cd43418c9a4b1a18ec52706390c8656a8f651709069636b81a506420b0a193cc331a12365c5d34325a6663f3218ec539294d021640d808483bf040c32a886c81f703ec0ef4263882a383c0d185570a4e01f4042c1a30c7e2acc99180852352012427483ce848f3c6c1de420ba2ee3cac0a0886c8003127c238916f106620ec3af878f00020efa0c0c5850a2d059e03f85cd0bce1c2c105886f0302060c8628705048e4dac076816704c61f5a171c2e307120e2c193430f85c64bda184c3871c310b8603f87b326d509fe21b8e630a8507f61c98f0309123e820d7c325124505d67be8eff08e212248124169a4c6119415f411fa9563e12077c1c70f7e2572074c24b122d031630f940c813730bc17c8ca080ef01dc093807d02ea096c11e811f23d6160404d82b301760f5c83c915d008a0f441cf81110c8a16a407781690db249d412c9183024226bc0d784f10f3a103c376850f0c2603a4350828125f608543328f2b03fa3df4062824196620c7418740c586ce126c1a880c50946099a0fec0bb053217240fe8ecf01ba3aaa0fec5c90ece17a443b8817087e17243b3801b132e09fc6e082ff237906be03e80190be210747478095171905d603b809b02ea03bc15d81af04bd047e08f8175813605a61ac80ee823f026c03b807d003202ec2c0811f02d2048409481fd01d205d42e282890b321794068824b171907f62c08e8f05023fda0d7c07d003204a4090865b0b02096c0ba859b1d1e08fc700863f0be105d603e80bb0b0203a4a068c7082d30aec03b411f813603be03e80190681026e34e86a30b8616ec03b807d003202ec2c0809b019a03bc402853081df47ac1ed811d024e03bc3c0852681df457408e807d0032258c97d8b4901de0a2415d8e1881df3c8c47e409b8b8601dc03e809b023e096c4b7825d0512160403e80190b761a74077896f0176457408e86a30b86049c81c852305c2201430485dd0d9a19242468ac71f21047e03b807d003240e415d88a6813701f400c807907ae026c553841a813701f400c80a91b8501de03e8019017616040ad807907ae01dc2dd85c30d461a7405280cd023e2c6c04d87270cf2090420b86cd0c91047e05d8077183a01f434a85c30b760a2408f88ab04f5047e2c08659000503be32b8003048101de05d815b00f60f5c03c8c1d00fa00642c0834124ea03bc03b811f0c42187c2dc85b70e4221cc8cf86a106b2094c2a5802d04b604f44a08cf7021e2d840ba88f115e6147c805411f80fa00641a08581019a3484a06889906b2251421040778176056c03c80ef00fa00641a08c1d0b0201dca06827b061101de05d815b00f601f400c83410b02188430f85b90b6e1c844398e0100ee0d8c12f8df108261062077c581123902ee2c086a701de101405d411380fa00640fa8995023e410a05dc5810d4e03bc747807d05ee19142d482b70b8a3484a0685970b3247241568d59141a0ae418689d90a8a0a2408980bb017a48a413780d500ce01ec12f8987013236ac3718731086e2a8c46487c5127a29aa089c07d003207240e991610026) (ReplayFast.packedGroup 6 0x21a127c07d049d1f0603e8bb4880b01f420243fb80fa0fea052c07d01490fa603e83e88f7f1c4450347bb8e22358a23dc71108f5090603e824084ff01f413f42d980fa0b62363c7110d8d1ed638890ae868b01f41a247b380fa2cc23d5c71113c11e963888b128f3b01f47f744d78e22135a3cbc7111719073e38881ce8f271c44553409d8e2202720f1c07d03c51e463888a6e8f0b1c4445e47818e2224c23bec07d142d1dde03e93ea8edf01f43b7476b80fa2692325c7110c9506c638881b0805701f401547638e222bda1a3c711068d1d3638888e08ddf01f437744d580fa1352233c07d08cd122e388848a88af1c4422b44f98e2213e23a5c07d137105de38881768e8f01f482547398e22226239bc7111b851cce3888a008e4f1c44460472380fa1c8a390c71113011c3e38888d08e1701f4520470980fa28da21bc07d086d04b6388812c8e0f1c444e647018e222cf237fc7111c4d1bf638889768df301f46cc467d80fa19f237bc07d1fa91b5e38888688da71c4477246cd8e22286a364c07d28b11ade38888e68d5b01f451f44b78e2212da354c7111a2d1a9e03e87008d4701f46f5469d80fa29d2342c07d144d19fe3888f10815701f405543338e220cca221c07d088519e63888b708cef1c4457244538e22114a33ac7111a9d19be03e8bdc871f01f41c7465780fa391232ac07d1de1192603e8a308c7f01f4481463580fa2a92318c07d1df918ae03e88c88c1b1c44514460b8e223012304c07d118d17ee3888e088be301f472445ed8e2225a22f4c71112ad179638887c88bb31c444b145d78e22273a2a1c07d0a85175603e89fa8b9f1c444bd45c98e22182a2dbc71111e516d638888f48b6301f431f45a380fa23fa2cfc71112f9166603e89828b1f01f43be458d8e221c3a18fc07d063d1606388945a8ae31c4436641798e2205e22b7c7110ce9152e38887628a8f1c44306454580fa4c8a29ec7110ae108fe388823e83871c440e140d780fa035a298c07d11a514a603e88ce805b1c44016451b80fa2942289c07d1485144603e8a4a8a1b01f452244ff80fa28ba27bc07d149113d603e8a7889e701f453844e980fa291a06fc71101bd134e03e8a5e89a301f452e44cf80fa2932264c07d1471131603e8a4e898301f455844bb80fa2aa2251c07d1505126e03e85c8892701f455f449180fa2a2a247c07d1521120e03e8a9688fb01f454d446d80fa2952235c07d14b5115603e8a6688a301f4519444f80fa28f2222c07d147510fe03e8a84883f01f4546441980fa2b0a1d1c07d151d0b8e03e8a9c859f01f4529428980fa2a1a143c951159a26a202fc07700bd047ea4c8077023e3ab213cd27727521492101c641189d077e13682e905120c041c4838b04f2167c16741a380ee35aa00cc2870032414a079c0f300ee2872079ca1d04ba26fa043c0a50dde240c0e08e78810b097437e40738c9a19ac25f8c0280db15d47ca4069891a1484a53404f809e3a7403c806d1f223e3c29e80311f0e11fc0348f950842105c2be870f074203ac3f988390996131424e807307aa3e2424f8f8d0c96101c78040738d0e00c47c3857d07421fbc4088f9311d20f6430c8029087e39ec3ac84231ab2375a036cf911f1e00c47c3847f021d013e0338f911f1e14f40188f87006611fc4b98f9507c601dc7cb86df0dfe0e8c3f98839098a1274343921503b100c67ca804f00da0f84018806d1f2615d47c7804f1d3a242430c80851ee6372c03985b4810b01b47c980311d8e013c74e83191e7e0214017857515de3e2c20788c31ba60b8a042c0311d8e01b47c98f8f009e3a747c883e11212186418c853d1e7e111440c877f229237847aa403180da013c1f0808726221054474803123de068c1318557010a2c8c58e80d980fa4ad2043cf8f00da3e4c30c85751f22021c29e8445102221c420c8585211a43bc7c5408780da3e4c30c804f07c2010c7c7806901b203cc7c88203083242340438029090611ac78081df1f19021e8468f8b1f1e3e4429e804f07c2010c03488092a3635fc04381df1f1a1dbc235890083bf18d40ef4087809e021c8b084ed091910667c78f910a7a01b47c986191f2e1bfc24086df0052546c6a142039f1e0eac2c284191f2d03ce02780d907c24c4420a88e9006247bc0d182630aae02145918b1d256900c67cb8f931f1e013c74e8f01058a00c49998f3f22563d8a036c3d104063e4449d8f891f1e013c74e8ec71212107c20781d7263a3e3478080f300ee3e5c036882108a9107e0178f8b132e396a101cf8f009e3a7429e841f1212113c278864509021b7c37f8ab10406350a20fd3051f1e14f41e88411132e107c227c0771f2d107e20884f10c8a120436f85411a86151c68744198902043a171c25f04da0a241718e94849f006401d825b049d101667e8cdb08722a721fdcca3151e10e466343bf96c6026e04d82fd05fe30321d8c361022d06563a481948047008c08743938c323f32185c5fb29ce448c3ef858f12bd0b9e2d482f70d1e485c12842cf85ce02440f2421b8d76248a0fac0bf10ca270c3e082cf114907ae093881c81eb41e46ff40a5974e2e6421c8a4e812b01540e6807d003202542c291eb0cb2115c0a681db03ea053c1b494f100fa232455282d90a86141403b8232812b01540a7814d06d21ac41e8807d29e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2433e457f82f615cc1a4928928ae49345e7457ba352111c6cf457988a22c0c21c843d15f600245824567a06e1afa1b2c4370c560f9c19b836486bf0d7c144454f8ed6097a2a4c07b15b10d4e1a985d083470d240d1421b8676086a29fc1270b9d0bb636582ec89031564240419d8e4a067227cc4f90a4d0b961b1892a8397072c17245238e6e27f228ec5710bc513d697b927c897715ec7fa41dd84ba07720e7c683039d12062b4879088f709445af84f7283e2e2a0b8c1712879118629680bb02d6049c03c807b02960f5c2458461024e03341b08a3488c3002422e92e905021c8a22ec1fd0441100e3b3849a8783035435f436788621afa168c36f06cd03be1b882d105a603ba1d2d00509023ffa063c5a3018d0d9654c84f4818f3124063877c86bf112421f432f8e761872190c9e50dca286218dcffd20d2421c3469080861f3c8414442a58cee148214dc4a3087a32a202dd0ab00b506ae0188f86834736ec29180de826b0f242fd89a7005904b60ad809507bd048e95e854281ef029412884c306422f02050c12d01423802058c9f70a92096c18f8097071e36b448f409780860eac054845d1c0100f62df854905023cac058803d20f201840a1804507a22c2c95586d70f564c3438a8725005a03dc3bc806507ee025a01ec07907aa053473692ab0dae00f432582530c1902c61408c090b7e056c43a83d51cda4aac36b871d034602c412c8ff1058102c694289748013487400488d9024604d40d5829b0ee602c214dc13b245248120d5c1ab02cf16fc2dc80770f4102c60d5812302ce018405d8135243a002405880b30a4e14e47dd40b184ba043c0588a1f0a4d06ae091816707c504d6091816707c6048c004813502b5061631085b2826b02ec09181850b7e16e43d08134830b16fc004922908ad04d630180210246059c004901f0d9a48740c2412382ce4874004860300f604d41ea915729061b4c60e80bb02460fcc02c8461030b276c1b0825d2335048e004813507aa455c60e80bb0b7e16e43d08167001204d41ea9157183a02ec90e81230a4e0d7a091c009026a0f548ab8c1d00f6180c36981cd2906487409180bb07aa455c067825d136a393c28e83fd00b22b44161416f830a371209acd6b251a180c3ac807b02ce0a1490e800911b2008409a87110da61adc380831b118637fc2f483ff1322147423180230d7a3df209ac6030c461cc46b5928d0eb201ec0338167050a487400488d9004203ac0b790c9085a0ecc0d58361255e1dcc09a81cd02b20bdc05e8809136a212c95784f10132096c9a292c3088e3e3c08787471fb224f40f88c93131232320d5c603219202f4311873110121d6403381ab09e2149c8cd809904ba093c935829b1f1e19246408c490a7d0a6e1de8f87035b277c78041ab8c061d6420b81ac82df04d40128d6b251a180c3ac807b02ce0a1490e800911b200840b7842b09160d940d591f9035b14e43b98fba83572024301875903561b2412783f113f106ae8cd87730afd05be1ec8167a43a0024301802102de0a6c03d83d707a61b4c3ac8d6b0c4620241409157026a307419783ab07e206ac246816718b20c3c2b1911108f5059e1e9915707560fcc2078603035a07541eb82851c22037c181888f0c6637bc15289ab05860cd455086131f8a3e947e18f091d963d247ac90670722162c0288166865f002414d83d322ae307417b81cd07ae180c03d86d30f721d640b78285243a236442488070ab20e94072825d0c0e13c419787731f810cbe0878773065d0e9603d880705ee043c3b98fc1065e048c29c432f9c820f9c67d864d19f90a6e3018021001205bc14d8285243a23640ad922905ee455c1e083d10eb2230c50f832f081e0fc424694a705320952197c8d900120a14301802102de0a6c914915707a2287c46187590782056c90e82f704aa0c7414c425592aa3b2412a868485372bb418f425581ba3a92049c8c305e50026301802109761d543a48403208e0e943ab80930252049c389853923de156c7c8855d02ee0cbc19881010536095400486b72191100e09486030042100a1d2c1290c0600841d284038242100a1d2c4bb0eaa1d2409481270c06411c1d2952503c10e9625d8757012604a409387130c0600841d2804f0aba0acc0bb832e874b12ec3aa87490ace1d5c0498715251a153c1d24567824e14e22a7c1270aba23bc087937b08010e963098eef2076416c82c86211a9600dc1d291df1f261fbc7ff85790ec21a2c2a740938c06008439b80cf1bfe180c01082590e6e549415a8093128e482c264caf900c112ee3018623004212ec094814f0292180c01081210f0912ee25d806107aa1e4ca4144bb87ae0f4457e44618b7e114e2dc87a0888b132426084a3032e12ea13bc6390d41088e640864915b62b320f7c4890c5d077e63f84bf18f5044e3a492231511031e0f7844480a70c0413e8222809336b4156865b0572012405d83e301ca25ac46e846102250126024825d01660124156865b0cc20ae4079825d12d6031c12d80530ace50f446e835913221bb437886bf04ee035455e845280a700ec3df93c300a622bc93040498092077a1cdcf3b0735077e18180f306b2096c35f854503be26ec81b81a083bf0d64330865b01e6096c35f800301ca0ae49148e81255501f603e81de8e231c4480d408780fa) (ReplayFast.packedGroup 6 0x5840ba817107b602c404b80bb0b7216fc0048417011617b40be81e3895e1a820bec46511d905860ba817107b602c4004814f0152048439b83c900ba0584231846909b905860b880b1012e02ec05180970b7e16e405885c3001205c40c0921d02ea0f6c090814f01521cdc02e82ab056a096c367817d0ae21a840b083c905ee03cc04c86ef09aa18fc73f8f8f286a2a7c57488531f29060605c817582e202c404b80bb00124874489845c82e3025c05880658176019204bc181243a025c12e80f302e205d20c0c0970a5a4874079852682eb05d4058830324f6529a0b8c4f10a7205c447c4175a43a002404b865682d348740048656812f4874058830302d2025c12e948b0062267a04bc0b910120024058830306220a14079833504b6025c0c0864902ea1a8a0c0c33505ee06046408d8302eb217c0ba409784b602e440491c907c60c7c04b4181818e10e40eb87670301075e0898c0d19464ecc31f4181818e0f9c278848d13ba36fc1da8c6d1cfe4a1c38541698172002405280b106060c4414282f701e625440b481b503022f020dac25108f6130c8d1418182d203cc4a880b1050a0c44128943500120294181809916ce2b545c283cd11ca2ba414c8bb702c20f8c8e48415063e0eac2ec4169801202940588809050a03cc19a8acd02d2096c0bd8175865a18f429082ab055a11d20b4c80914e503d620a852681632894079825d04b60a14058816900c248744048763063e03d48ae8331044600c20b4c16900c102c603080b102d301dc03240b187c20a049dd949900c220240ad80f31efa098ca8d8299036a002405840d7811e035a09dc65d092d046e52c8b0282273314694841e821f022c0f040ff85de42aa067c2bb02b9027603c8792810b03fc1c04055a5121afa01fc767087a002401440379046031a00dc0371d8900567ba800b9d363e0c0058f7d002a006c208841500aa033c90a841508220f4c1eb803f010a02e404e408581720212067c3d31efa0f5c0679016813b1a1c07f88bb0862034c04e4085882a0f4c95587150e3a0214246403f8d0e00fc94583ab01fe04eca8880790bad015600a801b082a10441e98f7d07ae48744048d6b076203cc9558055019e1234276876f10ea09740b440cfa05a1fec80740558d0e402480b909f09cd006e57c83d7002a01541e981e322721afc95e82dd0036335a02ac03f06cd005600a8af907a61a1c02a83d7002a35ac95583b1101248747be803f081e01e41d588bb0212033c089851706420c6c0c3848d1dfe192c37e40cf8762487408483d713a233bc0c38278802b01541e98f7d07ae0054067813b096a075c0f1811b02760f4c25a81d7097219ec39292ad21160f5c03c85810c960fcc1fb85db183a150c13d809c819f0f4c34383d701fe22ec0f183d3257a01e401f83d7081e0fc41f983f50756046c04e805b244a37b41038c1d2a81027667786bf06ba123200ac3d3007e4854595840f03ae3bd493a816b242a44e40878525002a05d202acf7d00aa0604151809d227246a41008717016a033c388409d85460f4c1eb809d083a078a04ec58507a61a1c04e91c91c560d6437a854f09ad02762c283d30d0e00fc07f877502420272151c687007e0f5c90e880907622be420e80790546427c37f852085470f5c50e418181a6015c1e990970d0e0f5c4438181241a044c07fc34b0c1101567be83d7123d002e7c18e9b00163de402a800907ae35ac90b8251076248747be838f081e0eac377807901fe044c28b89dd2062122413cc7931dfd03fe6778a1d13b90156151805501fe103c1b4827881ff046c90a83810c5602544ad405587a64af401f83d70d7e44e40d481ff06ba015412880d9081e0fc41fa8965038633bc0ac8057131603fa151c03f054610441b3c73d011614fa151c00b1ef108ce90e8d6b21aa08ca005cf7d07ae172c16e8f810aea0f4c1f2801b1eee162c1dc85af1006219c1f6875f0016215a13ccaf919fe336423e423380120e3a0f2c49f1b6104de29c85270465024649a825f05d2165404841078cba1ac2067c0e90d7d005600a921d020e1384067931d10920f842ac89470dd60f042044107a3521c4c00a8201019e4c74424804507c2156c03c8151020e1bfa067d21d07b203341ed4015a3521c5c00a83c5026e079486480cf0e6d07961ff8736826f005490a810f078646a43aa87130e2a05ac100893906ce138421583fd07fe13640f281c300f6056c00b83af01be04dc32182a3055215742134137a42a05ac15b82790aba00c200bc3e3017617ba00ad21523521d443aa87170e2a1cc40b582c90b26080449c80e709e2043c09b82f7070a1f9c3cc8015002e2bac1e781511ab207f200bc16b0592164c100801700250056073816b0592164c8d48731040224e438a87170eaa1d4409b82f7070a1f9c3cc84f10e260f441e980151b7a0f3c00bc5730ed2157200ac5570ac2158c3fc91ef002a005c8b0840927e115ce009878300b904de8e88201220204dc2b983d30d7e03a43934137819a244409b91d48ae7043c6eb85631ab22d84083869a81cf15cc2e78c930b46323408784bf16f6487464885ad0ba2039c64a816b059219ac7208b910d22224c43d821b18961b5444887b70afd174693a85728b9f04742b945a38ae6487403a86f68ae715cc2d18c8e8b67023c4c845a38ee2)) (q (ReplayFast.packedGroup 6 0x64142801b01760bdc90e85c30b7e16a40be8009007a01841f2840d003a0094310861f0ef212dc57582e5081e11d431f84d5012e111401f8d37032e0762030c01b243a05f400f841d0d8a148201ec01b003202ec90e817d0012007c17282b5055614840a3841c80330a14140803d030214cc2df83050036018400c8103243a05f40c6848d081e00f414285c30b7216fc0048621034e1e04111819520a9069e00d80610032040c90e817d091a103c19a8fbb032b018400c8103243a05f424683e507a20a1401e8181255a170c0048241018e0f5c0ad8111135a110c849816503221e5441e88b92426355a0c6c01b00c2006420785b90b7e1d2403b8720803301841e88285007a0604956813907ae45740ad801b243a16e42df817d003e10740c6852100321b1402c8e010a6a096403b8564831b19dc30585690e1900f603083d722ba056c1e8801b0b7216fc00f8195083a069c0c6850f0ae200f413b81b0834f065403083d71d363df41e8921d0b86002400f8b0b09361d9c06e80771db63ba476e8edf084a11bc6844195803601841eb8e9b1efa056c1e8921d0b86002400f840f02060634585849b0ece037476d8edf03ca3b8a0c6d37b2a2e4652081c01b00c2103c14083d722ba41e40ad83d1075a16e42df87bb07f20fdc081940504161e5a06bc4f3036e0a22030c2810036018403c8077003e106c00480d705ca01ec00d801f0842106c90e85b90b7e05f44f1852107f215c41fb84e10e22070c35080590dd618ec1dd4181a43a170c0048b3f015610e41df417d803e287a0bac2510d6a2cfc56591c316b905b60ca801a811b0234a5941698e4626420a3c01f05023a2412f40f38a4220c2046c6e11ae5008e00f8613069e52cc2b5906705aa3a3200dc169011a0c0c188828505ee007c004921d01ce008c00d816d0062031c164855d067a0d4c6818cdb184e0b8c603828104be03043ef8be5047a1edc10b82668037023400d830301e649ec04682b7243a006c296816901e60b9418e402382fa006e046921d0622051c079801b07a635ac95587728037007c50f8175011a0c0c90e80090f820c441c780f3101201e403d8151050a039c0b4814705ee006c06382c9180e1f7c3db852700461c1c223818d1b2e0a04337417d81e60f8a0a3c08d0622051a0bac0f31439051e14280e7028e1d1439f921d19f5051e90e8281011a0a1407382f7003e05d40be84830a561f7c3db8303028d05f609383e709e207ac45f88f682eb0a04046828501ce03cc17b80c705920e143ef87b70606051c9ee8009143a10120a3c48317262f84610950100123352079d21d011a03cc15a80bb137e03cc82380f3263a051c07986210c3e023405d8009044210043948059232a1b4435084af02a20f6a0a3c0f30c42187c04680bb00120884239840081e7023407980bb08c20b9429340f381e600241108583028e188430f808d0176006c23a87290c9e0164368916109d903ce04680bb01e5051e04680bb07ae03ce004845c811b0a1407988091ad6132490e83b1018e007c00d8af904d6019c0738009144a1d2c1c78015180e1f9c3cc83d904423df41c7807900f6019c04184c3090e11fc3b9814d028e471c8b28c5f02061b1c046863281e7132490e83b1018e002432b806701ce16a42e180f3071e08e4603401b8012006c1888303003e432c12f833505020d8c1a48c79050a0bdc90e80c701ce0b241be87e30fbe1f843e787b70fa621ec07386130cae19bc3e0838f1b2e085ca1a8cd51362123c66d8c5b28ee140c35d924b06160a3c978401ba43a0a1400d84c881b706ac7c694a11e01006e1d880c701b608343a5801a82e30c6c12840dba19613242e185a9003e019c90e8657071e097c1428363286a0cd407985f104720dfa00dd21d050a17c4140866f0cae019c00a839f04660f6439f801f2196097c19a837d0fce203400d83e50c260ecc461918f13a2268424780db18c608b40fc40f58b661c42079c5c30e95020e5798014809f097c00fc21904ba007c03c804f0106002403b82c502e2007a027c25d010605d407a8285003e01e41d8800901e635ac404824f02fa1574027417d80f200ec05488750a460af4162855f1c2e213c6ac8585283905d600f8079001205c601d814d028e1cb414087230bc903d600f815d01e6007c041921d10120ec407a83d902ea01e412782851ad613c40b888c3220105c600f8bcb02e105d6209873c82e3020c1d8921d001203cc309817104462b347ba8eff1ef2268457994da82e335ac1d8921d018e03cc04c8f93058a37143228f731b262dac5ae82e727d1020e12e801f12d600240ba801f12d61c4490e814b02a60a1403c830302e220246b58009007603cc12d824f05021c8c2c792f70b221c6c10985fb1ab2381427c848d079e19d404183bd1c8505d6140854882e3097400f80bb12d6002401d81c300f2054c38882130502163a0b0c7eb0699007e142801e80e72ec45c2825100e62f02058c3fb108a1c2a04bc6ef014a135431f85d5038219ac69a81a71a5d007e90e818102ea02c404b81710b7216fc00480f302c2458400f801702fa105c3dd808b23221234310825d073239fc7c8417d88260a9200fc171243a060404b800901e605f429084db03c62bac00f827710d9078e0c080f3243a025c0b8817d0a42136c0f183da82fb) (q (ReplayFast.packedGroup 6 0x2c0138031007f00f400c84f102fa00241118c810c920f9c4e24027803600f40be80190a42103c0118d91077a00c2011c17d0036006429083ab075a005c6b591c916164aac22c813504a6037a005c03d02fa006c00c8521081e13c400b8d6b004e002c506805900ba0a0415a82f70036005c19a83ab075a05f40638d6b0012096427a885f00c20a64084844300460f4c0ef8163007e3bcc1be851d0fce18943cc8073032100fe004803e80e7005c30984891f9a419c0fb85e710de3ea41db8f4e8047005c01184891ae5017601e817d00360064290840f07560eb4004805d04b2100c030c017101235ac00f91c9014101760be80c7066a0bdc004863f06fa1f7c3db832704c9016617b8335003213c4004828100ba18fc052837900b20f9c573405d85ee0cd401e801909e205f4063800900ba02c41f381d7022610e49d9845480bb05f400c852104b2217c17b8335007a13c4063800900ba0df41fd81130af2305462a8bd7193a1934a1a866d0bfa25c202ec7e110f61f7c3db87e3112a0bdc19a803d02fa006429084f104b2217c02e806100e60ca45e08d97188901ce1288d97188501860be800918ce2c84692821b1a4d01763f0887b0fc622545fe8adf035e2fea02cc01909e205f4004863f0baa0de41f391230bfa3422005c0270582006c00b8d6b02fa00645068111066a00f4290840f00b209645118061050201a427a94970015016600d83ab075a005c4048d6b003e472412c80a0804f006c00b817d0032148420783ad101235ac00f82af055209642a3815903920734277802708ca04d4955403d86d2006600d83ab003200f432c859e807b006400d83ab075a005c404930d00b20adc15d805d0dfa01e401e405d8032006c6ac8281075639cc3318059056e05041128017069219140be8009003e123407980a500ba002c7e9902d1dc60c64817405d84a205f459f8acb16d62d7426181fa80b3006c00f841d00320eac7398009028d00f600b8809233a13aa00cc2810032006c00f841d0756002401e82af04be4e5c462832303464724477403d8036005c02c8019007a044400f841d101235ac004923300ba3a24196807300d2002c043808f1dce3ba476c8ed30df63b52047c17d00120a4438580dd0316130420c83a50161021e00b801f0c2640b4771902f20623f8c2bb82d480e705f44a88acd02ea3ffa02ec059003200f400b817d00ba053427a949912a205c202ec25900320cd4090834909ea0172034c009296202ac21c809a80c305f40638009014a2544030405d80b2006401e81110036007c20e817d018e005c004805d128e023c013911b29321234052806182ea06d4039405d80360eb4388854a80b3006400d801f083a002415582b5028d013e0a18298807b005c6b5856c8033005c6b5856d002e35ac004801905ee090401e83d308ea4aac4f7403d80320bdc0ad40198032013c01e8009002e0f848e888091ad605f409c916105ea119423a84eb00d20292027c39f00ce0c0c00a403d803200f41e992ac807b00640a280171ad60f8404983030033006401e801b075a005c4048d6b02fa007c58592ab088e42ac1e48255009e4a841a3404f802e05f4004806901ed00f600b8d6b07a64aaa00cc01b003e10741cf80090032019c00a8153007a4e5c027801f003605f4246841d00120f94063805908ea18fc3778445180e0d243f38fbb0fba1d9c67a40598012118c39782810eed00f603c801b075a005c4048009254205e4012c28102d1006600b817d003e0f84855825509360a64084834f294e35cc06e89dd030e1a247494017802e0f5c02e4017804a48740be803d02ce14842468f09003e006c00c80bb004a48740be8167091a005c290805d1f76002414285c300b20c0c67b8b0b0c4216fc18287791f8e03aca28841d1d4e0f9424488b70c7e135437784450f1203743e18ed71b0a450202ec0190b7e02ec0be80250036487400f842108a6148201ec059004a006400d80bb243a05f400f803d0842148415a89be80b3009400b80590036006490e817d003e113429a8a64807b005c00c8025232a2c2c2e1830319ed009600b80590032170c2dc85bf0036007c2b883f70d42106c1d683d107ae00940a4803d09661c3a01ec5b9003216fc00b80250556006c28e82591b36044400f805907ee106c1cf841d09e215c43508665017605b4142921d0b8605f4223803d048e00c201ec019050a0bdc90e85c30b5205f40048087092a20a444d83730d563e3a012c01b003e005c02c83f708360f5c1e883ad0b7e16e42b886a10a3a006405d8621060a48a48b0803d049a0964129802505d21e5a012c45b1209005e00c801b0012007c2b4801702a20f5c03c814b00f6054c20d86751502264407a840d08be12840c28104802f006400d85b90b7e002400f8025002e0eb41e8805d0c42187c394803d056a07540bc8091141d017601285bf002e16e42b8801b22c209dc01e403fa37a044a01ec57109d6103c33b4017803202ec012816d0ad21894142801b05ee48742e185b90b7e16a40be8009003e106c21083db13c60f9427083b3096e2bac02e814f02be005c31f84d50dde025c0ec93cf09361d9c3f187e70fbe34bc4f689e91a1220bc3e7880d0fa619ac0608ff3085218147eb85f90bee0c0c11e85551866492c3e392a3026203ec25640258ad2) (ReplayFast.packedGroup 6 0x1f52077c66d05fa16b458840ed90a220bc25583b3085e10b405e871f0ce1027e35d816306da027c16982cd038e505a04fc6bb06da219404f87d905964b8a067c0151d35027e0f48b14810702a4340407188822104a8388950c321a42025c21d009601c203fc64700790126284804880df10ec650404991de09646df40058bea02fc1b880ef03e9000600083d9076607f41958015000a077c0144005800a07f40248f0f1e1a1864225875c809300140fe906700de01247e6406f80720e9c3f787610fe620e444485ff0ca20764313862901c6186430b861b13be382c43080ed120e131a002c1fd20ce3ef47ce8f0b1f96272c4ef915329422564075862526a63ed2000c0cf0656419c35882c500023f247858e031f9612240ca853b04b24c1c2658f5b1d9a20cc41d8837106a173403f8035218a1e3c3bf90e3110a17ac1228119000a01bc04f85e70ca21b7436d85f5017e03b40c188e280030b0416283d301063e9c786858b00023edc1a4810d26124ab458f408385820f4c30c802906a20434320808308c9033e1e9832b20ce3efc7e08f071f7a3e8c30c858b0b5e21ac44485ff1f620b04320810d07a62c7c041d2ad27c1012630c8028802b019c00a8f830092033c77f8039010615f41d387f121c60e7c03b82dd07b2045412c90ed1ea504560088f8300ce00540678eff0072020c0f5825b1bc23b140b7811483d73e0c6318f5280933e140338015019e3bfc01c80831f0615f41d387ef0ec21fcc4448f7d00923e0448f878b0aa2246a024c0cf1dfe019c00a8f85124e3d847c1857d29423dec320804901d601e401c8083074e1fb43af83d51eee21b424e90971e89045601c857d0229033e7c18083019e01dc16e8028819f033c03380150afa020c1d087f121c601e486687931ef1033e03380150afa020c1d087f311123e147be86d90dc23dcc067891f25fa0abc7b040cf8106019c00a839f019a097404081272336050a041c067002a3df42428f8500ce033c04141e587b22f2c79241e38962050a0d8c6b1145a0f5421981b083bf3d0c7cf41d9a6a21a2c28341d7886200f20eac15902da0cf4018401b882210542a09261131e196c2d3801a827704ec0a141d388c2208a0e4c24d137907060ad81290a9506fe130803c82ff01646d383a282770564282816c8093019c0418eff080e005201fc7650079002e01f8a2b023a050409f802b0b7a002c0248bc10cba04ec05786f3020e1abc2e086730ade115c24083d520f10126008843d09ee11ac0578169066a12f48e5403f9456004408e8141007e2e1421e84f6807f031c008813f0b7a002c015833d24021f9c01f804900ab482401e404988da0cf400892010fce1f743cc87e906d61cd482b8bb7037e0b7c92284a928da12940bf403f90aa00444bc843d097a1312015c01115aa009e21e84fe8013196c330800908261bd4013919f04bd009e37886ed001201dc207859d07b1002637886f50056444c004873d2622009c0b3874d07fa0e7439c84d70b420f72004c65b0cc200ac37686f10dea097c865919f0e9a167421992bd135e073474a82ad071a0022015c055004e147c01585b100925222013c1c10392081428a850b26da146437891290b62022c2a2910d0ba61584013803e8393145402481c18a2a142c02ac6f515e100260048054837700241b2412d801204b2091c009024501f6004807c812b002404a41b780120fa20dac00904fd00a600480288363002416c40cd80120332008c009002102160048084835f00243ce41a7801233fa0d1c00915b906860048742832f00243b541958012119a0c8c00906e9063600487088317002421b418780121be20c2c0090cf9060600486a682fb00244e94175801235820b8c0090ca905b6004863482d300243184167801206820acc0090c55051e0048e60828b00244994143801218220a0c00906b504fe0048542826b0024690413180122bd2089c009280d036600480d8822300241c0410580123a3a081c0090b8903ee004875a81ef002464140f580122f6206ec009193d030600484928163002424840a58012113a050c0091609025e0048c168127002466440918012330a047c00918ad021e0048cbc80e700246234069801232d2030c009168d01760048be280b30024665403f8012159a01ec0090d7d009e1078228804b0c54984402380120d5a00fcb0f0059006e11f85dd01bd00660048af5190210f4324401786221ac2005c0090022146c21e8bb08013005c50e8285243a05f400d801f001610844f180171ad6459420d852109c20fe400c800907c60f64a0e8079185a155c2b1874f0cc6008c012801b002e0f641d9801f08360f940be80c700121a6c7be863f0dde126c60387670fce20341408ff28047005c6b582f7220201a200cc0190036007c00584210836005c0be800913c6148405283f907c617bc03c87368033006c00f800b0842106c00b817d00121484270801911aa180451283e3283a04fc07a40198012006c0be801f001610844f180171ad635648b2941c8017006c1d5803d02fa0064290840f001616240e981c9261a48e401383bd0045009e00d83ab007a05f400c8521081e002c2c481d303924c3491c803f004706ec018400b807a05f400c85210016008c9b18031077a00fa011c00b004e05f400d80190a42103c0118d90804f)))) (q (q (ReplayFast.packedGroup 6 0x574983406f813a01dc1ea8065187e30740c781b080d301941ed85bb02b601dc12c8a2d00d20d54157803d239a321a034c25d20f204741418167007a47e420d8765215630b410191cc80cb01a42c1806f020a0314038806507ae0d540aa803c80df01941eb806e80e30964034c3d700ca01a4037c09502b501a62c1810500ee01941e883d700de011483c8a0f00d2262c15f406987ae01942c18105018a41e409a8679028a01dc03481ff071a3f6c4c682be80df2274032c0bb0b060f5c032806f00e20e1c1c5830904be03140818145026a165c371922902c234540d981a480e3019401e831307ae074c03883d1007a4af4037806501760bdc2c18311020a031408181450eca47240e58fdf02b202147c78087831206ea038c06f07ae48a2037c06507a2011415a825f00fa0c3409081af06ed01a6074803c80bf0234a45405b88762e7202ac26d2931013602682c4804300840c580550622172402d815b024204a438080e680b70c4403d805b039a02d435b405b86221ccc1ea940b0d62196422b80e680b3017c082405580de01c40508021012602440c2818b0052008404884c3115221444178055010e016404b839700b50166a66940100d222a4426926d03b20164a26853c80e300840378091030a024c0c580b906c201c417b89c080e300840488029016207c4261843500b24f7c428889502de016e02d806880df023c038806f087a107c2d681850e82030c22a866d094603541f7845081ab130c9d188a88187023c038806f087a107c2d687410042062ca668303087e005425188231bf2114444d803d0fba060a047c06f087a107c0c28021031602aca66843f094600f49048b3b01ad01be010818b198a023c17b8b3f299a04e4a01803d004232cc335807105ee046c07381130b5a062c95e843100de0f141fa867f0e6e0eac3fa86910c8a27fc2c3408f8042046c662811300e216b40c5803d29ee32cc0378df9053501be010818b01ce53dc65992091976183c44881d90535016ea7b803c809b538c15e40499cd200f2010d27500e200840248087005205ac8d4811d0e2a1c4c049805b009a01a202dc0a100b21ae425f84fb1c9a2104098882f1b2a0e5c04b404d82d60284014927500b2021c35c80b100ea459406e844728a251b45068843107a025c3de88a32a02086c49180f5011e0cd445040498256039a010c0e700e205fc39a804900ea39f4026816b2352047438a8021197e32c458085ad0c9a19ac25f8691112621ec10d8c531b2a01c402d8c13044e254c5ea4021a42a13c408e816b009a012403a817f0e6a01c40108aff160e19ac25f84490b5a19340de402182fe1ae4073804900ea39f4026816b023a46a438b8021242a080493a806f196e13ec41e88a3007a0354218872f081e0fd439b88df1e2a2db435592c680df05fc35c8735009a01c4073804900ea39f40b5811d23521c5c0378715242a13c42d6864d018603bc08c88a304361b9c6288d9518220dbc17e866d0c2a102a08cc1e908461cd43db883d28da484c23883e5062e10c419d8f1317a503be0bf8735009201348d4871700e216b432680c300ea1c4c38a80ef107a484c1f281d681df19342d6889111461a5c077834104360bdc608833528463142061c66b097e07644d1406f8e6a10fc144841f08a219ac25f81d90b5a19344d1404d8102039a024c04d02fe039c03880491932325c90d8afb0e6a047465085ad0cd612fc3268691242a226c28487dd23e6326a024c04d01ce486c0bf80710be610ec22884a30092047420f40498a0a10fc39a85ad0cd612fc326869112e2226c27987dd23e60124144404d809a0474037841e809b013407380c301ce4854284843b0511030e0958c9a809b039c90d817f009a2bec06181190af651b208ccc0d0cda1a1c038809b0b5a05fc39a8841112a071c34940c3809a05fc073921b15f613f40b290d7088e477441e88a3099a325c1d4821b0682313419a9014809b17cc0bf86b9099a01c42d680e724361cd493a843b0a62114429484fd02ca046419785e10bbe077c4208843108e20f43ee883f104e202c3cd87d911460b4422a92ad21ae0ecc1e383c9009a199c334855510b61f1c3d7817703260f949cb8429231e030c122924b09e6128c31e83350681064e20d80b701520c0c0e74177888e13f42668687073e427c25194510c9a086c24c82931ee101362f98863009a07140dc836d09a210a427983e50492064c1d683ab02ee514419941938836026431e83350325077e073921b08a205fc35c80710b5a1a1c39a946d088e435c22a80ab06de19b44eb840b08de128a08cc6b9110221f43ee847728da046422a417fa4ea077c65c807502fd077e93a817f24ea039c0388caf023a333425f866b0b5a48542848cc123521c5c38a873102d62c2401081d9112203bc34c8c1b05ee440410880d30f2629f20ecc449097e20ac41e84a711720ecc1f2842c838f193464b40038b8216dc001923c80e3071c5c2816b159e2dec0ec81c7170a49d45c58b7f0c9a077c5c180110e7613dc21d8b7d00ea2e0433591f3097e01c20efc1c702562e120ecc251038e04745c241c789ee065621e801081fb035430780fd0e01060e280818b030a10c4a7b920907ca0d7c1874161858a0e2c1c4816082df19ac25f94088233111c86b40f989e203e208ad16900ee) (ReplayFast.packedGroup 6 0x49d433084b70105003e1e98031007a0c0c12f9037003e03941d5801b01ca01e403a800f03b9007e05c816b01cd003e0a5815300ea01e4494400d86220c0c03382f7042a015c97b90ab04e608d402989350f52008401d896b0fca052c24581e100ba4854063817c8013001c188806705ee0cd415482b5056e03441b1836106aa097412c834920ce0984010806f03421f8c3d382350476085403f800903fa003c15a82a9001a3e6c78389271ed5003e7b88f0f23b23e82006c2b7056a07f41888689030d00261e980091d9e3f347df8f6f1e1a3d747d3932f01e200d41c880510e0a220a004c00d1d920024768400d87a6082400680091eae3c1c7d18f6b1caa0372006c2091ebe3dc47878fa901e200d41c8805105c1002634481110c320182003c0d5000e0aac15c800904b601f44aa94b3069e067c02f8d730c5a003c74f830d007a09bc03e800c801f1214329400d8496092429680450386522c02280210572053c1bb81210e6e007c006876d0a1e1572006c649026210ec14680708013001c15c82ab01aa0024a59948b0ad6067c37d8d728013001c06a825f05720312003c30d001e001c12d807d069e0354a4594b3007a065c1248271004a3a7ca2087ed218e002405786a50d3e13348158d5d09be138c99a80a71cfd00261a794b31d3e51043f890e30fee003436c84d7219a14b46ae800900850036a45852d02ea264c0068f0a804b00f41388249032e01f412d8311007a522c4aa852d004a135c2ae804324ea1614207839d08621aa40424043a4ea255461d91c90211009684f81751e163ed42388e7e801f001c12d807d2966423c06a805f1ae6003c0fe8e9f09ca154c874400f800e035403e830d007a09246b982c304b6522ca598025001e49d43b6840f0a1e10c4a28835102850096003807d01aa522ca59803d04920094056855c804b00f4124807d1ae60b0c12d948b001f423c181831101664c240ba89931e1612ec7da400787c60c3400380d504be4c4400780b9082200f42188021060648a490a81d50186263c8558190801f1614981825e800f035400780071d39003e007839b01aa0b0c0588e9f2946017ca21856a801f035412f8043013e104420a80b90a8209f42188021242a0752003c0d505863aac7548ea51d1a3ab474b868909121b842e682950a9a16ac441888b111a43141ca878d0fb63a8c0038261007a0dec1808025067d001e2e6801d048a090c003827d001e35d401040438086098404f4043803a0c0c18880e7003a09f412f80430166043c0f0803124ea03a40ba8fdb235103a67e48fcb1eb63eb43708147208210ec17140d585520ad415b825d04b2034413080d51d0e3ab47528eab1d523a6474687b11d2d035606a80ed01d245ac7ab8f5f1df64ccc7a840ed9f9245ac7ad40e99f7e3dbc1928f0c81cf321c0b340dd80a203c41c882e081af42ac79240d59d7a3b447618ecd26663b22068c3550079032618193ae818b0c0c8558a0a818701941f040bf80ca084493d40b5a57a06d2050d3d11c5e0a643cf80a0816344ac1ef4069804252ec566806920ed02861438020813f0c3401e40978006051204ac261009500ae015800a81272cb4014408f8622000a046c9351b89021e01e903703c5018634480f7034e01840f7808081070214043815880eb00843248131087601c2037c37d270a06da02dd2b31599013613e801c805709f4002402786aa01340ae8230804710f40394005835244e4015913906b2009c00880050e8200742fa81a900b61d4c5b2802300061ac435986450cca10f4235834512e213a202dc1ed00221d042fa81a903fe0dc4128819508d60d14286866d0a2201bc42687b712be217427486b906860b3c9b1817b047a09a455a80bd099e1c641f8851b0b3203b2013c011000a1d0400e85f5035207fc1b8830706aa1a54465838d04a21c5471793bb2556009c0f6819508d60d14274851b164e1aec33583ea804f009c0084005803a2f040028139060e004439a846d017e06a456a85f503fe0dc41aa88cb071a2dcc38a8b1705e20854145895d25224b8a002c46d00222f040d48ad517261cd40f480bf0bea07fc5b38355061a0e340028bb700b62dcc5cd833b02c6027c03a405b88da00447ed92771b360a84388911b13d60fc402d400580221cd423681e9017e17d435c8165000a01d6297801522362ec2037c8b502d101a60f9866d05f6306407c83e680bb10541ec401d807a0c3401e81ff00ba01a40328355071a1c543959101009a070488e801d01062baa034c06f007a01a4026c1ff06aa0e3405a871102ba3f6c026406980ea52640344075807a07fc03792f722ba1eb2037c03d03fe017409c835511960e3438a82f105e60a7487f92250ac2095c12f80a90e210176269805d00de10f45f0406fa27200f2034c06916ae01bc0b58ac880df01bc010806922722d5a037c06916ae49d45ad921f0fce1f742898011169a10ec5a780751cfa2d4c5aa91f306f101a60ca85128007000c0378068800701bc032800307b501c663683388007023408a8e19007a01c403780770b820194047809300c624d48558041053e262c0458002812704045168115007a1c0c4758093008203440c84093815e097c0cb856f01920064048c5c70ef605a2047c077057d0236037882280e3056c037c077019a0194037841b04ba)) (q (ReplayFast.packedGroup 6 0x1940644007856a00160008461000a023c0004005800202ec03281fd028a057c01082f7060648a48b08005058600a400381e7040205f43f187a70016004415380eb002e1a7421e8c64802f3c048d881aa801716a410a823702d1001e3d18011131900161818001017601940fe802105ee16a419a834904b20d8c03787e30fce1f843d3885510f6021c10a87a3046e0804006400180160014000835502b900160008007009a0014a4c8001009a42241f0400b800e009401380018032000400386b10c8a005c005815d056604b4555811e80330004003810724de1ac45158115002e056c43a8079037e047415e80390cbe00644759309021a11940178047003a16342ee40198032006a002c26100090076044801c808f24d400e404582460072021c53700390106323801c807f1b0c00e403d82aa007201dc94b003900e6a5e801c806b4af400e403184ea0072017c26d003900b6124801c803f087c00e4013966e00a421e87b28003007c00b8007022e004c01e9021005a0574017803104b600d48138007002e004c00f803d005a00c412d815d10ea045c0178035113e521400082bd0c6e01e403d86c1033a0f645e585a5231a2adc14b80de806b0084015822b15960cf45a58b6a8063057415e825f126a092c388813d021a029c35a402f82ba0af41308f9303563c047c7801b00721a3c08682510e220234125800f8116003a016c01f07c500ae01089211599007e00b8031000e045c009803d2042007c0ae83d3000221d415e92bd0b0a18dc0159311242a06d2015c03d004224d40088a211596264c7148337045e2d7200fc007007a004c8108021002e00c408b815b22ba007c12d831f0056094419582fb0566161445982d7297500ae18f803d293209d405f90c90369007e003815b024204a48ae803d2042005c08b893504be52640e480110496094456687370f2e0cac1e584d68027007c00380151f023e0c0098f7504b624940cc8f52803f00f41308007002e00543b18f811f06004c12d831f1ea63de458c887e8027001c7c0803d002a3a6c00b825f126a3b1402a8f3d005e004a00bc25904ba007c63c8363000e005403d8079007a408401582af05761e4c3758017065605e4128802d006a03cc1ec80d301fd00b600b825100f21e4c0908021005a161c20d82d7184900b6010825105f2053403d83d30eea433c38a88cd015601cc21d809a8057001c00f803d2042008403c834904b2097463c8363002a0cd40008645056200b4937802b239a00fc17c89372156281439880c707061f8443d8733027606340b686bb0dd100b60008c7906c6005401680350076191c0da403b87b20084065919b02820bfc06c403587a602d2016c001204201e403d8d1b0402469c46f854703ca01ec77a9214803f0d8c003801f0d620aec0ad401f803e0aec012400d801a0942012c00702b5007e12c825d06c2001c19582512932056c8ae82af025204841f090ab1cd6018c10882ef241604da008c03d04920cc438f8048801f3e547aa81331f15002601982db0dbe154c48a4007800e00440718007061a0024007814b02a60c4401e8151060601ec03c8537005a03ac00f825b02e600d401d9037004a01d493a813e807700f4139910509162b3493a8298806b3e4c03681ad0355007e003830d0012052c0a9803d001e14dc03d8079005a0c440a8825f143e0934124826f13221644109801b159a49d433084b70531006e7c9806d01b5003e00882f7061a008419a93850fc221ec3f38855062209441a4836106c6003418682b7062209440088151001e01fc0b8801b0d120e4a00dcf0b1f961224040400f861a01e403d82b702a600f40a88303215609cc882899102f24af4397835103c5002600482b9056a0aac003800f1f7e3dac7c78fc10036096c37d8f5680373a947de825f1d9201f40178f470027025401e400f8012001c009800f007a053c020891301fa04fa007c013056a097c01e807d049609bc007873703b6013a009c01324ea0f8490a826307c5004e93a82b504be00f4007c2b9056a0924188812704a22b3447440098a5a003c12d825d000e0c4401e916124520c0c00481410026361c1f180a9016e070c1288031063e01a40cd87a50531004e12d825d007a0984009839b07be42ac13d801b0e3e016a009c021063e06040ea400f807a001c18882510606003c84782610042097c49a82490496004c00d806920ee130ca5c401b9f263a740258f3e802749d41008acd0b6a00c4023400f800e0c44128802106060bdc19a836304b20d2403787e70fc2215443d8009001b031c4a88169116a2f045cd81d0801300f491481570402004c06b83e0800f0c340038009001a0c440a8803d02a6003c935801b0c22096c124826f132200ec0928035055a007c02180a70b221c42021cf2f005100ee7ce89931f7a01ac785403584261c4200dd26b00420c44181806705ee097c81b80990076009400d9275018e05f43f187e70f4e21543c3823b006a0ab4458801f05da09ec05e80e10d3a1ab42d680c1014a140445a4035a4ea36bc0a14025817205ac0b3401ba06e49ac00d82ad003e01d445081731aa9007e0d58f011ec6235c8ec401ba06e49ac1618587123201d498480da801f00f40a8800d06220bdc01883d3001e184412d8197049209bc4c892bd143e1c4403a82130216) (q (ReplayFast.packedGroup 4 0x9c0008077000a000404b800306aa00140ff838d000e04a43da90ff1fb60b1a001c00100ee001400480150002000c005815d000200140018009002a002c066806504ba027420d400b87aa06fc01a806503fa024c0da4009800a06fc0008003026a025c010800b00ee0afc145815b02520484004876300ca4574006802f005a00fc47582c70402028c050809105fe31d2006c00b000a0afc000815b025200243b1800300ca0034a81800f007a1c94717400f8016097c000800500060164175801f0056081c74e800f0355003635a894d01450026000800500ca033c7ba892500ee3dcc7c18f85057e0b14370800921d23dfc2a985cb09ca3de423c82031ef5002e0008077000a001c09082af06c60d241b0800100ca097412c83350006025c0df800b236e010400686b5014621b49c381b4801b3e0c7ba8ec5025e3d4a005c1bf0042000c03285a9042a166c0188a13006e03ec0d187e30fce1f843d3885510f6003411b82ff05f2002c87284730146004a005c0ab00462cfa003c15b000b0c341888001000a118405d806502a207f40668081018e0f5403382f70b5200840df817d04720112002c311000205140df8007000a002c008400f8066003a008c001017601940a4814f024204a401d80430f2e1cdc1e4828d105a028c0f1400b8002) (ReplayFast.packedGroup 0 0x50006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33645 : (runProg 6 (evenMask 217) (s33645,get4 s33645 0) p33645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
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
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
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
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h38 h40 h76 h82 h84 h86 h88 h90 h100 h104 h106 h108 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33645 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,Z7640,(R u1 Z3 1)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z4670 u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1913,(R Z5589 u38 38),Z1913,Z1913⟩,⟨(R u127 Z2837 127),(R (R Z6220 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3831,(R Z7843 u108 108),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4851,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2148,Z5704,Z2148,Z2148⟩,⟨(R u127 Z3062 127),(R Z6703 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4158,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1421 90),Z5143,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2361,(R Z5815 u38 38),Z2361,Z2361⟩,⟨(R Z3229 u118 118),(R (R Z7042 u18 18) u82 82),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z676,Z4498,Z676,Z676⟩,⟨Z1629,(R Z5262 u84 84),Z1629,Z1629⟩,⟨(R u113 Z2569 113),(R Z6011 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3392,(R (R Z7235 u18 18) u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3706,Z7674,(R u65 Z26 65)⟩,⟨Z961,Z4716,Z961,Z961⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5621 u38 38),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u88 Z2903 88),Z6312,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3868,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u90 Z1267 90),Z4877,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2193,Z5730,Z2193,Z2193⟩,⟨Z3106,(R (R Z6756 u18 18) u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R (R Z4218 u38 38) u84 84),(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1482,Z5168,Z1482,Z1482⟩,⟨(R Z2397 u106 106),Z5831,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3255 127),Z7131,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z712,Z4540,Z712,Z712⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5290 u84 84),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2634 113),(R Z6084 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3467,(R (R Z7256 u18 18) u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,(R Z7700 u108 108),(R u65 Z66 65)⟩,⟨Z1038,Z4767,Z1038,Z1038⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),Z5644,(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u113 Z2958 113),Z6568,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3939 u38 38),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z4899,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2248,Z5746,Z2248,Z2248⟩,⟨(R u63 Z3138 63),(R (R Z6901 u18 18) u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4338,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1527 90),Z5187,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z5848 u106 106),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3272 63),(R (R Z7178 u18 18) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4604 u38 38),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1796 100),(R Z5309 u84 84),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2687 100),(R Z6152 u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3543,(R (R (R Z7286 u18 18) u82 82) u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,(R Z7757 u118 118),(R u65 Z129 65)⟩,⟨Z1129,(R Z4806 u106 106),Z1129,Z1129⟩,⟨(R Z2130 u106 106),(R Z5677 u38 38),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u90 Z3009 90),Z6628,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4023 u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1366,Z5100,Z1366,Z1366⟩,⟨Z2330,(R (R Z5798 u38 38) u106 106),Z2330,Z2330⟩,⟨Z3195,(R Z6977 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z618,Z4450,Z618,Z618⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z5238 u38 38) u84 84),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2530 113),Z5869,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,(R (R Z7215 u18 18) u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z754 79),Z4642,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R Z5477 u38 38),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨Z2764,(R (R Z6191 u18 18) u82 82),Z2764,Z2764⟩,⟨Z3615,(R Z7429 u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3670,(R Z7647 u108 108),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4678,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1920,Z5597,Z1920,Z1920⟩,⟨(R u127 Z2847 127),(R (R Z6224 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3847,(R Z7852 u118 118),(R u65 Z226 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4855,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2152,(R Z5717 u38 38),Z2152,Z2152⟩,⟨Z3085,Z6720,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z449 65),Z4168,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1427,Z5147,Z1427,Z1427⟩,⟨Z2376,(R Z5819 u106 106),Z2376,Z2376⟩,⟨(R u63 Z3238 63),(R (R Z7049 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z690,Z4510,Z690,Z690⟩,⟨(R u88 Z1649 88),(R Z5266 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2594,Z6019,Z2594,Z2594⟩,⟨Z3412,(R (R Z7239 u18 18) u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3713,(R (R Z7680 u108 108) u118 118),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),Z4726,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2003,Z5626,Z2003,Z2003⟩,⟨(R u49 Z2917 49),(R Z6476 u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u86 Z283 86),Z3876,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u90 Z1315 90),(R Z4884 u106 106),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2212,(R Z5734 u106 106),Z2212,Z2212⟩,⟨Z3115,(R (R Z6761 u18 18) u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R Z4238 u84 84),(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1493,(R Z5172 u106 106),Z1493,Z1493⟩,⟨Z2401,Z5835,Z2401,Z2401⟩,⟨(R u127 Z3259 127),(R Z7158 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z718,Z4548,Z718,Z718⟩,⟨(R Z1737 u38 38),(R (R Z5295 u84 84) u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2647,(R (R Z6103 u18 18) u82 82),Z2647,Z2647⟩,⟨Z3512,(R (R Z7264 u18 18) u82 82),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z88,Z3746,Z7708,Z88⟩,⟨(R u86 Z1051 86),(R Z4773 u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2084,Z5652,Z2084,Z2084⟩,⟨Z2968,(R Z6584 u108 108),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z331 79),Z3990,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1343,(R Z5058 u84 84),Z1343,Z1343⟩,⟨(R (R Z2267 u12 12) u36 36),Z5750,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u127 Z3153 127),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4356,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5191,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5852 u106 106),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3292 127),(R (R Z7184 u18 18) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4612 u38 38),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1800 100),(R Z5447 u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2701 49),(R Z6164 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3560,(R (R (R Z7290 u18 18) u82 82) u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z147,Z3794,(R Z7762 u108 108),Z147⟩,⟨(R Z1153 u24 24),(R Z4829 u38 38),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2135,Z5684,Z2135,Z2135⟩,⟨(R u63 Z3023 63),Z6663,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4036,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1376,(R Z5120 u106 106),Z1376,Z1376⟩,⟨Z2343,(R Z5803 u38 38),Z2343,Z2343⟩,⟨Z3200,Z6981,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z634 15),Z4462,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1553,(R Z5244 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2534 113),(R (R Z5887 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,(R (R Z7221 u18 18) u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z760 15),(R Z4657 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1892 u38 38),Z5484,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6199 u18 18) u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3619,(R Z7479 u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R Z7658 u118 118),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4692,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1957,Z5602,Z1957,Z1957⟩,⟨Z2855,(R (R (R Z6228 u18 18) u82 82) u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z237 65),Z3858,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1254,(R Z4868 u38 38),Z1254,Z1254⟩,⟨Z2156,(R Z5722 u38 38),Z2156,Z2156⟩,⟨Z3092,Z6744,Z3092,Z3092⟩⟩,⟨⟨Z459,Z4178,Z459,Z459⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5160 u38 38),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2383,Z5823,Z2383,Z2383⟩,⟨(R u63 Z3247 63),Z7058,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z694,Z4524,Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5279 u38 38) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),(R (R Z6035 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3425,(R (R Z7244 u18 18) u82 82),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,Z7684,(R u1 Z37 1)⟩,⟨Z980,Z4756,Z980,Z980⟩,⟨(R Z2027 u104 104),(R Z5633 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2940 113),Z6547,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 Z289 86),Z3881,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u90 Z1321 90),(R Z4888 u106 106),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2231,Z5738,Z2231,Z2231⟩,⟨(R Z3121 u108 108),(R Z6824 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4246 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1497,(R Z5176 u106 106),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5840 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,(R Z7163 u108 108),Z3264,Z3264⟩⟩,⟨⟨Z722,(R Z4591 u38 38),Z722,Z722⟩,⟨(R Z1763 u106 106),(R Z5299 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2670 u36 36),Z6132,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3522,(R (R (R Z7278 u18 18) u82 82) u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R Z7721 u118 118),(R u1 Z104 1)⟩,⟨(R u86 Z1058 86),(R Z4778 u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2096,Z5657,Z2096,Z2096⟩,⟨(R Z2989 u26 26),Z6600,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),Z4006,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1350,(R (R Z5064 u38 38) u84 84),Z1350,Z1350⟩,⟨Z2316,(R Z5790 u38 38),Z2316,Z2316⟩,⟨(R u127 Z3164 127),(R (R Z6916 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4422,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u86 Z1535 86),(R (R Z5215 u84 84) u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2515 49),Z5856,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3296 127),(R (R Z7189 u18 18) u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4621 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1847 100),(R Z5457 u106 106),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2719 49),(R (R Z6174 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3579,Z7332,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3811,(R Z7787 u108 108),(R (R Z165 u12 12) u36 36)⟩,⟨(R u88 Z1159 88),Z4838,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2140,(R Z5689 u106 106),Z2140,Z2140⟩,⟨(R u63 Z3037 63),(R Z6675 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4122 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1390,(R Z5131 u106 106),Z1390,Z1390⟩,⟨Z2348,(R Z5807 u38 38),Z2348,Z2348⟩,⟨Z3215,(R Z7027 u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z648 79),(R Z4478 u38 38),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5251 u84 84) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),Z5960,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3351,(R (R Z7226 u18 18) u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z767 15),(R Z4661 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1899,(R Z5491 u106 106),Z1899,Z1899⟩,⟨(R u63 Z2811 63),(R (R Z6210 u18 18) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3635,Z7582,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,Z7664,(R u65 Z22 65)⟩,⟨Z923,Z4706,Z923,Z923⟩,⟨(R Z1972 u104 104),Z5606,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u40 Z2871 40),Z6251,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z247,Z3862,Z247,Z247⟩,⟨(R Z1260 u26 26),(R Z4873 u38 38),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2161,Z5726,Z2161,Z2161⟩,⟨Z3096,(R (R Z6751 u18 18) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4194 u84 84),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1464,(R Z5164 u38 38),Z1464,Z1464⟩,⟨Z2390,Z5827,Z2390,Z2390⟩,⟨(R u127 Z3251 127),Z7101,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z702,Z4532,Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5285 u84 84) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),Z6072,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3456,(R (R Z7251 u18 18) u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3729,(R Z7692 u108 108),(R u1 Z44 1)⟩,⟨(R Z995 u24 24),(R Z4761 u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u40 Z2039 40),(R Z5637 u106 106),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2952 113),Z6555,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z293 86),Z3885,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u90 Z1330 90),Z4895,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2240 u108 108),Z5742,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3127 63),Z6835,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4326,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1504,Z5181,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5844 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),(R (R Z7173 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4596 u38 38) u106 106),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1786 u36 36),(R Z5304 u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2679 100),Z6140,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3538,(R (R Z7282 u18 18) u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R Z7728 u118 118),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4782 u84 84),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2121,Z5661,Z2121,Z2121⟩,⟨(R u90 Z2995 90),Z6615,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z353,(R Z4016 u38 38),Z353,Z353⟩,⟨Z1357,(R Z5071 u84 84),Z1357,Z1357⟩,⟨Z2326,(R Z5794 u38 38),Z2326,Z2326⟩,⟨Z3177,Z6971,Z3177,Z3177⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4436 u38 38),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u90 Z1539 90),(R Z5219 u84 84),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2526 113),Z5863,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3300 127),(R (R Z7198 u18 18) u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4636,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z5461,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u113 Z2744 113),(R (R Z6184 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3596,Z7356,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3817,(R Z7836 u108 108),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1167,Z4845,Z1167,Z1167⟩,⟨Z2144,Z5693,Z2144,Z2144⟩,⟨(R u127 Z3051 127),(R Z6688 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4146,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1399,(R Z5139 u38 38),Z1399,Z1399⟩,⟨Z2354,(R Z5811 u38 38),Z2354,Z2354⟩,⟨(R Z3225 u118 118),(R (R Z7037 u18 18) u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4488 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5257 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2544 49),Z5998,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3372,(R (R Z7230 u18 18) u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z787 79),(R Z4665 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1906,Z5499,Z1906,Z1906⟩,⟨(R u63 Z2823 63),(R (R (R Z6215 u18 18) u82 82) u108 108),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3642,Z7634,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,(R Z7641 u118 118),(R u1 Z4 1)⟩,⟨(R u79 Z793 79),(R Z4671 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1917,(R Z5591 u106 106),Z1917,Z1917⟩,⟨(R u127 Z2840 127),(R (R Z6221 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3842,(R Z7845 u108 108),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4852 u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2149,Z5705,Z2149,Z2149⟩,⟨(R u127 Z3063 127),(R Z6712 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4162 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5144,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2364,(R Z5816 u38 38),Z2364,Z2364⟩,⟨(R u63 Z3233 63),(R (R Z7043 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z682,Z4500,Z682,Z682⟩,⟨(R Z1630 u24 24),(R Z5263 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2570 113),(R Z6012 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3393,(R (R (R Z7236 u18 18) u82 82) u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3707,(R Z7676 u118 118),(R u65 Z27 65)⟩,⟨(R Z964 u84 84),Z4718,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,(R Z5622 u38 38),Z1977,Z1977⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6332 u108 108),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u86 Z276 86),Z3873,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 Z1268 90),Z4881,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2197,Z5731,Z2197,Z2197⟩,⟨Z3108,(R (R Z6758 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u90 Z491 90),(R Z4222 u84 84),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1490,Z5169,Z1490,Z1490⟩,⟨Z2398,Z5832,Z2398,Z2398⟩,⟨(R u127 Z3256 127),(R Z7132 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z715,Z4542,Z715,Z715⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5291 u84 84),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2635 113),Z6091,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,(R (R (R Z7260 u18 18) u82 82) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,Z7701,(R u65 Z68 65)⟩,⟨(R Z1045 u22 22),(R Z4769 u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z5648,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z2961,Z6572,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z315 15),(R Z3947 u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z4900,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2254,Z5747,Z2254,Z2254⟩,⟨(R u63 Z3140 63),(R (R Z6904 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4342 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u86 Z1528 86),Z5188,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z5849 u106 106),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3273 63),(R (R Z7179 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4606 u38 38),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1797 100),(R Z5310 u84 84),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2690 100),Z6155,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3553,(R (R Z7287 u18 18) u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,Z7758,(R u65 Z130 65)⟩,⟨Z1141,Z4809,Z1141,Z1141⟩,⟨(R Z2131 u106 106),(R Z5678 u38 38),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3012 u106 106),(R Z6655 u108 108),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4024 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1369,Z5115,Z1369,Z1369⟩,⟨Z2338,(R (R Z5799 u38 38) u106 106),Z2338,Z2338⟩,⟨Z3196,Z6978,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z621 15),Z4454,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5239 u84 84),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2531 113),Z5870,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3321,(R (R Z7216 u18 18) u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z755 79),Z4646,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R Z5478 u38 38),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R Z2774 u38 38),(R (R Z6194 u18 18) u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3616,Z7430,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3684,Z7648,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4680,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1922,(R Z5599 u38 38),Z1922,Z1922⟩,⟨(R u127 Z2849 127),(R (R (R Z6225 u18 18) u82 82) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3848,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1235,Z4856,Z1235,Z1235⟩,⟨Z2153,(R (R Z5718 u38 38) u106 106),Z2153,Z2153⟩,⟨Z3086,Z6727,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z450 65),Z4170,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u76 Z1430 76),(R Z5157 u38 38),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2377,(R Z5820 u106 106),Z2377,Z2377⟩,⟨(R u63 Z3239 63),(R (R Z7050 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z691,(R Z4518 u38 38),Z691,Z691⟩,⟨(R u88 Z1650 88),(R Z5267 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2597 49),(R Z6022 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3417,(R (R Z7240 u18 18) u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R Z7681 u108 108),(R u65 Z32 65)⟩,⟨Z969,Z4730,Z969,Z969⟩,⟨Z2016,Z5627,Z2016,Z2016⟩,⟨(R u49 Z2920 49),Z6519,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3878,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u90 Z1317 90),(R Z4885 u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2214,(R Z5735 u106 106),Z2214,Z2214⟩,⟨(R Z3118 u108 108),(R (R (R Z6762 u18 18) u82 82) u118 118),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z512,(R Z4240 u84 84),Z512,Z512⟩,⟨Z1494,(R Z5173 u106 106),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5836,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),Z7159,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z719,Z4550,Z719,Z719⟩,⟨(R u100 Z1750 100),(R (R Z5296 u84 84) u106 106),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2654,(R (R Z6104 u18 18) u82 82),Z2654,Z2654⟩,⟨Z3514,(R (R (R Z7267 u18 18) u82 82) u108 108),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R Z7718 u108 108),(R u1 Z91 1)⟩,⟨(R u86 Z1052 86),(R (R Z4775 u38 38) u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2089,(R Z5654 u38 38),Z2089,Z2089⟩,⟨Z2976,Z6587,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z335 79),Z3998,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1344,(R Z5060 u84 84),Z1344,Z1344⟩,⟨(R (R Z2268 u12 12) u36 36),Z5751,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u127 Z3154 127),(R (R Z6913 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4358,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u90 Z1532 90),Z5192,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2510 49),Z5853,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3293 127),(R (R Z7185 u18 18) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4616 u38 38),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1801 100),Z5450,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2706 49),Z6168,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3561,(R (R Z7291 u18 18) u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z153,Z3797,Z7765,Z153⟩,⟨(R Z1154 u24 24),Z4832,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2137,Z5685,Z2137,Z2137⟩,⟨(R u63 Z3024 63),(R Z6668 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z406,Z4038,Z406,Z406⟩,⟨Z1382,Z5125,Z1382,Z1382⟩,⟨Z2344,(R Z5804 u38 38),Z2344,Z2344⟩,⟨Z3201,Z6986,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z645 79),Z4466,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5246 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),Z5939,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,(R (R (R Z7222 u18 18) u82 82) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z761 15),(R Z4658 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1893 u38 38),(R Z5488 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6200 u18 18) u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3620,Z7574,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,Z7659,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4694,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1959,Z5603,Z1959,Z1959⟩,⟨Z2859,(R (R Z6230 u18 18) u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z238 65),Z3859,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1256 u26 26),(R (R Z4869 u38 38) u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2157,(R Z5723 u38 38),Z2157,Z2157⟩,⟨Z3093,Z6745,Z3093,Z3093⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4182,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u76 Z1439 76),(R Z5161 u38 38),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2384,Z5824,Z2384,Z2384⟩,⟨(R u127 Z3248 127),Z7062,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z695,(R Z4526 u106 106),Z695,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5281 u38 38) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2619,(R (R Z6036 u18 18) u82 82),Z2619,Z2619⟩,⟨Z3427,(R (R Z7245 u18 18) u82 82),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3725,(R Z7687 u118 118),(R u1 Z39 1)⟩,⟨Z990,Z4757,Z990,Z990⟩,⟨(R Z2028 u104 104),(R Z5634 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2943 113),Z6548,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3882,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u90 Z1324 90),Z4890,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2236 u108 108),Z5739,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3122 u108 108),Z6825,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4250 u84 84),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1499,(R Z5177 u106 106),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5841 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7166 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z723,(R Z4592 u38 38),Z723,Z723⟩,⟨Z1765,(R Z5300 u84 84),Z1765,Z1765⟩,⟨(R Z2671 u36 36),Z6135,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3524,(R (R Z7279 u18 18) u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,Z7722,(R u65 Z115 65)⟩,⟨(R u86 Z1059 86),(R Z4779 u84 84),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2104,Z5658,Z2104,Z2104⟩,⟨(R Z2990 u26 26),Z6608,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),Z4007,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1351,(R (R Z5066 u84 84) u106 106),Z1351,Z1351⟩,⟨Z2317,(R Z5791 u38 38),Z2317,Z2317⟩,⟨(R u127 Z3165 127),Z6934,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4426,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1536,(R Z5216 u84 84),Z1536,Z1536⟩,⟨(R u49 Z2518 49),Z5857,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3297 127),(R (R Z7190 u18 18) u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4622 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1848 100),Z5458,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2738 113),(R (R Z6175 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3589,Z7339,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3813,(R Z7808 u108 108),(R (R Z166 u12 12) u36 36)⟩,⟨(R u88 Z1161 88),(R Z4840 u38 38),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2141,(R Z5690 u106 106),Z2141,Z2141⟩,⟨(R u127 Z3045 127),(R Z6676 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4130,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1392,Z5134,Z1392,Z1392⟩,⟨Z2349,(R Z5808 u38 38),Z2349,Z2349⟩,⟨Z3219,(R Z7028 u108 108),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z656 79),(R Z4480 u38 38),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5254 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2541,(R (R Z5962 u18 18) u82 82),Z2541,Z2541⟩,⟨Z3352,(R (R Z7227 u18 18) u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z768 15),(R Z4662 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1900,(R Z5492 u106 106),Z1900,Z1900⟩,⟨(R u63 Z2814 63),(R (R Z6211 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3637,Z7591,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3697,(R Z7665 u118 118),(R u65 Z23 65)⟩,⟨Z926,Z4710,Z926,Z926⟩,⟨(R (R Z1973 u104 104) u118 118),Z5607,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u40 Z2876 40),(R Z6276 u108 108),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨Z258,Z3863,Z258,Z258⟩,⟨(R u90 Z1262 90),(R Z4874 u38 38),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2162,Z5727,Z2162,Z2162⟩,⟨Z3097,(R (R Z6752 u18 18) u82 82),Z3097,Z3097⟩⟩,⟨⟨(R Z484 u26 26),(R Z4202 u84 84),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1465,(R Z5165 u106 106),Z1465,Z1465⟩,⟨Z2394,Z5828,Z2394,Z2394⟩,⟨(R u127 Z3252 127),Z7118,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z704,Z4534,Z704,Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5287 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),Z6079,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3458,(R (R (R Z7252 u18 18) u82 82) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3732,Z7693,(R u65 Z62 65)⟩,⟨(R (R Z996 u18 18) u24 24),Z4764,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u40 Z2040 40),Z5638,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2953 113),Z6556,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z295,Z3886,Z295,Z295⟩,⟨(R u90 Z1333 90),Z4896,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2241,Z5743,Z2241,Z2241⟩,⟨(R u63 Z3128 63),Z6873,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4328,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1510,Z5183,Z1510,Z1510⟩,⟨Z2454,(R Z5845 u106 106),Z2454,Z2454⟩,⟨(R u63 Z3269 63),(R (R Z7175 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4598 u38 38),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1787 u36 36),(R Z5305 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2681 100),Z6147,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3539,(R (R (R Z7283 u18 18) u82 82) u108 108),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,Z7729,(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4783 u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2122,(R Z5672 u38 38),Z2122,Z2122⟩,⟨(R u90 Z2998 90),Z6616,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u40 Z357 40),Z4018,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1361,(R Z5072 u84 84),Z1361,Z1361⟩,⟨Z2327,(R Z5795 u38 38),Z2327,Z2327⟩,⟨Z3182,Z6973,Z3182,Z3182⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4438,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u86 Z1540 86),(R Z5221 u84 84),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2527 113),Z5864,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3316,(R (R Z7199 u18 18) u82 82),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z751 79),Z4637,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5462,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u113 Z2745 113),(R (R Z6186 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3604,(R Z7357 u108 108),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3823,Z7839,(R u100 (R u76 Z182 76) 100)⟩,⟨Z1181,Z4847,Z1181,Z1181⟩,⟨Z2145,Z5694,Z2145,Z2145⟩,⟨(R u127 Z3056 127),Z6691,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4148,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1401,Z5140,Z1401,Z1401⟩,⟨Z2355,(R Z5812 u38 38),Z2355,Z2355⟩,⟨Z3226,(R (R Z7038 u18 18) u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z660 79),Z4490,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1606,(R (R Z5259 u38 38) u84 84),Z1606,Z1606⟩,⟨(R u49 Z2546 49),Z6000,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3376,(R (R Z7232 u18 18) u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z788 79),(R Z4666 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1907,Z5504,Z1907,Z1907⟩,⟨(R u63 Z2824 63),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3644,Z7635,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,Z7642,(R u1 Z5 1)⟩,⟨(R u79 Z794 79),(R Z4672 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1918,Z5595,Z1918,Z1918⟩,⟨(R u127 Z2841 127),(R (R Z6222 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3843,(R (R Z7848 u108 108) u118 118),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4853,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2150,Z5706,Z2150,Z2150⟩,⟨Z3068,Z6713,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z446 65),(R Z4164 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1424 90),Z5145,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2367,(R Z5817 u106 106),Z2367,Z2367⟩,⟨(R u63 Z3235 63),(R (R Z7047 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z688,Z4502,Z688,Z688⟩,⟨(R Z1631 u24 24),(R Z5264 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2575 113),Z6015,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3395,(R (R Z7237 u18 18) u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3708,Z7677,(R u65 Z28 65)⟩,⟨(R Z965 u84 84),Z4720,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z1978 40),(R Z5623 u38 38),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2912,Z6412,Z2912,Z2912⟩⟩,⟨⟨(R u86 Z281 86),Z3874,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u90 Z1271 90),Z4882,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2205,(R Z5732 u106 106),Z2205,Z2205⟩,⟨Z3110,(R (R (R Z6759 u18 18) u82 82) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u76 Z496 76),(R Z4230 u84 84),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1491,Z5170,Z1491,Z1491⟩,⟨(R Z2399 u106 106),Z5833,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3257 127),Z7133,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z716,Z4544,Z716,Z716⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5292 u84 84) u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2636 113),(R Z6096 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3508,(R (R Z7261 u18 18) u82 82),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,Z7706,(R u65 Z70 65)⟩,⟨(R Z1046 u22 22),(R Z4771 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),Z5649,(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨Z2965,Z6580,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z320 15),Z3978,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z4901,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R (R Z2264 u12 12) u36 36),Z5748,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u127 Z3151 127),(R (R Z6905 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4350,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1529,Z5189,Z1529,Z1529⟩,⟨(R Z2503 u108 108),(R Z5850 u106 106),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3274 63),(R (R Z7180 u18 18) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4608 u38 38),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u100 Z1798 100),(R Z5311 u84 84),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2695 u84 84),Z6156,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3557,(R (R (R Z7288 u18 18) u82 82) u118 118),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z139,Z3787,(R Z7759 u108 108),Z139⟩,⟨Z1142,Z4826,Z1142,Z1142⟩,⟨(R Z2133 u106 106),(R Z5679 u38 38),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3018,(R Z6656 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u88 Z391 88),Z4028,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1370,Z5116,Z1370,Z1370⟩,⟨Z2339,(R (R Z5800 u38 38) u106 106),Z2339,Z2339⟩,⟨Z3197,Z6979,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z622 15),Z4456,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1545 90),(R (R Z5240 u84 84) u106 106),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2532 113),Z5871,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3322,(R (R Z7217 u18 18) u82 82),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z757 79),(R Z4652 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,(R Z5480 u38 38),Z1871,Z1871⟩,⟨(R Z2775 u22 22),(R (R Z6195 u18 18) u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3617,Z7440,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3686,Z7651,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4684,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,Z5600,Z1923,Z1923⟩,⟨(R u127 Z2850 127),(R (R (R Z6226 u18 18) u82 82) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3849,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1247,Z4857,Z1247,Z1247⟩,⟨Z2154,(R Z5719 u38 38),Z2154,Z2154⟩,⟨Z3087,(R (R Z6731 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z452 65),Z4174,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5158 u38 38) u106 106),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2378,(R Z5821 u106 106),Z2378,Z2378⟩,⟨(R u63 Z3241 63),(R (R (R Z7051 u18 18) u82 82) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z692,(R Z4520 u38 38),Z692,Z692⟩,⟨Z1655,(R (R Z5277 u38 38) u84 84),Z1655,Z1655⟩,⟨(R u49 Z2598 49),Z6031,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3418,(R (R Z7242 u18 18) u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,Z7682,(R u65 Z34 65)⟩,⟨Z978,Z4732,Z978,Z978⟩,⟨(R Z2024 u104 104),Z5628,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2921 49),Z6536,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3879,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u90 Z1318 90),(R Z4886 u106 106),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2215,(R Z5736 u106 106),Z2215,Z2215⟩,⟨Z3119,(R (R Z6763 u18 18) u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z529 15),(R Z4241 u84 84),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1495,(R Z5174 u106 106),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5838 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),Z7160,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z720,Z4552,Z720,Z720⟩,⟨(R u100 Z1751 100),(R (R Z5297 u84 84) u106 106),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2665,Z6108,Z2665,Z2665⟩,⟨Z3517,(R (R Z7269 u18 18) u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,Z7719,(R u1 Z92 1)⟩,⟨(R u86 Z1053 86),(R Z4776 u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2093,Z5655,Z2093,Z2093⟩,⟨Z2977,Z6588,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z340 79),Z4002,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1345,(R Z5061 u84 84),Z1345,Z1345⟩,⟨Z2295,Z5752,Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R (R Z6914 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4362,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u90 Z1533 90),(R (R Z5213 u38 38) u84 84),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2511 49),Z5854,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3294 127),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4618 u38 38),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1808,Z5452,Z1808,Z1808⟩,⟨(R u49 Z2707 49),(R (R Z6170 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3572,(R (R (R Z7292 u18 18) u82 82) u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3799,(R Z7768 u118 118),(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 Z1156 88),Z4833,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2138,Z5686,Z2138,Z2138⟩,⟨(R u63 Z3025 63),Z6670,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4042,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1388,(R Z5129 u38 38),Z1388,Z1388⟩,⟨Z2345,(R Z5805 u38 38),Z2345,Z2345⟩,⟨Z3209,(R Z6987 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z646 79),Z4470,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5247 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),Z5954,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,(R (R Z7224 u18 18) u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z762 15),(R Z4659 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1894 u38 38),(R Z5489 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6203 u18 18) u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3632,(R Z7576 u118 118),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,(R Z7662 u108 108),(R u65 Z20 65)⟩,⟨Z917,Z4696,Z917,Z917⟩,⟨Z1968,Z5604,Z1968,Z1968⟩,⟨(R u40 Z2862 40),(R (R Z6231 u18 18) u82 82),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3860,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1257 u26 26),(R Z4870 u38 38),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2158,(R Z5724 u38 38),Z2158,Z2158⟩,⟨Z3094,(R (R Z6748 u18 18) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R Z481 u12 12),Z4184,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1447,(R Z5162 u38 38),Z1447,Z1447⟩,⟨Z2388,Z5825,Z2388,Z2388⟩,⟨(R u127 Z3249 127),(R Z7063 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z696,(R Z4528 u106 106),Z696,Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5282 u38 38) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),Z6064,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3451,(R (R (R Z7246 u18 18) u82 82) u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3726,Z7688,(R u1 Z40 1)⟩,⟨(R (R Z991 u18 18) u24 24),(R Z4759 u38 38),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2029,(R Z5635 u106 106),Z2029,Z2029⟩,⟨(R u113 Z2946 113),(R Z6551 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z291,Z3883,Z291,Z291⟩,⟨(R u90 Z1326 90),Z4891,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2237 u108 108),Z5740,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3123 u108 108),(R Z6827 u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4318,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1500,Z5178,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5842 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),Z7169,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4593 u38 38) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1782,(R Z5301 u84 84),Z1782,Z1782⟩,⟨(R Z2673 u36 36),Z6136,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3525,(R (R Z7280 u18 18) u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R Z7723 u108 108),(R u65 Z116 65)⟩,⟨Z1063,(R Z4780 u84 84),Z1063,Z1063⟩,⟨Z2107,Z5659,Z2107,Z2107⟩,⟨(R Z2991 u26 26),(R Z6611 u108 108),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z346 79),Z4008,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1355,(R Z5069 u84 84),Z1355,Z1355⟩,⟨Z2318,(R Z5792 u38 38),Z2318,Z2318⟩,⟨(R u127 Z3166 127),Z6959,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z612 76),Z4428,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5217 u84 84),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2524 49),Z5858,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3298 127),(R (R Z7191 u18 18) u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4628,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1854 100),Z5459,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2739 113),(R (R Z6176 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3591,Z7345,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3814,(R Z7833 u108 108),(R (R Z167 u12 12) u36 36)⟩,⟨(R u88 Z1162 88),(R Z4842 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2142,(R Z5691 u106 106),Z2142,Z2142⟩,⟨(R u127 Z3049 127),(R Z6679 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4138,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1393,Z5135,Z1393,Z1393⟩,⟨Z2351,(R Z5809 u38 38),Z2351,Z2351⟩,⟨Z3222,(R Z7030 u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z657 79),Z4482,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5255 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2542 49),(R (R Z5964 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,(R (R Z7228 u18 18) u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4663 u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1901,(R Z5493 u106 106),Z1901,Z1901⟩,⟨(R u63 Z2815 63),(R (R Z6212 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3639,Z7596,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3699,Z7666,(R u65 Z24 65)⟩,⟨Z940,Z4712,Z940,Z940⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5617 u38 38),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R Z2881 u24 24),Z6280,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z269 u38 38),Z3864,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u90 Z1264 90),(R Z4875 u38 38),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2189,Z5728,Z2189,Z2189⟩,⟨Z3099,(R (R Z6753 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z4206 u84 84),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1470,Z5166,Z1470,Z1470⟩,⟨(R Z2395 u106 106),Z5829,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3253 127),Z7122,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z706,Z4536,Z706,Z706⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5288 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z6080,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,(R (R Z7254 u18 18) u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,Z7696,(R u65 Z63 65)⟩,⟨Z1023,Z4765,Z1023,Z1023⟩,⟨(R u40 Z2050 40),Z5639,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u113 Z2955 113),Z6559,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z300,Z3915,Z300,Z300⟩,⟨(R u90 (R Z1335 u82 82) 90),Z4897,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2243,Z5744,Z2243,Z2243⟩,⟨(R u63 Z3136 63),(R (R Z6884 u18 18) u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4334 u38 38),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1516,Z5185,Z1516,Z1516⟩,⟨(R u40 Z2465 40),(R Z5846 u106 106),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u63 Z3270 63),(R (R Z7176 u18 18) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4600 u38 38),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1788 u36 36),(R Z5307 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2684,Z6148,Z2684,Z2684⟩,⟨Z3540,(R (R (R Z7284 u18 18) u82 82) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3769,(R Z7754 u108 108),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4802,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2125,(R (R Z5673 u38 38) u106 106),Z2125,Z2125⟩,⟨(R u90 Z3004 90),Z6619,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u40 Z366 40),Z4020,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1363,(R Z5095 u106 106),Z1363,Z1363⟩,⟨Z2328,(R (R Z5796 u38 38) u106 106),Z2328,Z2328⟩,⟨Z3188,Z6974,Z3188,Z3188⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4442 u106 106),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u86 Z1541 86),(R Z5235 u84 84),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2528 113),Z5865,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,(R (R (R Z7200 u18 18) u82 82) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z752 79),Z4638,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5473 u38 38),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R Z2750 u118 118),(R (R Z6188 u18 18) u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3613,(R Z7388 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3829,Z7841,(R u100 (R u76 Z185 76) 100)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4848,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2146,Z5702,Z2146,Z2146⟩,⟨(R u127 Z3057 127),(R Z6696 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4154 u38 38),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1403,(R Z5141 u106 106),Z1403,Z1403⟩,⟨Z2358,(R Z5813 u38 38),Z2358,Z2358⟩,⟨(R Z3227 u118 118),(R (R Z7040 u18 18) u82 82),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z669,Z4492,Z669,Z669⟩,⟨(R Z1627 u24 24),(R Z5260 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2547 49),Z6007,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3378,(R (R (R Z7233 u18 18) u82 82) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4668 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1911,Z5505,Z1911,Z1911⟩,⟨(R u63 Z2826 63),(R (R Z6218 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3645,Z7637,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3668,Z7646,(R u1 Z6 1)⟩,⟨Z811,Z4676,Z811,Z811⟩,⟨Z1919,Z5596,Z1919,Z1919⟩,⟨(R u127 Z2846 127),(R (R Z6223 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3845,Z7850,(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4854,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2151,Z5707,Z2151,Z2151⟩,⟨Z3071,(R (R Z6714 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z447 65),Z4166,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1426 76),Z5146,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2369 u38 38),(R Z5818 u106 106),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3237 63),(R (R (R Z7048 u18 18) u82 82) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z689,Z4506,Z689,Z689⟩,⟨(R u88 Z1643 88),(R Z5265 u84 84),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6016,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3397,(R (R Z7238 u18 18) u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,(R Z7678 u108 108),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),Z4722,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1980 40),(R Z5624 u38 38),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u49 Z2914 49),Z6456,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z282,Z3875,Z282,Z282⟩,⟨Z1287,(R Z4883 u106 106),Z1287,Z1287⟩,⟨Z2210,(R Z5733 u106 106),Z2210,Z2210⟩,⟨Z3112,(R (R Z6760 u18 18) u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R Z4234 u84 84),(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1492,Z5171,Z1492,Z1492⟩,⟨(R Z2400 u106 106),Z5834,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3258 127),Z7136,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z717,Z4546,Z717,Z717⟩,⟨(R Z1736 u36 36),(R (R Z5294 u84 84) u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2645,(R (R Z6102 u18 18) u82 82),Z2645,Z2645⟩,⟨Z3510,(R (R (R Z7263 u18 18) u82 82) u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3741,(R Z7707 u108 108),(R Z87 u82 82)⟩,⟨(R Z1048 u22 22),(R Z4772 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2083,Z5650,Z2083,Z2083⟩,⟨Z2966,(R Z6583 u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z328 79),(R Z3982 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1341,Z4902,Z1341,Z1341⟩,⟨(R (R Z2266 u12 12) u36 36),Z5749,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u127 Z3152 127),(R (R Z6906 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4354,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1530,Z5190,Z1530,Z1530⟩,⟨(R Z2504 u104 104),(R Z5851 u106 106),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3291 127),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4610 u38 38),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1799 100),(R Z5312 u84 84),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2700,Z6159,Z2700,Z2700⟩,⟨Z3559,(R (R Z7289 u18 18) u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z141,Z3793,(R (R Z7761 u108 108) u118 118),Z141⟩,⟨(R Z1150 u24 24),Z4827,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2134 u106 106),Z5683,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3019 63),Z6660,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4034,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1375,(R Z5118 u38 38),Z1375,Z1375⟩,⟨Z2342,(R (R Z5801 u38 38) u106 106),Z2342,Z2342⟩,⟨Z3198,(R Z6980 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z630 15),Z4458,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u86 Z1546 86),(R Z5243 u84 84),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2533 113),Z5872,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3323,(R (R Z7218 u18 18) u82 82),Z3323,Z3323⟩⟩,⟨⟨Z758,(R Z4654 u106 106),Z758,Z758⟩,⟨Z1885,(R Z5481 u106 106),Z1885,Z1885⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6196 u18 18) u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3618,Z7467,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3689,Z7656,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4688,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1955,(R Z5601 u106 106),Z1955,Z1955⟩,⟨(R u127 Z2852 127),(R (R (R Z6227 u18 18) u82 82) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1248,Z4858,Z1248,Z1248⟩,⟨Z2155,(R Z5721 u38 38),Z2155,Z2155⟩,⟨Z3091,Z6737,Z3091,Z3091⟩⟩,⟨⟨Z455,Z4176,Z455,Z455⟩,⟨(R u90 Z1433 90),(R Z5159 u38 38),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2382,(R Z5822 u106 106),Z2382,Z2382⟩,⟨(R u63 Z3242 63),(R (R Z7052 u18 18) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z693,Z4522,Z693,Z693⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5278 u38 38) u84 84) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2609 49),(R (R Z6034 u18 18) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3420,(R (R (R Z7243 u18 18) u82 82) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R Z7683 u118 118),(R u1 Z36 1)⟩,⟨Z979,(R Z4751 u84 84),Z979,Z979⟩,⟨(R Z2025 u104 104),Z5630,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2932 49),Z6540,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z288,Z3880,Z288,Z288⟩,⟨(R u90 Z1320 90),(R Z4887 u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2229,(R Z5737 u106 106),Z2229,Z2229⟩,⟨(R Z3120 u108 108),Z6819,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4243 u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1496,(R Z5175 u106 106),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5839 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),Z7162,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z721,(R Z4590 u38 38),Z721,Z721⟩,⟨(R u100 Z1754 100),(R Z5298 u84 84),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2668 u36 36),Z6131,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3521,(R (R Z7271 u18 18) u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,Z7720,(R u1 Z102 1)⟩,⟨(R u86 Z1057 86),(R (R Z4777 u84 84) u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2095,(R Z5656 u106 106),Z2095,Z2095⟩,⟨(R Z2988 u26 26),Z6591,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z341 79),Z4005,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1349,(R Z5062 u84 84),Z1349,Z1349⟩,⟨Z2300,(R (R Z5789 u38 38) u106 106),Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R (R (R Z6915 u18 18) u82 82) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4366,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u86 Z1534 86),(R Z5214 u84 84),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2514 49),Z5855,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3295 127),(R (R Z7187 u18 18) u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4620 u38 38),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1817,(R Z5455 u38 38),Z1817,Z1817⟩,⟨(R u49 Z2713 49),(R (R Z6172 u18 18) u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3575,Z7296,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3810,Z7783,(R Z164 u36 36)⟩,⟨(R u88 Z1158 88),Z4836,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2139,(R Z5688 u106 106),Z2139,Z2139⟩,⟨(R u63 Z3036 63),Z6672,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4046,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1389,Z5130,Z1389,Z1389⟩,⟨Z2347,(R Z5806 u38 38),Z2347,Z2347⟩,⟨Z3210,Z6988,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z647 79),Z4472,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5249 u38 38) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),Z5959,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,(R (R (R Z7225 u18 18) u82 82) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z766 15),(R Z4660 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1896 u38 38),(R Z5490 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2806,(R (R Z6204 u18 18) u82 82),Z2806,Z2806⟩,⟨Z3633,Z7578,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,Z7663,(R u65 Z21 65)⟩,⟨Z922,Z4702,Z922,Z922⟩,⟨(R (R Z1971 u104 104) u118 118),Z5605,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u40 Z2865 40),(R (R Z6232 u18 18) u82 82),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z244,Z3861,Z244,Z244⟩,⟨(R Z1259 u26 26),(R Z4872 u38 38),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2159,(R Z5725 u106 106),Z2159,Z2159⟩,⟨Z3095,(R (R Z6749 u18 18) u82 82),Z3095,Z3095⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4186,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1452,(R Z5163 u38 38),Z1452,Z1452⟩,⟨Z2389,Z5826,Z2389,Z2389⟩,⟨(R u127 Z3250 127),Z7097,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z697,Z4530,Z697,Z697⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5283 u38 38) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),Z6068,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,(R (R Z7247 u18 18) u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3727,Z7691,(R u1 Z42 1)⟩,⟨(R (R Z992 u18 18) u24 24),Z4760,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u40 Z2038 40),(R Z5636 u106 106),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2947 113),(R Z6552 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u86 Z292 86),Z3884,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u90 Z1327 90),Z4892,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R Z2238 u108 108),Z5741,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3124,Z6833,Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4322,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1503,Z5179,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5843 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),Z7171,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4594 u38 38) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1783,(R Z5303 u84 84),Z1783,Z1783⟩,⟨Z2678,Z6139,Z2678,Z2678⟩,⟨Z3536,(R (R (R Z7281 u18 18) u82 82) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R Z7726 u108 108),(R u65 Z117 65)⟩,⟨Z1075,(R Z4781 u84 84),Z1075,Z1075⟩,⟨Z2108,Z5660,Z2108,Z2108⟩,⟨Z2992,(R Z6612 u108 108),Z2992,Z2992⟩⟩,⟨⟨Z349,(R Z4014 u38 38),Z349,Z349⟩,⟨Z1356,(R Z5070 u84 84),Z1356,Z1356⟩,⟨Z2319,(R Z5793 u38 38),Z2319,Z2319⟩,⟨Z3175,Z6967,Z3175,Z3175⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z4434 u38 38),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u90 Z1538 90),(R Z5218 u84 84),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2525 113),Z5859,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3299 127),(R (R (R Z7197 u18 18) u82 82) u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4634,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1860 100),Z5460,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2743 113),(R (R Z6182 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3595,Z7349,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3816,(R (R Z7835 u108 108) u118 118),(R u100 Z174 100)⟩,⟨(R u88 Z1165 88),Z4843,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2143,(R Z5692 u106 106),Z2143,Z2143⟩,⟨(R u127 Z3050 127),(R (R Z6684 u108 108) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4142,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1394,Z5136,Z1394,Z1394⟩,⟨Z2352,(R Z5810 u38 38),Z2352,Z2352⟩,⟨(R Z3224 u118 118),Z7035,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4486 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5256 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),Z5994,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3359,(R (R Z7229 u18 18) u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z786 79),(R Z4664 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1905,Z5495,Z1905,Z1905⟩,⟨(R u63 Z2820 63),(R (R (R Z6214 u18 18) u82 82) u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3641,Z7622,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3704,(R Z7673 u108 108),(R u65 Z25 65)⟩,⟨Z960,Z4714,Z960,Z960⟩,⟨(R Z1975 u118 118),(R (R Z5618 u38 38) u106 106),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u88 Z2892 88),Z6283,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3866,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u90 Z1265 90),(R Z4876 u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2191,Z5729,Z2191,Z2191⟩,⟨Z3101,(R (R Z6754 u18 18) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u76 Z486 76),(R Z4210 u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1471,Z5167,Z1471,Z1471⟩,⟨(R Z2396 u106 106),Z5830,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3254 127),(R Z7123 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z710,Z4538,Z710,Z710⟩,⟨Z1712,(R Z5289 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2633 113),(R Z6083 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3465,(R (R (R Z7255 u18 18) u82 82) u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,Z7699,(R u65 Z65 65)⟩,⟨Z1037,Z4766,Z1037,Z1037⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),Z5643,(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u113 Z2956 113),(R Z6564 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3923,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z4898,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2245,Z5745,Z2245,Z2245⟩,⟨(R u63 Z3137 63),(R Z6896 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4336 u38 38),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5186,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2477,(R Z5847 u106 106),Z2477,Z2477⟩,⟨(R u63 Z3271 63),(R (R Z7177 u18 18) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4602 u38 38),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1789 u36 36),(R Z5308 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2685 100),(R Z6151 u108 108),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3542,(R (R (R (R Z7285 u18 18) u82 82) u108 108) u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3771,Z7755,(R u65 Z128 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z4804 u38 38),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2128,(R Z5676 u38 38),Z2128,Z2128⟩,⟨(R u90 Z3006 90),(R Z6624 u118 118),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u40 Z368 40),(R Z4022 u106 106),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1364,Z5098,Z1364,Z1364⟩,⟨Z2329,(R (R Z5797 u38 38) u106 106),Z2329,Z2329⟩,⟨Z3194,Z6976,Z3194,Z3194⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R Z4444 u106 106),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1542,(R Z5236 u84 84),Z1542,Z1542⟩,⟨(R u113 Z2529 113),Z5868,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,(R (R Z7201 u18 18) u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z753 79),Z4640,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z5474 u38 38) u106 106),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2755,(R (R Z6190 u18 18) u82 82),Z2755,Z2755⟩,⟨Z3614,Z7426,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3830,(R Z7842 u118 118),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4850 u38 38),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2147,Z5703,Z2147,Z2147⟩,⟨(R u127 Z3061 127),Z6700,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4156 u38 38),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1412,Z5142,Z1412,Z1412⟩,⟨Z2360,(R Z5814 u38 38),Z2360,Z2360⟩,⟨(R Z3228 u118 118),(R (R Z7041 u18 18) u82 82),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z671,Z4494,Z671,Z671⟩,⟨(R Z1628 u24 24),(R (R Z5261 u84 84) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2549 49),Z6008,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3380,(R (R Z7234 u18 18) u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4669 u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1912,Z5587,Z1912,Z1912⟩,⟨(R u127 Z2834 127),(R (R Z6219 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3651,Z7639,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33645 ok33645)
