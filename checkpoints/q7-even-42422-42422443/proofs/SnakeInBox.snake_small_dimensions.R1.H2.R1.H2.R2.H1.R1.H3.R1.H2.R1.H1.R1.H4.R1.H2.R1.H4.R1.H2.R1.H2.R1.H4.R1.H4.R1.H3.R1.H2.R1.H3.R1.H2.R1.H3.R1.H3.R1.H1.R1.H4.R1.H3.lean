import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s16676 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 95663954755630) (lf 155653) (lf 155653)) (node (lf 66524279136281) (lf 765688906225369100) (lf 66524279136281) (lf 66524279136281)) (lf 13577380161132323242088) (lf 5756068777307456864272)) (node (node (lf 24740957921293) (lf 1117010363385905238) (lf 24740957921293) (lf 24740957921293)) (node (lf 12175328513094792527882) (lf 765703203903062054) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 68727732084845) (lf 1080947480969150488)) (node (node (lf 118757994471574) (lf 1004413778987139114) (lf 118757994471574) (lf 118757994471574)) (node (lf 136354006220952) (lf 107759924707384) (lf 136354006220952) (lf 136354006220952)) (lf 3457297) (lf 85768349777948)) (node (node (lf 864779649611399312) (lf 118756382769160) (lf 864779649611399312) (lf 864779649611399312)) (lf 1941733) (lf 3457359) (lf 113256140750888))) (node (node (node (lf 4630618117) (lf 1080963973644025910) (lf 4630618117) (lf 4630618117)) (node (lf 1532061) (lf 945832895347048460) (lf 1532061) (lf 1532061)) (lf 7852679251) (lf 79170474672144)) (node (node (lf 13892968591) (lf 74774576095240) (lf 13892968591) (lf 13892968591)) (node (lf 15906611397) (lf 1062968270456193062) (lf 15906611397) (lf 15906611397)) (lf 974959) (lf 9150368770466037219352)) (node (node (lf 15944730714125) (lf 1004423676336767044) (lf 15944730714125) (lf 15944730714125)) (node (lf 68725718605909) (lf 8117459212916736180292) (lf 68725718605909) (lf 68725718605909)) (lf 3522847) (lf 927827291588378652)) (node (node (lf 57728185999369) (lf 74770549194760) (lf 57728185999369) (lf 57728185999369)) (lf 1908841) (lf 3408225) (lf 1135043453861691432))) (node (node (node (lf 11208417415) (lf 8855401031261475225664) (lf 11208417415) (lf 11208417415)) (node (lf 11806492703664705568800) (lf 107756703383572) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 7986667575) (lf 837748701165731856)) (node (node (lf 5570207763) (lf 107758515421204) (lf 5570207763) (lf 5570207763)) (node (lf 102158438020456222141603906) (lf 8117450191423830261802) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 2105473) (lf 8855364980474223640600)) (node (node (lf 516111) (lf 111058459811914) (lf 516111) (lf 516111)) (node (lf 778319) (lf 1044953874094161990) (lf 778319) (lf 778319)) (lf 3424567) (lf 113254932512808)) (node (node (lf 11142328850567594852390) (lf 972885280778911752) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 7315742763) (lf 3375473) (lf 963875879145439276))) (node (node (node (lf 1138699) (lf 9150666037728258162766) (lf 1138699) (lf 1138699)) (node (lf 5839118407) (lf 108859436351508) (lf 5839118407) (lf 5839118407)) (lf 141303956185305) (lf 6715317487938654404632)) (node (node (lf 5838921751) (lf 12818743316) (lf 5838921751) (lf 5838921751)) (node (lf 64327135043605) (lf 1044942872669356082) (lf 64327135043605) (lf 64327135043605)) (lf 17248952513) (lf 864776894657396764)) (node (node (lf 8191210140627507527822) (lf 127551134302303) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1990885) (lf 3227973) (lf 1080963973643681832)) (node (node (lf 16107700368) (lf 8707908112678497615880) (lf 16107700368) (lf 16107700368)) (lf 16980484331) (lf 3391869) (lf 119853210615852)))) (node (node (node (node (lf 1138821) (lf 1116988373153349678) (lf 1138821) (lf 1138821)) (node (lf 66524279021593) (lf 909804095509299212) (lf 66524279021593) (lf 66524279021593)) (lf 1657395039200723048) (lf 684626314640162832)) (node (node (lf 10537246859) (lf 1135026961187078234) (lf 10537246859) (lf 10537246859)) (node (lf 14698504331) (lf 118758396330022) (lf 14698504331) (lf 14698504331)) (lf 14020102025499227553884) (lf 819738698689380376)) (node (node (lf 3959660571) (lf 127558314950706) (lf 3959660571) (lf 3959660571)) (node (lf 104576584825608357357961242) (lf 1062958370958917688) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3277077) (lf 783712102706954268)) (node (node (lf 1876101) (lf 6272640657369000624136) (lf 1876101) (lf 1876101)) (lf 7047274535) (lf 3277139) (lf 6443139112))) (node (node (node (lf 13221568645) (lf 9150449853951027707962) (lf 13221568645) (lf 13221568645)) (node (lf 16980123805) (lf 882796790993436692) (lf 16980123805) (lf 16980123805)) (lf 137455464243410) (lf 1134986279256391696)) (node (node (lf 1224996691971784716) (lf 76972189696012) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12322920488879339913230) (lf 93462246866986) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 2105591) (lf 9150404799263056248856)) (node (node (lf 10537361549) (lf 107759924928580) (lf 10537361549) (lf 10537361549)) (node (lf 53332555767837) (lf 8117513256112264724548) (lf 53332555767837) (lf 53332555767837)) (lf 3309867) (lf 1080949679992766492)) (node (node (lf 1400875) (lf 118756383014920) (lf 1400875) (lf 1400875)) (lf 8121032745) (lf 3514795) (lf 95663149137964))) (node (node (node (lf 1122313) (lf 1116998268757999680) (lf 1122313) (lf 1122313)) (node (lf 565315) (lf 120952453529620) (lf 565315) (lf 565315)) (lf 16712130743) (lf 79171280338960)) (node (node (lf 15944596496389) (lf 111057050353684) (lf 15944596496389) (lf 15944596496389)) (node (lf 1089988771729391762) (lf 891806192492920874) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 8658067521) (lf 1080947480969510936)) (node (node (lf 1319063) (lf 1044957723190165586) (lf 1319063) (lf 1319063)) (node (lf 1585337444088922204) (lf 8707908146763358076998) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3440955) (lf 131948911886376)) (node (node (lf 11745452175) (lf 882780301540491272) (lf 11745452175) (lf 11745452175)) (lf 15906726059) (lf 3482023) (lf 1116998268757737516))) (node (node (node (lf 5033517067) (lf 119853210615892) (lf 5033517067) (lf 5033517067)) (node (lf 1035941177349128326) (lf 115456506216468) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1153058410315186392) (lf 7895909108658213191704)) (node (node (lf 14429659287) (lf 105014500982822) (lf 14429659287) (lf 14429659287)) (node (lf 135804250415315) (lf 990907372917112882) (lf 135804250415315) (lf 135804250415315)) (lf 3227907) (lf 85768349745180)) (node (node (lf 6509830173) (lf 6124949611188743929864) (lf 6509830173) (lf 6509830173)) (lf 1990891) (lf 3162439) (lf 102260219002920)) (node (node (lf 1499191) (lf 76969572204556) (lf 1499191) (lf 1499191)) (lf 1957999) (lf 3408255) (lf 136347495694380)))) (node (node (node (node (lf 1204359) (lf 864791190456238134) (lf 1204359) (lf 1204359)) (node (lf 11585104751532957843482) (lf 7305793435686459179020) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 16175194345) (lf 702640709660016656)) (node (node (lf 1140973579) (lf 74773166194696) (lf 1140973579) (lf 1140973579)) (node (lf 1941707) (lf 7748515307749944885286) (lf 1941707) (lf 1941707)) (lf 17249050845) (lf 83569326522392)) (node (node (lf 10537361547) (lf 891820484734795844) (lf 10537361547) (lf 10537361547)) (node (lf 9224371956933029675210) (lf 129756868476984) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3408153) (lf 837755298235498524)) (node (node (lf 56628540137479) (lf 8707610875103090622472) (lf 56628540137479) (lf 56628540137479)) (lf 15638257863) (lf 3473751) (lf 117654187327528))) (node (node (node (lf 2617319431) (lf 927847081992372288) (lf 2617319431) (lf 2617319431)) (node (lf 516155) (lf 91267250044948) (lf 516155) (lf 516155)) (lf 13724918087124272316500) (lf 79170474704912)) (node (node (lf 88520417976457) (lf 1004413776973873164) (lf 88520417976457) (lf 88520417976457)) (node (lf 13893165199) (lf 909820588183715882) (lf 13893165199) (lf 13893165199)) (lf 2056439) (lf 8855274908481676066840)) (node (node (lf 270359) (lf 990900776048754758) (lf 270359) (lf 270359)) (node (lf 12839366271999406669852) (lf 1062968272469459012) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3408175) (lf 1080949679992864796)) (node (node (lf 129205167055019) (lf 882780298319167496) (lf 129205167055019) (lf 129205167055019)) (lf 1117024664621465828) (lf 3309923) (lf 1080963973643681836))) (node (node (node (lf 2751668233) (lf 113256140800078) (lf 2751668233) (lf 2751668233)) (node (lf 1614019) (lf 891820483057057812) (lf 1614019) (lf 1614019)) (lf 16577650871) (lf 981863890047156240)) (node (node (lf 10182981044251920580612) (lf 14496292884) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 64327672045651) (lf 118758665257002) (lf 64327672045651) (lf 64327672045651)) (lf 8657969249) (lf 8855401009271242670104)) (node (node (lf 1269911) (lf 129756868477023) (lf 1269911) (lf 1269911)) (node (lf 1585337444088922144) (lf 990907374527807570) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3350935) (lf 95663149137960)) (node (node (lf 8781505959233624260750) (lf 891787500795248648) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1941613) (lf 3277173) (lf 1117005965339246636))) (node (node (node (lf 11476787339) (lf 131948912312404) (lf 11476787339) (lf 11476787339)) (node (lf 4765294601) (lf 120954064437268) (lf 4765294601) (lf 4765294601)) (lf 8389615675) (lf 83565836828696)) (node (node (lf 1253401) (lf 990883183862710310) (lf 1253401) (lf 1253401)) (node (lf 135804116164759) (lf 127551134302258) (lf 135804116164759) (lf 135804116164759)) (lf 3293443) (lf 783712100156801052)) (node (node (lf 4362346513) (lf 7305541231908302716936) (lf 4362346513) (lf 4362346513)) (lf 7852597349) (lf 3457353) (lf 927847081589604392)) (node (node (lf 135252682399910) (lf 1044912086343385100) (lf 135252682399910) (lf 135252682399910)) (lf 7449927727) (lf 2953117731) (lf 1135043453861691436)))) (node (node (node (node (lf 872488965) (lf 100062001266742) (lf 872488965) (lf 872488965)) (node (lf 1126004372998013082) (lf 8560172032700990390284) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 17248952557) (lf 79167790317584)) (node (node (lf 5301985295) (lf 122610043125768) (lf 5301985295) (lf 5301985295)) (node (lf 1613965) (lf 882796794214907942) (lf 1613965) (lf 1613965)) (lf 1056879) (lf 7600842268271616311320)) (node (node (lf 14698111115) (lf 945863680263340100) (lf 14698111115) (lf 14698111115)) (node (lf 1810525) (lf 127551134302264) (lf 1810525) (lf 1810525)) (lf 3440925) (lf 8855301932278463594524)) (node (node (lf 126456052375686) (lf 7453250292487068925960) (lf 126456052375686) (lf 126456052375686)) (lf 16577781959) (lf 3244381) (lf 136347495694376))) (node (node (node (lf 11208302727) (lf 981890277923520576) (lf 11208302727) (lf 11208302727)) (node (lf 1564859) (lf 909820588183601172) (lf 1564859) (lf 1564859)) (lf 8121147479) (lf 1134986279256424464)) (node (node (lf 1187977) (lf 1044957718492545036) (lf 1187977) (lf 1187977)) (node (lf 1974417) (lf 7305793452179133595690) (lf 1974417) (lf 1974417)) (lf 2023647) (lf 9150449835259330035736)) (node (node (lf 221199) (lf 945866978798223434) (lf 221199) (lf 221199)) (node (lf 1826911) (lf 990899677946413124) (lf 1826911) (lf 1826911)) (lf 3162419) (lf 95660598984744)) (node (node (lf 128655344099466) (lf 1044909887320424456) (lf 128655344099466) (lf 128655344099466)) (lf 136355549880548) (lf 3244397) (lf 102261024309292))) (node (node (node (lf 79174032212100) (lf 981897974907617358) (lf 79174032212100) (lf 79174032212100)) (node (lf 1613893) (lf 1044942872669356052) (lf 1613893) (lf 1613893)) (lf 13872528070710259515496) (lf 9298275985030361579536)) (node (node (lf 1677910035) (lf 127550328922132) (lf 1677910035) (lf 1677910035)) (node (lf 64327135158293) (lf 120952453529650) (lf 64327135158293) (lf 64327135158293)) (lf 17249050865) (lf 9150666008041444212760)) (node (node (lf 1237135) (lf 120954064461916) (lf 1237135) (lf 1237135)) (node (lf 942187) (lf 129756868542572) (lf 942187) (lf 942187)) (lf 3522881) (lf 837769590141796392)) (node (node (lf 12886327440) (lf 1062968268442927112) (lf 12886327440) (lf 12886327440)) (lf 13429734148749317144620) (lf 3424633) (lf 136347495596076))) (node (node (node (lf 15944059559947) (lf 1135039055815114836) (lf 15944059559947) (lf 15944059559947)) (node (lf 180326886834184) (lf 7231889380094826070054) (lf 180326886834184) (lf 180326886834184)) (lf 16980599003) (lf 864774695634141208)) (node (node (lf 10330428900450345598984) (lf 91267250511910) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 136903762043033) (lf 118760409694264) (lf 136903762043033) (lf 136903762043033)) (lf 3178765) (lf 927827290380140572)) (node (node (lf 10805813393) (lf 74770548949000) (lf 10805813393) (lf 10805813393)) (lf 7852564549) (lf 3260747) (lf 1080969471201902632)) (node (node (lf 35737953558553) (lf 7231871351402665394188) (lf 35737953558553) (lf 35737953558553)) (lf 16040943823) (lf 5637505059) (lf 864786791604420654))))) (node (node (node (node (node (lf 286739) (lf 1135002771931168814) (lf 286739) (lf 286739)) (node (lf 35737953443865) (lf 1044912086343630860) (lf 35737953443865) (lf 35737953443865)) (lf 13577380161132323242088) (lf 684626311150501904)) (node (node (lf 9887580933094851559428) (lf 1135024762163822678) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12175328519691862294538) (lf 891803990382493734) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 70926889558125) (lf 1116976278524985368)) (node (node (lf 118757524684936) (lf 1062942977796333610) (lf 118757524684936) (lf 118757524684936)) (node (lf 16644776088) (lf 118760543928376) (lf 16644776088) (lf 16644776088)) (lf 3490065) (lf 1080949679992438812)) (node (node (lf 319523) (lf 990866690986377224) (lf 319523) (lf 319523)) (lf 1876165) (lf 3490127) (lf 1080977167783411752))) (node (node (node (lf 4630683653) (lf 1116992771199860790) (lf 4630683653) (lf 4630683653)) (node (lf 2072763) (lf 1044953870201847820) (lf 2072763) (lf 2072763)) (lf 7852679219) (lf 79171279978512)) (node (node (lf 7600842263877932630150) (lf 76972189450252) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1062970471896088716) (lf 118758396821542) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 909407) (lf 7084369463003828371480)) (node (node (lf 51129237020685) (lf 1044957722250641476) (lf 51129237020685) (lf 51129237020685)) (node (lf 51133398294557) (lf 8707755023276515573828) (lf 51133398294557) (lf 51133398294557)) (lf 3424553) (lf 963856087936303132)) (node (node (lf 1333122667058085896) (lf 882780298319118344) (lf 1333122667058085896) (lf 1333122667058085896)) (lf 8121098345) (lf 3440993) (lf 819750793317302316))) (node (node (node (lf 13355901063) (lf 9298122889031309770816) (lf 13355901063) (lf 13355901063)) (node (lf 1441222253865320480) (lf 108856349229076) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 16712130803) (lf 864770298930003984)) (node (node (lf 14161207443) (lf 122608700391444) (lf 14161207443) (lf 14161207443)) (node (lf 102158438020455122562727954) (lf 8560172049193664806954) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8658067577) (lf 9150512885654113337368)) (node (node (lf 778255) (lf 122609103437898) (lf 778255) (lf 778255)) (node (lf 1827035) (lf 1062968272603676742) (lf 1827035) (lf 1827035)) (lf 3277113) (lf 5637505064)) (node (node (lf 11142328850567594852366) (lf 8117450172732132589576) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 7181262891) (lf 3408241) (lf 981890277923356716))) (node (node (node (lf 1006739467) (lf 117654187327572) (lf 1006739467) (lf 1006739467)) (node (lf 98531217821735768159698950) (lf 118761349333012) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 140754200477928) (lf 7084252369413516525592)) (node (node (lf 10268893331) (lf 14966226964) (lf 10268893331) (lf 10268893331)) (node (lf 12618104422856248672278) (lf 107759924707378) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162371) (lf 927827290380107804)) (node (node (lf 2214830105) (lf 127558315049064) (lf 2214830105) (lf 2214830105)) (lf 1876163) (lf 3260741) (lf 1116992771199516712)) (node (node (lf 63225878470707) (lf 1044909888126124040) (lf 63225878470707) (lf 63225878470707)) (lf 16980517101) (lf 3416479) (lf 1117012562409111596)))) (node (node (node (node (lf 1204357) (lf 9150666020136072118318) (lf 1204357) (lf 1204357)) (node (lf 11511308769138242289688) (lf 118756651499532) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 1657395039200706664) (lf 8855121781696298680336)) (node (node (lf 10537279629) (lf 1117024657037197408) (lf 10537279629) (lf 10537279629)) (node (lf 8634058124478159274122) (lf 990883183661088806) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16980599021) (lf 864774695634173976)) (node (node (lf 6107144219) (lf 14497079352) (lf 6107144219) (lf 6107144219)) (node (lf 104576584825608357357895706) (lf 990902974870536248) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293461) (lf 7084369465202851627036)) (node (node (lf 1867908) (lf 7231871349203642138632) (lf 1867908) (lf 1867908)) (lf 6912794663) (lf 3359063) (lf 131948912214056))) (node (node (node (lf 1155205) (lf 102261024522298) (lf 1155205) (lf 1155205)) (node (lf 2072733) (lf 945847186716147732) (lf 2072733) (lf 2072733)) (lf 68727597867123) (lf 819734300642869264)) (node (node (lf 1224996691971784712) (lf 882782499154460684) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 13893198023) (lf 909820588183666730) (lf 13893198023) (lf 13893198023)) (lf 2105583) (lf 9297978751853001097240)) (node (node (lf 14832345243) (lf 122608700784708) (lf 14832345243) (lf 14832345243)) (node (lf 68725987057693) (lf 8560235113882099269700) (lf 68725987057693) (lf 68725987057693)) (lf 3326251) (lf 1134992876326518812)) (node (node (lf 32438747504683) (lf 990866690986622984) (lf 32438747504683) (lf 32438747504683)) (lf 108807751488355205487820840) (lf 3539297) (lf 864791188308672556))) (node (node (node (lf 22541666230281) (lf 1135012667535917120) (lf 22541666230281) (lf 22541666230281)) (node (lf 581699) (lf 127550328602644) (lf 581699) (lf 581699)) (lf 16577880279) (lf 1080943082922999824)) (node (node (lf 46731190542357) (lf 122609103093780) (lf 46731190542357) (lf 46731190542357)) (node (lf 1089990970752647314) (lf 8560199070791429079082) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 8658034801) (lf 1116976278525345816)) (node (node (lf 1319055) (lf 1062964968028889170) (lf 1319055) (lf 1319055)) (node (lf 1585320401457348640) (lf 1044943972986585158) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3473723) (lf 136347495268392)) (node (node (lf 16040452267) (lf 972886380290555912) (lf 16040452267) (lf 16040452267)) (lf 16040943787) (lf 3506545) (lf 1135012667535654956))) (node (node (node (lf 9597722763) (lf 1080983764853276756) (lf 9597722763) (lf 9597722763)) (node (lf 1035945575395639430) (lf 127557845188628) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 140754200363224) (lf 702645111196188696)) (node (node (lf 12282159251) (lf 882810541465698342) (lf 12282159251) (lf 12282159251)) (node (lf 119311441748119) (lf 1044950569250865202) (lf 119311441748119) (lf 119311441748119)) (lf 3252619) (lf 1080949679992406044)) (node (node (lf 2214797329) (lf 630578717978099720) (lf 2214797329) (lf 2214797329)) (lf 1089999768121016514) (lf 3211591) (lf 102261024309288)) (node (node (lf 31339772796967) (lf 882782497342128140) (lf 31339772796967) (lf 31339772796967)) (lf 7584211047) (lf 107212584943640) (lf 138546787385388)))) (node (node (node (node (lf 1204363) (lf 8855301946572114755638) (lf 1204363) (lf 1204363)) (node (lf 12550758555) (lf 7748515293456293724172) (lf 12550758555) (lf 12550758555)) (lf 1974511) (lf 7084252365015470014480)) (node (node (lf 1140973575) (lf 122604673466376) (lf 1140973575) (lf 1140973575)) (node (lf 1663117) (lf 972885282792177702) (lf 1663117) (lf 1663117)) (lf 16980484317) (lf 1080947480969183256)) (node (node (lf 12550643867) (lf 1004411581708681284) (lf 12550643867) (lf 12550643867)) (node (lf 8191345281055680184474) (lf 14496464952) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3424537) (lf 7600923335263932383260)) (node (node (lf 100067236438150) (lf 765686707202113544) (lf 100067236438150) (lf 100067236438150)) (lf 15638257831) (lf 3359067) (lf 1080981565829988392))) (node (node (node (lf 4765048839) (lf 927847082797678656) (lf 4765048839) (lf 4765048839)) (node (lf 516151) (lf 93462246801428) (lf 516151) (lf 516151)) (lf 13724936101522781798484) (lf 79171280011280)) (node (node (lf 9731940489) (lf 990868890211549196) (lf 9731940489) (lf 9731940489)) (node (lf 8781650092016033906830) (lf 118758664765482) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2056431) (lf 864774696976515096)) (node (node (lf 270351) (lf 1004423676470984774) (lf 270351) (lf 270351)) (node (lf 16980353243) (lf 118760410087492) (lf 16980353243) (lf 16980353243)) (lf 3440943) (lf 1134992876326617116)) (node (node (lf 102266259726474) (lf 891787497708126216) (lf 102266259726474) (lf 102266259726474)) (lf 1117024664621465828) (lf 3342691) (lf 1116992771199516716))) (node (node (node (lf 79790579942186610048679940) (lf 1080977167783460942) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1630403) (lf 945863679390810132) (lf 1630403) (lf 1630403)) (lf 9150697582724241866934) (lf 1080943082923098128)) (node (node (lf 10182981046450943836164) (lf 14967046164) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 51132995624981) (lf 1044928579823796266) (lf 51132995624981) (lf 51132995624981)) (lf 8657969217) (lf 9150548914451132366872)) (node (node (lf 1269903) (lf 14967046260) (lf 1269903) (lf 1269903)) (node (lf 876645) (lf 1044950570056351826) (lf 876645) (lf 876645)) (lf 3440961) (lf 95663954444328)) (node (node (lf 12953444497) (lf 945830696323792904) (lf 12953444497) (lf 12953444497)) (lf 68727060930667) (lf 3309941) (lf 117653516222508))) (node (node (node (lf 11476885643) (lf 136347495694420) (lf 11476885643) (lf 11476885643)) (node (lf 7047012361) (lf 1062977062656868372) (lf 7047012361) (lf 7047012361)) (lf 8255135803) (lf 783709901133512728)) (node (node (lf 31337759285257) (lf 1044940128051331110) (lf 31337759285257) (lf 31337759285257)) (node (lf 135804116066455) (lf 891820483057057848) (lf 135804116066455) (lf 135804116066455)) (lf 3318163) (lf 819740897712635932)) (node (node (lf 6509830161) (lf 972854494452875272) (lf 6509830161) (lf 6509830161)) (lf 7047258181) (lf 3162443) (lf 105558753935400)) (node (node (lf 135252682399894) (lf 76973598736396) (lf 135252682399894) (lf 135252682399894)) (lf 7449731119) (lf 4496654376) (lf 819750795330633774)))) (node (node (node (node (lf 1409359877) (lf 1080963973643927606) (lf 1409359877) (lf 1409359877)) (node (lf 1581243) (lf 882782500563746828) (lf 1581243) (lf 1581243)) (lf 1974509) (lf 819734300642836496)) (node (node (lf 11745239183) (lf 990866691188293640) (lf 11745239183) (lf 11745239183)) (node (lf 1941725) (lf 8560181054193896308774) (lf 1941725) (lf 1941725)) (lf 1056863) (lf 783709903683698712)) (node (node (lf 14698373275) (lf 118760409915460) (lf 14698373275) (lf 14698373275)) (node (lf 53332555817045) (lf 129750157590584) (lf 53332555817045) (lf 53332555817045)) (lf 3490077) (lf 9150449837458353291292)) (node (node (lf 31338833174537) (lf 972870987127537672) (lf 31338833174537) (lf 31338833174537)) (lf 16577781927) (lf 3277149) (lf 138546787385384))) (node (node (node (lf 13355786375) (lf 105559559405632) (lf 13355786375) (lf 13355786375)) (node (lf 1564855) (lf 118758664650772) (lf 1564855) (lf 1564855)) (lf 8121147447) (lf 783705505637187600)) (node (node (lf 1319057) (lf 1062926485121916940) (lf 1319057) (lf 1319057)) (node (lf 16107815056) (lf 7453367404769078444074) (lf 16107815056) (lf 16107815056)) (lf 2023615) (lf 9298023787849274884120)) (node (node (lf 778267) (lf 990902975072010314) (lf 778267) (lf 778267)) (node (lf 794719) (lf 8707908145663846449220) (lf 794719) (lf 794719)) (lf 3277107) (lf 100059182366760)) (node (node (lf 59926403964941) (lf 1062924286098341896) (lf 59926403964941) (lf 59926403964941)) (lf 1925227) (lf 3260781) (lf 1080966172666970156))) (node (node (node (lf 83572078723204) (lf 1080977167783559246) (lf 83572078723204) (lf 83572078723204)) (node (lf 11953940565910645915652) (lf 107759924707348) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13872528070710259515448) (lf 702645107438092312)) (node (node (lf 1677910023) (lf 127558314950676) (lf 1677910023) (lf 1677910023)) (node (lf 64327672045637) (lf 127550328602674) (lf 64327672045637) (lf 64327672045637)) (lf 17249050817) (lf 85764860084252)) (node (node (lf 1564823) (lf 122610311397468) (lf 1564823) (lf 1564823)) (node (lf 106994141370981130044981282) (lf 1062977063193772136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3547567) (lf 864791188308672552)) (node (node (lf 16107700398) (lf 118756383555592) (lf 16107700398) (lf 16107700398)) (lf 13429788193594314407980) (lf 3449251) (lf 138546787287084))) (node (node (node (lf 24740957888523) (lf 1135043453861691476) (lf 24740957888523) (lf 24740957888523)) (node (lf 1663051) (lf 7453250308979743342630) (lf 1663051) (lf 1663051)) (lf 16846119099) (lf 927825091356852248)) (node (node (lf 119307280507017) (lf 93462716678186) (lf 119307280507017) (lf 119307280507017)) (node (lf 16644776150) (lf 990899676335603768) (lf 16644776150) (lf 16644776150)) (lf 3260685) (lf 85767544471580)) (node (node (lf 10805780625) (lf 882780298318872584) (lf 10805780625) (lf 10805780625)) (lf 15906709733) (lf 3293515) (lf 1116998268757737512)) (node (node (lf 66524816023607) (lf 972868788372684812) (lf 66524816023607) (lf 66524816023607)) (lf 16040714415) (lf 5637693484) (lf 9150449847353957941294))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8855401021365870575662) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 66524816023593) (lf 882782497342423052) (lf 66524816023593) (lf 66524816023593)) (lf 1657386792662171752) (lf 7084234350616960499728)) (node (node (lf 9887652990688889487364) (lf 9150666042126304673878) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 99740291233317385788735498) (lf 118758396280870) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 68727329366109) (lf 1134990677302902808)) (node (node (lf 118757994471560) (lf 122608700391474) (lf 118757994471560) (lf 118757994471560)) (node (lf 51133398278219) (lf 990900775847247928) (lf 51133398278219) (lf 51133398278219)) (lf 3522833) (lf 1116978477548273692)) (node (node (lf 352291) (lf 1044909887320129544) (lf 352291) (lf 352291)) (lf 1892455) (lf 3162451) (lf 1117005965339246632))) (node (node (node (lf 9463472261) (lf 1135007169977778230) (lf 9463472261) (lf 9463472261)) (node (lf 1581213) (lf 1044912087149379596) (lf 1581213) (lf 1581213)) (lf 16577880275) (lf 1080943082922639376)) (node (node (lf 1187857) (lf 860278797688422412) (lf 1187857) (lf 1187857)) (node (lf 1695823) (lf 8560280133385698639910) (lf 1695823) (lf 1695823)) (lf 115457138689183988937637950) (lf 819738701508034584)) (node (node (lf 10478164982626875818004) (lf 1062957271447494724) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 68725718605853) (lf 891820486144081988) (lf 68725718605853) (lf 68725718605853)) (lf 3162411) (lf 981870486714220572)) (node (node (lf 10920940896786378440712) (lf 891787497708077064) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 66528037642281) (lf 3473761) (lf 864786790262095916))) (node (node (node (lf 13356032135) (lf 981890278326222912) (lf 13356032135) (lf 13356032135)) (node (lf 1581217) (lf 115454224302100) (lf 1581217) (lf 1581217)) (lf 16712130791) (lf 864770299735310352)) (node (node (lf 14161240211) (lf 108858027065364) (lf 14161240211) (lf 14161240211)) (node (lf 1089990970954113218) (lf 882798993238163498) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 8658067569) (lf 981868287690965016)) (node (node (lf 86441664369572614215221262) (lf 122610043732050) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1827031) (lf 8560280150977884684358) (lf 1827031) (lf 1827031)) (lf 3359035) (lf 117653515894824)) (node (node (lf 11142328850567594819598) (lf 8560172030501967134728) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 16040960235) (lf 3441009) (lf 105559559241772))) (node (node (node (lf 2885787659) (lf 1080981565829988436) (lf 2885787659) (lf 2885787659)) (node (lf 1035945575865442498) (lf 990907372917112852) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 140754200477912) (lf 7600761203478323494936)) (node (node (lf 10268893319) (lf 860280998456541222) (lf 10268893319) (lf 10268893319)) (node (lf 12618104422856248573974) (lf 1044943972181000242) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3187075) (lf 85767544438812)) (node (node (lf 2214830097) (lf 129750157590623) (lf 2214830097) (lf 2214830097)) (lf 1925351) (lf 3293509) (lf 1135007169977434152)) (node (node (lf 11289920813158002606098) (lf 1062924286635638792) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 16980484325) (lf 3359103) (lf 1135026961187029036)))) (node (node (node (node (lf 1597573) (lf 837769592691966006) (lf 1597573) (lf 1597573)) (node (lf 1531963) (lf 1044912086343680012) (lf 1531963) (lf 1531963)) (lf 132507192107241) (lf 9297843639466133225488)) (node (node (lf 10537246853) (lf 1135039055815114848) (lf 10537246853) (lf 10537246853)) (node (lf 1663173) (lf 1062940778772758566) (lf 1663173) (lf 1663173)) (lf 16980599005) (lf 927825091356885016)) (node (node (lf 6107389979) (lf 14967046200) (lf 6107389979) (lf 6107389979)) (node (lf 121510733439179) (lf 115456506216504) (lf 121510733439179) (lf 121510733439179)) (lf 3326229) (lf 819740899725983772)) (node (node (lf 1368103) (lf 972868788104249352) (lf 1368103) (lf 1368103)) (lf 16040927463) (lf 3408215) (lf 136347495596072))) (node (node (node (lf 1613957) (lf 1135009369000935482) (lf 1613957) (lf 1613957)) (node (lf 138551351525532) (lf 118758396182548) (lf 138551351525532) (lf 138551351525532)) (lf 68727597867093) (lf 837748699420786704)) (node (node (lf 1224996691971768328) (lf 1004410478438940684) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 13893197967) (lf 1044928579018047530) (lf 13893197967) (lf 13893197967)) (lf 2105567) (lf 7600896311467144855576)) (node (node (lf 10805813389) (lf 1004413780866187334) (lf 10805813389) (lf 10805813389)) (node (lf 68725718556701) (lf 945863681672626244) (lf 68725718556701) (lf 68725718556701)) (lf 3391789) (lf 981870487116922908)) (node (node (lf 90068884478223274941366282) (lf 1044909887320375304) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 136905372803303) (lf 3162467) (lf 100061195714604))) (node (node (node (lf 1677860873) (lf 9298239982621621616704) (lf 1677860873) (lf 1677860873)) (node (lf 614467) (lf 129749620293652) (lf 614467) (lf 614467)) (lf 16577781975) (lf 1134986279256752144)) (node (node (lf 83418980732527781374738436) (lf 115455096930324) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8929206034056095482002) (lf 909820591002435626) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8658034785) (lf 1134990677303263256)) (node (node (lf 1564833) (lf 120960775348316) (lf 1564833) (lf 1564833)) (node (lf 12987084341976450695200) (lf 1062958371496099910) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3506491) (lf 138546786959400)) (node (node (lf 11745419407) (lf 8117459179931387346952) (lf 11745419407) (lf 11745419407)) (lf 16846250155) (lf 3539313) (lf 113255335444524))) (node (node (node (lf 10403029131) (lf 1117012562409111636) (lf 10403029131) (lf 10403029131)) (node (lf 8486466157489704943750) (lf 129756868476948) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056315) (lf 8855139800492854706200)) (node (node (lf 12282159239) (lf 882796792805621798) (lf 12282159239) (lf 12282159239)) (node (lf 135804250415303) (lf 127557845188658) (lf 135804250415303) (lf 135804250415303)) (lf 3260675) (lf 1116978477548240924)) (node (node (lf 4362346521) (lf 630578718380752904) (lf 4362346521) (lf 4362346521)) (lf 1876069) (lf 3227975) (lf 1080966172666970152)) (node (node (lf 93696104730989123407757334) (lf 945832893064839180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7584211023) (lf 85767544397852) (lf 1117024657037197356)))) (node (node (node (node (lf 873778601320824964) (lf 9150449851752004452406) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 16845856939) (lf 972885281047347212) (lf 16845856939) (lf 16845856939)) (lf 16175177961) (lf 702640712344371216)) (node (node (lf 3154255887) (lf 860278797419986952) (lf 3154255887) (lf 3154255887)) (node (lf 1810629) (lf 8560172046994641551398) (lf 1810629) (lf 1810629)) (lf 1153060609606910172) (lf 1116976278525018136)) (node (node (lf 14698127515) (lf 909834883244310596) (lf 14698127515) (lf 14698127515)) (node (lf 9224371956933029675162) (lf 120954064437304) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3473689) (lf 864776895999770652)) (node (node (lf 126456052433063) (lf 7231889363602151653384) (lf 126456052433063) (lf 126456052433063)) (lf 16040911047) (lf 3391835) (lf 119853210615848))) (node (node (node (lf 9597689991) (lf 8855365002464456196160) (lf 9597689991) (lf 9597689991)) (node (lf 516143) (lf 882798990016725012) (lf 516143) (lf 516143)) (lf 13724936103172250566740) (lf 1080943082922672144)) (node (node (lf 9731940489) (lf 1004423672578670604) (lf 9731940489) (lf 9731940489)) (node (lf 1974479) (lf 990885382684344362) (lf 1974479) (lf 1974479)) (lf 2056415) (lf 864774697781821464)) (node (node (lf 778273) (lf 1062958370959122502) (lf 778273) (lf 778273)) (node (lf 14832853149) (lf 8560280149878373056580) (lf 14832853149) (lf 14832853149)) (lf 3457327) (lf 9150666010240467468316)) (node (node (lf 128655344124075) (lf 118756383064072) (lf 128655344124075) (lf 128655344124075)) (lf 131957033582820) (lf 3211625) (lf 864793387331960876))) (node (node (node (lf 684626317392527492) (lf 1135020364117213262) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1663171) (lf 118760409694228) (lf 1663171) (lf 1663171)) (lf 2039929) (lf 1116971880478933008)) (node (node (lf 10182981046451145187332) (lf 120952655151124) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 64327135158341) (lf 107756703383602) (lf 64327135158341) (lf 64327135158341)) (lf 8657838145) (lf 1080947480969609240)) (node (node (lf 1564827) (lf 1044957723861254236) (lf 1564827) (lf 1564827)) (node (lf 942181) (lf 1062977069904658536) (lf 942181) (lf 942181)) (lf 3473729) (lf 1080959575597105192)) (node (node (lf 16174817455) (lf 990910674404868104) (lf 16174817455) (lf 16174817455)) (lf 68727060930661) (lf 3252619) (lf 6443139116))) (node (node (node (lf 13624500363) (lf 138546787385428) (lf 13624500363) (lf 13624500363)) (node (lf 7046995977) (lf 127551134302228) (lf 7046995977) (lf 7046995977)) (lf 16980599027) (lf 819738698689347608)) (node (node (lf 10330320810210796666888) (lf 1062940778773078054) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9076798002144061472918) (lf 909834881834975288) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260681) (lf 837755296490553372)) (node (node (lf 6510092321) (lf 8559919828922833928200) (lf 6510092321) (lf 6510092321)) (lf 7852630117) (lf 3195211) (lf 963875879145439272)) (node (node (lf 1107989974220062870) (lf 747674507313201164) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 16175194319) (lf 131948911853603) (lf 819750796135940142)))) (node (node (node (node (lf 4630585349) (lf 1116992771199762486) (lf 4630585349) (lf 4630585349)) (node (lf 12953542813) (lf 972886380558991372) (lf 12953542813) (lf 12953542813)) (lf 1974505) (lf 837748699420753936)) (node (node (lf 11745222795) (lf 1004423672310235144) (lf 11745222795) (lf 11745222795)) (node (lf 1810573) (lf 945847188998209574) (lf 1810573) (lf 1810573)) (lf 1007727) (lf 783709904489005080)) (node (node (lf 8043618171440365453450) (lf 122610043617348) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68725987057755) (lf 7748524331441874059332) (lf 68725987057755) (lf 68725987057755)) (lf 3359007) (lf 9298023790048298139676)) (node (node (lf 57728185999399) (lf 8560054936911655288840) (lf 57728185999399) (lf 57728185999399)) (lf 15503777959) (lf 3318163) (lf 1117024657037197352))) (node (node (node (lf 11208351879) (lf 1080969471202066496) (lf 11208351879) (lf 11208351879)) (node (lf 1564847) (lf 1044928579017981972) (lf 1564847) (lf 1564847)) (lf 7986896951) (lf 7084369458605781860368)) (node (node (lf 1204243) (lf 76973599350796) (lf 1204243) (lf 1204243)) (node (lf 1728595) (lf 7748515309948968140842) (lf 1728595) (lf 1728595)) (lf 1958079) (lf 927825091759816728)) (node (node (lf 188431) (lf 1044957722653294666) (lf 188431) (lf 188431)) (node (lf 778331) (lf 1044942873474957380) (lf 778331) (lf 778331)) (lf 3309875) (lf 102258474057768)) (node (node (lf 164933992292394) (lf 74774575775752) (lf 164933992292394) (lf 164933992292394)) (lf 7449976939) (lf 3342701) (lf 927847081589604396))) (node (node (node (lf 83572548509830) (lf 1117005965339394126) (lf 83572548509830) (lf 83572548509830)) (node (lf 125357547602052) (lf 990900775847247892) (lf 125357547602052) (lf 125357547602052)) (lf 13872528070710259417144) (lf 702645107706527768)) (node (node (lf 3691192343) (lf 129749620613140) (lf 3691192343) (lf 3691192343)) (node (lf 51132995510293) (lf 891820483057057842) (lf 51132995510293) (lf 51132995510293)) (lf 17249018097) (lf 783712100156768284)) (node (node (lf 1826967) (lf 1062977062656868447) (lf 1826967) (lf 1826967)) (lf 1892581) (lf 3178821) (lf 100061195714600)) (node (node (lf 16107552912) (lf 8560280116893024223240) (lf 16107552912) (lf 16107552912)) (lf 13429788191944845590572) (lf 3187075) (lf 117654187327532))) (node (node (node (lf 15944059559941) (lf 981902372954128470) (lf 15944059559941) (lf 15944059559941)) (node (lf 12175328519692063694914) (lf 972870989140803622) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 9298289549712696230074) (lf 83568521183256)) (node (node (lf 119307817394313) (lf 882798991828877354) (lf 119307817394313) (lf 119307817394313)) (node (lf 14564376728) (lf 1044942872669356088) (lf 14564376728) (lf 14564376728)) (lf 3326221) (lf 963856087935975452)) (node (node (lf 12953329817) (lf 891787497707831304) (lf 12953329817) (lf 12953329817)) (lf 15638241477) (lf 3359055) (lf 1135012667535654952)) (node (node (lf 31339772715033) (lf 8560036924712169029644) (lf 31339772715033) (lf 31339772715033)) (lf 8855513644349823500462) (lf 131948911886371) (lf 8855364992568851546158))))) (node (node (node (node (node (lf 1106053) (lf 1080959575597514798) (lf 1106053) (lf 1106053)) (node (lf 66524816023577) (lf 891789696731381772) (lf 66524816023577) (lf 66524816023577)) (lf 1657395039200723052) (lf 684626313834856464)) (node (node (lf 9887652997285959254020) (lf 1080983764853325914) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 14698537163) (lf 882796790993584166) (lf 14698537163) (lf 14698537163)) (lf 14020102025499227619420) (lf 783709901133545496)) (node (node (lf 1269787) (lf 122610311200818) (lf 1269787) (lf 1269787)) (node (lf 67626206978123) (lf 1044943972181000248) (lf 67626206978123) (lf 67626206978123)) (lf 3178773) (lf 1134992876326191132)) (node (node (lf 417827) (lf 74774575480840) (lf 417827) (lf 417827)) (lf 7047274567) (lf 3227987) (lf 117653516222504))) (node (node (node (lf 1122437) (lf 9150666024534118629430) (lf 1122437) (lf 1122437)) (node (lf 2072769) (lf 765703198936973332) (lf 2072769) (lf 2072769)) (lf 16846315731) (lf 1116971880478474256)) (node (node (lf 1224988445433233416) (lf 765688908842614796) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12322920488879339945998) (lf 8707908129171172032550) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 2105595) (lf 8855256894083166552088)) (node (node (lf 10478164982626875817996) (lf 1062972120760156228) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 68725987057749) (lf 972892981386952772) (lf 68725987057749) (lf 68725987057749)) (lf 3244331) (lf 85768350105628)) (node (node (lf 1333122668064743432) (lf 945830694041829384) (lf 1333122668064743432) (lf 1333122668064743432)) (lf 7584161833) (lf 3490145) (lf 927837185984806956))) (node (node (node (lf 7305658333200028598407) (lf 1080969471202164800) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 2105537) (lf 14495973396) (lf 2105537) (lf 2105537)) (lf 16712130775) (lf 9150449830861283524624)) (node (node (lf 15944596496403) (lf 122608834625556) (lf 15944596496403) (lf 15944596496403)) (node (lf 981902380672499858) (lf 8560181056392919564330) (lf 981902380672499858) (lf 981902380672499858)) (lf 8658067553) (lf 83569326850072)) (node (node (lf 1319067) (lf 990907373118521426) (lf 1319067) (lf 1319067)) (node (lf 1827023) (lf 990900777458040902) (lf 1827023) (lf 1827023)) (lf 3391803) (lf 6442811432)) (node (node (lf 11745452199) (lf 8707745983091911983112) (lf 11745452199) (lf 11745452199)) (lf 16846266603) (lf 3457393) (lf 1080969471201902636))) (node (node (node (lf 5033271307) (lf 1135024762163740756) (lf 5033271307) (lf 5033271307)) (node (lf 963883583311200390) (lf 1044950569250865172) (lf 963883583311200390) (lf 963883583311200390)) (lf 136905708339416) (lf 702645110390882328)) (node (node (lf 12282175639) (lf 105014500933670) (lf 12282175639) (lf 12282175639)) (node (lf 119311441748167) (lf 108859436351538) (lf 119311441748167) (lf 119311441748167)) (lf 3219847) (lf 963856087935942684)) (node (node (lf 4362346525) (lf 630578715964833800) (lf 4362346525) (lf 4362346525)) (lf 1990887) (lf 3342661) (lf 864793387331960872)) (node (node (lf 11289920815357025861650) (lf 747674506507747340) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1135039063399416036) (lf 3383707) (lf 131948912312364)))) (node (node (node (node (lf 1138823) (lf 864791189650931766) (lf 1138823) (lf 1138823)) (node (lf 11585104751532957909018) (lf 76973599031308) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16175194349) (lf 702640709391581200)) (node (node (lf 702640716170477700) (lf 630578720997998600) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1810635) (lf 7305793449980110340134) (lf 1810635) (lf 1810635)) (lf 17249050861) (lf 83568521216024)) (node (node (lf 10537361555) (lf 122610311200824) (lf 10537361555) (lf 10537361555)) (node (lf 138003407855771) (lf 127557845188664) (lf 138003407855771) (lf 138003407855771)) (lf 3375385) (lf 9150404801462079504412)) (node (node (lf 30239724216359) (lf 8117315064743311228936) (lf 30239724216359) (lf 30239724216359)) (lf 16577798375) (lf 3424599) (lf 138546787287080))) (node (node (node (lf 1105927) (lf 9150666026733141884986) (lf 1105927) (lf 1105927)) (node (lf 532543) (lf 1062940778772611092) (lf 532543) (lf 532543)) (lf 13724936103172250681428) (lf 864770297587662864)) (node (node (lf 1187983) (lf 909804096918732812) (lf 1187983) (lf 1187983)) (node (lf 16040714439) (lf 882798990016839722) (lf 16040714439) (lf 16040714439)) (lf 2105535) (lf 837753099212242968)) (node (node (lf 990879889489084556) (lf 122610043633734) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12839492374438441861204) (lf 1044953873959944260) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3359023) (lf 9298140883638609985564)) (node (node (lf 102816082649227) (lf 74774575726600) (lf 102816082649227) (lf 102816082649227)) (lf 136905372803301) (lf 3228003) (lf 100062001020972))) (node (node (node (lf 2751602697) (lf 981897974504915022) (lf 2751602697) (lf 2751602697)) (node (lf 680003) (lf 7785086996) (lf 680003) (lf 680003)) (lf 16577781943) (lf 963849491537641488)) (node (node (lf 10182981046451145187346) (lf 122609640030228) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 51132995625029) (lf 1044953872215113770) (lf 51132995625029) (lf 51132995625029)) (lf 8658034753) (lf 963853889584152600)) (node (node (lf 1826977) (lf 127558315868264) (lf 1826977) (lf 1826977)) (node (lf 12987084341976450695200) (lf 118761349611602) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3522875) (lf 927837185984806952)) (node (node (lf 16040452263) (lf 8707754990291166740488) (lf 16040452263) (lf 16040452263)) (lf 15772246187) (lf 3178869) (lf 113256140750892))) (node (node (node (lf 11476770955) (lf 1135026961187029076) (lf 11476770955) (lf 11476770955)) (node (lf 7047012421) (lf 14496464916) (lf 7047012421) (lf 7047012421)) (lf 8389615707) (lf 9297861658262689251352)) (node (node (lf 14429905047) (lf 1004410480183771174) (lf 14429905047) (lf 14429905047)) (node (lf 119311441649815) (lf 1062977062656868402) (lf 119311441649815) (lf 119311441649815)) (lf 3285391) (lf 1134992876326158364)) (node (node (lf 6509830169) (lf 7231754255613330292744) (lf 6509830169) (lf 6509830169)) (lf 7315726437) (lf 3424585) (lf 1116994970222805032)) (node (node (lf 104465886920854) (lf 118756651204620) (lf 104465886920854) (lf 104465886920854)) (lf 7584210991) (lf 85767544659996) (lf 1135039055815114796)))) (node (node (node (node (lf 1089541) (lf 9298023804341949300790) (lf 1089541) (lf 1089541)) (node (lf 138001260044443) (lf 8117450174931155845132) (lf 138001260044443) (lf 138001260044443)) (lf 16175177961) (lf 702640713149677584)) (node (node (lf 5301739535) (lf 74771019005960) (lf 5301739535) (lf 5301739535)) (node (lf 1941701) (lf 8707745999584586399782) (lf 1941701) (lf 1941701)) (lf 1056887) (lf 1134990677302935576)) (node (node (lf 14698111123) (lf 1004413780731969604) (lf 14698111123) (lf 14698111123)) (node (lf 9224371956933029609626) (lf 1062977062656868408) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3391773) (lf 864776896805077020)) (node (node (lf 126455515504774) (lf 7305676339897124077576) (lf 126455515504774) (lf 126455515504774)) (lf 16040911015) (lf 3178845) (lf 131948912312360))) (node (node (node (lf 10134560903) (lf 9298086860234290741312) (lf 10134560903) (lf 10134560903)) (node (lf 1581247) (lf 891806189405683732) (lf 1581247) (lf 1581247)) (lf 2023543) (lf 1116971880478507024)) (node (node (lf 1187981) (lf 1044912086343999500) (lf 1187981) (lf 1187981)) (node (lf 1695889) (lf 93466273447978) (lf 1695889) (lf 1695889)) (lf 2023663) (lf 8855301930079440338968)) (node (node (lf 221207) (lf 108859436556358) (lf 221207) (lf 221207)) (node (lf 138553297944732) (lf 8707854102468317904964) (lf 138553297944732) (lf 138553297944732)) (lf 3506479) (lf 9298275991627431346204)) (node (node (lf 128654538793098) (lf 990866690986672136) (lf 128654538793098) (lf 128654538793098)) (lf 136355549880550) (lf 3178861) (lf 102260219002924))) (node (node (node (lf 684626317392527492) (lf 963883576398102606) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1728707) (lf 990899676335603732) (lf 1728707) (lf 1728707)) (lf 66528306077753) (lf 9150666003643397701648)) (node (node (lf 1237015) (lf 122610311200788) (lf 1237015) (lf 1237015)) (node (lf 46734814781461) (lf 14495973426) (lf 46734814781461) (lf 46734814781461)) (lf 17249050873) (lf 1116976278525444120)) (node (node (lf 1826971) (lf 1062970465587028060) (lf 1826971) (lf 1826971)) (node (lf 942183) (lf 127557845287016) (lf 942183) (lf 942183)) (lf 3506497) (lf 1116988373152940072)) (node (node (lf 16174817425) (lf 1044953869933412360) (lf 16174817425) (lf 16174817425)) (lf 68727060930605) (lf 3375481) (lf 131948912214060))) (node (node (node (lf 1155085) (lf 1117024657037197396) (lf 1155085) (lf 1155085)) (node (lf 180326886850568) (lf 129750157590548) (lf 180326886850568) (lf 180326886850568)) (lf 16980599019) (lf 837753097467265048)) (node (node (lf 10330428900450345598996) (lf 105014501474342) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9076798001593970114710) (lf 945863679390810168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293449) (lf 864776894657429532)) (node (node (lf 10805813401) (lf 630578722407284744) (lf 10805813401) (lf 10805813401)) (lf 7315693637) (lf 3244363) (lf 105559559241768)) (node (node (lf 35737953558569) (lf 747674507715854348) (lf 35737953558569) (lf 35737953558569)) (lf 16175194287) (lf 131948912074792) (lf 837765193840148526)))) (node (node (node (node (lf 1409392645) (lf 1135007169977679926) (lf 1409392645) (lf 1409392645)) (node (lf 16980123835) (lf 8560181039900245147660) (lf 16980123835) (lf 16980123835)) (lf 2105585) (lf 864770297587630096)) (node (node (lf 11745222791) (lf 1062924286098661384) (lf 11745222791) (lf 11745222791)) (node (lf 1941645) (lf 1044953871946678310) (lf 1941645) (lf 1941645)) (lf 1007711) (lf 8855220865286147522584)) (node (node (lf 1286173) (lf 990899676537126980) (lf 1286173) (lf 1286173)) (node (lf 53332555816989) (lf 972886384317087812) (lf 53332555816989) (lf 53332555816989)) (lf 3490079) (lf 927827290783072284)) (node (node (lf 57727112241161) (lf 765686711228645384) (lf 57727112241161) (lf 57727112241161)) (lf 9076870068535266164902) (lf 3375457) (lf 1135039055815114792))) (node (node (node (lf 13355835527) (lf 1116998268757901376) (lf 13355835527) (lf 13355835527)) (node (lf 1581121) (lf 93466273333268) (lf 1581121) (lf 1581121)) (lf 7986798647) (lf 9150404794865009737744)) (node (node (lf 3422724115) (lf 105014500835348) (lf 3422724115) (lf 3422724115)) (node (lf 50033618231379) (lf 972885283060613162) (lf 50033618231379) (lf 50033618231379)) (lf 9445859000902036996286) (lf 927825092565123096)) (node (node (lf 778263) (lf 1062960569982378058) (lf 778263) (lf 778263)) (node (lf 778327) (lf 1062957271984472132) (lf 778327) (lf 778327)) (lf 3359031) (lf 105557411594280)) (node (node (lf 1433647) (lf 7748515291257270468616) (lf 1433647) (lf 1433647)) (lf 7315742795) (lf 3285391) (lf 105558753935404))) (node (node (node (lf 83572548509828) (lf 1135020364117311566) (lf 83572548509828) (lf 83572548509828)) (node (lf 1630279) (lf 1044943972181000212) (lf 1630279) (lf 1630279)) (lf 136905775456473) (lf 6420169582758764707864)) (node (node (lf 5838675991) (lf 129757338238996) (lf 5838675991) (lf 5838675991)) (node (lf 64327672045589) (lf 945863679390810162) (lf 64327672045589) (lf 64327672045589)) (lf 17249018049) (lf 819740897712603164)) (node (node (lf 1826959) (lf 1062977070374420584) (lf 1826959) (lf 1826959)) (lf 1925349) (lf 3195205) (lf 100062001020968)) (node (node (lf 131954281660560) (lf 990866692597579784) (lf 131954281660560) (lf 131954281660560)) (lf 13429788193594314358828) (lf 3375485) (lf 1080981565829988396))) (node (node (node (lf 24740152582149) (lf 1080981565830070358) (lf 24740152582149) (lf 24740152582149)) (node (lf 12175256455500754599946) (lf 8560054953404329705510) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2072701) (lf 83569326489624)) (node (node (lf 87971199107208) (lf 1004410480452206634) (lf 87971199107208) (lf 87971199107208)) (node (lf 136354006220952) (lf 1062957271447273528) (lf 136354006220952) (lf 136354006220952)) (lf 3375377) (lf 981870486713892892)) (node (node (lf 12953329809) (lf 945830694041583624) (lf 12953329809) (lf 12953329809)) (lf 1908965) (lf 3440975) (lf 113255335444520)) (node (node (lf 66524279136297) (lf 747674511742386188) (lf 66524279136297) (lf 66524279136297)) (lf 1974385) (lf 131948912074796) (lf 9150512897748741242926))))))
set_option maxRecDepth 524288 in
private def p16676 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x170c24445e7869a12242f2c5af0b41178e28080aa8117022c09745e18a42167a2eec04b010202b201bc035006e05822edc0050a390ece1bd83b28bab2d9c18845d18152101c282c5050b99172604b80aa8b8f131c2dfc32b0699153e2a785aa8b53121c1ba84888a570614295436d86ea0db2184c33d0611167611a8ba08b0719d435c422f845e2e4a2adc249173511ae011846a82170cf408540b1804a02c20e1c235038506b60c281ac850b093414241ed846607b20e2c23503890a061268280838308d40e041e7830e079a120c22f0481096e124825a84c7092c13142c1849e0b02185c33d06150a9e1a082a68a13156c28445598ab615622a7c55b0a9d14162ad8504828b16a40a2451b8b52146a2a8c5a90b05140e2d4850289fb154427e40058b3a00122d8c5c90b8d16062e485808ae317242b845358b9214d22c7c5db0b1d15be2ed856e8b5f178c2f045958bc616522a3c5e30a8d14b62f1852c8a43179c29044f18bce13c22c9c5e70b25162e2f3858a8afb179c2be45458bce151229fc5e70a7d16b62df85d08b3716fc2cd45438b7e150a2ccc5d50b3115de2ea85768a3f177428f44e38bba138a2c2c5dd0b0912962f484a48a431794252435b8b5e0d6a28fc5ad06b514762d8835a828b147c0a245098a420512278c51d02890016278800489db13b400244e989d20012271c4e30009083e118820e842308c410842e3867e0b8a172c33f05c90aa61a082a884ff093413f4283849a0a0a13ec24d04f90b0e12782c2869b0cec1a6434986760d221a5c33b069509460ba8a5480530944014431182e60d3a166c4d516b90b16124850883a308f40e842b3868e0aca145c3430621095612a828a83e308ec0f841f5847607d212bc2570589086611c8218858f095c166426b84ae0b1a129c25304d50bde1a282f685eb0d1417a41ef847607ba0f9c23b03e509a6129826884cb094c132426784a6099a165c25705950c561a1831486270d0c189431786860c5a5ddc3810b712e9e12b8ba6970708ec5c14bb9817e07945c880d2976f168c289c5db0a2528c619383508a47176c29145418bb615022b2c5650ba528a65148a30964f0724548c071036d0d8e28585d2813f0e6c1c98462813b027c04e8014801b00341b1818a94c708ec22480e703e5295619d84d5069928ae51582d905aa2952515ca6305c22c9a514ca2914560b845484a2985b20b545144bb586520d425d9c35d03152ec61c98b71000e06625d7c10902492ca616c8b2888e70b8416c8b2a86a305d440a4309821a11cc15f830884bb0cec1a84029805209725d6c34505f52d4611d80e703dd1a8e2d185d98bb6176233ac6a316a219e40fd867496a3081c100875a8d4708240ff82050d452ce61c0818a953b0e0c0164a9994e22ce416b8b508ec712a425884948d731d8c35c4a3194622a7416b8a98902b0cec26a834d15ae2d7a2d9c14702a203fa295c3c100ca0d6c0d685b30aa214aa3b1c815040607e43b148158ef607f440a4bab829e057407f46b98d521a0c0fb86b897530e5c01c8198974f0d0c1a282c4872f0e6c1cb84be83cb061c0f24ba582ee03fa164c257059113de2ce84f69747094c1c8826896e70e4c0ca452f96e614ba5d0c09503892d061e7807503712c7e5a08b2f04e62c7a5a0c27504e22d024f7ca0b01e627ba27cc52509f12e7e2628486973b00845cdc37704b515962ce85648a1716742854b99841210c2235c249024614242358b978ace14362a8850c805b00b40c54b9586ca0d9c23e4b61873a2d822e1c5e10bc6170a121c4c7045e05d41214b93899209021a7c33b09a20d3a5c8c1050a0d14e623a84d7097d09b61298347068a09b2082c5dd0a71040e081814902092d761178b5c971b094c01f80a104d92e162f3852e8a2f168423bc5e30a2d11d623b847506d5042e085830a97030fbc2044b7d87de063c0e24ad78aae169e2d485a6948f0dfc2dcc02b031513ae1a1823908f612fa235c2e1017e034a05ac0b500b101565be8055136a0e0c272446788d612a423344e584ea2be202ac05507062e021b6c48505be10ca02acb8507062be45898b8d14160154523838116220d8c0138015017a2c4c1b6835f0aba158427284eb0a7216e456b81870846079c10681b915662e3e1e081bb07b101565c28363004e0ffc05c805503c22d940be8100971b2e141b18027016a023c02a8b65171705dc0804b898ac217542dc4b8787fe0772058c12d0162023a5c2c03b160609bc1c18af897032e0457c4b8388a203bc0f94b8196fa003c0048275136a2dfe05c8058948f09242848a4696fb0dfc58745738ae617742ae4b7b801e002402c450986f2008c170825a87bf16fc284405f80de023a02ec05f000e01721edc45f08c212fa1a9c3df06a60f6a5bcc5390bba173a5bbc34707f60aca5bac0e701fd2dce2f385c08b6b17742b9456989ca15a2292c5dd0a491626074816089df13bc2c444e789ce16d229dc4ef0a7515ae273856a96e30dfc0c54b6f87ba15cc2ee85b696db0dfc1c18381167515ee20e83b489e713cc2bd4b6b84a20972293c5d50a4d2da61bf838314312d9e05685018b4a03b62e4850081d703b4075801496cb0394071801496c702540554b61808a06620a0c141027211c410884890a8a179c2ef4b5f845e090a4e5c26f04ea272a5aec1750481) (ReplayFast.packedGroup 6 0x2daa235c345068e319a150c2a111720a7c4af42a192be11ac4aa896311b6007c150894909260f7c2b182c5172d124e0608c81003e0d0c066811f09260cda150cc81068a0d0c13580bd0542034449183df0ac60b12640c2e1172f0a84491446b92c6236c2358a9d124511ae235890884ab0d141a18b9712920d1c6408255002609aa5b7cb6f0acd32065cb894906d22e9a5cbcb97052622e263fc3430e5621bc18f8874972f2e5c46d4c7786860d1c03ac075079e09525cbcb970522257a5cbcc7f18ee093e00f80c1049e0b5c5cb8b9c98ff048c147895498fb003c0474c7b868a0bf263cc4231211306e04c8c1a98ef0a344914c7398e6236a63ac16918da0d325cbcb97019931ce170896298e32f341204c6f89a20c44636cb67081131ae098825c979b2f342aa4c69804e2ce2633c03b04cd318e3958c61863a1c921ecc37707b12f860228be088d313742344b91817e108c0688b9103cd0a0e0338282988b0c0c22382fc9713019c1df828096df143406848f788a23112479c067077e2dbc14048eb8bd2096a2e8c1670ba116ee2d685ba91d3034c1ef856304b5141e271850687b3096c5c483d8914b00c4079805285070c14141402d805a08ec11e88a5047608f40c988e7800e062a40ec1f7103923962d68430917f019404248a586ba0652414c3c305011fee22a83028b9f0b9c11cc03b04a500b663088e9047212bc25d823d046e23dc634802d0b9e23cc231845710521fec0d588e5112b06d40d9835f0012062a2e7c02d114a22fc00f88f711ce23a40ad814d046e319c54e8b7111d6009c1bc889501fe2e640798678805b229445f801f11ee239c47485cf005a23ca2e7c8a5117e007c47b88e711d20dc42e782e118c531a647b88e9047631a46368c6b11e6115c3d981f70e9531ae6348c6d114a22fc00f88f711ce23a4016c37f18d600b42e74c6d91d208ec11b87c90f5607fc39f4c69914a22fc00f88e711ee23a411b8c6918d6173c5cc873e98d723dc1bc8c6298d312bc25d846318cf0dfc47b88bf005b0b8401688ea98cb07dc36d4c63953a23aa630c23d046e02dc0ec45cf884602fc63081e50a7a041428585cf01a2081c2184c6183f607e41b14b99884602fc63081e50a7a041428585cf17320342630c1fd03fe0d8e06883630861317e03280869867108c218437d86fa00a25fac23b047a00e40c945c7846211c4290459182e22fd2244c47109110a9e04c82a68b03131c0b48c330b8d126604b85910b1616042cf82a90932315218ac11b08f60c5261ac4c7186931765ef824098b7042462cc471041d315e263831d069904460b9811098ab05cc12e4c5383563052628c32b024d313e06f843905c51e3e195878e989b168c2d285d90b6211742508400989703ac0f94c49864a0c8c43a47e5988e1f9418f8706988f0c7419586fe97370e945cd4c4581de0bda621c16f01f1030e06280c302c131061d38276987f1334604c16f18112f6611c811302c119d60ba8bd88773148433a43b7876e0d741dc4c3d812e059461dc5c70153140405440db89a205cc06d4c0582e6301405543cd879a06e261cc1690b8d179619385e4986f16042d24b9f81de0bd22f2cb9f0bca0c4261ac34d186717942434141835605022f3c4c70bcd30c61448119062d303e607857e977f0f5c5df438980620e242ed452989fa159a002c0050a5130be2f2834c985b0e641294c2b81ce0402614c35f036d309e2c785a2984b16542d04c2382d6012c05545d196be049c28d85568223025c05440db87da025c2e840d981b603640f2853b09d9043e08781110029308606e80f88a0b0e9c02784050a0a02b260fc18d03e930762be86758b82101a2dec3a7009e19d21eec3dd09fa16f2225c44b097d0a9e1f982a698370fcc0e14c1982ca0fc42e34c17898e0d322cec5a50b6203b42cf8b85012a0fbc5c0859d033e02aa60ac10908e20842609c3c9036916261a285888ae315c42d24c1183560842607c58f05c9303602680aa98172f0c2034c0984ba2edc07c4bf389a62fca603c04d015a3016280825c98072e1427f4c0182b203fa5ffc09905512ff61958bd4902b059c195881497ab05a4040831117aa169409c80ed01512fee13085b78882038417243f188e20424118832b098e05a419d859f0b42151423b85af0422083c09281270912121c2d480650782108c05f83d90b6e1494082851f035a079421f83f10a412fe607381f297a70fb45e94bf7812a2fd65af8bdf01512fce5f285cd080d2fc602785c897df039c0fa4bed89922d7a5f5c04f01552f861ce825288df11bc1854bd582d22f525ebcbd7054d2efe2628be10621177e2e08b850a8a2efc0e1414188e212240a085df170a070a5f4c28717cf046c23d83168817032c0924405881612642024be582ce2f8a5f0c5a10b4a16bc2d88be097c7134c5af4be1891212742034bdf8a06155a5eec17509aa2d7c5edc5570b4e09725ecc4d516bd2f5e13d82a297ab0c4428b812697a7025c1534bd181da02aa5e7c4d107da2f0c2044bcd8b6210225e5c109024d2f2628b834c978f0fb413082a88b9b15642e64bc5827a03d25e1cb6704b92f061308276977f04e41084bbd806e01625d0c3a717370fb42044b93869a2d9e2d385ca96bb02e402e4a55874e2e0235cc3f3038919d60558505081117a627785628b87)) (q (ReplayFast.packedGroup 6 0x101e40881f7040a208a0e7c81303fa1ada042c4d11726101a00cccdb19ee336411380b708fe029425b81cf19e207c41ee8cd70b06282c5898ab316222c3c4da801906e2021267bc38d19eb0dfc1da498b938a06744c54989933a06744c4496992ea06744b44cf38e7e1d2c0fd873a954f1cfc33882070e95264655389e1033a2642553c1a103362a9a678c1cb03b5336e6768cdb052e272c157895f07ca239a2e6c5cd17c521264b682751409204642481ff102133be3bb875f03f61e625a5c1751695336e6768cd919ad2d2e0b486e081f3014407c465b82d205bc32d4b0d8e7e2f6c3a3497192e209bc4ba487784ea09c45a5482987520e9c43b45cd8b9a336a2edc069105100ce01985da948b290452782d514892bde10281ff0f55274e4e982e105ae2c324e9cb0105b22bda4bfc9d312f625fc16a898693a733bc17082d713a533be4e482d9137d33b61c68ceb86f60ed2674c30305f603a417b4ce786a21cfa672c3510ef12a265448b0f033e26d20e7c1cf044e076a66bc30307bb05ec2a54085878206ec03283dd0109198e66b8662979b13446364b4589a62f345f245d1821217422a5c0ff020603a417d45358a9614d460d46638cc62d12671c0c304d533860d58c1a99bf32b41d18c6c99bb0e8c2044a6594ca0b5452b4cdb89a6101a0e0c1ab0381287e1388a1e981713446054cd9895612dc2314cd78cc605b40b3866a8a9f30e42a78c14986b10b41938c3488170cb420545bf898616fa66ac17504b90606096818099a714842408458994b00cc6524b6b898e2daa668c1731931321e5818b0f04de2be2617c32b185d15c6269824084ef15c413b466382ea05a40b7866298d70e5413243fd86ba0ff25a2c6b502c61c5a1fec35f07f92cd65a28271166915fe13082a90afe15f42c7859f18d6321a667c06d00d6058258fc0070012028a1e5c43904c22c7c17241b7879606da666c07302c109461948250999709d44b94bc986562f245fb4cc986060bd261bc02b00bd08be130822f04b9146e1c683b4845f30dc5ff40f7819605b4196822f0aa6155c289851b01ed24761f1891c8a7b10e42e344f789ee14f209bc3c507cd03de09b80f6976f2edc07a458b995e10e42c585d708b9303e04b8c0e998f086c39e4cc5822a0b2a661c115025d184e0b486129983054417b4a9b81ba2a6a65fc099181f03846074c2f985e1222607c2610882303a65ec94f152932ee2638c0887070e0c59f4cb9899a0972171c0e105c532de0b7816b0c4532d6266879c981f303c1544cb381ba3022657c0df195d32c60b48bca862f0c5c1458117059132be130843905c932b6268825c995713441a44b1f827a0aa24e5cb1f139532a621d820108b91006268840104b9329e2688c08994b0e2c1314ca381de07d25a4c9e1167609c45a44ca18a7e07b25ebc5a70aa20d2412e831902662f5a5a1c9d9166209c45a14137826e049264fc04103313276340877903f21d8264dcb17137609d457f4c8d80da323264cc4cd0541325e19984948237046c10c4c95808a065a4e5c9d7139627024e8c9d113c609bc4e44c9380860bbc129405b8012003c02d4c91899a323e0b7825c98fb001c63e4c8d8252023a2b8c57104b9322e10981b899130804104873a990f09841724bdb82ea2f6a591c27304ea2c8a5edc4d517b60b325acc45716b10a86150825c990b10ec22e4ba380762e8a200c5a50b621002283c50701a5320e01d826883cf108c05f81e6990302fc4804c51801e06da603c16b180d17760b285dc8a5706ec29548a5833622925fbc16918a12fd60b88bf697532fd45d44c7b8042096a624c31f189131e60be80fe96fb08d45be4ba783762e9a639c16717d92e761248b9c98c7009c5b84ba780ca0f040d64b9f88a22e7a5cbc38d071e12fa5b5c34d186e0aa254dc05103fa310a4b1c04304cd257e1ca826892ab00fc0b0494f84ea09c454d494982da03da2c3c5990b0d24f61eb84c5080d248e04b83ed055101be03781b8923b12ac259849492131d0c02586309203108c0f248df98c61c9a05ac025007202d2465c0270315231e5d58c7a8bab09bc48e438782e61752001c0cd070e000a449c3250a530cac4344387870e0a344614387870e09bc463451d870600a2279c061070a019c032890089df096c043c529010d0e161e481b884a305d426a824115ae0942001c003070a0a54461826f01990e1600188c7052a230c1c380cc8007033446b88cb0006230c1c288c7070f11ac13a8892870b09bc461400391c603341b88493119e10841688385118e0e1c0014385868a0d1c13283850007000c14b83bf11bd0c164a9845712190b0e00481b88507025c6024003860a0934141857909e613bc28e80030585236e05c82ba917311ac49946a387920f9a066c94f019a03c463d426d868a0d0c1358ba700220d9c13642a18d46117212ac5730ab50336066895505420954491890911b6008c16e80bf16de156a127c35f0371033612a892318e60d0c49e8337023e0954491829d1172008415083450ab6159c28688db049e03344a480bd04d524f612a8923053a22e401082a108fe258c49e855b0ac616b412a8923127a0a841bb8c79086524f617088da84ab0a54249894912c60a841e88255127a12d4256834312aa12541688305090a21ba249c345068609ac5d3800b06c2) (ReplayFast.packedGroup 6 0x2c620c3c169030d29160b48a44966710ec5994421899610822e3c16f0b8d16560ba859497ef135466a419186f20642422c4d510890276006809c830f131c61740d9830e0362205c16308150d3e0b4834e82170c7c08542f581d20bd25e4c4c919b9252604b89488b1b05b41018bc88613163418445df82ea1732201c1ab07de177c20145bf82d216fa5f7c02306f22e62444c1c703b508e611c8bee873f11141cf4645833e28a2019c38b00650c8e191832d065222220b3c16902ce05943224b9f86062e7a5e4c4d318e12bce1398af2951f09bc503494f997a253c1398a8e936726cc13789b8960f09c413a8b06857f110415f4ba388922e025c3c2b305752e0626b8462958f09d45634b77833a28a25acc55d05892d3e47b82fa8bc30fbc2f042bf857e0b8a4e6c9c3139a09bc4ee4b33875207fc6684b2182e6178a117c3f3045d2c760fd8bda82a309cc58e410182a2040258dc26117252c660ab84be95af106c0f04ab7889207c2522c4c7179128ae25884a708c924ce26b8464924328ac5998a6f05ae2d3a480c0df18111266130849917f51b361398b208d8b04446018c1a8d7b02845bb446f82ee330a086c10d08dd1ace07482f9020108e61cc8451047104c621d813084ef0ea413b45e7865605a42f343c78732111c11c43c5878a0f1c25f46af81ba0804621469b96b22d521b9c37906e62c6230dc61f03f6186a333c0a90d6517ae65685a30ade31022e3c3a709a22e02298c173197114b60738c9e8a5714ac30c80510c0514ae027804d0ce1147e0be8b7488bb2c6c4908a0e889709cc4d142cb884e0b2a21fc41d076d10f62248bee884310e422e438783f230820c8c2db18f5060e0828183084602fc28f84e3032224021b1c345089503062a2832b08e2042460a85c7091216a45fb843d087e14aa056c42101820d8a053c0a7026602b20a0c34d184a0c2a054c2270282181c34782250cce020436380a90d921b3461e82b50d79036e296853081531a3c0a08b870282181c11286670102059405486cd07ae1a6a054c6c701521b2c26f82250cce0e1c18c831f0d8a11e424a82250cce0e1c18f86c508f20d0c0a08607010202a436584df046e17ac1e883e107ca036c62786bd07f612fa1c3c1410c0e08945ea86668153050430382250cce1a3c04080a90d921b1c33e86af009e0e1a357c0a90d9219f40a086070d1e089433386c717fa1b3426d808106320c7c362893308f20f4424a469b8a0a19f2054c1410c0e0894333868f0102059415a86c70d7a32e404b80a883af06345a94141844e1b3452281d30d361a3c0eb86c9098a0fbc1eb81410d5d29161128a450ccd1abe10d86ae948b0cac36349d3832a064c1b28c5092b70fb4605493382e61412490c1bb156d243e0d9807119990b3610282cc920f274c52248d7874a069222dc16d08b522e61bb837306f22d6a45acb9f16262d4a44ec237047a07660ec82b903b5175e1558ba285430fcc65f4131899a0ea40ff818f190a0a842eb81311941143654e89210a1a033449988b91139143654e8921116a235c68a8d1112b60de456b82c50aba159c2b181050a1a16b40688431120e243c10089009a2b34544ad48b586fe2a7449080210b7222d2019c183006522e613788b89a2b0b8446b4933868a0d1c13a8271019a343c4994d1386f6105c1f34d11817e241a56bc423120d160619585808b2b315456b85708b1b16542c64d0f8722099208bc119022d34361c88238822f045c00a4d0b867a0cec4344d0986820cec4284d078056023a682c2db1299340e09185791a03166c198440f881e12fa142c341067a01a41e1828498bb33fc62e85e899fb0d0419e8cfc8bd30cf419d8d0085830cf419f84210581161e19e833f08420b442f48587058117a619e833b090a0b44197455b867a0cfc16a84210bd2156a680c485065d17a62f482c099ff0d0419e83bf04f933f6033827e99f7048c1984cf984fe31762da8596917b291c45e4c2787da0ca45e642f585f20bd2172ccad184e0b92067c099019d2ae6013803900b10e7611d8449097d0116022839c943b111c231499595722b0c1398994879b285450e826f14450e761ce8268842b08541e64427884e109425f490d87260662093c1650102049a35cc0990d71242e486890b02c1313e222844306d525260b88c5d0155116e06f8439099e09042a985130b1e17644a48c4f05b2116a5c0cbc31701329e0288ca698ab134462a44a189ae125222cc4cb18aa168c2d285d90b621164250840885eb111c17a4cf184ca31ac676c399097d337e5a081d0807f00fc1334cdd82e22d7a297c3ef038a14bc153c4cb19b9033e1f982a7019e07121e5c3ed09960e8c20485c50b96163c1e54cdb97c207421e5c551079511761d1845c9023204459e4cd787da1732651c22503c132561ae836507cd31d601d805888eb1e341d1878a875f132c66f43ad875e0eb423a40d598360a9c067c5510a6d000606a8001019d2ffe1c883b4979b134463a4bb7818202fc56f484589a2131c426432590960c9442248a5874e101200dc01b11490e0e1c0838297270fcc5ff4b5388a2328a589c39d1929036606e80d892bf2f346564839855e257a206c40d19d91c560b78bb68b3320ec38a831f107115862cc8560803302e400c4a1385b2284a408cb5305ae29d200cc4130031))) (q (q (ReplayFast.packedGroup 6 0x1f5462387da801b0034189477d8f1e1b923b5c77d03fa205a352c69d031e1a922e8c329064e1bba22dc7770f321dac37484cf0ba1081e103845a8dc31bb436f81fb0dc11cbe18d872e80e7001c0078c290315016e039849300b5249e57f8a0503762aba48bc79b05df2f743be400380060bbc0674305894e2874182426784ca099c489c35d11cd243e4498539037615fa485cab3162206ec50549058eca1df40fd87a091ff05ac30b4219843208b219cc0731915056e1708338829b05340ad80fe91df01cc0dc436786f60d9a421c5a30b1e210a472c4b7095611921b6cb7906d9238e57f89bb04e22c222e7c5cf06890d9e1b383e6823711ec08d48d397062f82467c30705910efe26f83be813f137c04f48c78006094a097c179025d124624684908297052c5ba48c3803208b2449c89312e209d450f406f986e16e4110806e91632764598827516a922b60fc8764913305840cc489394222864139896e90f70b74167444d859e0b8454c436386c611341b548738606287417e4843902e0b8c42145d583720d942ea486385fa135c50e484f85da0bea424ca1b08ae286216bc2d705c2288241cc307103b030c164472593d627cc16a89ec892312440a747158e2a0b7416f8b008e2b2bec1708b148d970b6c52446af8d5e29644c2827114bd1abe357827504de25f2357c97b04e62942315ca5d14ae09c44c1423d847a06bc1098b19019d177e38a8c8e8bab0da4229406f86be01ba2e7c213019d1666245848f029d16064b68a0504e2281a179c019026d010e02182f28aff2d2459189c704de273a29cc9950a722b1c4cb453984de09c44ce450d97fa118a27aca2319962852279c849141901b6036808e897f0e04351415d82ba0f9a25cc0f314d912b622880ef063e2d92087c45715a103ae0cc810f01d6033a253c4b1094e118a0aecbfd02b90bbe1778266892703ec07e80ce8873133421c857e88d70fb45a2442b96322e2a213c62f0c5607ec31b430f8e761d043a282a10e7105561878154842f085c0dc4353890a0d4c2dd843485130a2418943ab95b202fc524435786ae10ac1d542f385e630b220cc14b180108ee11d80e7019d07061f781c0881f1abc1398ca8813b053c0018838808302740e8403d808200f406743db8416150c27a42d1888e0be423242cf87b60b3c53482db14a50b3e16782d114b50f6e5328a70878b01cc06743bf8892118a1cec4710b010e5604b83ed0b79000e0018394857f000c15f43978006103a1b3c00307890b2e00182ca868f000c1ed43458006243a1a1c00319c50c7e0018cce860f000c2134305800633c2136c003177909ae001839c84c3000c5cb424b80062f62061c003018500de001803682c3000c1cb415f80062ea20aec0030a71053e00184be819f000c0b040cd8722173a001c0cd000612b425c846317590336183814e8007000c12c8347068a053c633892f0baa0c1c0664033831e033a001c4f3029e02e40ae88ad02be053c2358913049624ac20c82610a1a2ae4147829b11de245c4938375077e318c001801f120a02fc01941f386ce0d841da415f80ce0194249415d84c20a74286415787da2f320a7c15d068a053c0ab826b01fe0bfc469831f12a622640af80cd060a09cc365892f05b209b44a2415f868a0bfc4a988d302ba12e40f9815f0b06251416c80a884d712e425688c708c9057e1a2834304d6002c5b84157868a055c5d582fc82af057c0ae814f02ae242a125c2490496244a279c261052a1432100c2c50aba041405f842319020de416283390ac60804472431f82be05740a78157063d12d611481e08927245c63b88fe88030e8c1d386ec86730b140118b6e863f242c44c80f311a50c76102881c860f10741a388da84c312b425a8319060e12541488260860f0c74183840118fd0c1e1a18323060e0c6c1908732860f0d0c191872f064e1cb2130c261060e0b7c249430791c60b7414b892a84c30f4418e8343068e100463f83e304c20c7c393871f0e4a1ca418383ed0bbe166410f871104620d1c38f83ed0e4e13441a2872302ba0ce425c83b9088207cc386431f863a100463f83e307a20d0c1a384f3063e05a4427895b10d513ce1e8831d080231fc1f18871068e21441f6822717e620ea130c31d0802098463f4401863a0d0c2008c610e4d10061a1889284c3250c200834510c60d1c428831d0e4e0a7c458812304c2000c687892c88030f8c1e88343068e13cc18f8169109e21ac1f6829f1162048c00183a1080113ce1f183d1063a0d0c1a387290e3e0a7c14b88b1122e0644010856709fa21b404184f3043e2f742cc486d87da134460e8bd2863b0c740ae84ad068a053c25c82fd05f603fc63184628927238c16882db119e124c461431d84560c640ab814f025e12b425c834308ca254c46982df148e0334182887310da0c7443d441988462412171c44105c5103e20c840e83b708940ed4c11838612746084c21810230ea601c479192d14d62688408824f11dc0934115835614d4629408b866a0454045495586f60f9a1cac04312a9022e0bc808a86130e4c1da42bf872a33b213bc4cd02de014413b411786120afa006c00d022d043e006810e875b00341d64bfd801a313a5b2c00d189514e6006853881d700340754b19801a2d9200ac00d00290dae006836a86a712141a9415582aa) (ReplayFast.packedGroup 6 0x1c560dd89fe8d97200c0d5882c86c708ac1b145e38bc62c1c4d946c5920e1aae4bf819b14511a6e4c88543037613d2314c9ab0f0e270a311c19b129d11363a887690356113229ec9a104ea2b6a0f8c1f10a7a107426e88728c3b188c3078629030e187230dc71514821b2c52745e395fa2bcc4d843d980420f6229ec30303e113d64c481a1033629fa1c9c3930c4513960158c8d186e086225cc1650c1111960b981690c0111363a887890c421b143bf419f93762a340cf8b1684af0c1c12b44018f6633ca1b1c44d0d560d8a1cccb1704ea26ea178c2f11039043e022810e87270204374438f975e331a167c3fb19b61af2158c7470e961cfc58e873a80df040c03741f58c36189a079c391118d01be079846701e601bc0fa8695153a113a0fac1f101e601bc0fa87470ce21d243a5833b09a20e8c6478b0f13ae167c644852b0436089c0e9873d0e9a1ce445a83ef0a7a1d12157c3fb0d7a028466f41f583e203cc03784b9153a113c15783a713ae14ac0e981f4855f1a4c10487ec83e303cc23381f084d317c43a385f30c321b6c3a68c190e7907c615c806f03e21a544c141f1857203cc03781d503e212e454e81f59626272a0f8c52b0e8e19c430c8cb70e961ce464880950bc5060626b8933085d03ce079841706f62552079ca9d04d20adc13480b7083a244c1db806f074206040fa837f076a2ff41c980f300a226d40f8868884d3107448983b700de14ac0f081dd0576270411282650d7a0a3c14389d506fe260449582dd0f1d09961c88cf483eb1d1c3a4874102de2f3a0f7c747132a1d220c0c6910d261a3426883ed08122f5c2e540c38186033a079c4df08c901be54e80f308ce01ba079c18100de03cc44e838e81e701bc23380f303020c22079c06f08ce01bc0c0889d01e62dc41bf801714562adc48983b512560e4413084df16860b3c0fa819b138226044ed81ef135107d65498a2d15462a140f7c37705c22e6204ec4df048a027422388c681e726d457c805504e20ed41c88b0280df01bc14b80f3138e2722079c06f138e060422780f3139607bc2c182b7021d07be1138c95056e09a40edc0071671043e5a9826512c60e640fa40f38302271c03781dd03c2089c4e582bb055e0ac425f81d080df271c0c08a9d00de139408781b312e6242c07986810d060e8c34d410f938e2a7445889c7153a01bc2728401089e060427a89cb0376043c0e981ee821f07640ed822704362254407810f159d10064e3806f09ca06040f08a9d116210040dd84f488032a742278181044e1a6c10d822509ea203c20083a30102189234dcb2f14d62d5c1008aec89cb12e40d989731216068434d899a897312e4544406f816e2a744e389c9030207740f0806f03020894683806b03a20fec15d44b989ca12e44c649c991a6272a4e3c181076d25a61fd896883030604256c41d08cd060654e841d030212b40d9841b121e234e4698b608d37288c0dd8ace895b106c25644e5833a066c4eb44b98342066c54f44ad8302107454e844f095a271c4b9819b01e61a0c34d84f503762afc13a8ace895b2a7422789cb0ed607be2c181f1008607ba227c9b509ca2c3a079c9ef097203cc0dd8a3a8303107454e82b9113a16e4015835d00aa113c2568583139606045f044ad857207541128c7d032d06060c084ac93372d540d089d8889f16e402a835d083a2a744cd89cb0826272411281d90b06113c0e849c9857231f415a826893370ae4037497393b225cc0dd899a938f29f455081bb13f525a605081d0889f2d4c0ac8b8d089e07d22a1c54312d206840cd89fc8ed707540e3c21b112906ce0e381d9043606d43b581b29347071c4e94997829e0afc229497b92f6268c5c889c886130dfc1844955876e244c495895491cb293451981bb13d1150e506896d033e27da1c7c8e5071d10d6113842f83c2076405781d086ab10d41aa842e8417150c10541b7839606da4cac7430db6309c3a049838a5626d2121c559048525f61eb840492e30e9c4dc459987de302a1c7c91306f60f9c1da838f0b31026e04d8a908e5f0c8c193872e907f0da441f4819898e0a0a019c78910322004019885092a7212c1eb87c485a713442628874859f32741eb8362825304b409480ce85970b2c16782df05a512be25d84af08c5030e0aa80c2926709ac44c492b97fa24ca355c20303ee1aaa1b1c3630899080617082008f271e4c3c18797045e1d52344c6891255244e1b2835f07691a2634487ab03fa1a2a456c5c70f6121ee5c08c94907f0d841f3440188021cd41d486ea901f1bb43cc87a10a9e1dba1abc37106ad0bce15c82f28f0f0b845f7428989a62e8208cc119051100b60c6802c8eeb132c62640ad85b202b23adc4cb17351a5634a8aa6863b0c7440781ff107d187e30f875b0eea12643b842d385a621ec596476b86ca003c0cb476795f62c1413889b68ebb2d1c13889de8e371e1c3bf875d05421d42385c4dd08c51aee38d81ff0e151a163b3875903f61dba226c76b0d750d8e456868485972a642268b29059d030e06182ca832b0d8c0a74193832a244c0c94689840607dc344494584062f6a4a1cbdb0fd124be5ed8690925b1cfc5ee87468f672bdc3e481f70f651a5649687c904061a52496c20504121a2a495c73f0ce207e439d4161831a0654016c02d02c1205e15f88c68f1f)) (q (ReplayFast.packedGroup 6 0x11f401880530faa1f5c37d87d30f6e1eb43ed87a906760b4c61c823108821782029c17b0a96115407f80e90b662dd407882b9056e034418c80d48063241c514897f0062066c1ed805281ab035410584c70692168c2d2858f0b6225f4432881b17f6214a105c86710aa200c150881e81ab165443a882b10020b4c1eb840281a30b2c189827b00661c6c06880d506561c7c386870905421c8a06ac6cb10aa035440140d18c3e18ac3b3875d06f21e1c0568ae8813f05ec2a580ff01ca16cc15c8cd9094e0604068852d013e0862068c2b902f603fc2a58cd9094e115407480e30b66227407880a5085e08fc26f88cf102e2a7448785e311261abc29c801f117e034427d84e50415060644e82270301187e50b8ac103762cda17bc7d517ba1efa04ec09d05ed0dbe45c836f167a0dd459d436f86de0dc459f4613856e258a068c6af112608bc2bf8539121e0dd445f84fb09fa0f7c2b380d104b62eda2e9ca7903762a5a2e8cb6916da06ec56145bf97c207444b48c6a8b2b216c4038821054221fa285c74d06561d1a25cc163097113e6263825c89eb1f043d587c3022e1ed2275c0810e6d13964bf86450025113619d833f0682215a19bc44d066e1e6a207c4d114a9030626380c080e31334207405b80e2016a133c8df0e5e099a261c52d01fd0d562d6835488f32f9c23c8c31070912ee4838b77002512be0328c5f09f206b20dbc1b7029d12a637b87010e0616543084473925e1a2a232c16f08c90276254809c810f0084043445b82e6184a0ffc20503fe18f2061c2eb05d2030a227c26f13490b9622082e4889b174418243b382d209721c9c7a10f320cac376435387de0fb43a7432184c20eca18eccc106250c163be878884d31dc40b7895a84cf1ccc190872c84af0a445c3424f874a1dd20f8c59d18a9027625884b70976065203ac96916c21af2009c81108e6299c16a8a588003106c20e807509ba118c257809d19b207c403782f9002603c41278269056224b415c84dd045a1d8c14e8455112615fc357822f003e0dd40568c0304ae00041338081035e2f7432142b189ba12bc15a830484d307c420c85b300ea107426e84630886129c257806f05f21154078811f02ee207440b87690003224c2bf86af045e007c1ba80ad04ce00041ef850b0ac6174c5ce8c3315bd099e4bf847305c20542127c075083a129c04e82b903e201bc17c8013087a088c11084e5063a24b444982b507262f7430f422f93a221dc5928273167906be39380810c91027620e8075057213740f8806f05f2004c1ff823702fa07541128227043609a43b58463094e16cc20c8443102e207448782b9053a0b2c15a844c808f06740d0898e8027106c0f88075083a01bc17c889d0572113c26e845501e2264415884630886111404e81d9101e07241178543002605dc5d2881d19261b140d7401380ea07c420e806f05f2227415c8cd909ba027440780470026233c1178543089e115407886c504ce08b2009c00b0026093c0c5426793220ac415a8c0304ce095c0d7c6af0c46007c4e880ad1732269a023c2b903e2107403a8cd909ba027440781d9035e118c0d88bfd03122c64106822f0a860724222844f00de0be444e80f1008e1aac467801104a61abc31189d105c2262a023c2b504ce011c00a80bd0d5e188c00f89d102b625ea117c769186d027603a841d09ba118c2228443094e0ae4227899103e201bc17c889d08aa0ffc0be81d5044a089c10d876b09ea16cc20c8185013a20743628353045e1bec3ea86310fb61edc2fd8c1886a70ac41ff829d0d5e188c4e8862906a61214365444f883a01d40f8806f05f2178c18ec2b504cd01d60f88075062b05dc2a542d78e4a0b5c5098a1a860f0c543704075883601d422d8307105a0a8c27581f0860f107415a830716a6043c17d89ca860f01d418c806f05f6123422782b908b613641118307113a0c74355841305d2053a227c41d00ea20b422784130bc6116c0f8889d09860a8c275c2231682203a261c84f0921116e1138074880f003c1c24307860e116c5a5834b0b4211dc3428cb10dc10cde19686e880eb106c03a43158d7608140fb870e860f10040fa80810dc10ac61bb836f138a066c54a422f8ed61a6a03ac3370f1e01d40f88b51080101d619b882d045e107c15a82a30f1e104c20e81f1057201bc44e82b10a861a6c4638b4100ea0c5423d84eb060e2d441748997080e1abc5ee81230d7508be3d982b5063208bc158c33703e22d44158422f905a10740f882b903aa01bc482874b0c321b6c3a687390e8e1d0426181650b7e08d404a833b045e0fcc14185a30b3e2dac3a285d904be09cc5a9857f19a610ec39d490582fa08dc3b5890f0b66106400148b182e63082158c2b90dc207d41588905010222c23d9c41d066e0c6441681f105721e3c4638b510f65231e2a18b51080e0d4435d80810c7a07fc32343378f1e07641fb806f105a07c419b82a3083e0ad44078b4100ea0c5427582e905f50cde20e878f03b20fdc037889d083e0ad42f1826705da053c19b847b045922d60ec841303a120b63c7882c91631b840fa8cef02ce308444ac139148920b615c81f1186e203e0ec84130ea11e3e0f8877f82fa152a0fdc7c50fd207ec3d74769811a2e921e2c07107891d4620c81d0811b02340448b18889b1b9422680810c41) (ReplayFast.packedGroup 6 0x14945d38217147d0c4e14786bc861709d452d403f97c225a401f85be832f0d740cb4309916a0782182c02109dd0b9601188e885a70dec64a83b108c2117c1b34269914a1e220e0c3a70ee506f600182b904d219e206dc8250f5e20843fa880d098a0f5c23881ab080606740de80db038109a63bc82690eed0b3620e8308857f18c43d687d50fa612643e642bd858a0d542b14273953a000200dc273057a29ec0528ab1159a2aac51c81eb003613dc64042bd85720af41848aca857b2a7413a8aba84e702e44cc4265857a0994573827304e226ba132c273135e234c54e8ae3000209d41328af0857b2a7457142a1872215ea139c27318c62bc2139c027153a2b8c05c8c7504de2b9a11ec025191a2dec058826c832b0654074420587e6303a0dbc56104b5066e2538494821f043c47b4153843604720a6c3ed07de1ffa089c153022605320c0c0b902f7009c63a410d85720172018c0310e01022e00181e08063022c043865d000618440b980310e0e13e42d280ed021a05ec3814031821a1c0c043865d000618440b980310db6066c0c086f703aa1bc404a82a10e0a14c42d280ed17d506060cd86db17b608140c0870483371b6c37982270dee07dc5ed410d8336043438280870cba000c3088173195a16ac2ac86db059a089c37b419b8e0e043438280870cba000c30886db074a116421686fa821b021c32e800307fe0604379810d0dee3194254410d844e021c32e80030c2205cc656859f03021bcc2d1858f0e0e086c37a8471010e1974383817d0466164c268833b0dea1acc37e84410b6e148412f83ef07da1bc437c86bd04f60a1c37f87e5021906060438a630cb9021e0c087030e0208f438384c702de323c2d58559010e1b6c2e381b703361bc2043c611009a1c0411e8707098e06043818c8f0b4a16c407685a30ade1b6c1d38273184610146038279173a024404341818e0208f438384c7191e169407682b90c2201340b786db128a1bdc0ea81808483169409e8bd0847b1c0411e86f7128a1b6a11ec6db047a184438086fb0062012c120870504e60a8437980dd153607f42878cb30a7e125c0f6818f03aa1bc2150c4db04d60eb45d142738c22012c380816f0e06134462a85eb0b3a0e541d3859f0b4a097c37886f912be164c07686bd093a308c13d828702721bfc18d830a8483082411e861100961c042668c3f027a301211ec2270e020ae438184d1191e16ac2ac816f0dee1b6c0dbc203048103e606f80f88337074c37b418196c61bc2018c03108261c0a018c0310e0a0fa415385cb0b4e06043088c550e010606018870507d20a9c2e285d90746132c001865d19521bcc29186db00a2082446b8421031a2d4c37e40318e02060418c819b0e0600c425e84b3096e0e5c250419b83361974001861102e612ac1f484b712be0e84231403180621bea0c0c19b0cba000c30883e9036e1c0c0c08c6e836f104466c419b83361c020d8c4d117861d6a0cdc1b70c2206c4026870307ea066c37c88190e0d06de36d82b90e0613441f48c8f074e31b20d8c4d107d231542cf85a50afa03b42d8840903621bc41fd86f9050609cc49141b182de0254606419b8e0205bc15c83f50c221be404b86db009602ac07685a506960c6448e4181874e1b6a0bdc1d50db61bc404a8bea82bb05742688cb482bb1e5c265879882a308540db412f866e0c1202cc00b00220162051c035014502b618189d6813f0cac3e5408b8e022f7437b401792861f22001c89d017201bc15c8003076e005c0bd845f08c216cc05780cf01ca08ec486822503b233dc04f81d0800702e405b810307ba0be400b817b083216cc097829b056e022c14a800302f610641a1845501e202b20a6c8ef03a1005e05c801700dd03a615f825281c3038417240e3905211d200bc0b9002d014e3a180530fa900c60188329064e1c1a00bc0b7002d00c63f5832d0e01005e018801702f6152c22f84610572053404f40d587fa146a04fccf716e2053c0048214806300c400b809f03a6086c609409f802e07640e5817b01fe03a45ba89a300620ae41e4889d056e258c2a5839f07020572018c0af002e0f7417c803103a6071a018c1d919b205ec5ba89a301fe0adc4b1839f01c6129c54e889d01e20ae406a822d036208f40c4850d06d62ff42608429057a05442a181810bc600c418c819b013e2f741a485a30b4a163c2d882a1074e0f5c20483ed0f790a86409883517f6210204fc2a1074e0f5c04f42a1904207dc423419b83362f7442183488337212c0fb88248303264464d4031845e1abc2bf85e30062121416f81230e55054649689170afe0f5c079c79717ba1de206accd908aa135c46780ad845e1abc2bf85e311260dd405640d1838e0762056c01f015a0344595820115d50346068820104ea113a068c151137d027e38087c50fce11ac3e740538f521eb409887d8808f2d4c21e82fa802f05ec07f80e516ea0ae400b80471226243420684351a25011e0bd80ff01d2005c309854b01ca038c5ba80af0572336425381810536325441f8c9f056e0a4414b82c903a20c5c16585e311261abc38d80310246099a018c04713ba066c552401782f6152c22a80ff01d2039407185b316ea227405780f10572029404f83a103e6244c48680f305922a7467b837f03160d1c0e8842f002e11b411f82270436)))) (q (q (q (ReplayFast.packedGroup 6 0x63e11e89a316c2093c05b8003031e1a22127c23d17620ae4019891304c2093a133c3d706c509865b882210585093e67b842e84972b0c0dd8b3a80370194033801a847b01bc0018b8305f9073e00182b9039e000c15c820303ee1a9a10ec5d502a1070640081c117ba1fe20e0c1750c7620043d4821d0fee089411387090382200a10ec1750c76087410f8709100608de040889511610706040811482eb07040ba8789000619f40b682b90f162f8c2ab85a717ed05d615c81c1000605d43648217928a21c20bac003038205d410b820317ba1b1a0bac17502da1b1a10bc1c10ae215542d885570b4e2fdc14482b710a106c601e81b08383000c3338033057220f441d816f056e20c41f681c112bd02161eb80848413075c10a41ef913a0c820f6c89d05a5075e44e83c4832b22740ca41d3913a08f20a8c89d02a103a644e80e8818722740614149913a0522094c89d0251071e44e893280b7227402d41c5913a173a0e1c89d092106d644e84928363227444c403d913a00f2075c89d01d5069e44e8346834b227418f417f913a09b20b5c89d0b11057644e8260806f227401b414f913a053a067c89d019d05360e48b1e828b227441c4133850e1af2090c26718920c8c294886e822b0cac0b48c390a2e2f2a06bc2dd01ad043e0b58c0c820f05b41c340dd913a0ab206dc2870565035e16d821681ab076401981dc80e30dfc150406385c2008c1248423017e01c45ce815b05ca120c240855d0ac6058c09081050b5a32040f38c3301ba305421d85490a9a151c2a08145094a07b403183bd030502a620e8cf4813b00cc217407186ea10cc2b28b9c806700cc03880b900de000c622830a806708dc15c817f015e0adc03880b900de086c0e980d5068e244c0f9822708fa117c11284df00060bf4061810f153a33d41bf8391013a035c0838319025e0c74165827b015200cc06d8051194e32ec43c4107846e0ae415b8071017201bc10d81d301aa0d1c113846d0742089408381ef02661e0c3aa86eb0f3e04543b6413386a604c43778bcd0f3504c649e83d7098a170a083c2b900e202e4037821b046e05fc26f80af056e074c06a8003016e0c8448981b5044e0bf4061810f19ea0e4454e8b730d8a02a4083805101b616040d288e281b707f406d87f30b8e206a083c3670fa90266001887280e30adc0e98003057204cc03888070eaa1ff434f880b099a05bc1d48051041209dc604858b1932097c06b8805086e3322038c133056e000c15c807110c21b64445879d0132306c29985370a26154454d8b931636209c12f8b9f11090266099807105721fb40d5821b105d01c6099843f01720ae404c80710f2e0ea41a14071813232442cf857d0b461764289816f099a04cc15b81d300060ae408383a90f061e4c5c9825f00e22e7c3b041079922167c5c285a30bb205bc2668ca90262082408341318f061e4c3b081d70d71041e64885a30a4601440d3409982660adc057817f00060ae411b86810daa1b041d48131067613341f980990d4e10e4368845101de033c083814d0cda05a40e283b2829b02bc11b817f000604cc15c8693087e074c12586b1068a06ac1818ace82670adc21f80b70172074c001814d02ba0a9c0e183ed07961d6c0d885cb026605bc0b485510552097c0e38131000608943308b9f0cd1071e0e98003044a197a0e1c3a303861e9c34c8051192208244ba81c7049d070e2e3840f07de1a342e083af170a04cc0b481c30cca06ac10e86ac854f05740a683a3087e0adc05c8003054e0d0c35f42a782ba05341d1843f0172074c00182a70d3a0d0e028820913710a9e3ad85cb0aa217141e580990a5e2e4c12f82a70d4a2e7c36742a78a460e8c0288209034d05760a683a309960adc0e9800306a60a9c2e285cb0b1e17642a8815d0f0219fc3a98caf19522e4c3c8836b0ebd05760e982b706a60a9c2e08b85000602941d7816f0cb60d0c339867b043a338433b414d887e0adc05b80b903a6000c15c814d0d0605743cc87850e961d5c0b78c8f0b32167c1e88b850afa306c5c981a904be063e54e890e829b0e9c0a686d710ba1fa40288975038e22942e2856f1782063c44041c78376071c4ce418f80a2217440485c50b82148c5c2818f0d72075c411414d874e053426885350b9617042d38551170a323c35086c301322e4c5be8bc704be1aa45cf86d286d7097c5cf436785720d9c0b7834b0b46144c54d88ad0f450d9e00182b90d261a1c6558b67081d06960dd8992831f07f40c781a4866f00440058b7e859f07a4640415981420b3a0a4c14902b10c9e193833686ab05a425c432d85720cb21a4c1750cc6000c22d40c186760302178c33308f105660ac82f0868719c40018618838b167c5c285ab046a14240e280d7183d0cde0b78c16865b0cb41c2800916710cb611184be8617137c2314153844a054a06dc1fd01b5085e10b8987153a296c185827514ea0dfc1da839106590c861698227091e122c115822303c2230c1a38320865b09c4530430b865a085c4c38a9d06150cb620e8a74807300e45bf42ad868e01ba10bca9d14b6085c53a8027017231d41378a60842f085c1be8a5a842f107405c8a6f03ba06fc20e8913076e07cc05c8b7b00ba016412c88e105f20b2468682bb0d7a0ab41fd829105260a3c249834714ee27cc1658b9d0aba) (ReplayFast.packedGroup 6 0x7dc31f4143953a29040a18a9d1482107467a8391148609c463189788287292c13a826f12f20604521413f837e035206dc39102ba036c5ca413b89ae12540cd83ad03c104d608481ab182104961d681a68203051c080410f98c601ba06bc313057503363f38bdd0f8d02f615c8cf6810f118c253844902c101c601a82b280c72b1455e82d91469018615781dc808f011c61540578a023152006c00d00c500be00683b8804b00342784023801a142200ec03d0331005625381c6801b021c0068015003a0a54459401d810e005445180611176003401782df18ba0a3445740158532003601780d7001a007400a891e803b003406b8071005d003606b8023001a007409d814300c200bc19e833b004a015c13885b50b0a0b04149813f058a24fc4ab8563050a166c4818331023e30da02bc023001a007401783790aba096a012c061005e079c46a4023805e018449280d7123e317448a8087052622aa006c0d7010e0184017800d1156249448f802318ba0a4c48a4023801a035c48f802f002b0b7c460400d81ae00bc03881b701ae003446a806101ae255c011810f039d00360db8061005e076c0118135113e2544030802f004604d40a1801512ba02d447a8025001a24d4092856916b1003606b833d0676175c066803b001a21a200ac025005e008c09a806104de254449a803b00ae03c407d80fd034a005405e815a83b7018401781db11b2234446e85e90b0e165c46685b504de33fc462820d1191079e09a88dc83b7291c0dbc02f01ae021c45982db0276008c4514143828602dc04381da8287035c0438143010e00bc0db81e705b602dc45941e7803a00bc09d810f026a073e149893a826b0de409a41b7810e018405b88ba828702dc455413f805e0de412d85630b36043c2f48947127624c4106894c827700bc1bc808700c222ec4598135836e17a2087c25519fd035e0438061005e0a7414788bb115622bc67f85b50aba0b144514087805e035c1ba8087021e00842ad825b039e158c2cd85e9026a24e41478946826b00bc06b8087021e00841ba825b0ac6166c2f4855d0ad2073c09a893b0276253209ac02f01ae021c08781351a160cec19a8d090e4e0ad415b82670fa904d6010837504b6158c2cd85e90aba15a409a813b051e253209dc20d051e24c41388125113600e4478413580420dd412d85630b3617a40e7833d067624ec434833310e9043e54e810f122a021c68582871a11043e043802f01ae0d045c485790b3617a454e891f06820cf419d885110d20ad4199887110ea0f5c3ea4087805e079c043810f1a0a2a7448f410f810e00bc08782951235043e17088d0810f00bc06b8375153a021c087813b026a246416c88c0826b0d0409a828f05ce24544888b8911e615d40dd856b11fa04940d988ec8277021c087802f01ae00842ad82e1026a04ec462827104de224463188d882770b9c4664135867a0cfc19d8883066621f2092c341067e3292087ca9d03ce043c0174087953a079c0178087021f01c448f4087805e079c1a0833d027604d409f833b04c2021c35f8859066a1c8406581250a32144c07a80510f01021e01780d703ce0984251833d026a050c24d833b056e0ad404383350ca2221c2de8794810f0cec13180870196043c133804d0c65099e1eb80810ca5021e04383d70e61043e09d8135027e050c19d80f50a22145423b80ed024a043c30b42638946127c19d86d502621a42130c261085a128c1a081350286126c19d800305f2195442e82b5111616f43cc4261894604d40a1849b067e0cec17e844d00060ad4327887f0b7a1e42127c1b516b9079e01782db05be2a7446040d780c200bc06b892503ce0a544ab82df11b9079e03080d7124a0d0419e88dd052a255c146893f00ce33e40f3420d85ce0aac22640d7804200bc1bc806101ae252c16a88eb0581035e030802f06f2035c4ab820d05c22372106c33d0676073c434830d127d035e030802f067a0cec0c882db0ac6166c198812311b9018614b80d700c2230206bc0d7005e0de410681cf053601c2106c061053e228a0edc0b9111d035e03082911191018614b8291053e00bc19e833b00c2035c48a82e1049d035e017829f05220a5c03080d706e2076c1338061041a15e467e420d80c2035c1b881db0b36098c0f3c33d067633ea030c341067a22ac45782c50aba04142da828504fe09f44538061077606e410681e71151035e1368261115622bc45b837b082a0a6c16288b30aba158c2da859b050a035c453847f0d450986136833d0676098448a824f85360b1449d824f0ac509b6170826785be098e14d891e84c309841bc81ce84c30cf419d829b19fa340c48f424f824634020edc2e1039f33f42b98c7a81af0cf419d832e80e30b6c17088d4805f01c4450802f12ca0a5c494827104ea24dc4b08391082a33d2038c02f18d22592017c02f00e225840e788a104ea035a0e7c181005f24dc017896104de035a017c8bd126e00bc450827101af2a74494402f926e0d0419f802706fa02e45bf8929157200bc47c838b04c615b42b485770aba2e245ce894101ae0a3c4ac4039804e00e20c7c37f076a33dc1db8b95034d027605c823d0006093c0c7809d132200cc0e782670d11027615c832d07020bcc04e418f849e08f400182b90066160c0c7826103b60662130c39b10f5)) (q (ReplayFast.packedGroup 6 0x8fc017866700ee089c09780570bb901d631882250c2a1924113864d00ce01da017c22500ee02340be84df0c2a0774113872709a2298c386823300621cac1eb8bbf0632048404b87110d6611c43918441005e0fa41f6871f01420a1c0a2807502320854145409797ce2fa413d886d0e3d02360ee8227023e02343ed864d00ee21d45ea812102d2298c40f809700de318c066409790ea01dc17c813310ce097c070408d94c601dc0ee81bf01a6023404b8471021230e403385e7022a153c2cf85a10bf217ec3d683d307aa2e9c2a284770b5e03042938c5907d6078c1ad40d380ee1d0c0338788811b01dc04680978c921f540b283d701021412046c07700ce086c3db4077811a01dc43c408d82ea034a03bc0770e5202240ba864b046e21c203bc1750c96089441e8171024621e4264808d0d9221c403b8319069a16ac2ac8bec811b0894093883c80ef01dc112883c80ef21c426a81750c96048c096808d10d6214c237809700ee1642046c12310e213540ba864b025a21ac2378077011a04a45fa80a1038104b643c81750c9605cc62b82430b55049e10b805e824705d425a411b82e6323c12085de81d32424347403b807603a2088c35508ca23fa07bc0f700a2013c30340f78c42013433e40f3823608b2075c0eb089e26b2075c27104ea2b9202fc0f300be0894375405f8f161e5c19480eb0c4a05942fb85f50696168423b80f70436089c3b6805f0f3d03de3c5879706523392075c0eb00661de2075cbdd0f2d034e11381e0819b298c0ee84df08ce129c231815f078e0aec15780a112d2084c12740b589be2872020c1b9008102960be81008117318c5ad802716fe00ec5a688cb04de0e0a044c08b0d2602243ef87e7014a02d43f787d7040e10b43e3821b0f760e7407540a581a603dc01880cd01161a4c3f3816f098e30e4195859f0b42151423b85af014a04242388c5b073a061c5e58c15081616a421184310b762e3a07bc2250199022e00181e1011603ae11280308117022c069c7ef016b089c066408b8fce30e42d5855918e61f1c00180b50c6902263f387d7011600c40448bb50f8d022611380888117022411480d301161a4a044c7ef011200c426380d30d26000c31a817304ba16ac2ac8c73016a1f1a044c0d30d26000c044863481a71f9c0698749128a08943e340d38062034c3f780eb0f8e2e0c3d881f901ee1f5a075c7e70fae00c406987ef0656058c19380cb0b4211dc5d780a481a700c406987e70fae09440fc8b830f61034e11387c6816b17fc2fe8c19014b086c3dd408f89ae0b42044c0a5194501b630786dd0dce1b7c10286e280d71d1c18c8ce7044e1d0c01887470e9a30e42d084770b46163c019861902d217c42f9806b0ce205f4036821b0e7a11c41f88c350bca007c16c8a630d661cec171874480db05a418c838e80d700c43a68c390b4211dc0b4831901960e3a02fc32b183202045e5403d93f227fc4f3820113e900561fb8040800f0054096802b0572323404482250b7207641ae803d04e6001c5bf403d839a00f4075401580560ae463e808f002a07542dc8a9d032e2dec0004015948e00ac15c806d00be005410c84a70962023c0358c7d0b720c241ae8199016a2e0c5fc830100dd005601582b9011e01ac02f8c7d148e13641f185b903b20c241ae83f7033202d400a829d170601bc3b18bf90601030e212814881670b8415e40b189ae066a042c0c30289020e05981d280f70b2c0ba406997c2000200fc7990e9601a400f83930f421bb403d879d0572189c4588c390272049c2d0407b803e1e8403486ed00ce1d2a00fc74b00d21bb403d801f0f3a01a4376808317aa189a041c01f0f3a01a437680830b560d3a041c55917ca00cc3bd401f8572189c03486ed0e96020415a8785022203b42aa84ff012e19d43bd821f0ede007c0414069844a1dec04280690f4102161148bdd0ef5020e0ea875680f70ca43c640698f1a28c43cc406782d20cac1eb8085093a179a01bc77f0605007e5c285450269001e0078007016202cc64680368037071c54e81cf00d20a446348143003e006c091807b15f62ad44db8b0b162a0f0c162855d0b6a176c15283790492050c56c827103062c140228a8a8037071c20d8a9d0522073c03480670286007c11380d303c2029400d808280cf01a40e383810286106c54e81cf0c360a446348c9507ce0eec0c5806f03da001c0c8801f13622bf45808af5155e2b541b8824d00ce061421180bf17720e240f48199150d06460a1837305ca02fc29e40d38286007c30d84fb09fa0f7c2b380d3017e0eac132819115a9073e14d81c680d301540e382970522050c5008a09078601a45078a0508360b142ae85b505020a9446d815d09e5071e0e381cf153a28120e7c1c7039e076c4b68181151d076e13a81cf84b2071c506841d18c60dfc5ff8580838f11740e38a9d124d071e0e788e506f2071a0e7c259039e0e6420e837f17fe238a0e7cc63030214741b789270286071c584826f162d071e0dd88fb001a2aa2081c7c7057218ba038c03b00e104060e38003020604040bf41c7804e040a0dbc391192506ae1a481670e2d01560d589b500aa232a0d5c04900dd06965ae806e826704cc15d40db871a036a062c0c51989051e0fa81ff028d058611381d882bb105c0f7415b85f20b220a3c6270c8e) (ReplayFast.packedGroup 6 0x109a00bc0290042089400b8401004204340bb803916a60bec615401780420434014817300720894024801717b600d426685310472088414185a50f7a03b415780ab012a1e9201ac01717b61eac5998b0c804304340bb8101083a008200ac10d01fa00e40138029057200844658a9d16f601640bd8b7f02fe0d741af8361006a2d4415c8339061200540a9822509c2104c01e845305d2014c16584bb00d500f60aa8ce880430ae4014810d14c6015417a82b5057e2a7407e8039004e336438588cb088600840bf835f09760b2c187811300d500a60868029083a020c01e805100e6119a028c03d01061074014810d00a201ce07e841b0572009c4658a9d02fe0d7c19c85d100da01cc1008a0300ef2bbc0dd8aac80e72b4c51281bb011501b651e89f1037629ca028c10d0052107402882b916f6020c0138a9d014a10ac039405180722d44086403d821a107401c82b916f600f402880830052009c54e80a508562d44039403d810600e4014810d08360ae4036803d0116009c5bf8b5104ca00d41848225044e086c03b819d03d61b7c3af8765010a1d6203bc715150100f620d80290072020c0288a9d00da115c03d8077003e067401e8a27037628ba03dc01f033a174c01e40778052115c20d8039153a10741b782b907fe0b8410082c50166158c2af85ad09ce10c41ab819d04de05ec541406d80ee0432028ca9d021a1074233870b08860ad402a82f514c6020c01c80290572012403d80590042009c00a81d9043608941138051033a12ec01e81af0416131c036808105061c7a036c615010a1902028c71b00da0b5c02880810c3901ee086841d08ce01de07e80fb056a0ae403b81c9036a0ce41af88ca80ef075c05181c480e705ec0a3830701020f32014c0830036009c15c8b7b03160d7c0dc822316fe01cc0ea8035083a01dc014810d045a084c0da8a9d190d01de15c817a80ab04341e382b508d20be46334029803601541af802900ed01560868b27067206d402a40778836006c086817705720d941e782a3056a10740958c8302fe043415c814d036a321a03ac7c50c6625243e7406397922f7c2e4405d939a2cd413a86cc8077053c176803a80a3035420e8013083e0b2c14e82d71242014425d800100d603440c081bb00c609bc51b82e1159101465898087169e064a019c00303bd008602e805902b500660e880d48007000c01080b900de00641814021857201dc03a888d00421cc400186d502c600cc42384c916be154c289805f0406014407c887f020e2e0c410407780ea0084019800305720adc03b807b07da01fc1d389530b1a2d14335407f8e8e0f5c3cd407b80fe1f3a03bc2b70006198c03b84d316be17342aa83ed0b6222943c040778172000c15c87770e2e1ad41d3805100ee0cb464a829b19d62774079832480ef1ddc00186b500a20adc41983ed074e212c3e2871701720ae44f0822d017a0edc06e846d08f60c94098407580660ae40468077004201ec033832b06a2017c03a8c390b46144c54d8813017208f203dc2b917ba1c641eb807a80ef0084001803305de01dc04b866f128a1c7204bc02100660bbc00186630572211412e85a50b5616c42ac8be5074e14d41f682b7106d0236046874d012e00cc3e540978006251434b408d804200c415c808918720cac2d5855918e600cc39f82b70f7a0e9c0ab4085830e30e42d08477065632c40dd854e80f7000c33182b700f60214033895b106d02164ad87bc80f7256c389407785722f74426407580060ae433686d5102a1ada010c075006608ac01082b900ed01d603a80218066008405c806f02f22a7400182b905fa01ec05780d51112072c0ba84bb05d6033c0628369022501ee05c806f00060c0c010809d02f22a7415c8913017a118404d8085120e05d2010c09d016e00cc03d80b9023e2a7400182b9003601f400d89bb136225b44c980d500420f040df84ae80f702e4037800305720cb4181801b0032022403e81ed12e1006626b8019153a02bc05d8085011a069c246807a811b135c04c407780ee24b203fc85b07ae217a03bc07700bd01f6028847280ef0f5c48b4075856e00cc00182b900be06f45ee867f0f0205b466b406587460e9c00f404d809a046a002c065000a2e9a02bc41d122500be11f802f0cce01d402b87d5009a08940d78077014e140c2e5807d044e21d203ec3d704d1015e0178077047e199c112807501ee044462a85a501da02ac09e807700ea31542d280ed005e08fc333822500ae01f426880a71812020437281fd17061c3203ec1110e8603a462a85a30b4a144c2b780ed0b6202ac053813d0122024c07a80310bf217ec03e80c709c60e9c452855d173a09e202bc075047e00bc3338225022201dc03f81c1012e015c046409789a207c4372408d8e8613440f8407f80ea01dc268823f005e199c112811109be06fc03f80310e861f4c07485fb0bf2037c62a89010506168c2cf85a503fa1f34289854501da1eb41fd80f50156086c13580c9018e04e404880930f6e11b427684e9041e084429d852703ca0d640d6407f80ea01dc268823f005e199c112811109be015c2f685ef0dca1c8c02580df18aa240414185a30b3e16940fe871f0a261514076870d07f603d405580a7043609ac09c8091012601fc388846d0a0e02fc107405780ea01dc5ea8075044a))) (q (q (ReplayFast.packedGroup 6 0x2d740034011801a00543bf40078002028c0564003802e00040308001000e019400f80010fd201d4268895f195a000c0278395093a168c2cf85a504be01543e8856f0b2603b42d886bd00a204e4048827900f2229413d87e306ee042c0a0831b0609001e3f4817300e9000e02785ea8003005c00680010036000c00c81a4800707241228247014a00442d980ff0a3e05ac072821b0006115410e800700122eca012c45500d1004603d801080331fec001401180b608540e581c9001a2d7419b8247036a00ec10980510239000e0068003044e086c054810f002e01141c88050801f25a400b40038006137c2318445016a336400b821b000e003c00888e700020d7c0c48040800f0004129801c800700340018025002a0c52001c017003e10fc0008227002a000c01a8969015e150c00c83d7000d00760248034803725a401a4003800600044c8819e8003000400181b3001a089400a8a9d00360b34013801d077e016200ec003003e00ac00e81a1006625da015c00300560684019896b12de1e1c4b34033874e0062015c06d00ce031410080b300320f5c5774027804e115c0368067018a080403b4027802a0074013802b12ee09d4424402b837600cc13a8b3e804f2b1413a899e803b00f45124001801a0914015809d053a005400b81cd0b720d745dd8a47153a06cc067801d01de07a4000805d045e15fc02380270d5d019e12580c480b32d8448740398142005a016c02d013201ac03d8059044e2ed401c402d80f60164035807f005a019c038407b844a0032002c3110b4211dc0b9800501922eba03cc04f014d01be4c289c505c2278a034c3a900d100a6113800c80330064040802880d3019402f400180020332031c00101a500be000802e80bf000402f406180020222029c0010179014600080ba8093000403040458002063a01fc00103e500de0008cf6806b000404d402d8002025a014c00100a500660008734802f000406a400d80020142003c7f109d601a2000c41d002a003454e800116c2001c0c981d5002e10042f14017801a00045b081b3007d003600a8b83000e0bec0374007883a001c0ea801509ba2a740438000800f107426e8413153a00a400b800708360064253800101160032014c029083a0ad4003841b095a00b4022801503662a74010890f006a00c401b80830f9e1fac3e2804f00c500de5ee809f17ba0d2c2d280ed0f7a2fc403d402d802a09ca014ca9d0052107415a80070836000402281b3121e24b2014c0291259006620e82b0801b000401682250032003401b826b0d110036006807d161900660bb8018807f001c20d890e807b2b4c0dd8b5a806f1a5401e8400801b003454e89b0801b003400189ba801b09644de81431362225c01f896d006e06a400689a0807f0124523803e809300ac0a189b1137a0b142ae8105013a001c0c5805106ba091400e82cf134100fe4d8803f02860b844de403f800226e4028802f01c500de4de814312da264c1e081bb13620b8416283d90aba0ffc292813f174d009618181a4804706c40a5823a800b0cac18885a10b5e11dc2cf85450b56131c118848918b604245e584710a9e01e4243842301b2008c012809300090086010803f044e014401b8223044e000c0928ba30172000c26b83190386111c60184f517ba1f743dc87af022e1f8201bc227006d00fe0248c45007e05841fb81250e1501261138051011e000c003816100520fdc09280b1052a0124000808b8366243a010c003007e001c045816107ee0084092808f14c602c401482950092243c4d18000804300fc1fb81250041022e11382f6807f089c028403788260142019c08b13c900662618000801b0dd400640038006057406040038836000c06880c118d200dc05b400b82d2059404140038006106c1c08c95107e04dc25f8c69016e02fc0378a9d16720064005829b058e0b2c01782fe803305f420c80ff0a3e03940cc80188007122c247809507ca0f8420d8227044600cc1fd8003007e101c0ca4035815600d205fc41b01aa02fc04a828705e2056205fc41b192a20fc14d8c6919d601bc17d84a705220c5a01ac349006a02fa069c02f0f7d034605a8050819b00fc06a40c59432280c506820114490306634806e812b106c04d405596423152001c3fb0142000a011c235012a008a01ac17100a9000e0018034805f000c01740bf800606aa05ec00301ad02ee001813280c3000c03040b9800604ea05bc00315ad02be0018c368157000c0b340a3800614aa04ec0031919026e00182ba8133000c30340978006182a046c0030c31021600186388107000c319407f8006180a03dc0030c5d01d6001863680e7000c316407180061832035c0030c1101a6001865880b3000c30040558006185a029c0030cad00e60018604804f108c1b68c80802b2d740298c63002a014402980fd0006009c0bf805916f62dfc01c82bb00d20fe402a406980e20a1c0a9405581aa0ce44b4405380a6318c23340538072000c0808c63153a05ec1228b5103c200a42008c8680a3000c0f0404980aa01a2023c0eb15c2112c56e403d81ce005c5d240358836095a010c8630605005e01480210072089400b810d02ee00d402381fa806b00841128029002e1fa43e284cf0572012415a8074802f043415c80290042005c1ff8225020600e40bb8bdb008e) (ReplayFast.packedGroup 3 0x4a008c00d044a00c461c85a108ee0cac005802d005e032c5d7821b00e5001e00684df002a0094003817d043631e42d984a708c6010c011801c800f003411280310016001c34b832b000a018405183a70bd6097c0084007802e00340308c550b4a03b42d18513044a00c40788005000e032c03140258006003454e801501061d1c030802f074e013c037401f801a01841d082250062002c4af4017847e0032008c011002d006e028801680331d4400b400580f6000400680290032017c3a38031011a17c42f9874d0a16134402680c7000a331a00cc0010ce1004602989dc800f012c5e28c22800710fc00180250022)) (q (ReplayFast.packedGroup 2 0x62002c003087e00340018005007e0e8403082250042015c0518245043600c400384d1003e0ecc1f485a3034e148c23e81a3031a00d400d800f036e0822003c00b08c2018404187eb098a0e543e7803901b602a2001c00d044e000c0068a9d002a009403084df000e02340428011005e31e41d384630186) (ReplayFast.packedGroup 0 0x10006043c0018005087e117c230801516e200dc166800902a2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16676 : (runProg 6 (evenMask 217) (s16676,get4 s16676 0) p16676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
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
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h82 h84 h86 h88 h90 h94 h100 h102 h104 h106 h112
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u90 (R u82 Z1319 82) 90) 94)
  have u92 := (R u94 (R u90 (R u82 Z1325 82) 90) 94)
  have u74 := (R u94 (R u90 (R u82 Z1331 82) 90) 94)
  have u122 := (R u94 (R u90 (R u82 Z1332 82) 90) 94)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s16676 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5490 u106 106) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1404,(R Z6934 u92 92),Z1404,Z1404⟩,(R Z2880 u40 40),Z4733⟩,⟨⟨Z261,(R Z5858 u112 112),Z261,Z261⟩,⟨(R Z1894 u38 38),(R Z7306 u122 122),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3182,(R Z4934 u84 84)⟩,⟨⟨(R (R Z614 u74 74) u92 92),Z6320,(R (R Z614 u74 74) u92 92),(R (R Z614 u74 74) u92 92)⟩,⟨(R (R Z2293 u100 100) u112 112),(R (R Z7651 u92 92) u122 122),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,Z3395,(R (R Z5084 u86 86) u112 112)⟩,⟨⟨(R Z810 u112 112),(R (R Z6743 u44 44) u74 74),(R Z810 u112 112),(R Z810 u112 112)⟩,(R u113 (R u82 Z2574 82) 113),Z3684,(R (R Z5288 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5647 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z7026 u122 122),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,(R u49 Z2920 49),(R (R Z4777 u84 84) u106 106)⟩,⟨⟨(R u79 Z346 79),(R Z6027 u122 122),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u102 Z1967 102),(R Z7390 u44 44),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u63 Z3241 63),Z4964⟩,⟨⟨Z676,Z6556,Z676,Z676⟩,⟨Z2354,Z7737,Z2354,Z2354⟩,Z3467,(R Z5168 u112 112)⟩,⟨⟨Z990,(R (R Z6806 u89 89) u92 92),Z990,Z990⟩,Z2647,Z3759,(R Z5312 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5740,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1629 u30 30),(R (R Z7108 u74 74) u92 92),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u63 Z3037 63),(R Z4842 u106 106)⟩,⟨⟨(R u1 Z415 1),(R Z6131 u74 74),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z2104,Z7449,Z2104,Z2104⟩,Z3264,Z5033⟩,⟨⟨(R u15 Z738 15),(R Z6627 u122 122),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7788 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3575,(R (R Z5200 u84 84) u86 86)⟩,⟨⟨(R Z1151 u24 24),(R Z6843 u44 44),(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R u49 Z2707 49),Z3826,(R Z5367 u86 86)⟩⟩,⟨⟨⟨Z194,Z5835,Z194,Z194⟩,⟨(R u36 Z1770 36),(R (R Z7144 u74 74) u122 122),(R u36 Z1770 36),(R u36 Z1770 36)⟩,Z3114,Z4908⟩,⟨⟨(R u15 Z531 15),(R (R Z6166 u74 74) u122 122),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z2156,(R Z7594 u89 89),Z2156,Z2156⟩,(R u127 Z3299 127),(R Z5062 u84 84)⟩,⟨⟨(R u79 Z757 79),(R Z6707 u122 122),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u113 Z2527 113),Z3635,(R Z5244 u84 84)⟩,⟨⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z6881,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,(R u102 Z2787 102),Z3874,(R (R Z5408 u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5504 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1414,(R Z6974 u92 92),Z1414,Z1414⟩,(R (R Z2884 u24 24) u40 40),(R Z4747 u112 112)⟩,⟨⟨(R u102 Z282 102),(R Z5865 u112 112),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u102 Z1906 102),(R (R Z7338 u44 44) u92 92),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R Z3201 u30 30),(R Z4939 u86 86)⟩,⟨⟨(R u15 Z621 15),(R Z6440 u89 89),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2318,(R Z7658 u92 92),Z2318,Z2318⟩,Z3417,(R Z5095 u106 106)⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z6764,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,(R u49 Z2598 49),Z3703,(R (R (R Z5294 u84 84) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5661,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 Z1542 94),(R Z7058 u74 74),(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R (R Z2961 u89 89) u122 122),(R Z4783 u84 84)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z6051 u89 89),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z2002 u40 40),(R (R Z7411 u89 89) u92 92),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u127 Z3249 127),Z4989⟩,⟨⟨(R u94 Z705 94),(R Z6567 u122 122),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z2361,Z7755,Z2361,Z2361⟩,Z3524,(R Z5175 u106 106)⟩,⟨⟨Z1023,(R (R Z6813 u44 44) u89 89),Z1023,Z1023⟩,(R u36 Z2667 36),Z3763,(R (R Z5320 u86 86) u106 106)⟩⟩,⟨⟨⟨Z141,(R Z5748 u112 112),Z141,Z141⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7114 u74 74) u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z3051 127),(R (R Z4885 u106 106) u112 112)⟩,⟨⟨Z470,(R Z6139 u74 74),Z470,Z470⟩,⟨(R Z2133 u106 106),(R Z7460 u122 122),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u63 Z3268 63),(R Z5039 u106 106)⟩,⟨⟨(R u79 Z743 79),Z6664,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z2475 u40 40) u44 44),Z7794,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3593,(R (R Z5205 u84 84) u86 86)⟩,⟨⟨(R u88 Z1158 88),(R Z6847 u122 122),(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R u113 Z2733 113),Z3830,(R Z5371 u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5843 u106 106) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1814 u100 100),(R (R Z7162 u74 74) u122 122),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z3122 u92 92),Z4915⟩,⟨⟨(R u79 Z545 79),(R Z6246 u92 92),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z2218,(R Z7619 u89 89),Z2218,Z2218⟩,Z3321,(R (R Z5069 u84 84) u112 112)⟩,⟨⟨(R u15 Z762 15),Z6715,(R u15 Z762 15),(R u15 Z762 15)⟩,(R u113 Z2534 113),Z3642,(R (R Z5251 u84 84) u106 106)⟩,⟨⟨Z1341,(R (R Z6889 u74 74) u92 92),Z1341,Z1341⟩,Z2806,Z3882,(R (R Z5413 u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5604 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1471 u30 30),Z6992,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u88 Z2892 88),(R Z4752 u86 86)⟩,⟨⟨(R u15 Z302 15),(R Z5959 u74 74),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z7356,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R u94 Z3219 94),(R (R Z4948 u86 86) u112 112)⟩,⟨⟨(R u79 Z646 79),Z6535,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2342,(R (R Z7680 u44 44) u92 92),Z2342,Z2342⟩,Z3433,(R Z5131 u106 106)⟩,⟨⟨Z937,Z6777,Z937,Z937⟩,(R u113 Z2623 113),Z3721,(R (R Z5299 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5725 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7067 u74 74) u122 122),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2989 u26 26),(R (R Z4792 u86 86) u106 106)⟩,⟨⟨Z390,Z6072,Z390,Z390⟩,⟨(R u104 Z2010 104),(R Z7426 u92 92),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u127 Z3253 127),Z4999⟩,⟨⟨(R u15 Z727 15),Z6587,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2370 u38 38),(R Z7761 u44 44),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3538,(R Z5187 u112 112)⟩,⟨⟨Z1064,(R Z6819 u92 92),Z1064,Z1064⟩,(R Z2694 u100 100),Z3773,(R Z5349 u86 86)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z5819 u106 106) u112 112),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7128 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z3063 127),(R Z4894 u112 112)⟩,⟨⟨(R Z483 u26 26),(R (R Z6151 u44 44) u74 74),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z2142,(R (R Z7482 u44 44) u122 122),Z2142,Z2142⟩,(R u63 Z3272 63),Z5044⟩,⟨⟨(R u79 Z747 79),(R Z6683 u44 44),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7839 u122 122),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3613,(R (R Z5215 u84 84) u106 106)⟩,⟨⟨Z1181,(R Z6855 u122 122),Z1181,Z1181⟩,Z2753,Z3847,(R Z5395 u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5847 u106 106) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u36 Z1822 36),(R (R Z7169 u74 74) u122 122),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u63 Z3128 63),(R (R Z4921 u84 84) u86 86)⟩,⟨⟨Z565,Z6279,Z565,Z565⟩,⟨Z2231,(R (R Z7631 u89 89) u122 122),Z2231,Z2231⟩,Z3325,(R Z5073 u86 86)⟩,⟨⟨(R u15 Z766 15),Z6722,(R u15 Z766 15),(R u15 Z766 15)⟩,(R u49 Z2543 49),Z3656,(R Z5260 u84 84)⟩,⟨⟨(R (R Z1389 u89 89) u92 92),(R Z6898 u74 74),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,(R u63 Z2824 63),(R (R Z4189 u84 84) u86 86),(R Z5417 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5634 u106 106) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1499 u89 89),Z6998,(R Z1499 u89 89),(R Z1499 u89 89)⟩,(R u88 Z2900 88),(R (R Z4768 u84 84) u86 86)⟩,⟨⟨(R u15 Z320 15),(R Z6012 u44 44),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z7361 u122 122),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R u63 Z3234 63),Z4958⟩,⟨⟨(R u79 Z659 79),Z6547,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2348,(R (R Z7686 u92 92) u122 122),Z2348,Z2348⟩,Z3454,Z5145⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z6785,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,(R u113 Z2634 113),Z3745,(R (R Z5308 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5733 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7074 u74 74),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u63 Z3024 63),(R Z4798 u86 86)⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z6092,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z7444,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,(R u127 Z3258 127),Z5010⟩,⟨⟨(R u15 Z732 15),Z6607,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2401,(R Z7765 u122 122),Z2401,Z2401⟩,Z3553,(R (R Z5193 u84 84) u86 86)⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R Z6826 u92 92),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,(R (R Z2699 u84 84) u100 100),Z3813,(R (R Z5359 u86 86) u112 112)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5828 u112 112),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1712,(R Z7134 u74 74),Z1712,Z1712⟩,(R Z3092 u44 44),Z4903⟩,⟨⟨(R u15 Z513 15),(R Z6159 u74 74),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z2146,(R (R Z7574 u89 89) u92 92),Z2146,Z2146⟩,(R u127 Z3292 127),Z5054⟩,⟨⟨(R u79 Z751 79),(R Z6699 u122 122),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 Z2518 49),(R (R Z7848 u44 44) u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3619,(R Z5235 u84 84)⟩,⟨⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z6876 u44 44),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,(R Z2776 u38 38),Z3860,(R (R Z5401 u86 86) u106 106)⟩⟩,⟨⟨⟨Z249,(R Z5851 u106 106),Z249,Z249⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z7297,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,(R u127 Z3153 127),(R Z4926 u84 84)⟩,⟨⟨(R Z590 u44 44),(R Z6291 u122 122),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z2278,(R (R Z7647 u44 44) u92 92),Z2278,Z2278⟩,Z3372,(R Z5080 u86 86)⟩,⟨⟨(R u79 Z786 79),(R (R Z6736 u74 74) u92 92),(R u79 Z786 79),(R u79 Z786 79)⟩,(R u49 Z2549 49),Z3666,(R Z5265 u84 84)⟩,⟨⟨Z1400,Z6922,Z1400,Z1400⟩,(R u127 Z2846 127),(R (R Z4285 u86 86) u106 106),(R Z5457 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5493 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1411,(R Z6968 u89 89),Z1411,Z1411⟩,(R Z2881 u24 24),(R Z4735 u86 86)⟩,⟨⟨(R Z269 u38 38),(R Z5859 u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1896 u38 38),(R Z7323 u89 89),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3188,(R Z4935 u84 84)⟩,⟨⟨(R (R Z615 u74 74) u92 92),Z6343,(R (R Z615 u74 74) u92 92),(R (R Z615 u74 74) u92 92)⟩,⟨(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R Z7655 u44 44) u92 92),(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R (R Z2294 u100 100) u106 106) u112 112)⟩,Z3397,(R Z5085 u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6744 u74 74),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u113 (R u82 Z2577 82) 113),Z3686,(R Z5289 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5648 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z7028 u44 44),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,(R u49 Z2921 49),(R (R Z4780 u84 84) u112 112)⟩,⟨⟨Z349,(R Z6031 u74 74),Z349,Z349⟩,⟨(R u102 Z1975 102),(R (R Z7391 u44 44) u122 122),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u63 Z3244 63),Z4980⟩,⟨⟨Z689,Z6560,Z689,Z689⟩,⟨Z2355,Z7739,Z2355,Z2355⟩,Z3510,(R Z5172 u106 106)⟩,⟨⟨(R (R Z993 u18 18) u24 24),(R Z6808 u89 89),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,(R u36 Z2664 36),Z3760,(R Z5314 u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5742,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z7109 u74 74) u92 92),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R u127 Z3045 127),(R Z4852 u106 106)⟩,⟨⟨(R u65 Z447 65),(R Z6132 u74 74),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z2108,Z7450,Z2108,Z2108⟩,(R u63 Z3265 63),Z5034⟩,⟨⟨(R u15 Z739 15),(R Z6628 u122 122),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7789 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3585,(R (R (R Z5201 u84 84) u86 86) u106 106)⟩,⟨⟨(R Z1153 u24 24),Z6844,(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u49 Z2719 49),Z3827,(R Z5368 u86 86)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5839 u106 106) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1791,(R (R Z7158 u44 44) u74 74),Z1791,Z1791⟩,(R (R Z3119 u92 92) u122 122),Z4910⟩,⟨⟨(R u79 Z539 79),(R (R Z6168 u74 74) u122 122),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z2212 u44 44),(R (R Z7596 u89 89) u122 122),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3317,(R Z5065 u84 84)⟩,⟨⟨(R u15 Z759 15),(R Z6708 u122 122),(R u15 Z759 15),(R u15 Z759 15)⟩,(R u113 Z2528 113),Z3637,(R Z5245 u84 84)⟩,⟨⟨Z1248,(R Z6882 u122 122),Z1248,Z1248⟩,(R u102 Z2793 102),Z3875,(R Z5410 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5506,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1420 u26 26),(R (R Z6977 u44 44) u92 92),(R Z1420 u26 26),(R Z1420 u26 26)⟩,(R (R Z2885 u24 24) u40 40),Z4748⟩,⟨⟨(R u102 Z288 102),(R Z5869 u112 112),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1923,(R Z7339 u92 92),Z1923,Z1923⟩,(R u94 Z3212 94),(R Z4941 u86 86)⟩,⟨⟨(R u15 Z622 15),(R (R Z6474 u44 44) u92 92),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2319,(R Z7663 u92 92),Z2319,Z2319⟩,Z3418,Z5116⟩,⟨⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),Z6769,(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,(R u49 Z2610 49),Z3716,(R (R Z5295 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z5689 u106 106) u112 112),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z7062 u74 74),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,Z2966,(R Z4786 u86 86)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z6063,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u104 Z2004 104),(R Z7415 u89 89),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u127 Z3250 127),Z4990⟩,⟨⟨(R u94 Z707 94),(R Z6568 u122 122),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z2364,Z7756,Z2364,Z2364⟩,Z3525,(R Z5177 u106 106)⟩,⟨⟨Z1025,(R Z6814 u89 89),Z1025,Z1025⟩,Z2669,Z3764,(R Z5341 u86 86)⟩⟩,⟨⟨⟨Z158,(R Z5749 u112 112),Z158,Z158⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7115 u74 74) u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3056 127),(R Z4886 u106 106)⟩,⟨⟨Z472,(R Z6140 u74 74),Z472,Z472⟩,⟨(R Z2134 u106 106),Z7465,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3269 63),(R Z5040 u106 106)⟩,⟨⟨(R u79 Z744 79),Z6667,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z7795 u122 122),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3594,(R (R Z5206 u84 84) u86 86)⟩,⟨⟨(R u88 Z1159 88),(R Z6851 u44 44),(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R u113 Z2739 113),Z3831,(R Z5372 u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5844 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1815 u100 100),(R (R Z7164 u44 44) u74 74),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R Z3123 u92 92) u122 122),(R Z4917 u112 112)⟩,⟨⟨(R u79 Z550 79),Z6254,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z2219,(R Z7620 u89 89),Z2219,Z2219⟩,Z3322,(R Z5070 u84 84)⟩,⟨⟨(R u15 Z763 15),(R Z6718 u89 89),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u113 (R Z2540 u81 81) 113),Z3644,(R (R Z5254 u84 84) u112 112)⟩,⟨⟨Z1343,(R Z6891 u74 74),Z1343,Z1343⟩,(R u63 Z2811 63),(R Z4096 u106 106),(R (R Z5414 u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5605,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u94 Z1481 94),Z6995,(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u104 (R u88 Z2895 88) 104),Z4757⟩,⟨⟨(R u15 Z305 15),(R Z5960 u74 74),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z7357 u44 44),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u94 Z3223 94),(R Z4949 u86 86)⟩,⟨⟨(R u79 Z647 79),Z6536,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2343,(R (R (R Z7681 u44 44) u92 92) u122 122),Z2343,Z2343⟩,Z3434,Z5140⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z6781 u92 92),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,(R u113 Z2624 113),Z3733,(R Z5300 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5728 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7070 u74 74) u92 92),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2990 u26 26),(R (R Z4795 u86 86) u112 112)⟩,⟨⟨(R u88 Z391 88),Z6087,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z2029,(R (R Z7429 u44 44) u92 92),Z2029,Z2029⟩,(R u127 Z3254 127),(R Z5005 u106 106)⟩,⟨⟨(R u15 Z728 15),Z6588,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z2382 102),(R (R Z7762 u44 44) u122 122),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3539,(R Z5189 u112 112)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R Z6820 u92 92),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,(R Z2695 u84 84),Z3774,(R Z5350 u86 86)⟩⟩,⟨⟨⟨Z162,(R Z5820 u106 106),Z162,Z162⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7131 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3068,(R Z4898 u112 112)⟩,⟨⟨(R Z484 u26 26),(R (R Z6152 u44 44) u74 74),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z2143,(R Z7487 u122 122),Z2143,Z2143⟩,(R u63 Z3273 63),Z5045⟩,⟨⟨(R u79 Z748 79),(R (R Z6688 u44 44) u122 122),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 Z2510 49),(R Z7841 u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3616,(R (R Z5218 u84 84) u112 112)⟩,⟨⟨(R u88 Z1216 88),(R Z6873 u122 122),(R u88 Z1216 88),(R u88 Z1216 88)⟩,Z2755,Z3848,(R (R Z5397 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5848 u106 106) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u36 Z1828 36),(R Z7170 u74 74),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u63 Z3140 63),(R Z4922 u84 84)⟩,⟨⟨Z579,Z6282,Z579,Z579⟩,⟨Z2235,(R Z7643 u92 92),Z2235,Z2235⟩,Z3326,(R Z5075 u86 86)⟩,⟨⟨(R u15 Z767 15),(R Z6726 u44 44),(R u15 Z767 15),(R u15 Z767 15)⟩,(R u49 Z2544 49),Z3661,(R (R Z5261 u84 84) u106 106)⟩,⟨⟨(R (R Z1390 u89 89) u92 92),(R (R Z6900 u74 74) u122 122),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,(R u63 Z2826 63),(R (R Z4191 u84 84) u86 86),(R Z5436 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5635 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z7000 u122 122),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,(R u104 (R u88 Z2901 88) 104),(R Z4771 u84 84)⟩,⟨⟨(R u79 Z334 79),Z6015,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z7367,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,(R u63 Z3235 63),(R Z4959 u106 106)⟩,⟨⟨(R u79 Z660 79),(R Z6551 u44 44),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2349,(R (R Z7687 u92 92) u122 122),Z2349,Z2349⟩,Z3456,Z5146⟩,⟨⟨Z978,(R Z6788 u44 44),Z978,Z978⟩,(R u113 Z2635 113),Z3746,(R (R Z5309 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5734 u106 106) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7077 u44 44) u74 74),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u63 Z3025 63),(R Z4806 u106 106)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z6095,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z7445,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,(R u127 Z3259 127),Z5011⟩,⟨⟨(R u15 Z734 15),Z6615,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7766,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3559,(R (R Z5195 u84 84) u86 86)⟩,⟨⟨Z1086,(R Z6827 u92 92),Z1086,Z1086⟩,Z2700,Z3814,(R Z5360 u86 86)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z5832 u112 112),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1737 u38 38),(R (R Z7136 u74 74) u122 122),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z3094 u44 44),(R Z4904 u84 84)⟩,⟨⟨(R u15 Z517 15),(R Z6160 u74 74),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z2153,(R (R Z7575 u89 89) u92 92),Z2153,Z2153⟩,(R u127 Z3294 127),(R (R Z5057 u84 84) u86 86)⟩,⟨⟨(R u79 Z752 79),(R Z6700 u122 122),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 Z2524 49),(R Z7852 u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3620,(R Z5236 u84 84)⟩,⟨⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z6877 u44 44) u122 122),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,(R Z2777 u38 38),Z3861,(R (R Z5402 u86 86) u106 106)⟩⟩,⟨⟨⟨Z255,(R Z5852 u106 106),Z255,Z255⟩,⟨Z1871,Z7299,Z1871,Z1871⟩,(R u127 Z3166 127),(R Z4929 u84 84)⟩,⟨⟨Z600,(R Z6301 u92 92),Z600,Z600⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z7648 u92 92),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,Z3376,(R (R Z5081 u86 86) u106 106)⟩,⟨⟨(R u79 Z789 79),(R Z6738 u74 74),(R u79 Z789 79),(R u79 Z789 79)⟩,(R u113 Z2568 113),Z3668,(R Z5266 u84 84)⟩,⟨⟨Z1401,(R Z6927 u44 44),Z1401,Z1401⟩,(R u127 Z2852 127),(R (R Z4287 u86 86) u106 106),Z5462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5496,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1412,(R Z6972 u92 92),Z1412,Z1412⟩,(R (R Z2882 u24 24) u40 40),Z4740⟩,⟨⟨(R Z270 u38 38),Z5860,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1897,(R (R Z7327 u44 44) u89 89),Z1897,Z1897⟩,Z3194,(R Z4936 u84 84)⟩,⟨⟨(R (R Z617 u74 74) u92 92),(R Z6412 u89 89),(R (R Z617 u74 74) u92 92),(R (R Z617 u74 74) u92 92)⟩,⟨Z2300,(R Z7656 u92 92),Z2300,Z2300⟩,Z3399,(R Z5086 u86 86)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6745 u74 74),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2594,Z3697,(R Z5290 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5649 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z7035 u122 122),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,(R u113 Z2952 113),(R Z4781 u84 84)⟩,⟨⟨Z353,Z6038,Z353,Z353⟩,⟨Z1977,Z7392,Z1977,Z1977⟩,(R u63 Z3247 63),(R Z4987 u112 112)⟩,⟨⟨(R Z694 u30 30),Z6563,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2358,(R Z7740 u122 122),Z2358,Z2358⟩,Z3517,(R Z5173 u106 106)⟩,⟨⟨(R Z995 u24 24),(R Z6809 u89 89),(R Z995 u24 24),(R Z995 u24 24)⟩,Z2665,Z3761,(R Z5316 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5743 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z7112 u74 74) u92 92),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,(R u127 Z3049 127),(R Z4855 u112 112)⟩,⟨⟨(R u65 Z450 65),(R Z6135 u74 74),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z2130 u106 106),(R Z7452 u122 122),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 Z3266 63),(R Z5037 u106 106)⟩,⟨⟨(R u15 Z741 15),(R Z6656 u44 44),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7791,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3589,(R (R Z5202 u84 84) u86 86)⟩,⟨⟨(R Z1154 u24 24),Z6845,(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2727 113),Z3828,(R (R Z5369 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5840 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1812 u100 100),(R Z7159 u74 74),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R (R Z3120 u92 92) u122 122),Z4913⟩,⟨⟨(R u79 Z543 79),Z6234,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z2214 u44 44),(R Z7602 u89 89),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3318,(R (R Z5066 u84 84) u106 106)⟩,⟨⟨(R u15 Z760 15),(R Z6711 u122 122),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u113 Z2530 113),Z3639,(R Z5246 u84 84)⟩,⟨⟨(R Z1259 u26 26),(R Z6883 u122 122),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u102 Z2796 102),Z3880,(R Z5411 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5594 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1447,(R Z6979 u92 92),Z1447,Z1447⟩,Z2886,Z4750⟩,⟨⟨(R u102 Z291 102),(R Z5870 u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z7341 u92 92),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R u94 Z3213 94),(R Z4944 u86 86)⟩,⟨⟨(R u15 Z634 15),(R (R Z6476 u44 44) u92 92),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2326,(R (R Z7677 u92 92) u122 122),Z2326,Z2326⟩,Z3420,(R Z5120 u106 106)⟩,⟨⟨Z917,(R Z6774 u44 44),Z917,Z917⟩,(R u113 Z2621 113),Z3718,(R (R Z5296 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z5692 u106 106),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z7063 u44 44) u74 74),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,Z2977,(R Z4787 u86 86)⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z6064,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u104 Z2007 104),(R Z7420 u89 89),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u127 Z3251 127),Z4994⟩,⟨⟨(R u94 Z711 94),Z6572,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z2367,(R Z7758 u122 122),Z2367,Z2367⟩,Z3528,(R Z5183 u112 112)⟩,⟨⟨Z1046,(R Z6815 u89 89),Z1046,Z1046⟩,Z2678,Z3765,(R (R Z5345 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z5751,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7116 u74 74) u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z3061 127),(R Z4888 u106 106)⟩,⟨⟨Z481,(R Z6147 u74 74),Z481,Z481⟩,⟨Z2135,(R Z7467 u122 122),Z2135,Z2135⟩,(R u63 Z3270 63),(R Z5041 u106 106)⟩,⟨⟨(R u79 Z745 79),(R Z6675 u44 44),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2477 u44 44),(R Z7796 u122 122),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3595,(R (R Z5207 u84 84) u86 86)⟩,⟨⟨(R u88 Z1161 88),Z6852,(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R u113 Z2744 113),Z3832,(R (R Z5390 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5845 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1817,(R (R Z7165 u44 44) u74 74),Z1817,Z1817⟩,Z3124,Z4918⟩,⟨⟨(R u79 Z555 79),Z6255,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z2223,(R (R Z7624 u44 44) u89 89),Z2223,Z2223⟩,Z3323,(R Z5071 u84 84)⟩,⟨⟨(R u15 Z764 15),(R Z6719 u92 92),(R u15 Z764 15),(R u15 Z764 15)⟩,Z2541,Z3645,(R Z5255 u84 84)⟩,⟨⟨Z1366,(R Z6895 u74 74),Z1366,Z1366⟩,(R u63 Z2814 63),(R Z4161 u106 106),(R Z5415 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z5606,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u94 Z1482 94),(R Z6996 u44 44),(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R u104 Z2897 104),(R Z4761 u106 106)⟩,⟨⟨(R u15 Z308 15),Z5966,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z7359,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R Z3224 u122 122),(R Z4950 u86 86)⟩,⟨⟨(R u79 Z648 79),Z6539,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2344,(R (R Z7684 u92 92) u122 122),Z2344,Z2344⟩,Z3436,(R Z5141 u106 106)⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z6783,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,(R u113 Z2632 113),Z3735,(R (R Z5303 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5729,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7072 u74 74),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2991 u26 26),(R Z4796 u86 86)⟩,⟨⟨(R u104 Z392 104),Z6088,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z7430 u92 92),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,(R u127 Z3255 127),(R Z5008 u112 112)⟩,⟨⟨(R u15 Z730 15),Z6595,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z2383 102),Z7763,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3540,Z5190⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R (R Z6824 u44 44) u92 92),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,(R (R Z2696 u84 84) u100 100),Z3794,(R Z5352 u86 86)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5822 u106 106),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7132 u44 44) u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3071,(R Z4899 u112 112)⟩,⟨⟨(R Z485 u26 26),(R Z6155 u74 74),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z2144,(R (R Z7568 u89 89) u92 92),Z2144,Z2144⟩,(R u63 Z3274 63),(R Z5051 u112 112)⟩,⟨⟨(R u79 Z749 79),Z6692,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 Z2511 49),(R Z7846 u44 44),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3617,(R Z5219 u84 84)⟩,⟨⟨(R u88 Z1217 88),(R Z6874 u44 44),(R u88 Z1217 88),(R u88 Z1217 88)⟩,Z2764,Z3854,(R (R (R Z5399 u86 86) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5849 u106 106) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u36 Z1834 36),(R (R Z7171 u74 74) u122 122),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u127 Z3151 127),(R Z4924 u84 84)⟩,⟨⟨(R Z587 u44 44),Z6287,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z2240,(R Z7644 u92 92),Z2240,Z2240⟩,Z3355,(R Z5076 u86 86)⟩,⟨⟨(R u15 Z768 15),Z6728,(R u15 Z768 15),(R u15 Z768 15)⟩,(R u49 Z2546 49),Z3663,(R Z5262 u84 84)⟩,⟨⟨(R Z1392 u92 92),(R Z6919 u89 89),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u127 Z2840 127),(R Z4241 u84 84),(R Z5439 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5636 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u94 Z1529 94),(R Z7004 u44 44),(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u104 (R u88 Z2904 88) 104),(R Z4772 u84 84)⟩,⟨⟨(R u79 Z340 79),Z6016,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z7387 u122 122),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,(R u63 Z3238 63),(R Z4962 u112 112)⟩,⟨⟨Z669,(R Z6552 u44 44),Z669,Z669⟩,⟨Z2351,Z7735,Z2351,Z2351⟩,Z3460,Z5147⟩,⟨⟨Z979,Z6790,Z979,Z979⟩,(R u113 Z2636 113),Z3756,(R Z5310 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5735 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7079 u74 74),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u63 Z3031 63),Z4827⟩,⟨⟨Z406,(R Z6099 u122 122),Z406,Z406⟩,⟨Z2083,Z7447,Z2083,Z2083⟩,(R u127 Z3261 127),(R Z5029 u106 106)⟩,⟨⟨(R u15 Z735 15),Z6620,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7767 u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3560,(R (R Z5196 u84 84) u86 86)⟩,⟨⟨(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R Z6828 u92 92) u122 122),(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,(R u49 Z2701 49),Z3817,(R Z5365 u86 86)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z5833 u112 112),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z7141 u74 74),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R Z3096 u44 44),(R Z4905 u86 86)⟩,⟨⟨(R u15 Z518 15),(R Z6163 u74 74),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z2154,(R Z7588 u89 89),Z2154,Z2154⟩,(R u127 Z3295 127),(R Z5058 u84 84)⟩,⟨⟨(R u79 Z753 79),Z6703,(R u79 Z753 79),(R u79 Z753 79)⟩,(R u113 Z2525 113),Z3632,(R (R Z5240 u84 84) u106 106)⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z6878,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,(R Z2778 u38 38),Z3866,(R (R Z5404 u86 86) u112 112)⟩⟩,⟨⟨⟨Z258,(R Z5853 u112 112),Z258,Z258⟩,⟨(R Z1892 u38 38),(R Z7302 u44 44),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z3175,(R (R Z4930 u84 84) u106 106)⟩,⟨⟨Z609,Z6311,Z609,Z609⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),(R Z7649 u92 92),(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,Z3380,(R Z5082 u86 86)⟩,⟨⟨(R u79 Z790 79),(R Z6739 u74 74),(R u79 Z790 79),(R u79 Z790 79)⟩,(R u113 Z2570 113),Z3680,(R Z5267 u84 84)⟩,⟨⟨Z1402,Z6929,Z1402,Z1402⟩,Z2855,(R Z4301 u86 86),Z5485⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5503 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1413,(R Z6973 u92 92),Z1413,Z1413⟩,(R (R Z2883 u24 24) u40 40),(R Z4744 u106 106)⟩,⟨⟨(R Z272 u38 38),(R Z5863 u112 112),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u102 Z1899 102),(R Z7333 u92 92),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R Z3200 u30 30),(R Z4937 u86 86)⟩,⟨⟨Z618,(R Z6436 u89 89),Z618,Z618⟩,⟨Z2303,(R Z7657 u92 92),Z2303,Z2303⟩,Z3412,(R Z5087 u86 86)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6747 u74 74) u122 122),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u49 Z2597 49),Z3701,(R (R Z5292 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5650,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z7053 u74 74),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,(R u113 Z2955 113),(R Z4782 u84 84)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z6043,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z2001 u40 40),Z7395,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 Z3248 127),Z4988⟩,⟨⟨(R Z695 u30 30),Z6564,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2360,(R Z7754 u44 44),Z2360,Z2360⟩,Z3521,(R (R Z5174 u106 106) u112 112)⟩,⟨⟨(R (R Z996 u18 18) u24 24),(R Z6812 u89 89),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,(R u36 Z2666 36),Z3762,(R Z5319 u86 86)⟩⟩,⟨⟨⟨Z139,(R Z5747 u112 112),Z139,Z139⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R (R Z7113 u44 44) u74 74) u92 92),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,(R u127 Z3050 127),Z4857⟩,⟨⟨Z460,(R Z6136 u74 74),Z460,Z460⟩,⟨(R Z2131 u106 106),Z7458,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u63 Z3267 63),(R (R Z5038 u106 106) u112 112)⟩,⟨⟨(R u79 Z742 79),Z6659,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7793 u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3591,(R (R (R Z5204 u84 84) u86 86) u112 112)⟩,⟨⟨(R u88 Z1156 88),Z6846,(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R u113 Z2731 113),Z3829,(R Z5370 u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5842 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1813 u100 100),(R Z7160 u74 74),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R Z3121 u92 92) u122 122),(R Z4914 u106 106)⟩,⟨⟨(R u79 Z544 79),(R Z6242 u89 89),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z2217,(R (R Z7604 u89 89) u122 122),Z2217,Z2217⟩,Z3320,(R Z5067 u84 84)⟩,⟨⟨(R u15 Z761 15),(R Z6713 u74 74),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u113 Z2531 113),Z3641,(R Z5247 u84 84)⟩,⟨⟨(R Z1260 u26 26),(R Z6885 u74 74),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R Z2801 u86 86),Z3881,(R (R Z5412 u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5601 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1470 u30 30),(R (R Z6981 u92 92) u122 122),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u88 Z2889 88),(R Z4751 u84 84)⟩,⟨⟨(R Z294 u86 86),Z5955,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z7353,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,(R u94 Z3218 94),(R (R Z4945 u86 86) u106 106)⟩,⟨⟨(R u79 Z645 79),(R Z6480 u92 92),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2340,(R (R Z7679 u44 44) u92 92),Z2340,Z2340⟩,Z3432,Z5125⟩,⟨⟨Z922,Z6775,Z922,Z922⟩,(R u113 Z2622 113),Z3719,(R (R Z5297 u84 84) u106 106)⟩⟩,⟨⟨⟨Z88,Z5705,Z88,Z88⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7066 u74 74),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2988 u26 26),(R Z4788 u86 86)⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z6071,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u104 Z2009 104),(R Z7424 u92 92),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u127 Z3252 127),(R Z4995 u106 106)⟩,⟨⟨(R Z719 u74 74),(R Z6584 u44 44),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z2369 u38 38),(R Z7760 u44 44),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3536,Z5186⟩,⟨⟨Z1063,(R (R Z6817 u89 89) u122 122),Z1063,Z1063⟩,Z2684,Z3769,(R (R Z5348 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5818 u106 106),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7117 u74 74) u92 92) u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z3062 127),(R Z4890 u112 112)⟩,⟨⟨(R Z482 u26 26),(R Z6148 u74 74),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z2141,(R Z7480 u44 44),Z2141,Z2141⟩,(R u63 Z3271 63),(R Z5043 u112 112)⟩,⟨⟨(R u79 Z746 79),(R Z6680 u44 44),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2478 u40 40),(R (R Z7836 u44 44) u122 122),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3596,(R Z5214 u84 84)⟩,⟨⟨(R u88 Z1162 88),Z6854,(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u113 Z2745 113),Z3842,(R (R Z5393 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5846 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u36 Z1821 36),(R (R (R Z7166 u44 44) u74 74) u122 122),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u63 Z3127 63),Z4920⟩,⟨⟨(R u79 Z557 79),Z6256,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z2224,(R Z7630 u89 89),Z2224,Z2224⟩,Z3324,(R Z5072 u84 84)⟩,⟨⟨(R u15 Z765 15),Z6721,(R u15 Z765 15),(R u15 Z765 15)⟩,(R u49 Z2542 49),Z3654,(R Z5256 u84 84)⟩,⟨⟨(R (R Z1388 u89 89) u92 92),(R (R Z6896 u44 44) u74 74),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,(R u63 Z2815 63),(R Z4163 u106 106),(R Z5416 u86 86)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5607,Z35,Z35⟩,⟨Z1493,Z6997,Z1493,Z1493⟩,(R u88 Z2898 88),(R Z4764 u112 112)⟩,⟨⟨(R u15 Z309 15),(R Z5981 u92 92),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z7360,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,(R u63 Z3233 63),(R Z4951 u86 86)⟩,⟨⟨(R u79 Z657 79),Z6540,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2345,(R Z7685 u92 92),Z2345,Z2345⟩,Z3452,(R Z5144 u112 112)⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z6784,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,(R u113 Z2633 113),Z3742,(R (R Z5307 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5731,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7073 u74 74),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z3018,(R Z4797 u86 86)⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z6091,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z7433 u92 92) u122 122),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,(R u127 Z3257 127),Z5009⟩,⟨⟨(R u15 Z731 15),(R Z6599 u122 122),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z2397 u106 106) u112 112),Z7764,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3542,Z5192⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R Z6825 u92 92),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,(R (R Z2698 u84 84) u100 100),Z3810,(R (R Z5356 u86 86) u106 106)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5824 u112 112),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7133 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3086,Z4901⟩,⟨⟨Z512,(R Z6156 u74 74),Z512,Z512⟩,⟨Z2145,(R (R (R Z7573 u44 44) u89 89) u92 92),Z2145,Z2145⟩,(R u127 Z3291 127),(R Z5052 u112 112)⟩,⟨⟨(R u79 Z750 79),Z6695,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 Z2515 49),(R (R Z7847 u44 44) u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3618,(R Z5220 u84 84)⟩,⟨⟨(R u88 Z1228 88),(R Z6875 u44 44),(R u88 Z1228 88),(R u88 Z1228 88)⟩,Z2768,Z3858,(R (R Z5400 u86 86) u106 106)⟩⟩,⟨⟨⟨Z247,(R Z5850 u106 106),Z247,Z247⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R Z7172 u74 74) u122 122),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,(R u127 Z3152 127),(R Z4925 u84 84)⟩,⟨⟨(R Z588 u44 44),(R Z6290 u122 122),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z2241,(R Z7646 u92 92),Z2241,Z2241⟩,Z3357,(R Z5077 u86 86)⟩,⟨⟨(R u79 Z785 79),(R Z6730 u122 122),(R u79 Z785 79),(R u79 Z785 79)⟩,(R u49 Z2547 49),Z3665,(R (R Z5264 u84 84) u112 112)⟩,⟨⟨Z1399,(R Z6920 u92 92),Z1399,Z1399⟩,(R u127 Z2841 127),(R Z4243 u84 84),(R Z5447 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5637 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 Z1530 94),Z7006,(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R u104 (R u88 Z2905 88) 104),(R Z4773 u84 84)⟩,⟨⟨(R u79 Z343 79),Z6023,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z7389 u44 44),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R u63 Z3239 63),Z4963⟩,⟨⟨Z671,Z6555,Z671,Z671⟩,⟨Z2352,(R Z7736 u44 44),Z2352,Z2352⟩,Z3465,(R Z5165 u106 106)⟩,⟨⟨Z980,(R Z6792 u122 122),Z980,Z980⟩,Z2645,Z3758,(R Z5311 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5736 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1606,(R (R Z7081 u74 74) u122 122),Z1606,Z1606⟩,(R u63 Z3036 63),Z4836⟩,⟨⟨(R u1 Z414 1),(R Z6106 u74 74),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z2084,(R Z7448 u44 44),Z2084,Z2084⟩,(R u127 Z3263 127),(R Z5032 u112 112)⟩,⟨⟨(R u15 Z737 15),Z6623,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7768 u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3572,(R (R Z5197 u84 84) u86 86)⟩,⟨⟨Z1129,Z6842,Z1129,Z1129⟩,(R u49 Z2706 49),Z3823,(R (R Z5366 u86 86) u106 106)⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R Z5834 u112 112),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1765,(R Z7142 u74 74),Z1765,Z1765⟩,Z3105,Z4906⟩,⟨⟨(R u15 Z519 15),(R Z6164 u74 74),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z2155,(R Z7591 u89 89),Z2155,Z2155⟩,(R u127 Z3297 127),(R Z5060 u84 84)⟩,⟨⟨(R u79 Z755 79),Z6704,(R u79 Z755 79),(R u79 Z755 79)⟩,(R u113 Z2526 113),Z3633,(R (R Z5243 u84 84) u112 112)⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z6880 u122 122),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,(R Z2779 u38 38),Z3873,(R Z5405 u86 86)⟩⟩,⟨⟨⟨Z259,(R Z5857 u112 112),Z259,Z259⟩,⟨(R Z1893 u38 38),Z7304,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3177,(R (R Z4933 u84 84) u112 112)⟩,⟨⟨(R (R Z612 u74 74) u92 92),Z6312,(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z7650 u92 92),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,Z3392,(R Z5083 u86 86)⟩,⟨⟨(R u79 Z792 79),(R Z6742 u74 74),(R u79 Z792 79),(R u79 Z792 79)⟩,(R u113 (R u82 Z2571 82) 113),Z3683,(R (R Z5285 u84 84) u106 106)⟩,⟨⟨Z1403,(R Z6931 u122 122),Z1403,Z1403⟩,Z2859,(R Z4303 u86 86),Z5486⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16676 ok16676)
