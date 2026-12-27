import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s17847 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150449851752004452406) (lf 57349) (lf 57349)) (node (lf 1499191) (lf 6979780644) (lf 1499191) (lf 1499191)) (lf 13282196226605860044872) (lf 3228021)) (node (node (lf 9887652990688889487364) (lf 12818251812) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 175926223028280) (lf 1098999266766913578) (lf 175926223028280) (lf 175926223028280)) (lf 16846315699) (lf 119857706909740)) (node (node (lf 10537361555) (lf 76968364376076) (lf 10537361555) (lf 10537361555)) (node (lf 129755929673868) (lf 1062960569982451786) (lf 129755929673868) (lf 129755929673868)) (lf 141304224719085) (lf 819734300642869264)) (node (node (lf 10847144907794593103878) (lf 846758097832951828) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1558312547386998810) (lf 3260709) (lf 927851479636181016))) (node (node (node (lf 1204363) (lf 963875879145603136) (lf 1204363) (lf 1204363)) (node (lf 33539064487979) (lf 129757136912420) (lf 33539064487979) (lf 33539064487979)) (lf 68727060930605) (lf 113260637044803)) (node (node (lf 13892706439) (lf 860290894329774122) (lf 13892706439) (lf 13892706439)) (node (lf 15369576645) (lf 1062952873400696888) (lf 15369576645) (lf 15369576645)) (lf 8121147447) (lf 981886984287633466)) (node (node (lf 121506572230805) (lf 6567806579146423091212) (lf 121506572230805) (lf 121506572230805)) (lf 925713) (lf 1720442135784570942) (lf 900799095949033488)) (node (node (lf 59926403964965) (lf 7453331363877431509012) (lf 59926403964965) (lf 59926403964965)) (lf 843877) (lf 3277107) (lf 1117024657037197336))) (node (node (node (lf 13221666949) (lf 8855401038958056620110) (lf 13221666949) (lf 13221666949)) (node (lf 1548349) (lf 120958896013350) (lf 1548349) (lf 1548349)) (lf 1957999) (lf 10939105304)) (node (node (lf 10403094675) (lf 1062954528037240892) (lf 10403094675) (lf 10403094675)) (node (lf 4899528773) (lf 14764802104) (lf 4899528773) (lf 4899528773)) (lf 140754200477940) (lf 1080973872671359048)) (node (node (lf 221199) (lf 76972793724940) (lf 221199) (lf 221199)) (lf 64327135043605) (lf 17249050865) (lf 9298239956233342550032)) (node (node (lf 16040452267) (lf 9002956945263654748180) (lf 16040452267) (lf 16040452267)) (lf 1990891) (lf 3227973) (lf 864786790262095916))) (node (node (node (lf 2885787659) (lf 882810539720867852) (lf 2885787659) (lf 2885787659)) (node (lf 139100906021021) (lf 909820588183715882) (lf 139100906021021) (lf 139100906021021)) (lf 16175194349) (lf 900809546141335580)) (node (node (lf 1237015) (lf 129755190755432) (lf 1237015) (lf 1237015)) (node (lf 15772377291) (lf 8707809062073997606972) (lf 15772377291) (lf 15772377291)) (lf 16846315707) (lf 79167790186512)) (node (node (lf 105563922071696) (lf 1062970467734618124) (lf 105563922071696) (lf 105563922071696)) (lf 712777) (lf 3490065) (lf 131948911886360)) (node (node (lf 12550856883) (lf 120957687906340) (lf 12550856883) (lf 12550856883)) (lf 6778560549) (lf 3162467) (lf 117653516222508)))) (node (node (node (node (lf 548869) (lf 8855364996966898057270) (lf 548869) (lf 548869)) (node (lf 30239992635415) (lf 891816085010481188) (lf 30239992635415) (lf 30239992635415)) (lf 7315742763) (lf 3449251)) (node (node (lf 10537246859) (lf 14765514788) (lf 10537246859) (lf 10537246859)) (node (lf 581699) (lf 846774593460338738) (lf 581699) (lf 581699)) (lf 13724936103172250681444) (lf 138549404860460)) (node (node (lf 12550627475) (lf 846753699786424332) (lf 12550627475) (lf 12550627475)) (node (lf 5302214727) (lf 1062964968028962898) (lf 5302214727) (lf 5302214727)) (lf 141304224653501) (lf 79170474704912)) (node (node (lf 58827026571307) (lf 7231889370199221420052) (lf 58827026571307) (lf 58827026571307)) (lf 8191345281055680184474) (lf 3211559) (lf 1117002666804314136))) (node (node (node (lf 1089541) (lf 9298239982621621616704) (lf 1089541) (lf 1089541)) (node (lf 94905178124558541550600218) (lf 1099008059235991588) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 13429734148749317144620) (lf 734172510832263184)) (node (node (lf 149534722342924) (lf 1098983323848310826) (lf 149534722342924) (lf 149534722342924)) (node (lf 98531217785703672605851654) (lf 120959432949816) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16712130743) (lf 900825489529700416)) (node (node (lf 121506840682645) (lf 7305676342096147333132) (lf 121506840682645) (lf 121506840682645)) (lf 1089990970954113218) (lf 2105567) (lf 9298059812248247402512)) (node (node (lf 33538124849165) (lf 7748515297854340235284) (lf 33538124849165) (lf 33538124849165)) (lf 942183) (lf 3391803) (lf 6863008536317934354460))) (node (node (node (lf 1237127) (lf 1080981565829988436) (lf 1237127) (lf 1237127)) (node (lf 33539064438813) (lf 1098986069003108390) (lf 33539064438813) (lf 33539064438813)) (lf 7449731119) (lf 105564055535640)) (node (node (lf 12013756563) (lf 120959433957444) (lf 12013756563) (lf 12013756563)) (node (lf 598085) (lf 1099008059235991608) (lf 598085) (lf 598085)) (lf 17181909238) (lf 1135020366734786638)) (node (node (lf 1319063) (lf 7305757406889440149516) (lf 1319063) (lf 1319063)) (lf 135804116164807) (lf 17248952513) (lf 963856087935844376)) (node (node (lf 1581231) (lf 1098959680724336660) (lf 1581231) (lf 1581231)) (lf 1990819) (lf 3162439) (lf 1116992771199516716))) (node (node (node (lf 10403029131) (lf 1062954524816015372) (lf 10403029131) (lf 10403029131)) (node (lf 16980091037) (lf 7231970447087142141994) (lf 16980091037) (lf 16980091037)) (lf 7852679251) (lf 1080953531236483100)) (node (node (lf 12282159251) (lf 666609713215078412) (lf 12282159251) (lf 12282159251)) (node (lf 14832722117) (lf 1098981670956892220) (lf 14832722117) (lf 14832722117)) (lf 9298289549712696230074) (lf 864770297587499024)) (node (node (lf 352291) (lf 9003074034455920082956) (lf 352291) (lf 352291)) (lf 8120885273) (lf 3424537) (lf 95663149137944)) (node (node (lf 16308986035) (lf 846774590507466788) (lf 16308986035) (lf 16308986035)) (lf 134156258156740) (lf 3211625) (lf 900815588623450158)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150666024534118629430) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 135252682399922) (lf 103361072824356) (lf 135252682399922) (lf 135252682399922)) (lf 15906726091) (lf 3391869)) (node (node (lf 3154255887) (lf 105014769303590) (lf 3154255887) (lf 3154255887)) (node (lf 1630403) (lf 909824988243640370) (lf 1630403) (lf 1630403)) (lf 16712114419) (lf 1080963977066709046)) (node (node (lf 14698373275) (lf 120955674591244) (lf 14698373275) (lf 14698373275)) (node (lf 1071978770998018190) (lf 1099008059235991656) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 139104127525053) (lf 7084369458605781860368)) (node (node (lf 129204361715851) (lf 882786895388934164) (lf 129204361715851) (lf 129204361715851)) (lf 16980353243) (lf 3391789) (lf 117653516222488))) (node (node (node (lf 2483200005) (lf 963880277192114248) (lf 2483200005) (lf 2483200005)) (node (lf 103916399583387) (lf 1062942977795899430) (lf 103916399583387) (lf 103916399583387)) (lf 139104396091627) (lf 864780748316999696)) (node (node (lf 10805715085) (lf 1098983324385181746) (lf 10805715085) (lf 10805715085)) (node (lf 113812943986823) (lf 120959567183928) (lf 113812943986823) (lf 113812943986823)) (lf 16577781943) (lf 981890282822516800)) (node (node (lf 121508719730837) (lf 6936777489418304241676) (lf 121508719730837) (lf 121508719730837)) (lf 7852433491) (lf 2056415) (lf 9150512881256066826256)) (node (node (lf 11068532865973856059428) (lf 9002893894868871446548) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 1925349) (lf 3375425) (lf 837755298235498524))) (node (node (node (lf 1187975) (lf 9298276037806919712880) (lf 1187975) (lf 1187975)) (node (lf 68723839311917) (lf 134148204068902) (lf 68723839311917) (lf 68723839311917)) (lf 16040943823) (lf 117658683621400)) (node (node (lf 1220629) (lf 108864469794886) (lf 1220629) (lf 1220629)) (node (lf 13490512069) (lf 7748524327043827548220) (lf 13490512069) (lf 13490512069)) (lf 8389615675) (lf 136350381572180)) (node (node (lf 1269903) (lf 846753702739410956) (lf 1269903) (lf 1269903)) (lf 999917328870719638) (lf 3219847) (lf 95660598984728)) (node (node (lf 1974465) (lf 3758407716) (lf 1974465) (lf 1974465)) (lf 7852597349) (lf 3162443) (lf 900825483422728236))) (node (node (node (lf 11476885643) (lf 860285395295158292) (lf 11476885643) (lf 11476885643)) (node (lf 516155) (lf 8707709972986590625834) (lf 516155) (lf 516155)) (lf 7718199347) (lf 100060054863916)) (node (node (lf 14429905047) (lf 6936642381429482881036) (lf 14429905047) (lf 14429905047)) (node (lf 14832722061) (lf 1098999268511744068) (lf 14832722061) (lf 14832722061)) (lf 1711436586065756220) (lf 963849490866044944)) (node (node (lf 1315075282931302404) (lf 846758097832935444) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 5704851481) (lf 3490077) (lf 927841584031383576)) (node (node (lf 16443220147) (lf 1062947375842476068) (lf 16443220147) (lf 16443220147)) (lf 7986798631) (lf 3178861) (lf 1116988373153251374)))) (node (node (node (node (lf 1335429) (lf 7600959383852160712768) (lf 1335429) (lf 1335429)) (node (lf 66524816023607) (lf 1098986069003108388) (lf 66524816023607) (lf 66524816023607)) (lf 16846250155) (lf 3383707)) (node (node (lf 13892722831) (lf 14765514790) (lf 13892722831) (lf 13892722831)) (node (lf 11953940565910847266882) (lf 9003074055346641010738) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 16712114405) (lf 900822190994817082)) (node (node (lf 1279055281468424204) (lf 76969572352012) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 7583948817) (lf 9445872513899808129212) (lf 7600923328666862616592)) (node (node (lf 1053944578863022218) (lf 1062930883168108564) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 138553297944732) (lf 3506479) (lf 1080981565829988376))) (node (node (node (lf 1220741) (lf 9150666034429723279432) (lf 1220741) (lf 1220741)) (node (lf 9224227824150620029098) (lf 14764408870) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16175177957) (lf 981874338628845584)) (node (node (lf 5570207763) (lf 12818645048) (lf 5570207763) (lf 5570207763)) (node (lf 8486430125394151096454) (lf 111057654333496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8121131113) (lf 927851485340483656)) (node (node (lf 8117414157133615939732) (lf 882782497342423052) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 64327135158293) (lf 2023615) (lf 1116971880478834704)) (node (node (lf 61026049810471) (lf 9002920916466635718676) (lf 61026049810471) (lf 61026049810471)) (lf 1925351) (lf 3506497) (lf 9298023790048298139676))) (node (node (node (lf 1646725) (lf 860280996711710732) (lf 1646725) (lf 1646725)) (node (lf 106115557187741) (lf 8707664936990316838954) (lf 106115557187741) (lf 106115557187741)) (lf 16040714415) (lf 138549404860440)) (node (node (lf 10182981046450943836164) (lf 1098993770618060882) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12175328519691862294538) (lf 990902981312987196) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16980599019) (lf 1080983768276009050)) (node (node (lf 8191210140627507527822) (lf 8707745985290935238668) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 712789) (lf 3293453) (lf 109955994976280)) (node (node (lf 11289668611578869858322) (lf 93462246801444) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 7315693637) (lf 3391835) (lf 927851479636181036))) (node (node (node (lf 1155085) (lf 105013293416468) (lf 1155085) (lf 1155085)) (node (lf 1564855) (lf 909820590197129258) (lf 1564855) (lf 1564855)) (lf 16443662515) (lf 109964249595948)) (node (node (lf 1269787) (lf 7748299120674179547148) (lf 1269787) (lf 1269787)) (node (lf 15906414733) (lf 9002956972751445442630) (lf 15906414733) (lf 15906414733)) (lf 139105067245789) (lf 1134986279256260624)) (node (node (lf 10773348923200854310916) (lf 120956211462164) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 991257) (lf 3490079) (lf 105558753935384)) (node (node (lf 16376103090) (lf 108856349229092) (lf 16376103090) (lf 16376103090)) (lf 135255904018630) (lf 3285391) (lf 9297996782744185028662))))) (node (node (node (node (node (lf 90117) (lf 9298023804341949300790) (lf 90117) (lf 90117)) (node (lf 31339772796967) (lf 129749620293668) (lf 31339772796967) (lf 31339772796967)) (lf 13282196226605860028488) (lf 3277173)) (node (node (lf 9887652997286160605194) (lf 105015977410596) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 17248559293) (lf 1062942977796407338) (lf 17248559293) (lf 17248559293)) (lf 16309182643) (lf 131952334995500)) (node (node (lf 10537361547) (lf 765688905285795852) (lf 10537361547) (lf 10537361547)) (node (lf 129757137682572) (lf 1098989367538286666) (lf 129757137682572) (lf 129757137682572)) (lf 141304224719069) (lf 864770297587662864)) (node (node (lf 10847144912192639614982) (lf 882786895388786708) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 121510733439131) (lf 3309861) (lf 109956800512024))) (node (node (node (lf 1335435) (lf 1116998268757901376) (lf 1335435) (lf 1335435)) (node (lf 32439015923739) (lf 134155183489060) (lf 32439015923739) (lf 32439015923739)) (lf 68726792429613) (lf 119857706909763)) (node (node (lf 13892968591) (lf 882810541734133802) (lf 13892968591) (lf 13892968591)) (node (lf 13490495621) (lf 1098981670956531768) (lf 13490495621) (lf 13490495621)) (lf 16712130803) (lf 1080966176089964602)) (node (node (lf 103914386186381) (lf 765688906225369100) (lf 103914386186381) (lf 103914386186381)) (lf 1513271052682723344) (lf 2105595) (lf 8043681215233716191248)) (node (node (lf 33538124898317) (lf 990895282047123476) (lf 33538124898317) (lf 33538124898317)) (lf 876645) (lf 3309875) (lf 1135039055815114776))) (node (node (node (lf 2617434119) (lf 8855419053356566134862) (lf 2617434119) (lf 2617434119)) (node (lf 35738222026797) (lf 103361072824358) (lf 35738222026797) (lf 35738222026797)) (lf 7584210991) (lf 95668450738200)) (node (node (lf 12013707411) (lf 891820491177246788) (lf 12013707411) (lf 12013707411)) (node (lf 598087) (lf 129757136912440) (lf 598087) (lf 598087)) (lf 140754200477940) (lf 113260637093966)) (node (node (lf 516111) (lf 1062926485121597452) (lf 516111) (lf 516111)) (lf 1761367) (lf 17249050817) (lf 85764859985944)) (node (node (lf 16040452239) (lf 1062970468271489044) (lf 16040452239) (lf 16040452239)) (lf 1925315) (lf 3260741) (lf 837769590141796396))) (node (node (node (lf 5033271307) (lf 909832137485139980) (lf 5033271307) (lf 5033271307)) (node (lf 12953559197) (lf 120957688021034) (lf 12953559197) (lf 12953559197)) (lf 17248952557) (lf 927831143905607708)) (node (node (lf 3691192343) (lf 134153237332072) (lf 3691192343) (lf 3691192343)) (node (lf 14698504331) (lf 120958896373820) (lf 14698504331) (lf 14698504331)) (lf 16846250203) (lf 783705503086870544)) (node (node (lf 1335331) (lf 1098999264753647628) (lf 1335331) (lf 1335331)) (lf 991319) (lf 3178773) (lf 136347495268376)) (node (node (lf 12282388627) (lf 93465468026916) (lf 12282388627) (lf 12282388627)) (lf 16443613413) (lf 3195235) (lf 131948912214060)))) (node (node (node (node (lf 90119) (lf 9150512902146787754038) (lf 90119) (lf 90119)) (node (lf 65424633258023) (lf 909830483788398628) (lf 65424633258023) (lf 65424633258023)) (lf 7181262891) (lf 3187075)) (node (node (lf 10537279629) (lf 12818645028) (lf 10537279629) (lf 10537279629)) (node (lf 614467) (lf 8707709977384637136946) (lf 614467) (lf 614467)) (lf 13724918087124272316500) (lf 95668451049518)) (node (node (lf 14698111123) (lf 882782497342259212) (lf 14698111123) (lf 14698111123)) (node (lf 1071978770998051014) (lf 1098993765584797778) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 139104664527069) (lf 1080943082922672144)) (node (node (lf 58827831894059) (lf 990885386442326036) (lf 58827831894059) (lf 58827831894059)) (lf 9224371956933029675162) (lf 3309863) (lf 113255335444504))) (node (node (node (lf 1409392645) (lf 9298276011418640646208) (lf 1409392645) (lf 1409392645)) (node (lf 103916399648939) (lf 801734195516096550) (lf 103916399648939) (lf 103916399648939)) (lf 13429788193594314407980) (lf 89619861700624)) (node (node (lf 9731956877) (lf 882810542271004722) (lf 9731956877) (lf 9731956877)) (node (lf 98531217821732469624815622) (lf 107759119401016) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577880279) (lf 927847087293972544)) (node (node (lf 103914654638221) (lf 990885385905455116) (lf 103914654638221) (lf 103914654638221)) (lf 1089988771729391762) (lf 2105535) (lf 927820693713305616)) (node (node (lf 59927477723173) (lf 990899680093700116) (lf 59927477723173) (lf 59927477723173)) (lf 942187) (lf 3473723) (lf 7084369465202851627036))) (node (node (node (lf 1630343) (lf 1117010363385823316) (lf 1630343) (lf 1630343)) (node (lf 68723570860077) (lf 1062958370958917670) (lf 68723570860077) (lf 68723570860077)) (lf 16175194347) (lf 109964249595928)) (node (node (lf 14161240211) (lf 107764958167108) (lf 14161240211) (lf 14161240211)) (node (lf 7047028805) (lf 990899682778054716) (lf 7047028805) (lf 7047028805)) (lf 17181909236) (lf 117660831105108)) (node (node (lf 1319055) (lf 7453331359479384997900) (lf 1319055) (lf 1319055)) (lf 118211661586583) (lf 1157563659344281792) (lf 1080949679992307736)) (node (node (lf 1433745) (lf 9003074038853966594068) (lf 1433745) (lf 1433745)) (lf 8929278100447367282850) (lf 3211591) (lf 1135007169977434156))) (node (node (node (lf 11476770955) (lf 1098983321835044876) (lf 11476770955) (lf 11476770955)) (node (lf 1135012671898730652) (lf 7748479281151949111338) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 7852679219) (lf 1116982328255512604)) (node (node (lf 14429642899) (lf 6272559594774731063308) (lf 14429642899) (lf 14429642899)) (node (lf 15906463941) (lf 891820485338775620) (lf 15906463941) (lf 15906463941)) (lf 2072701) (lf 900799095143333904)) (node (node (lf 417827) (lf 765693303332306964) (lf 417827) (lf 417827)) (lf 696393) (lf 3375389) (lf 1080959575597105176)) (node (node (lf 102816619585683) (lf 882803388063301668) (lf 102816619585683) (lf 102816619585683)) (lf 1892455) (lf 3228009) (lf 927837186387722286)))) (node (node (node (node (lf 1106053) (lf 864793388674187322) (lf 1106053) (lf 1106053)) (node (lf 1107989974220161174) (lf 1062952873400696868) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15906726059) (lf 3416479)) (node (node (lf 3154239499) (lf 105015977410598) (lf 3154239499) (lf 3154239499)) (node (lf 1663171) (lf 9002920932959310135346) (lf 1663171) (lf 1663171)) (lf 16980549875) (lf 1116992774085738550)) (node (node (lf 1286173) (lf 76972793561100) (lf 1286173) (lf 1286173)) (lf 647241) (lf 9445872513900345131228) (lf 9150404794865009737744)) (node (node (lf 837765199679471754) (lf 945837291111645204) (lf 837765199679471754) (lf 837765199679471754)) (lf 14832853149) (lf 3457325) (lf 131948912214040))) (node (node (node (lf 4630683653) (lf 1080973869248577608) (lf 4630683653) (lf 4630683653)) (node (lf 138001394393259) (lf 1098976173398310950) (lf 138001394393259) (lf 138001394393259)) (lf 16175177963) (lf 927831143100301328)) (node (node (lf 1319057) (lf 105015977410616) (lf 1319057) (lf 1319057)) (node (lf 127008023060679) (lf 108858631045176) (lf 127008023060679) (lf 127008023060679)) (lf 16577650871) (lf 1080969474624847936)) (node (node (lf 121508719730829) (lf 801717706465624076) (lf 121508719730829) (lf 121508719730829)) (lf 5704933397) (lf 2056383) (lf 9298086833846011674640)) (node (node (lf 11068532865973856059404) (lf 7748524305053594992660) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1990885) (lf 3408193) (lf 9297996768450533867548))) (node (node (node (lf 13490069639) (lf 860268902083624972) (lf 13490069639) (lf 13490069639)) (node (lf 68723839311901) (lf 1099008059235991590) (lf 68723839311901) (lf 68723839311901)) (lf 16040943791) (lf 117660831105048)) (node (node (lf 46731190542357) (lf 111063493050442) (lf 46731190542357) (lf 46731190542357)) (node (lf 13490503876) (lf 891816087292264508) (lf 13490503876) (lf 13490503876)) (lf 8255332411) (lf 136352529055828)) (node (node (lf 1564827) (lf 8707709956493916209164) (lf 1564827) (lf 1564827)) (lf 1108007568553951382) (lf 3285391) (lf 100059182366744)) (node (node (lf 1974417) (lf 103358119854116) (lf 1974417) (lf 1974417)) (lf 7047258181) (lf 3195211) (lf 927847081589604396))) (node (node (node (lf 13624369291) (lf 105013293023252) (lf 13624369291) (lf 13624369291)) (node (lf 516143) (lf 882798992432857130) (lf 516143) (lf 516143)) (lf 16577896691) (lf 102265520603180)) (node (node (lf 963870385950048390) (lf 7231790286609372577804) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15906463885) (lf 1062957271447568452) (lf 15906463885) (lf 15906463885)) (lf 1711436586065690684) (lf 981863889643962384)) (node (node (lf 1315106069726666786) (lf 882786895388770324) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 8120868889) (lf 3522845) (lf 100061195714584)) (node (node (lf 16443138197) (lf 1098976173398310948) (lf 16443138197) (lf 16443138197)) (lf 6912794663) (lf 3195245) (lf 7084387493895012302902)))) (node (node (node (node (lf 1138823) (lf 8855337980866691924032) (lf 1138823) (lf 1138823)) (node (lf 66524279136281) (lf 1062958370958917668) (lf 66524279136281) (lf 66524279136281)) (lf 15772246187) (lf 3506559)) (node (node (lf 11745222795) (lf 12818645030) (lf 11745222795) (lf 11745222795)) (node (lf 11953940559313576148996) (lf 891816085010481208) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16980549861) (lf 927843788759089210)) (node (node (lf 1279055281468375052) (lf 846753699786440716) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 925769) (lf 9335178535360133824700) (lf 8855301925681393827856)) (node (node (lf 8633913991695749628042) (lf 1098959680723943444) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1827035) (lf 3162419) (lf 1117010363385823256))) (node (node (node (lf 1613957) (lf 963883575726997582) (lf 1613957) (lf 1613957)) (node (lf 9224227824150620029082) (lf 6979780646) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16980517101) (lf 1080953530431176720)) (node (node (lf 3422740499) (lf 129755190755384) (lf 3422740499) (lf 3422740499)) (node (lf 8486466154191170060422) (lf 1062960569982206008) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 66528306077753) (lf 109964249694280)) (node (node (lf 8117414157133615939724) (lf 891789696731381772) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 7852433477) (lf 1958079) (lf 1134986279256752144)) (node (node (lf 11142328850567594852366) (lf 990907376675209236) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1990887) (lf 3547567) (lf 8855364982673246896156))) (node (node (node (lf 1646737) (lf 860285394758287372) (lf 1646737) (lf 1646737)) (node (lf 139101174472891) (lf 9002812842170206535722) (lf 139101174472891) (lf 139101174472891)) (lf 8855513644349823500462) (lf 89620667007004)) (node (node (lf 10537312403) (lf 14765514856) (lf 10537312403) (lf 10537312403)) (node (lf 14698537163) (lf 8707773033276978577468) (lf 14698537163) (lf 14698537163)) (lf 16980599003) (lf 1135026963804553306)) (node (node (lf 10805813393) (lf 8707754992490189996044) (lf 10805813393) (lf 10805813393)) (lf 5839167561) (lf 3326221) (lf 113254932512792)) (node (node (lf 11289920815357227327522) (lf 846770192460890148) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 7315693605) (lf 3490139) (lf 1080973869248479276))) (node (node (node (lf 24740152582149) (lf 12818104356) (lf 24740152582149) (lf 24740152582149)) (node (lf 1564847) (lf 990907378151604266) (lf 1564847) (lf 1564847)) (lf 16577880275) (lf 113260637044780)) (node (node (lf 3959660571) (lf 666609717644263436) (lf 3959660571) (lf 3959660571)) (node (lf 15906611341) (lf 1098987168515031110) (lf 15906611341) (lf 15906611341)) (lf 139105067245757) (lf 7379400270195359711248)) (node (node (lf 30239724199943) (lf 81370840072212) (lf 30239724199943) (lf 30239724199943)) (lf 1794139) (lf 3178789) (lf 963875879145439256)) (node (node (lf 16376021140) (lf 111055640920100) (lf 16376021140) (lf 16376021140)) (lf 108807751488355205487820872) (lf 3482023) (lf 7600923349557583544374))))) (node (node (node (node (node (lf 155653) (lf 7600959378354602573878) (lf 155653) (lf 155653)) (node (lf 31339772796951) (lf 134148203675684) (lf 31339772796951) (lf 31339772796951)) (lf 1925227) (lf 3309941)) (node (node (lf 9887652997285959254020) (lf 107764957872164) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1153027620231151776) (lf 1098976173398360114) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 2007157) (lf 136350381572140)) (node (node (lf 12550643867) (lf 801717702841630732) (lf 12550643867) (lf 12550643867)) (node (lf 129757137633420) (lf 9003074068540780544074) (lf 129757137633420) (lf 129757137633420)) (lf 141304224719037) (lf 900799095143497744)) (node (node (lf 32438747504683) (lf 1098959680723795988) (lf 32438747504683) (lf 32438747504683)) (lf 120410684874907) (lf 3326245) (lf 963880277192015896))) (node (node (node (lf 1335443) (lf 1135012667535818816) (lf 1335443) (lf 1335443)) (node (lf 94905178124558541550665770) (lf 129749620686884) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 13429788193594314408036) (lf 138549404860483)) (node (node (lf 7600842263877932630150) (lf 120959098241066) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1026930679425286276) (lf 891820483057057848) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16712130791) (lf 1116994973108994106)) (node (node (lf 88521223348365) (lf 6936741460621285212172) (lf 88521223348365) (lf 88521223348365)) (lf 1728595) (lf 2105591) (lf 8855337954478412857360)) (node (node (lf 59927477723179) (lf 846758100785922068) (lf 59927477723179) (lf 59927477723179)) (lf 942181) (lf 3326259) (lf 819740897712635932))) (node (node (node (lf 4765048839) (lf 9150666037728258162766) (lf 4765048839) (lf 4765048839)) (node (lf 35738222026781) (lf 1062952873400696870) (lf 35738222026781) (lf 35738222026781)) (lf 7449960495) (lf 100066497314840)) (node (node (lf 14161191059) (lf 909834889686761540) (lf 14161191059) (lf 14161191059)) (node (lf 7047028807) (lf 134155183489080) (lf 7047028807) (lf 7047028807)) (lf 140754200477940) (lf 1080977171206242382)) (node (node (lf 1288063580033433614) (lf 1098955282677432332) (lf 1288063580033433614) (lf 1288063580033433614)) (lf 5839151175) (lf 17249018097) (lf 819740897712504856)) (node (node (lf 131403384971407) (lf 1098999265290518548) (lf 131403384971407) (lf 131403384971407)) (lf 1925283) (lf 3293509) (lf 864791188308672556))) (node (node (node (lf 5033517067) (lf 945860934504169484) (lf 5033517067) (lf 5033517067)) (node (lf 16980123837) (lf 93465468141610) (lf 16980123837) (lf 16980123837)) (lf 140753663541484) (lf 963859940924637212)) (node (node (lf 5838675991) (lf 1099008064269221996) (lf 5838675991) (lf 5838675991)) (node (lf 129206509461643) (lf 1062970470955843644) (lf 129206509461643) (lf 129206509461643)) (lf 16846250171) (lf 819734300642705424)) (node (node (lf 303139) (lf 1062926485121990668) (lf 303139) (lf 303139)) (lf 712729) (lf 3277077) (lf 138546786959384)) (node (node (lf 16308953267) (lf 1062942977795899428) (lf 16308953267) (lf 16308953267)) (lf 15906676933) (lf 3342691) (lf 136347495596076)))) (node (node (node (node (lf 155655) (lf 1116992771199762486) (lf 155655) (lf 155655)) (node (lf 65424633159703) (lf 945859281344233508) (lf 65424633159703) (lf 65424633159703)) (lf 16040960235) (lf 3219847)) (node (node (lf 10537246853) (lf 129755190755364) (lf 10537246853) (lf 10537246853)) (node (lf 680003) (lf 9002893911361545863218) (lf 680003) (lf 680003)) (lf 13724936101522781798484) (lf 864791194952532022)) (node (node (lf 12550627467) (lf 891789696731217932) (lf 12550627467) (lf 12550627467)) (node (lf 999912930287337614) (lf 129757136912488) (lf 999912930287337614) (lf 999912930287337614)) (lf 139104664527037) (lf 1116971880478507024)) (node (node (lf 90068884532266470469812234) (lf 8707628896098669903892) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 9224371956933029609626) (lf 3162411) (lf 1080977167783411736))) (node (node (node (lf 2483134469) (lf 8855365006862502707272) (lf 2483134469) (lf 2483134469)) (node (lf 103916399648923) (lf 93462246801446) (lf 103916399648923) (lf 103916399648923)) (lf 13429788191944845590572) (lf 819744752043212816)) (node (node (lf 1187983) (lf 120959098306610) (lf 1187983) (lf 1187983)) (node (lf 118211393167559) (lf 1062957271447273528) (lf 118211393167559) (lf 118211393167559)) (lf 16577880247) (lf 105564055699520)) (node (node (lf 103914386137229) (lf 765688909446594572) (lf 103914386137229) (lf 103914386137229)) (lf 1089990970752647314) (lf 2056439) (lf 7896134284241535614992)) (node (node (lf 59926403915789) (lf 882786897804951572) (lf 59926403915789) (lf 59926403915789)) (lf 106994141370981130044981282) (lf 3506491) (lf 9150404801462079504412))) (node (node (node (lf 13355835527) (lf 1135024762163740756) (lf 13355835527) (lf 13355835527)) (node (lf 68723570860061) (lf 1098987168514752550) (lf 68723570860061) (lf 68723570860061)) (lf 16175194343) (lf 10939432984)) (node (node (lf 14161436819) (lf 1062957277017636932) (lf 14161436819) (lf 14161436819)) (node (lf 7047028805) (lf 882808888037507132) (lf 7047028805) (lf 7047028805)) (lf 2056315) (lf 119857706909780)) (node (node (lf 1564833) (lf 7748479264659274694668) (lf 1564833) (lf 1564833)) (lf 135804116066455) (lf 3162371) (lf 1116978477548142616)) (node (node (lf 1974447) (lf 93461307244580) (lf 1974447) (lf 1974447)) (lf 1876069) (lf 3227975) (lf 864793387331960876))) (node (node (node (lf 13624254603) (lf 105013292859412) (lf 13624254603) (lf 13624254603)) (node (lf 1564735) (lf 990895283523518506) (lf 1564735) (lf 1564735)) (lf 7986896947) (lf 1134996726765027356)) (node (node (lf 12282159239) (lf 6567707499954620760076) (lf 12282159239) (lf 12282159239)) (node (lf 13624713357) (lf 990907379896434756) (lf 13624713357) (lf 13624713357)) (lf 68727329366077) (lf 927820693310210064)) (node (node (lf 1400995) (lf 801722100888141844) (lf 1400995) (lf 1400995)) (lf 991317) (lf 3391773) (lf 1116988373152940056)) (node (node (lf 8929061901273685835922) (lf 120958224842788) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 7047274567) (lf 3309929) (lf 963865983540953134)))) (node (node (node (node (lf 1138821) (lf 9298023806540972556346) (lf 1138821) (lf 1138821)) (node (lf 135252682399894) (lf 107759119400996) (lf 135252682399894) (lf 135252682399894)) (lf 16040943819) (lf 3539325)) (node (node (lf 3154239495) (lf 107764957872166) (lf 3154239495) (lf 3154239495)) (node (lf 1728707) (lf 1062947375842918450) (lf 1728707) (lf 1728707)) (lf 139104933028069) (lf 1135007172595253302)) (node (node (lf 33537050976269) (lf 1062926485121433612) (lf 33537050976269) (lf 33537050976269)) (lf 925775) (lf 9445872513900345131196) (lf 837748701165731856)) (node (node (lf 1053944579064422562) (lf 120956211626004) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 139103053766813) (lf 3359023) (lf 136347495596056))) (node (node (node (lf 4630814725) (lf 1117002666804412488) (lf 4630814725) (lf 4630814725)) (node (lf 138001260109995) (lf 103358120001574) (lf 138001260109995) (lf 138001260109995)) (lf 16980484331) (lf 89619862028304)) (node (node (lf 1204243) (lf 107764957872184) (lf 1204243) (lf 1204243)) (node (lf 118210990497927) (lf 1062958370958917688) (lf 118210990497927) (lf 118210990497927)) (lf 9150697582724241866934) (lf 1116998271643877440)) (node (node (lf 6936696433977169445004) (lf 9002812825677532119052) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 64327135158341) (lf 2023663) (lf 963849490866536464)) (node (node (lf 1433647) (lf 9002902902068126203924) (lf 1433647) (lf 1433647)) (lf 1876163) (lf 3440961) (lf 864776895999770652))) (node (node (node (lf 1646727) (lf 105012755988492) (lf 1646727) (lf 1646727)) (node (lf 68723570745373) (lf 801734195918815274) (lf 68723570745373) (lf 68723570745373)) (lf 16040911055) (lf 136350381572120)) (node (node (lf 10182728842672787832836) (lf 120960373481554) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1663051) (lf 8707755018878469062716) (lf 1663051) (lf 1663051)) (lf 8255135803) (lf 138549404860500)) (node (node (lf 1237135) (lf 9002857861673805905932) (lf 1237135) (lf 1237135)) (lf 1108007568553853078) (lf 3293443) (lf 102258474057752)) (node (node (lf 131954281660560) (lf 129749620146212) (lf 131954281660560) (lf 131954281660560)) (lf 7047258149) (lf 3244363) (lf 1116998268757737516))) (node (node (node (lf 13624500363) (lf 882810540257738772) (lf 13624500363) (lf 13624500363)) (node (lf 1581247) (lf 8707746001783609655338) (lf 1581247) (lf 1581247)) (lf 16846332147) (lf 105564055535660)) (node (node (lf 3825410069) (lf 7305577262904345001996) (lf 3825410069) (lf 3825410069)) (node (lf 15906611397) (lf 1098986069003403332) (lf 15906611397) (lf 15906611397)) (lf 1711436585663037500) (lf 1080943082922508304)) (node (node (lf 10773348923200854310916) (lf 891794094777729044) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 991305) (lf 3359007) (lf 1080963973643681816)) (node (node (lf 16443220117) (lf 103358120001572) (lf 16443220117) (lf 16443220117)) (lf 16040911047) (lf 3244397) (lf 837769591886659638)))) (node (node (node (node (lf 1204359) (lf 8855365002464456196160) (lf 1204359) (lf 1204359)) (node (lf 66524816023577) (lf 120960372588580) (lf 66524816023577) (lf 66524816023577)) (lf 9224444023324234301610) (lf 3539327)) (node (node (lf 13892706443) (lf 129755190755366) (lf 13892706443) (lf 13892706443)) (node (lf 97926681115941660810297348) (lf 120958896013368) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1135043461982863588) (lf 102265520816186)) (node (node (lf 86322065875085) (lf 76972793577484) (lf 86322065875085) (lf 86322065875085)) (lf 598033) (lf 9445872510601273245884) (lf 9150449830861283524624)) (node (node (lf 33538124898341) (lf 7231970434992514236436) (lf 33538124898341) (lf 33538124898341)) (lf 1827031) (lf 3195187) (lf 1135024762163740696))) (node (node (node (lf 10000375941) (lf 1080977167783460942) (lf 10000375941) (lf 10000375941)) (node (lf 9224227824150619963546) (lf 129749620293670) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16980484325) (lf 1116982327450206224)) (node (node (lf 5570453523) (lf 882810542942093372) (lf 5570453523) (lf 5570453523)) (node (lf 8486466157489704943750) (lf 1098989367538040888) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8121131065) (lf 963880284506996808)) (node (node (lf 8117414155484147122316) (lf 909804095509299212) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 5704818709) (lf 9445859000902036996286) (lf 8855401004873196158992)) (node (node (lf 11142328850567594819598) (lf 945837292588253204) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1892547) (lf 3178821) (lf 1134992876326518812))) (node (node (node (lf 109960827551876) (lf 105012756152332) (lf 109960827551876) (lf 109960827551876)) (node (lf 12685107357) (lf 846770192461004842) (lf 12685107357) (lf 12685107357)) (lf 1974385) (lf 837759151358033948)) (node (node (lf 10537312389) (lf 129757137592428) (lf 10537312389) (lf 10537312389)) (node (lf 15772278987) (lf 990907379359563836) (lf 15772278987) (lf 15772278987)) (lf 16980598971) (lf 1135043456478969976)) (node (node (lf 12953329821) (lf 909804097522712588) (lf 12953329821) (lf 12953329821)) (lf 8120885333) (lf 3408145) (lf 5637505048)) (node (node (lf 11289920813158002606098) (lf 882798990016725028) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 7852564549) (lf 3318163) (lf 1080977167783411756))) (node (node (node (lf 24740957921293) (lf 105014769303588) (lf 24740957921293) (lf 24740957921293)) (node (lf 1581121) (lf 120957688414250) (lf 1581121) (lf 1581121)) (lf 16577880243) (lf 10939433004)) (node (node (lf 6107144219) (lf 8707529812508821061644) (lf 6107144219) (lf 6107144219)) (node (lf 129757137682628) (lf 9003074066341757288518) (lf 129757137682628) (lf 129757137682628)) (lf 139105067180253) (lf 7600761199080276983824)) (node (node (lf 56628540203047) (lf 1062930883167944724) (lf 56628540203047) (lf 56628540203047)) (lf 1558295504352788506) (lf 3195173) (lf 1080969471201902616)) (node (node (lf 134153036513428) (lf 115454224302116) (lf 134153036513428) (lf 134153036513428)) (lf 13282160193960349040712) (lf 3178869) (lf 864791189650931766))))) (node (node (node (node (node (lf 286725) (lf 8855337975369133785142) (lf 286725) (lf 286725)) (node (lf 31339772698647) (lf 882808885621522468) (lf 31339772698647) (lf 31339772698647)) (lf 7315742795) (lf 3252619)) (node (node (lf 9887652997286160605188) (lf 115461539381284) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 565315) (lf 990895284060389426) (lf 565315) (lf 565315)) (lf 68727597867093) (lf 136352529055788)) (node (node (lf 14698127515) (lf 76969572335628) (lf 14698127515) (lf 14698127515)) (node (lf 1695823) (lf 1098999269451268178) (lf 1695823) (lf 1695823)) (lf 141304224653533) (lf 927820693310373904)) (node (node (lf 25841543503883) (lf 6936741465019331723284) (lf 25841543503883) (lf 25841543503883)) (lf 9224371956933029675210) (lf 3162407) (lf 1080973869248479256))) (node (node (node (lf 7158066364012550996100) (lf 9150666030031676768320) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 94905178124558541550665754) (lf 134148204068900) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 110016824881924623630630956) (lf 89619861536784)) (node (node (lf 1187857) (lf 105014769811498) (lf 1187857) (lf 1187857)) (node (lf 98531217821735768226848834) (lf 945863679390810168) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16712130775) (lf 1135009371618508858)) (node (node (lf 103914654638229) (lf 7231889365801174908940) (lf 103914654638229) (lf 103914654638229)) (lf 120410953375891) (lf 2105583) (lf 9150485859658302554128)) (node (node (lf 59926403964941) (lf 8707709960891962720276) (lf 59926403964941) (lf 59926403964941)) (lf 876647) (lf 3359035) (lf 85767544471580))) (node (node (node (lf 1171591) (lf 9298239990318203011150) (lf 1171591) (lf 1171591)) (node (lf 68723839311931) (lf 1062957271447273510) (lf 68723839311931) (lf 68723839311931)) (lf 7449927727) (lf 102265520603160)) (node (node (lf 14161207443) (lf 945863686705791044) (lf 14161207443) (lf 14161207443)) (node (lf 7047028807) (lf 129749620686904) (lf 7047028807) (lf 7047028807)) (lf 16712122612) (lf 1117005968225271886)) (node (node (lf 1319067) (lf 7231970430594467725324) (lf 1319067) (lf 1319067)) (lf 5839151127) (lf 17249018049) (lf 864776894657298456)) (node (node (lf 1071961176664260750) (lf 1062930883168501780) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1990851) (lf 3342661) (lf 900819985864507436))) (node (node (node (lf 9597722763) (lf 105012756545548) (lf 9597722763) (lf 9597722763)) (node (lf 139101174472861) (lf 1062942977796014122) (lf 139101174472861) (lf 139101174472861)) (lf 1990771) (lf 981874339434151964)) (node (node (lf 5838921751) (lf 666609713080860684) (lf 5838921751) (lf 5838921751)) (node (lf 8634058124478159274122) (lf 1062952873401057340) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16846119099) (lf 837748699420622864)) (node (node (lf 319523) (lf 1098955282677825548) (lf 319523) (lf 319523)) (lf 5839069209) (lf 3326229) (lf 864786790262095896)) (node (node (lf 12550824083) (lf 97860293378084) (lf 12550824083) (lf 12550824083)) (lf 16443547845) (lf 3178857) (lf 7084369475098456277038)))) (node (node (node (node (lf 155659) (lf 1135007169977679926) (lf 155659) (lf 155659)) (node (lf 104465887019158) (lf 120958896013348) (lf 104465887019158) (lf 104465887019158)) (lf 16846266603) (lf 3375485)) (node (node (lf 702640716170477700) (lf 134153237332004) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1614019) (lf 9002902918560800620594) (lf 1614019) (lf 1614019)) (lf 139104933028083) (lf 900819991971561526)) (node (node (lf 14698111115) (lf 945832893064970252) (lf 14698111115) (lf 14698111115)) (node (lf 1071978770998050958) (lf 134155183489128) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 139104664395965) (lf 783705505637187600)) (node (node (lf 102816082649227) (lf 9002776801278559600660) (lf 102816082649227) (lf 102816082649227)) (lf 9224371956382669815962) (lf 3244331) (lf 1117005965339246616))) (node (node (node (lf 4630618117) (lf 9150512912042392404040) (lf 4630618117) (lf 4630618117)) (node (lf 138001394393267) (lf 846770192460890150) (lf 138001394393267) (lf 138001394393267)) (lf 13429788193594314358828) (lf 837759150552727568)) (node (node (lf 1187981) (lf 105015306682418) (lf 1187981) (lf 1187981)) (node (lf 127007486189767) (lf 1098986069003108408) (lf 127007486189767) (lf 127007486189767)) (lf 16577781975) (lf 963875884313002048)) (node (node (lf 121506572181645) (lf 8707628891700623392780) (lf 121506572181645) (lf 121506572181645)) (lf 5704933445) (lf 2056431) (lf 8855364976076177129488)) (node (node (lf 59927477723149) (lf 8707745989688981749780) (lf 59927477723149) (lf 59927477723149)) (lf 1892581) (lf 3350935) (lf 7084387479601361141788))) (node (node (node (lf 13355901063) (lf 1117024657037197396) (lf 13355901063) (lf 13355901063)) (node (lf 35738221912093) (lf 111057654333478) (lf 35738221912093) (lf 35738221912093)) (lf 16175194319) (lf 13086916632)) (node (node (lf 7748434236364146507923) (lf 1098986074036666436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 860233) (lf 8707746011679214305340) (lf 860233) (lf 860233)) (lf 8389615707) (lf 131952334995540)) (node (node (lf 1269911) (lf 990895281510252556) (lf 1269911) (lf 1269911)) (lf 1108007568553951430) (lf 3187075) (lf 1134992876326060056)) (node (node (lf 1581201) (lf 97859890626596) (lf 1581201) (lf 1581201)) (lf 7315726437) (lf 3342663) (lf 1135009369000722476))) (node (node (node (lf 11476787339) (lf 860280997248581652) (lf 11476787339) (lf 11476787339)) (node (lf 532543) (lf 846770195413827626) (lf 532543) (lf 532543)) (lf 8255332403) (lf 100066497314860)) (node (node (lf 14429642887) (lf 666609714423037964) (lf 14429642887) (lf 14429642887)) (node (lf 15906611403) (lf 9002956971651933814852) (lf 15906611403) (lf 15906611403)) (lf 14020088513050675347516) (lf 79170474541072)) (node (node (lf 1466531) (lf 81367618846740) (lf 1466531) (lf 1466531)) (lf 696345) (lf 3473693) (lf 837769590141796376)) (node (node (lf 12685041813) (lf 97863514603556) (lf 12685041813) (lf 12685041813)) (lf 7047274535) (lf 3342697) (lf 1080959575597416494)))) (node (node (node (node (lf 1204357) (lf 1135009369000935482) (lf 1204357) (lf 1204357)) (node (lf 35737953558553) (lf 1062957271447273508) (lf 35737953558553) (lf 35737953558553)) (lf 16040943787) (lf 3359103)) (node (node (lf 5301985295) (lf 111063492804646) (lf 5301985295) (lf 5301985295)) (node (lf 1613893) (lf 1098976173398753330) (lf 1613893) (lf 1613893)) (lf 16980582645) (lf 864793393975787578)) (node (node (lf 10478020865789331144716) (lf 765688905285812236) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 647185) (lf 9445872513900345000124) (lf 7379562399781945344016)) (node (node (lf 1053937981793255562) (lf 81370840236052) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 16980353181) (lf 3457327) (lf 138546787287064))) (node (node (node (lf 1155205) (lf 9150548940839411433544) (lf 1155205) (lf 1155205)) (node (lf 7010609527555859234970) (lf 107756703383590) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 139104396091621) (lf 963859940119330832)) (node (node (lf 3422724115) (lf 14765514808) (lf 3422724115) (lf 3422724115)) (node (lf 127008023109831) (lf 120959835652152) (lf 127008023109831) (lf 127008023109831)) (lf 2039929) (lf 1135012670153392192)) (node (node (lf 8117288054694580748428) (lf 846753699786588172) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 46734814781461) (lf 2023647) (lf 1080943082922999824)) (node (node (lf 25841409253391) (lf 909808495569223700) (lf 25841409253391) (lf 25841409253391)) (lf 1876131) (lf 3473729) (lf 9150449837458353291292))) (node (node (node (lf 1187973) (lf 105012756004876) (lf 1187973) (lf 1187973)) (node (lf 12953559227) (lf 6936777505910978658346) (lf 12953559227) (lf 12953559227)) (lf 16040911023) (lf 136352529055768)) (node (node (lf 10182981044251920580612) (lf 115461539561554) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12175328513094792527882) (lf 7748542341442337062972) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16980599027) (lf 1117010366271782998)) (node (node (lf 1564823) (lf 882782499758440460) (lf 1564823) (lf 1564823)) (lf 9076798001593970114710) (lf 3244301) (lf 105557411594264)) (node (node (lf 32439284424723) (lf 801734195516096548) (lf 32439284424723) (lf 32439284424723)) (lf 7852630117) (lf 3244369) (lf 1135012667535654956))) (node (node (node (lf 7453250302387237781643) (lf 120959098060820) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564859) (lf 8707755008982864412714) (lf 1564859) (lf 1564859)) (lf 16443662547) (lf 109962102112300)) (node (node (lf 1261038683667218452) (lf 7453151215494289850380) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 14832672909) (lf 9003074065242245660740) (lf 14832672909) (lf 14832672909)) (lf 139105067245805) (lf 1116971880478343184)) (node (node (lf 1315106069256880132) (lf 945837291111481364) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 598041) (lf 3408159) (lf 927847081589604376)) (node (node (lf 12617924756) (lf 107756703383588) (lf 12617924756) (lf 12617924756)) (lf 16577781959) (lf 3342701) (lf 9150422830154240180278)))) (node (node (node (node (lf 1335431) (lf 9150512907644345892928) (lf 1335431) (lf 1335431)) (node (lf 1531963) (lf 14764802084) (lf 1531963) (lf 1531963)) (lf 1941613) (lf 89619861889040)) (node (node (lf 11745222791) (lf 105014769418282) (lf 11745222791) (lf 11745222791)) (node (lf 11953940565910645915652) (lf 103361072824376) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2023543) (lf 963872585778118714)) (node (node (lf 103914386186389) (lf 1062926485121449996) (lf 103914386186389) (lf 103914386186389)) (lf 7583899665) (lf 1007727) (lf 7600959357463881646096)) (node (node (lf 24741897609229) (lf 7305757411287486660628) (lf 24741897609229) (lf 24741897609229)) (lf 1827023) (lf 3227955) (lf 1080983764853276696))) (node (node (node (lf 13221601413) (lf 1117005965339295822) (lf 13221601413) (lf 13221601413)) (node (lf 9224227823600260169882) (lf 891816085010481190) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1135039063399416036) (lf 1134996725959720976)) (node (node (lf 10134659219) (lf 105015977771068) (lf 10134659219) (lf 10134659219)) (node (lf 1646665) (lf 1098993765584617528) (lf 1646665) (lf 1646665)) (lf 8121032761) (lf 981894680869027912)) (node (node (lf 8117414157133615890572) (lf 120955674755084) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 7852433429) (lf 17249050873) (lf 9150666003643397701648)) (node (node (lf 11745452175) (lf 8707809040083765051412) (lf 11745452175) (lf 11745452175)) (lf 1892515) (lf 3195205) (lf 819750793317302316))) (node (node (node (lf 1138699) (lf 860290892316508172) (lf 1138699) (lf 1138699)) (node (lf 16980091067) (lf 882798990016839722) (lf 16980091067) (lf 16980091067)) (lf 7584194665) (lf 864780749122306076)) (node (node (lf 85771907383428) (lf 134155184103540) (lf 85771907383428) (lf 85771907383428)) (node (lf 13893197963) (lf 945859282820808764) (lf 13893197963) (lf 13893197963)) (lf 16846315739) (lf 702640708586242064)) (node (node (lf 12953329809) (lf 990907376138338316) (lf 12953329809) (lf 12953329809)) (lf 5839167513) (lf 3457297) (lf 117653515894808)) (node (node (lf 11289920815357025861650) (lf 891806189405683748) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 7852564517) (lf 3514795) (lf 1117005965339246636))) (node (node (node (lf 24740957888517) (lf 105015306240036) (lf 24740957888517) (lf 24740957888517)) (node (lf 175926223028284) (lf 1062970469747884074) (lf 175926223028284) (lf 175926223028284)) (lf 16846315731) (lf 117658683621420)) (node (node (lf 6107389979) (lf 9002677717688710758412) (lf 6107389979) (lf 6107389979)) (node (lf 120959836651660) (lf 120959835897930) (lf 120959836651660) (lf 120959836651660)) (lf 139105067180221) (lf 8855139796094808195088)) (node (node (lf 10847144912193109418018) (lf 1098959680723779604) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1558312547387064346) (lf 3227941) (lf 1135012667535654936)) (node (node (lf 16376103060) (lf 14764408868) (lf 16376103060) (lf 16376103060)) (lf 13282196222757368004680) (lf 3195253) (lf 8855301946572114755638))))))
set_option maxRecDepth 524288 in
private def p17847 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e521bfc5af01fa133c0a2834706fd2f1e21d8464978b0ab41694bc38a322f062978464977f2c7c08c85710b712ef65c8829c820704040818b1c974b03ec5d24bbb8202040c0134ba5849a2e925dcc10702752ede23b8b7896df04145b74bb58a4a14b428c4bb3895614f223ec47d0a792ec622481ba96db05745b64baf87fe2eb62a8857c975715ec23585789753094c58f4ba781f62e9626882289747104c0ca4ba187ce18325cfcb1f173b13cc2fc85b2973706141144b99820e2d2a5cbc5510be52e5621d8606972705dc5c8c5850b8d2e3e5928214971b139c1c74b8985aa0c0a2bbc56d0aed18562b98614970b03fc26a822896ff03fc1c041eb83d6083a577caef163d2dc6083838c96af03f4267838096970b6c1c64b4987b606b40bc8b5308592cf616d830e8287134427981430c1e16540dd4b37855a0c32577c5610b71187604c8b3c8c3703ec08c461989b60e320dec4490379185e267837e8c270c1418082db0731184603780751669182e023804902b1178e0a285e28c0f113c2324603855a0d521ebc4f107ae13ca2fdc03d169113664d48aee827f136409f45e984e62dc219cc1650671177e14485e88bbb0f7c5a545db82ca2d5a16bc037166d07660b581d882e305940b841bb84e606ea0c6c16903190a9e14482a685570a24155418382ce060a0bfc16702fd06060b38180837b09cc0de428b85160b5a112c271044905de0b2817682e705940b941df82d6077a0edc16b03b50a6e143829a85330a1c14c429f850e0a7a154c289055105162ef81448ae3177c2b845af8bbe176a2b0c5df0ac116162d785848ab716bc2ad45a58b5e1692008c5dd002115662ee85588b2f17ec2cb45938bf6164a2fcc6130c21176630985d88b53184c2d445918c2616422f0c6190bc1155630c85548b4f18642d345e58bf2180a2ebc6070bad175630385d48aaf181c2ab45798c1615e22a6c60b0a99148630e85208bc7186c29045e18c2e14821d6c5e3075915e62f083ac8aeb17941d641458af205122aac575028900462aa80108a9b1534008422984e208a216cc28b05b12dee0b68b8896ef09dc5c242a5851e0a925bac27516e92dae0b68b7e968309dc5bb4b3f852a2dea265c40b167d0e7e1438b4082f30f6c0bc422784e2089a1cdc2890995071e13d81c6832705b40c9419782da065a0cac16d03290e1e1cd838685cf0a4c173430d873e0c32185c39f06150c461cf8310842309e4108421584f20852194c295065108fe13b823e847309dc11c423784ee08da0ccc16d03310aee14882ba86af0e741ab4355873a0d521a9c39d06a5083e13c820e842709e410941ed82de07b20cdc16d03350af614882bc85730a4415c432d852a0cb21a7c39d069d0d461ce8350850b09d41424b3d889e2c8a1c7c39b071d0e2e1cd838a87130e6c1c4438d87360e32524c16d16d518261ce8b3c8ba309e42e8456383ba158c06c45698c1215a22bbc577028916ee2dd8985067a29225c5c03305392e260df806f032d027e04f809b004d0a76143829c970f2e0c23249a986620cfc19d89a886570a5419545bb867e0cec4c145738b7615ca5c2c4dd04710a9601d82a49707113422583ca95df26c41998aee9703149429685128657120c066832a96ff0a4c20d83ca96fb00f4215423b84ee08ea5bdc0c5065907760b581dc96f30a54062832a96ef137411d4add86662b7209fc541027d2dd62a1828496e70a541954b71812206f211ec27704792dbe13b84dd04792db6082813a96d7106c03a819896d30f4c1ff445388ae114c1e54b6782d201840c64b658a5a148c2644b3f82d201940c645c58bba171219cc0b900620ce459f856501ad159e2d785668a6314bc29882ad06152d8e2a1851884ff09bc128827e96c30a1c1ec829a96bf0f5c276842c8ac7166c2b14b5d89ae14fc29e459b8c16166a50cca1907be0f6c57b4a19942e0f5c50c428184de0a023cbc35906ca1e5a5adc5b10b2b18642ca456d8c2615b226bc4d909ae0f2a5acc4db072a1462187c39f01460c3a113c4d501fe089a09fc44b0a7904f609e8147027d2d5e1ea817689970fcc02282aa884f117c21344c7899614942634b558a82144a5a9c5f50afd2d46288826a82f3059401681ad02f12d3e22f8b4d880e10a25a5c165033a05e25a4c08f023a04940ac4b478b8217d630385f4966f04ac59b4b458b0605d22e8c4b301e2084a2dec5d10c1616f25a1c12f01bd2d061ee803306820a7a59fc3df02f12cf625980f106a515962c0842f8bf21592215c06b011d0e8e21783a308552cee203842c96730e9c1fe4b378162023a598c0c1017e0562003c3ef000e0ffc2c3cb310b0d0c3e22c830e8a3b06944f0451b8a36148c28e4b35873e0c3a2e4c60b0ba1153e2a785c8800f001c00083ef03012cce2e48b318c16179a2c6c60b0b192cbe2e585d28013002400085e987da0aa22d0c3ff0aa315442f445538aa616822e5c5510b95183614782a48b131624306859c965b18342c44b2b8c16161a2cfc59f0b1f181c2c74b2987de0ffa2afc5fb0abd2c9e07580ef004d2c9607680e9004d2c8e1cd82db061d050e0a1814109a208a42798b218b4e18643074b1f84de09fa58ec05100ae009a58dc07d01512c661b7836d06b21e6a58bc149029e04ea58ac2cf159905d60b28174962714ac29181050475) (ReplayFast.packedGroup 6 0x1fcc3ea87c5030a21f206bc4b7053e00f443f88270406035c4478335110e22240628b4281af222409780d703ea220c217822110fa066c2e1c3b10ac70f0424e442f84ee09e413a87f30ff2094c3d440d784ee09e428788830faa035c43e429f90da0d044478889053e143c0fb429f84ee09d461281f681af08843b740b590fe209c1018855016a0e941ec83dd111a223c623887d04ee09d406b82211106143413581f5022621b405b80330ac5035e13b82790fe902d643f88270406215413b827904ea035c436829f0ffa1fd410e880d016a07d424b8883048e203a05ac87f104e080c01e888f03f211ac245812d0bfa037c2cd80b503b90a7e413820304f21dca06bc87f016e00cc07a80d7085e170c14f456782fe12361d481dc831709dc13c8c1b031617744428855110e123444781f308f207c443681ed11b20cdc00b80210ace02bc04745678ace05340a982fb0271159e43688830faa21f44468409034a00cc13b8275053e171c2e085670bea036421682530c030934409448d831622142ee8855091a30c4436803304ee09e40f680b51836221c19a84690c02122c1cf85c70ace035c46a88808c033144302448d891a223417d8888891b0f040cd887d0812306c443833508d2311443681ef110613b40d2848d0c0217d45af4c459836221c19a846918a2181424684eb04ee09d427688831197309444448c387de232a2eec18b110a0f4c445418b986a17740c588c3188a21e4627803502ee160c628c5c5073d313e60d88d7066e00d413b827911c611e40f68017003a05dc2c185c5053a0afc02e4c4d881210a2622c8c3015e219a46cc0b511b1235613c827510f7086c10e87fc8bbb230c465418b91861774465417d82fa062c2bc45dd806a07cc60d85dd10ca21ac19a887a8bbb07bc61883c1018607cc60d803d11aa066c47185dd168622922eec8bf006a30cc2ee419b84ee09ec0cd48d5807a311401e833516862352622cb4311bd230e46180350bb6160c2e28c44989700d42ed85830b8a0b2c14e4c338b06171414f48c390c2230c2ed8173006221d43ea81ef1865230e430857d0aa200dc41383ef18960ff415f80af058a230c025805c98971174624c27b04ea02bc0ea4c4784ee09ec209819a988b0b2c14d4c4396a610a2620c3ed08be0b141fe4c3f90c2067c4514c13897e0ffa469c409080e229c60988d2981314ec2958c0890c721646098862972f0f3c1f682c508be0ff45cb8428965f2cbc1454c3d88ee2dca380c2170e0130ee0bb8b9197220a6a46cc0b904ee09e460d81ed08f2236261cc06100c6228c60988c4986f086c10e87c4986b30d41ea83d3110930d646583e1111530ce451819d117930c613b8279185f030c0f64bbd977a05da616c1f11179066e035819a985701840404c298aa20ff2609c27704f62ebe20d807503350eb61d683fe97272eb41fe489d881215e244dc3d5175e176a44cc3df02ed1b9637282190dd1225e16882a4904f209c44c4895806a0f8443dcb93053d215e2c28176905b10a42fb858502e5209e413887b105a225417a82e905ee227444b885707b6304c016817900c60c662bd85830afe17242ac85f50516020418c8428905b209c43d83e1006a05d42c185c5105a0a6a449c5830ab20212448c04b0575205e1228253102d20b6165889a904f21ec13b8275104e20b444988910342067c44e8857184f1444612c13304d5308e099827704ea3086287826a983f12e419f848a8fcf09343e6476784f209ec13a87e704361d9a416c87b0faa30544164c1d88ee127260dc27704f23066066848303d9305e10d877e9827102460988908b3f000c002818d0b3e077a413c87b0356067460b47ff904e086c3ff47d584ee09ec60847c98faa085c3e44c17913a224460ac27704f62e8a609c27704f61014203819b00ea225a608c06b0325303e1f382a4981b00c406b8c0b8aca05da604c465180f09ec13a81d4980b14ac29c84c2905b22740d688568e4b11dc59f427184e213442f0471f8e4a0c8418a871e8e4b1c9418b882c931300d4018898888fb120423e4c0189a213ca5d3c03102e1056e045815b0275211612a8185174d07f624281fc906f2c9401381e3042520be422831b062a20ba3c4c789158e12f45884789897212fc564437598021e541b5878881970dd41bb80ca8f37108427a437586ea20dc1bc878486eb0d8c1b2878881970dd41b0879a818f032c063815898070ddc1b7883498030dd41b6878297ff00e406f4bfd820a097409a4bfb820a08f25fcc83f062e1ce2422c839062621125fbc15d16e91cc6398873f062e2112398c321062a1cc25fac45901460c425c2c243030a2e125f9c30f0146116452481c68b5316a458f4bf1830a090c26a80ff04532c7c11485a98b5216ca5f7c1d504cf05741338b7497ab2f5414d4bed8826065a5adcb5b03752dbe1308b6e96ff13545bf4593830a090c0d985930b6e2c7a5f5c105168115a601b808e81ef15a407b4be9899e13ca5f3c03900b92f96074820e97c703c41aa4143830a050a5f0c2e3021e0e325efc2db0a46149c5eec38d02a22cd230ac61502312f6e2b885ac97b300f40474bd782a20e321d6c5510759156e2ad85c697ab0ffc5e9c5510b7d2f4601c860b004d2f3e1278bbe979b0fdc15d4bcb8a822f2621d8bc29697136c5a54b958a82)) (q (ReplayFast.packedGroup 6 0x125c2624c938a6a149c264837498df0de41b68c848ff3067c3fc4ba596ee31bc5a047ad867617f23a6c7ad042e1d32022c04503052c865908ba499230b2c1e9887e8e3b0334196471383c2317411d4711806e0172372c7130dca087410d87108e271c7437b82170e25311e5d681728e8b1d1c10c87448f030c6c3c04811821a311a3bac77504321df23ffc8110ffd323e39780ca98db0a546364c8d80d2019c0ac4c8b807e023a644c417032d321e0388158990b0d8c3c84c83804a0f241964c8183c231744094c7f82da05bc3588c410d2d2c865908c0098fb105c0ca4781862a1e0263dc55305a531e633c867707951c1e18e870698ef007c15c445b87760f0422d4c6f821a065a3f2cc6f0fca1d8a456c16b115931d6156834e98e7103421f4c7182de08425c8c45517211f4601e80de8f8f1f4410b87c6852b0a54148834e8f9330dc3e44c6f86da1f943ae46878d0a1a1c1e54c6d964e0d52635c39107191c1e38383130e09317e1aa8c5f069d31a60378196844b13441124395872a2dc2633c22b0329319629385350985318e19083150e0d318612b81ed03f5204610e82171021317e075832c98bb053c109461b8492186a1c3c38d070e042c5b94c5b87da226a424c365109131660fd81e704d51f961b783790fc9315e196835298ab03c410a4c2b803a017243fc03510fd06061f981808bb317642d947f9805a1fe46154083805a1fe4041461581fa18545f44c53845607ea628c03102e9148629081188aeb14bc29385748b8f0d042e34c4f871e0e62625c22b04d5311e0848b1c986701a461945138722144a622cc030f420dbc4274c41822208fa61dc3171039300e1bc836d0f250dd6601837490df004c4374c338246023a611c0151845309e10c8752984b08c40cc40878042023a041c0870006020a3eec3170fb9308e00d805c83bf02dc0ef4c2190020a6a456c28d1159223e1e9888e905b0f6c416418d831606323e7c02d0f9d307e057856891bf0f8c46f47fd87de1ff2605c3cf18812cee1ec8b3a969f0f3c5a74c0386f2300a5f1c3e117c503b6076821496970e445a54b9987262e625f1c03505352f5633d83130ced2ef6082823e97630b7c04e830c8e5f12cc5f1471f8e5e1c7a20ac41505cd1cbe18e831b06261cba5c9c3930659194e1fa82b8809b01340ac400f904e22e445388af033a0884101800e831b063443046518ca2194c1e546d786ca1b5a5c8c45107952da623c849c96cf01ac0cc44c18a7e13025adc15d05092d1607e811881b300c406c4b43825a2df241ec3e30826237a39bc83d062e1cda472cb9302ed237e286843e91bb01ac05788d9825a2f6246ac03102ed17062e085f50849232e01a8bbc916f01ac0cb48b1806a30ea452c0351722176a14cc8a5053122762f383fa82d305a41e7889c915b02f4238819a9153074c21f45738042005406f45218ae61482452cbd316d1223e1668bd48f530c2443b455b8ab602122f8c3090be217243d4488987de0ff22ffc413033116862d085fe910f104c21f487f972205d243bc04507e60aa22eac5d50f5121ce03a841b05cd21c6287839890df006c047486d8f160c543c94865812e2ec242cc09708922d6a429c4cf173d11be23784d103bd204e12f8b40901f1514264480197a60ff23fec2cd07a6304a18cc3d1183d0606022818080c7018c20383188ff315645a247f78a6a11923e7c1ad0f9d1fd626d83868fe70f540ba47cf879e31045d681748f53018c203828a8b4b10240d38b668b3f137428a4575893614522a9c04b0579003e2a983a502e615ec2c6859b001d154e0ed859f0aa616040b8418d831a216a2b3c56702ed06360c681f510bd06362ba803507c205d42bd858d0b36063443185c91656209c42e82030b4a07741d583a908ce11c40c1886500162cfc1bd82d88b4b209c006818307de219a0c6c82704421694007c1db03b20eac007818c8c0b0f8401a8176885b09dc13a8c26826710b409986048b130f7c235817703ba159e2cd857a82ff159c2bd8177074a0e840ee858902fd159e595859b0acd1dbe45588270ecf080c45a460590c2062c455876710ea09dc13a833f119e1814464476790ea209c13c88b504061d9a099c42d016a062c41382790266216c429885d04060cf43b3c0f50ee5109e5d485550b6104ce13b8275112a04cc4388341115a18144584133912a1d9c099887911b60d0461188e282670cf443b813310e6209c1f783e1006a080c0bb857b1656166c0c1800d03ba11ac41383e1006a05dc2bf85f5048209dc13c827504d6109c287850d116e237410181a10f861f143d28223177d109e13a827704d613ac46f851111ca068420484268ecf1f5413b827510de0d0445288a90c0b04cc61045fd87c2312a06ccc0b01b117761f0803502e9171e1f08035186605d22d2c20310b915d60ce81ab10b23054434442d831607da14fc409085902d60c58885016a22020cdc1df0b4a15d206bc2530f9d02d642a80b50336035c13b82751195066e06b887f104e080c13b827904ea220c3ea887d04421fcc3fc82510f85035e06b887f104e080c13b827904ea066c44181f703f2125c3fb8801048a222409787ac8337066c44382690b8e07d414f45c783f610be01e8335818a037a0cdc335111e143c44440d790fe209c10180d7043a1d9c13c827504ee) (ReplayFast.packedGroup 6 0xa4a244c4890ef10b961728b348ecf0f844654763862e1e323aac09919f51d4e2358d168ea30fbc6094671836a060220dc0750836065a2f5c27904ea05f22f1c39d1765167623e81ec845b08b40f6456b8ffe1e822b3c0390bd5155607e8bbe89a7151c5ad44898912073c377448983a20c843c94467832601bc643442d892e131a0b3c3db02cd0ce64af8a7b033e2872146c3d502e506360c6885484db24540ce892e84470bfc665830483c706bc48341b78e3a1c940fc417d8ec632820bdc3e107aa2aaa0b3c02d022b06b45c640d582da071a05dc1e3041d010e4938a75142e067c4ac4005800a221468f859d117a21843ea88a30342233421688c8800b0014442882704da09e413d80d5115604543df804310c204cc3ea80d11146088411181b7117a07d409688cf0f4a0f7c2358173022e15ec2b5859b0aaa02ec0ee4043910a00b40b8857b1656010c00681150ace209a021c57b0b3622140168c3904f20454338827b0f7e03544558005104e059c13681dd0a9a0e94269846d012a010c0be817b114505f6442802d04ee292460a88c500c623320bdc2230372178a08ac76f01ab0014442882702ce09dc13c827b04ea30640c588c7005a0a3406a887503de30c40f988b5117a119c1e088cf032a0f7c0b888a30af616042f2811502f605f43e0417b848e0864244411584f209d43e28247091230dc3a940d584f209dc60c88c7110a062c13a80b9186a22d40bd87c901aa0ce408a8c2d119d05ee13c817b04ea1f14002852b0a72130c0f88497117a091c3e5417b84f209dc60c88c7051a2214413818b005a30e405c816704f609d40b8857b0a9a05ec3e088b5042e1d42002c00504ee1d9c13a87cd116a085c3aa4767904e16740c587671155001613b82790f8616740c58133000a22aa2cec88500f206b461f8c1511990016002827904ee1f0c68f88bd110a209c0fa81d9119e16742c48b2d0002159e4618182800b09e413b87c31a3e22f42b380051155159e13b8279183207bc46380b910e900164428005016e21d40fa88cf07be159c6734d1f910a06ac0ce88cd182a228a68ec02b022a021268dc3db188605e23b1c27d0ec5346605787109a2f0fbc10183ff0bce2cac2cd8183001a07722dec5bd17c52d0612d8b409a2b129c1a74d1384f6115c29e4d1188ae0752681c10f1a05343e26f82930719343638e86089a030ab46804d098222138c1958d089a170444684c4e70475180e25386029a0f0b2c4584cf3876e0f2424e42b788aa0adc188429385260f8c6794d0599c211dc239815706a53356293852519a9340e08580269a030d441a781550a6a0c4267fc2af08aa0c4267ec30b061a14d40aa835697af0c2c186852f17ad2e36031817889c704445c644df89be138c1e54cfb889e2cd267cc099062133de020860c99eb006401280de99e710441e54cf188c214f2677c44f19db15142324ceb803a037a44ec54f11392d7e0d58b5e99d300e419a4ce788d6076a672c06700da2cd22f5c0c5004d175e2eb85ea8c23113c3088bec99c709a428d4ce188ea11cc29e4cdf84aa01f408c4cdd81b6037404f41bd84862c7a04bc0970379336e25284a307952d9e2098b6699b3151c6694cd7894e3356156860302aa0c425f9cbf303a9334e1318b5a99a30ab45fa4ccf894e0d52666c0dd011a04f2665c41105cd33261fb853c997b0c0c17f856587ca183206ac03102ee159406a4aef95de02a22b1c3e30ac610fa63bc477065119e61df8c768cef19dc33c8026996b11e40f64ca7875e0ee421f461584aa01f430a474d881e10fa114c243030a110c3a681bb028208a23a6c5950b622c7a160c74d15560b045594c9d87c232d2217c12f085d315620f8ca6872b136c1ca4beb896631520cdc26117d505ae0b5819a990b07dc28681fa963306b44ec484b9632321442546d7993a1b5c32a4c9d86f20d8c3284c8586f232123f0c92519391d763ae83650fc127761ac836f0ebd249e49381ad034e2772493c9270342242a492ccbd12491b4651286d112c932f60d781a50356240a492c83f12120684492483f835a32f2360c3150d81194e02586528f170c5441f83790f15136626c89a9067a0cbc4e04cc794920bfa662c3e5054922c61f088b09987330c65f484990921e4c1ac879890930dbc4244a61880e10245304cc393b2069c48347d98fb60c543ec4cc1835224ba65fca031286067c5334cbd834e06bc4ed4cbb8f021e1a65cc333160d26ee19f8331137532660ff8c9903f132de1ea8b1081b30cdc06c4cb587b20f4c5124cb387aa0f6c1f08af28b7b16f41454cb186361a0a657c49b195d15d629785270a2a15d4657c4931705309e1228c26992b016c64a83748c9b2c64326477184321dc2368c19f1505193632686d08e3b120c38e4cad87b605da655c3e10ff132a60fb850f03f5329e1ec8a18994b297c0d089f69947126c1f44ca18f921d5a613c0fb177d1fee10d87fa8ec71f246138762954b2b1c0d68a008e9b0b2c1628aa48e8b1d143a64c9f92a206b45084c9d92a629c40cf8a128c9b0de43264c9b87b61fe23a2c21d0e8921fe1ea87f8900f0f8443f4805900e0c544024c998186037a40ec05b06e9206640e831b062a206240ec81b06262072322c21d04321912649c05b1925325629385351929212e42583650f29325e1f7889a992b))) (q (q (ReplayFast.packedGroup 6 0x3645bb838104521a921c0c16f02da03645bb83790c8d0a460e8823781b22da413381b2845303640b7849703f1082e32285b50d25057e0af8b7483fb10ec06c41b986421a0a0d9c0d5036a07520c3c16d19822792097c43b03a903de31883170d5503660dc865501ee03540da816d03660364097841f08422494351808b0c5e0c5c18e869b0d32193c303869f084e0d8c352412f81aa03dc0fe818703122ecc0dc80d90d2e06cc1488655025e283c572819f129e2b8c17c82f301162b2c56c862f05960c5c2de41fd976606e406c869703660a4432a816d14da04be1c988530d4103660d982910caa03dc06a83b7078a05b40c28c0113b629b406c8a71087e0bd422e8a6907c229bc1f782cb10022f8a06cc16d0522035407b818513b605bc52b81130caa0f240128925084604bc4c380b705ee2e4c53480d914d506ce0dc82910caa03dc5d980d5004605b400c81b30cbe197426882290cd207f4464892483fb13445cf41b3841606e4148865501ee2ecc06a81b30d2e061407d88450b5a16ac2d385710b2e183c66f88cb0c621acc30e8236836706e4148865501ee03540b68ba90b7216c42d985710b2a169c2c88845036607f40d389250342046c50782f70d3a0cf450341fd81ee035432a8ba90b6216cc2d388450bf216e42b881b905220e045de81fc87030a4407b83b7078a05b40e9843f015e1f820d9c20b03720a4407b80d5076e0f140b68a6d10ca1a6c1c08a71036610fc30e8bbc870306e432a80f7004605b400c8421124a1a8c04782f10ea9082e5d980f7052206e410580d50cbe199c32e85a91709082e0dc82910caa03dc5d980d502da082c35886a1030a2c8461381ad13b5082e0dc82910caa03dc5d980d5099e03f41058697030a21142d685ab0b4e15c42d785970c1e337c1c088cb0c620b543598755046f2194355420b81fa0a4432a80f702da2efc41f8852837305bc0b68237020a13cc03c820b0372195411c84cd0ca20a445cf81d30aa913ce339820b81ee06e432a816f02da08dc11c84cd020a0a440118019011e2c7c4928b9c837305bc0b6823701f2041461082910caa03dc5d980d504e6008c00c868d0cbe06e4318808f00fa152448d8209126106e65d9816f02da30843468239099a0a4407b86730416304c148865501ee2ecc0b681b914e210840e986b283732ecc06a82910caa03dc139816f0372074c359842109e62a2c27a860e841705bc0b68237020a01e45d9865f18421a3407c8239099a0a4406a827305f62a1c5368a41041606e42904673852203dc1db83c502da22a43f042918caa03dc5d9816f02da094412a8aed0522197a32ac0f7176605bc0b686b70caa090c12786a7052219b232ac16f02da035407b8655030a1a9c11b81050dad19565d986b702de05b45178a5714ba080c34a8c2d0dba087432c45e9899a133c2688c7e841b16c42ca85b904e602442f4820d028916d610b82190ca903de5d986890ce619d40b781f703f203443208cf3124e2c7c33785b5042e038c07b46738cea05bc0b6867304a608dc082865a89eb082c2f041fd82de046c27a80d103f919ce3398674985b05bc4934c2182de05b411c82370a5a3172609ca2f13a606845224c0181aa05b40c2824b145d2ece0b781f9176633ca5e3c52502920a125dcc15d17712ef632e807d0c5d2ece66c8b6982de1b5e67a81f68c8705bc2e883c9076e0f141df89270dad035632181cb16d2035418b81cd0c7529ee0b780e10412083c33740d581aa073436248b5916a214c53d463586da18d25c3c541178d2da632180d5165b0c8418a86328db305bc0b68bbc8ce7091c3394555965a19a42aa86d8965b2cb433685550db52cb6210865b0aaa1a02576c6750d6e092c34b4aeb8d061acc12186a294f718e4328862e8d17091c58f40d58146116406a46438d160dbc32148e587de0f5447248c983a6023a328c1110ca11f2e0b7816d04be2dda369c52d0a4a095c464823a8d9708ec11b8419116d1af61478545170d1aee25283f88caf0cec1988aec8ca305bc0b684e7047d193e66a86068c9714bc28b44278a8e15140ea426f84de03f42134577895208522a4c0910aee337a1e3c25916b50f0e25484c2877b14b428b43b5883e11921b8c54919a5051e0a3823c86bf094c2aa435b8f960cec1978abe852b0b3c575428f852a0a3c1af864b06b6193a1afc35f06ce1aea14ac2950d960f1c1da83c3077a19441b8828f0d790dfe137837f0b722ea214aca7b052a195c1b786d294f70de41b6864e94eb133c278495f80fa2efa493c4a904210fce59580448523041411b428f851e0a44169404587e60112467c4c30a5a1452466c24b0285232e2108c009193051c1424295894e0a52463c51d15ca29b40d08a0e8a3b231c28e8a20918f06740d58a7e8da70de41b288c70da6129c36548c786ca0a5436548c5839a065a080c10101b604e2461cc5303fd22f61778b348967126426343f7842a0fdc2598890916b091c60048ab87ee129c4484653889e194a451c40d081e14f2442c53f099121d624c83e88fbb1f74385486188ee0cb242ac5350a4e1322172c09d05c91f366598c9d142e0f3c50a4495891e12541e5459f8a86167a3e5caa706622aba3e2c02f05351f0e25383528f8326b419f8af48f7f2da40fb47a587a60fbc6104779940212e4502476f88ee) (ReplayFast.packedGroup 6 0x3dc06a818504e605bc0b680970c5a03845158a55040e0512070c0d504e605b40a28209040a28b204bc025011601ec31f82690c521f2c31780fb0c5603dc06a827302de083c0708144804b0094045826501aa025c0da8b9503a9009603d808b004a1a9c328825d0cda1a2406a809116361b6c33680fd0d1201f404582410aba15b408c402580f61a2404b808b01c603e407d80ff0cda1b6c13186b7004a157c2db81bc804b035404880a90792009400c807905b62e641c980e71979038e06a809101ee0354139816f028a0384071820f0d2903de06a8185011609042cc85ad0376147c5cd40e381c6196203dc07b01ee03540da81d501ee18ec315842101aa110c045824104ae050c31740f78c56074431880970116090413f85b30bf218d431e85450c0e107c45a407b811601ec13181d10116095c06a81b9064219a4351807d108a2f6c30d40e782d60e2203dc1b3012e039c03d839305b62f7c0838b990712133407b831d031103de04b808b048203dc5cf418987920094354816b8a622dca03dc44f01aa0244045824104e601ec33a85e90d62097434b80ff173616b42d7814516fe185c18e82d5068e1aa418582ad0d5d01ee045816b0d02188c12e831d0d421afc03d8cd50a8a19320b5c08b04822c7c2d985f90b62169c2dc844f01aa0244139885314ea107c12e831d02d633b40c48b8501fe089c342814514f612f425c8a3a83131a941b1864f0d3d05ae012801f0046006433b83810d31039e04b844f09d6022c120826b0ca2039c32f866710a6107c18e866119da193c33583630cc9039e04584eb04d61944120816f02da039c26685e9099e08fc34080f912bd039e04584eb04d6194406a827302d601f40c486b101fa0c7430a86430802152420f868d01ce193c3574189811609040b7816d173e257c20f80f9047e148c303416b811613ac135865101aa02441208025003e008c00c86750d022e7c20f831d06fe19dc327867e81ef107c30340bd89b6144a04bc26f036609bc07b808b012e1f2c13480bd0cc61aac34d867b01f601f45e7409784de03dc045809704ba05ac18b86c882d702f434d816b0a8a1b1c1b686c282d703dc33d86ab0c4201ee06a818501221a2c2d88595037611142238441011609042d382250b6617e42c884d102c6119420f8593036213bc03d83df1756226205ec31701ed025e13780f70116090406a8273079205bc0128023003202f4331865f0cda112458f85b10b6609ac047820d0b2a17e410f8651012e2194333832d0312133c5f485e107ae069c0d083f1120a22b448740bd84de03dc04580d5079205bc012802302da00641da862504d6023c10686590daa037c10f865100fa034c19688eb11f223a447688e711f6062405e847107de0f540b543b581ee09bc0458241076a194424f85b9163e03dc13780d5012219d435880fd19be15bc2af8b1a893f158406a8091163608321dac26b011509be07b8b2d062e074436240f781ee2cb40e8863a81ef127c07b863f0c662cb431d862b0c6209bc31786d90a4614bc318808b04822c7c2d985f9076a22d224fc63101ee18fc319808b04820354314862b04d6194458f86390b620d7c349885281ef022c132863301ee127c3e5862e893f18ac137c08b048203540c28859163d0836045826b0ca2035404882730d02196c344867b0cea133c07e8ba9089209bc2d880e10bc2127c10682150cdd1a4e2ca81a710c91a464ee875c8d1f0e4c04482e305fd0136027804c892b148c5e044038142009a200c08b048219845df86a88743100c1d0840087eb0fd4664428f851e12522b3c28f0acd1a1e1478d0e89bf0a3c26f4683851e340a33ec28f177519ce1478cda8cbb0a3c66e4655851e32ba2bac28f0ae9191e147881082070a3c0814645851e2e3a30ec28f172116f6147883688a70a3c22945b5851e2f422d5c28f170516a61478b5c89af0a3c26b4597851e2c922aac28f164d14861478b1c804f0a3c01343cb851e0f2a28ec2cb0f8913d636086b889e706840d6891689ab24040d389cc894328c40cf891e884f05b466144238716088a1dfc4a7101d0e0606a86a917e21afa148c2910d390b9604c88bc845b0e7468240c9819208b211bc4db18d502ee07480ba84531144172409f851e06d406a809e83fb09f43a24187857e1c1a06cc33f1971022e06c8187011503961cb8bc881170e040728b6901aa09cc1e483b7078a0efc11b81fd0116108c21386750d0619bc2218b1f0b62056c083868109aa17842508228884f03541c0818502da03940b78a57145e022c11b805b14ba080c348831b0d1d108e5b4839701b10a4606a86cd0d5a2fc433e408b846e2da40458b6901b205bc1cb8b17041d07f60e78236830f15040fe8b69072e2f0a072cb6901ca022c07282910846073c0c3442381b203940b7816d16ee1a6418d81d30d45061e148842301b205bc0b68b7701aa061412181870d5210ec18d8aea88470a4406c83c9076e0f141df8bd518f22e54658429180b60392114c2290d0d061e0b68925030d0a0604c8b3481cb0e0421182910486109c07f80d5012209cc0b782290c821a1410e82810b72051407180e50cde174433f442787020a44121823701b215045b4843b16b21a02148c291046e19d45b480d902da10ec1cb851c88470a441c08631048618aa1c0c16f02da)) (q (ReplayFast.packedGroup 6 0x145a2d8c5b10b15165613c85948cf7317c4254629805e18a233bc02d006223ca336cbaf0601094e29f8252848f1ec43de82470f6919ae4428ca68cd30ecc21f466785260bfa332c7bb062e1bfa255c49d183a12aa331c61d062113862b985fe888f052409a434d8596111a029c01b00a508e60e9834c822f120c08b41eb89c208e2074c0e903d508962a1822480ff01fc0e980108cc3016402a805b0022009a32fc1ad1a3516f663885bc8aeb022c2ba409787de025a29ec53d1355196e32d899106662a9a2dbc33b0b6d196e197833d132503260fd80c903fd192623c864886d70dac07d465998e21912255c4ab069d08e60f482388ca315541a9464d894e22122c5c58b02c5192623b80ce84a719cc0a184f702c50916129875681af091406b464389ba174228cc52f0a3118fe06d80dd004d094e3b282530e85106633e84188c7b112c226802518c910562328607082914c615982b50a6118ee48881a313c118e60d4819d1255165e0a780770b2d18be60a862e8c6f0cac26c46359166227c0ce88808c6729b44a7819f141d18c61f1849c831b0634099462f9106217c0cf88a08c5b05ac06f40f3836203ca308c61117da18ae00d82bc852b0b2416182948c5300cc47344af895e0fe22bcc4af0af1189e1cc82228b4304b42d046258a5614ec232462394ba27d40d08aa0894312844ea46218a4a1fda30fc26b03c208fa30dc0350f49185e0d081ad125916860f785a084db1f8413681a303522792305c1ad035e282220cc10904d50b9e1d783bb093901ce039868305cd102e51e8ab515760196205806506122cbc3d4424b94ce0674550424988320652121c24904861ebc12587b88bf706a44a145e9835606b449b45e3835a2ab22f0c913034e278a2eaccbf0baa069c58c45d5920e06844914243848609443d94249849e095412488148ba3150428a45878b0e0112240c48103f11736020856480e301c461243e18042064a1eec3dd07c2315451444e5847e138427245b78a7a27122dac1e104d516c629c815706a908c611882068b5b104403b45a98a1a0f8c2d3c209087d168e2738c408a6f0b0429b88b9059600121e2c54704250ede1e283b7087d168611f826a8b3b0b7c59a43c38a8e0f0a2ccc3870651165625681628b2727e418489fa8b23103c27083ca8b17178c25783ca828b051424483651041122e245882a8af30acc1fc414586de05122b7c28f18c9139627283ca8ad70c543954561818e2dca2afc4b9128115365fa88728a930de439c453d867a0cfc5784537841a0ae2256c4b1095a0f2a298c4df071b1a0c1c64529878207b2268c4d11281147e20983ca846308c40ac44ef84aa1dfa1a6cc9518e5013e027834c80df01bc05244c5898a12fc25e8ae889a30b2c49c44cf94be0b2c53244cd8a8a00940a144c5954612e454f449f89760f443a9447d88fa14b4442448d80d61b2c0c9406980d2023a245cc17100511062208950830b061421f447d892e14fc28a413982a2052c09c447b8a5a148c2614471864e0e62233c54f0b92041c2bc40f381e605620c2c6730309112628081ba888f0f4c40087c4888b252c1848948888312ec4aa4427901e131c1f186728163030c01340ab816202ac0ac4401989607ea105c20b0d6a192410d868c87e30c6c1f84171912605c21fac7ff0eea15aa1f9c81f042e202a1f8c31310110f5e1ef88d4876b15541a843a5835a101c68d439d873a0e944ad819f14ed0e960d081ad12510e764868a1b034e277a1c4c9e11222069c5104109821a042401343818aa20e821a6c34d17990dfe2298347813e071a0c4c3d11651014e0248053008e0622154c0b302b109ce5f5832a84df0f745c54227823a0562112c4dd04b6145a109c4a7099103de1ed8172809b03dc026420d81ee0fd2049c0f70125082607b88a2840f03dc233420581ee16720ebc0f71a2506f607b8c8c837703dc67041b981ee11f2063c0f7018d06ce07b85b4836303dc305418981ee17ea09fc0f7027d061607b85a882d703dc598416381ee14f20acc0f702b105161ac877a828719cc262412f87a21684245411788f6084a083c3ab07520a2c00582a881ff1ea418485d50b9903ee1ac836f0f0903e641883650f0503de294839d0a6e039e264884a81c706b440340e187e615ea068c3450735025e018889a812b14d4293845508a20094262409388c633c203fc43308720f2a03dc435087a19ca012c49909220f2a00cc0190ed20de43f8401986da0dbc3b640118116090403d80250c7e099431880110b722c7a008c0d5012e024c04a8025011601ec31f82690c521f2c31780fb0c5606140118019011e187c120816f02c605b42b880d100fe00440eb862d0ba230b431b862706d218f203fc02500f618fc045862b04ca03543e5862f030a06d40b7816d13ae07540d6843b14b100460b1802500f618fc045862b04d218a40b6816f0482187c0118019011e03543e5862f030a03ec04b80950126034403f80110b46162c2a6857b01c2038c0bb83a503ba039c65f82031461039e012808b00f618fc13280d5036a04ba071c025011601ec31f82650c5603543e5862f030a06d40b6812f13c903860b6841f035a27342138203091a060a068c9031242045c0688031016e32142a6892f0af632b204bc025011601ec31f82690c521f2c31780fb0c56) (ReplayFast.packedGroup 6 0x172042c0610b1e155c2fa85a5010a093414f477590ae173a3b8c54108c9128e2a284a28dab1de425f84bd144d130e22f82cb0da9128e26184650946129403f47438f4e0dbc3a144df85b60bfc5ee84550542137a2f1c9f70bc624e23b6c09506211d96180841b0ba91d6647588fd0342239a314c6770c5105b60b680768e8b001442e88811956227a1f8c1d30d12206410b83f11009146629385188e0b1f6c1908704819f054406744c18fca130434846c5994e221c36247378a1213fc21a858a86270c4c42044e583a620bc1bc8688876f329c1f283b7110e1392368c6d11619130625384c08e671f9c3eb4719836a035435d8191004918de31b81fa80e701cc18046fd98c207fa1eec3dd14311b4650f81a114f91b3e1f38cf68d8b022c3ac46b583e2139234cc6f106ad08262968523041114a6115852918cd185e0d789128bc31b442f086170da1100e0bb8cad0d31033e0aa80cf08051a3620d826c8af311342bc4687855a1a8a325c719064230ea052c067014918ee04387d0896312c40eb45b18ee21dda243c68d090e12b21a7c6f1069e16c203bc077199d167e25f888e8b2f1494399455b8ab61f122b5c7bf03fd14de1ea8c4707fd147e2b986c501bd0fce32583f28323026c0c8441784b6167a0e2c417038902c60b780b082db05b428f42258022074c3674129857e14da06ec3e30d0d030e06182a31932030c06e82f9002204a411244ad8e6e0c842b5412984ce1804094422581860f9406e866505d60be409e80db162e0a8c0ea8347110e0ef41ca81b706a6212a061c0dd002207fc0fc80c3095a09d411286010b2e04a431d459780aa1ad2256c1d50c7603740ff81f90186004466684ad0b2e06dc34786608b2f037432b878b188912b622c813b85621672094ccd302ba2db4292813b01f5037631d812903fe07e406182fb0022334c06e852700aa16743f28731098a12b42af81a90ef112b625f84bd12ce06a4513412983aa01640948397193104a60fc81ff05de0c3c13d82fb05ea0044653860118f604a464c448b8b2e12b20fec48b03f904ee666864501da022409d4065956e2ac453180651471192e10e87fa85630ac43a7463998c61f72112cb750292150c13a82250c960ef431c463b80b2326231cc215040918ce31c863b0c6501de0a7815500ed19963258c7286ff199419086fd0cc907a60f4837e8e1b167415e4171805a05c233ec6e506420fd2094c12901b62fac32e81ed0e1a063c3a2413b8cfa04ea3b1c413174a2e8a0e2c1c518d1070e0e181d48c7318e4319475d89760622070c0e102e51bc629286f08ab700bc2ad42af855e0fe23acc59104791d5e56284b915811156157845506150aee59a830d08aa0aea3aac483019a100c3a9c61d16690ed606283b488ff005c615429987a60a621a7c47f069d1d3e20183108e37030c33047018d061c022cec0270806167238cc7190e351d1e0f386608e8b03742aa81208e8304842fd4719862a0c8438c4403813a100a325c5270c951cce29383f8877b14941de46fd862a1bf2395c0611a390486094812102b11c3609080dd02b201de03b85548a2f135c28b47078c12212a32bc65715e20cbc583437f83ce0dfa381c7390642213a378c52d0a6a14e42c542c985920012313c32106b20dbc37844238c4e108c177838e8dab1b54214470189be0e3a37fc5410aea1192376c4bd097e259a36ec1cd116d0e8e00288b1016903de1d18b5301ed021e00b8086846331a411844ef89de1b743a344ef849e13ba315c2290c5515be40682171045112e0e98011089611342b7463d8c7a119236dc6db0dc11b76128874e8db71c0438146d98f8e1d62240c48101f51b5e20486c6843701f40fec1fd0f561d1c10d87b68dab2d1c14d459782aa165a245c255049e122a366c7030e1a087437046cb856616442c546c9839a106a311cca51559092e55488b113fd069612581a50c4517061ec85c116c11b1e1ed8c4302e903ee0fc8c2f03fd03e607d80f88d8b02940b546c3957212e455e46c1954a25020c8c191038d09ce1398991067e2aba35fc45f074112b625682148d6f116435b46b9816e0762027c211009e083a35bc0a3038d1ad601e80ab01b6022401346b3869e2f1c1a846a582c6083425a45fb802633aa254c4ad0421051e2098547050a12a40a38204834b06940d589d884e70cec19e899a817f09cc60c40ab8fa215cc06080bf01562f62125c24b1405078e0f186a50bf6280a2f4c531167d078e35285e903c51ac603682fc8abf157c4a246af855a212a356c07f19d91aae03586a983823222353c07d16891a9649b89f5035a2a82351c61d061516de0038c968a7b16dc29e469f835225921c2cc9f15cd0e0e1c1838505fd19a616782c912ae28540d68af28c030f0433442478d3e091c30088248d430b2458a469f902e091a34ec69d16160ccc4e4469d86620cfc4de468d8d1a0c5419087328d370d641b7879c8d330f7c588426d924a09b234bcb11035a259a34ac7971099105620a830086fb03f41be4693855e0b741e54447829e111a342c683071d04ae34283210ec5048e095812302b11a363a08317108d0d2e1a582d28d1714e429584c884130f8c10484f7087d0a3e14783988d1332ec3c083130f191a1637a83150dd912a613c84a9041119de01a86768d0314fc0a1467f8a7e)))) (q (q (q (ReplayFast.packedGroup 6 0x216006800f1116055c13b814d04f609d4042816d114e01840cf817111b6044c5a84085800a00bc006800f1116090441388e10eee06b42e388e303e222bc05b85dd0d8e2d242bd859b08de22e427882030c1e05fc0ee81d9088611b4138400d801a02b40068881000a021419688ba810b0034440800f000a055c0a6827b02da227c0cf8c90801b0014006802f104e0fbc2cf400d904e0fbc002818b031a02d409980350bb603742bd886b10b62cac101800c801f021460a800f000a22e44408635006a1fcc2c185c506ae02b609980dd10b9003e61a8085000a09dc0a6815304ea02b445f88a71116067401a81750af6166c0078c1b11ae062c03c85eb11b630140f9850b10f204d419b8246801f229c41388af001e080c11083ab03b502b60b480a7000a02b4602818d104e0fbc603845d069902b60c88085083e09e413a81f9031a02b40be4191810a107c13c8275031602b4345817c82d3021420f8169015a00140c8827904ea1b6a0c8c27904ea016c16586d882d306340c581f8815b01e40c880ac810b02140b48079050e06444464287835e06b44414169816a04cc06e885f035621a2042c827010a0fbc0028287058e062c0c680b5026600d43f980dd0af615fc435885f10b621a42fa84ed08d62cec0b48862858f00140178085058e22343f985830b8a0d5e1e9851c858f0214002827704f60b1c2028409032a21f4196c2cb01c50b1e002802f010a0f4c2614085800a09dc13d88bf11c21ddc1ec888b006a06ac0ba857f0bea2d7c471818d00f2021433688a6831b063406e8132832306a431788c08307292420d8d0b0a9900362c4800d030504a61f682c707fd008e2868128803f008c0c84013803e004a029c0dd00a50c4e14b8628811f00f40478227824a037411342b184ee1b2a0a3c40f028d07a60b781e88027004c15842c182de1d52055c0dd015509162778244853f014464a82e48463131c1ba418596ce331a0b6c413182a08c2094cc15089211e40e08762815b09b431780b5034621f2039c68d0601014602d831300a201cc07780af0ef613943ba81d3014e015c0e781cb07e202b409482c109ea131c3268d1507c6329c300876f02d904a615c864d194d02b63b283010fb2106c1d184d1099e21fc1fa4051815e1dec272877503a6016c05382750a5614cc60283f100a2063445c8745025222043bf8c15117501ce05680b3015e1dec27287750626074c02d829f00a2015c0e781cb07e20d5c063838300e60b0419684f50fb20eec1e083b308b606143b240738cf20ae41dc864d194e01ca1abc05b03a60c4c3ba84e500ae014425383570cf20ae41dc866b00e51dee5f5831289cb016c272477580b60dd402d8689981e131a1b3c4b30c190c4e02d81d30d1203e41b3831b06251bae37583210f0d1a66190881a8b97267429dc2cb1349119e5f381fe88170f8c21f40d183f6230c60c406380c626c420580d10a75018e34c8063139601e44e482cf0ee9018e23389b912fe00b44e483d5035a018c3f9446785d22712205c1d308ce102c4d8446788ba1dec4bf846713910a9e1f685cb0aa20a9c1b183fa8a771dec4bf89c90a7602bc47f877f0eea272a3bfc45f035a1f6a3bdc2cb13911de61ea845f1672197a3bac97f11fe1dd420588b113611dd64bf89c9014e072c43f898f11862e8a312c3d50c491a6647f80af081514ee4bf89c90816341c4d844678c362612205c0d1139225fc1ea8165064626d414483ed058a102c47f82f905da272c4dc840718160c2423385e6881727244da803b12fe1f3c2b289ca81a30afc29d89b105a226d434c85e70a9e2cac4cd89850736034402283430816270234cc9c90a7626c416889b507da25fc15f83d507fe12fc4cd46258eea1ea229dc2bf116225fa205c32b0406013a1d1c9f705962802164c337112904de0a8814b026d0aa62aa8698845b102c53340dd81ba3122073c1570a72212c1ba82d106a9037603c862501ba0be40c540dd8c4a1f5406e853302a609d415481f881bb0b24073805b180e00440ab853b0a56054c29c822d0af20d4c392842f01ba3022164c6cf05921b3c03c83a28eef234c47040e78a5614e407341c58616071418645d78bae06b40d5891a8c8f1a0c19645d7948a06a448f45a590aa094a2abc45f14010fd653289411402326c56343b78886108446641918796114c0c843af943a0ccc4bc434187b6067c01680850afe05d2154c43b0b41063e0108015031e0d1a137c34104dd013e0278a9705520b2c1628a8d151e0c8e01d8322855327cc1548035005a2a3449a855713e60aa40168935006a2a34014804f14662a5c1f783d508be0ff42f3854f06462a3c3d482ed15250c8e02582d100b90aa65428a33152e0fbc4f9824d897e226a027ca33152e27cc1ea804f151e0b1412685db0af6160c2be80af0a9e17142a889350f521f146058a93151a0bac54c424d93e600b40578934809f09340278a8c849b27cc6838a96809f2a5c19182bf03a6029c05781cb039e24d4542824d009e0fd40be820b08be0aa454c864710260eda126c9f3152e0f54632824d08361fe452d4323814e28cc54b83ef13e60f54025889705a20ebc1f282b915320c1c22f83fd0bae0c8a2c7c1b50835155e17c8a98855327cc0d6819f15322e8c52d429f815a0aa2126c04b00760a941d782b90502) (ReplayFast.packedGroup 6 0xa320c8c2d9098e215404082d100b60bd417b82e919da0c2c0c88393088e333c63b8189066612b20c8c2f50102025c16c82d110aa0ba418582f519da016c1d181a482ef064421f40e180b62b74256409785b20b4402d803b00aa0a8404b83bb01c205dc173834d0a6a14641c8867a869b12bc425428d895a0dfc069812a82ef03842cb83bb011613140ff81f9193202c45ad8bb102ee16ac39841778b2e11941a640e190aa1aea04bc097080605dc5088a9f15ce290c5698a8907b6080c0704177857e05dc50989f513a628244f483cf0ea2080c2c34177857e0a3451f817714690a3615f83ef051a14dc2be84bf0aa22a846058a9a880707cc26387e4812f0a84045808103fe07dc23c83cb06f61f9415f84b710aa33b404b83a381ea04aa0c4c18912990dee16e86a2869b0d3431c409793ea2a7c04b8a3485b3303c11841b780f22e220c4cae115be2b445068ad7035a0e8a001c00312a904be4a88937057e04bc168894902ef12fc1f68536825f0afc40389468007254448489370f5a251c24281ff07a211040978331129e253417a82e9036e254c4a5837b080e0b3c22f83a10bce17bc2e4858505b2000c0bb412f92a2242449b87ad128e12140fc84c70882100c48d83ef031204bc2f384690a9e2534195883506860b441cd894888070b3c4a84385870a100c34f8a24880706ac30b43a981ea303210dc50d0022086c5ba814b058e0c420abc4f702ad094e166875117a6094a14fc14902aa2c5c0024143864220e2049c0930a22022c283850b086a10f40a183a9053e030a1fcc37f0c72093c32543a98a16141c21a8511011610f40a18374812710c421b8511011613f404986f10752212a093c5510bea2ce4214411f823e049c0a941a7834e1d644be819f13190fd60d086d687e705e45d6877887e306ec280816d04e10f5e65386010ccd0ef64c589790342270a1b9c4ad06e61cc21a3c08708560d1a1d3c4f309410e0e1de8991070623bc17b8994870725bc1c18999132e0f3c22f81790cbe15f41d38c29059e265a0abc50102ad0ef61de896e870725bc1c18991077b22c4165899687070bd44ca401b80362312103c7df0eb608743e9400f862e003a081c207087a10d408184970d0209a40454207872e040c24b820682b733e4028410382060e5c1348ccd02b603b42de8089162e0852105c4610ae9056e5da83830779040e13380e504d2082c1cb83d703aa040c0ad43d784ce03940e5867c81cb150413480e4875310c421343a38be22d3a1caca8112c6067c5114319898e1e520ecc4b900620f5c44d85810752179418c4049808e01240ec408f98460a745f38047011d0b5e0e980110b39058e61180370e2230cc16b8162869f0d3c1e541a583c60694102c06b0ad105be258801e827309a424d847902de04e42d5877082730e5c5fb813903e604f209cc08d176a125c23c813905da0e5430682d10cf504e60ea808d011214645da849708f205bc17e81f30c8a04e41d18a49040a0f2c16e867d034a18e21d1c16f16de079c5b5802700960fe206ac0d50a1a142c0ad808b0205035627b85010706143404983a309ee14041c1815707c6124c06a43a396b607521c1c4970a1a022c1f184350de2212a03dc07b02ad0d860e980110b550d3667c821a81ab06d406a8452866f070463e432d8a0a13ec0ab42c78926126c30e4085810a0c74382429d80922f9a143cac308be2b0213dc661112109e60e98011043109de23a809284eb09945b1427187c6140421a818d0795094e16683d30539089e0248047044d04b609680aa848f01ec442424386ee0d843c84221892a2d5210dcbf503a90866219842680331da400c83650fd9006610c870f063a1fa400c82190e1e0c8418b87ef0fd6113c66b42198396016c3f481d306361fba0c1c18304d9036606c89bb00c5083610d86e4834f1d640d381ad12d508262ed8402840f2e04442420588ae071a002c0050c59077e00285a483bb001439b41db800a147a0ecc0050e8104860028120838b00143524147800a051a0dec0050b4d06ee0028208837300142b04123800a048a0d9c0050b5106c6002858a8323001412940f3800a03ca0c6c0050419024e002809283170014103417f800a08120b8c005037905b600281ba82d700140dc40c7800a031a0b4c0050365058e00281b0827f001409f4159800a05aa0abc00502c5054e0028158829b09b431c40fd81fa2f3a026c005023a18fc092804c826b0e64178868481af090c3a180d70e6504ce249849b0795039e349875281bb0cec19e8062816f087c0ef40b58d6a09aa056cbf508360712040c9a512e202b44ce8081134e117c4d182e905ee26841d288f0815b14ec4b889810102269c4d2845f0c35029e0d08c4c810b1c1418d870a810325c404082bf010a22c44ce408581020afc4b8808511e200b44d282d105d6267c4d08625130102066628080810b0be4040c5cb134a25c41ea88a513390186030887b0ee6086424440618ade1e52007c3f30b621e3a002c0050a5614e426480e6801b012c5f34005801a001409980dd10cd0016007800d1116021443c88b9000a23840d681f5180a17aa002c00d104e021443c88b9001e07bc4578203000a222c302857b16560114468804b0b0617142ac802f186a055c0a6827b02da229c030819f0f8a020415f80a717cd)) (q (ReplayFast.packedGroup 6 0x279c015804f0b9a27ac165802e80f300ac0fd407780ee0e244f540778056013c4f382bf005f0f441c08905005e0a6c2df85510eba273a015c02b07022412015c02b05ea27ac1ab85bf0aa20b2c1e989e70ea2273a015c3a3005625b403c83e300fe0bfc36780410ac6221c3a681f513ae0a7c4f480770f86068c34843a387c601fc208843e805700ac1c489e713d60cf403d89ce80ff01fc1c4c2f513d901fe1c0890508c611844f389eb07a60d5c16585bf0aa211741d083fd09760fac027816d00fd0e0617d89ec86ef1bec38b872901da1c8a146c3df05190d9619989b3067e2be2199c3330662018a06ec0dd0f810d365f5832b17ca2dca1a2c1fb11860f8429443438d361a5211ac4a1074e1352083c3e5093a041c2b140c5818a17a45b9407781161c945db8d0b17c214c42ff80768013073c00440b1815e02c2119c235046607e2189c05b01850c360f184bf07090c2600882c707e2086a173c1ff03f6095c60c42e187060ccc19f8abe85b3136400442858e620de4095427d87820b74343422f805a2e320a4c25f0c8503a6074866080130b6438480090e7609f42448095095a0c6c390814904ae1c541db83650032334439a41498a8e0a140a4860306ca1cd2004c265092e004423e847b087a08bc00442d98642025604a879284eb136c13a4225855a0b6c5eb4095988a21241bb8833044a025402d84ac812b025466b42d78436094a13bc2ad04ed0426084823c857714fc46742198a8e0862102c0af040901260248be6855f0ec41e084110d45085e33a866f042e1902155c31d06361bd2153c3ef07da29320a9c153018e191a01acb11059e28a401a8969005a2c443c48c9714a500d601a82a7015e294c514828d16222b243a885e705da153c58287a906462bf2153c2cf162100d65888af7059a28a401a83dd053616fc2a88a530ffa2b22146c3db196d0a26045851684f31f8c1b7876084ef0b4c129c3e505d60c3c185825318e609940ea425398ca030a117c0930cc9089e3cc879d08421d7a10cc6730991077637a86f90dc21b9c1db86e281db2ea42ec8b56807f00fc0768069047d033606681f683b70ee4315402180420ed20d2cc65094500961c48025034206b4495419f85be0c020c8c1d30022151413c863c8313113c16b40a787b6029a0c1c4a50991033e18980ce8273035409c4013803a004a0b2c2c5054d051e2fd81da828710340a3413d887a0772097c26b045e07ea092c1430e4d041e239827681ff155c50140ed80d6322a007c00f0dc9039e19e8382816300dc1028b43044e049203dc3d304a500964b0819f14fd003620b81f31681002629f807a800b131c004800500b600442598025012a19cc1574009800a015400080290452198405880c103ea2d9411d845107820ee402d80090d5a2fca004c45107820ec402d80110a8e0a140a580e7062100160008005001202845f34009802200343b64005800200a404c800910aa131c0258b3503ea03b4059800481db022c16f863e801302640048491093207d4045866281c302543a7400998ca33e2000c313019e04f4263802900020bd402d83e710aa2d9400482d101c20044175830b01da041c07f83af068a1cd418b883a820f11dc2cc40ed877e1934443807680030c4c067813d098e0f9c00480ed05a203841f6805b00220afc00084b7020e04bc1e7845f08ee0fec35e85e70a9e0aac1a188488013002409ec3130d12033a004c031005a0c4c0678001096e0afc02d82d1002223d442a84c711f60fb41f383d507fe179c2a782ab00120d0c1a2830911f223dc23b8c7705c21aec1e5412f800203b407f810701c20d141e7845f07da2274155412985a22242083c915005625f207fc9770056243a076c97b0056244a070c90d005625d2067c677121600ac4b94081813203b402b8beb0cb20b7c15d405380a21c7a001c00305b20bd416882eb05f20afc0298951121224dc4a4894b12360f543d48b330ea1014e15f8ae3141e00b454e84bf192e316c51f400381020b6416882bf019e038407f8053121224dc0b28003097e04bc08381f30305041e4a48c0b0bce17242a783ed05120f3c4a58445080e041c1d64097870217ca029c08105b2014c17b803b00b6025c463812581162df4035811d024a02c4013848d037e056207fc0e1019e0b6416882bf14262a8456a895307aa12fc09482ed0bce2b6c2a787a91489038606782d905a20afc0708a1315422b5401684bf18b5038603c80cf05b20b4415f83cf08be025c13681e3035a182c25f83ed07f6179c59589d301fe06042c78a0a819f2b9c0678c9f012d033e16c808100b6015431d808b011218fa040c08105b20b4402d803b011606440ff83e70ad603841c882f505ee0ba4067813d03120ccc37f84ac827b1c740fb40e185b20b4401d81ff03220f9c2b5808b01c2033c1758bb5043231d442540cf8d460c3423b8479019d038601d82d9032207fc0d282d101020f9c2b5813d05f22ed4070821987ce15ac04581f70e3a0cac26d8be118d906961f38bcb0ad5064616c82d1011621540c881a505f20bac18582190279069616c82d10102064401d84c707ce215402d8ced034a0bb4185812b01ea2a720d2c85519da131c25b82bf01160c0c09e8bf506221d3c16e815102aa19241e5841b07d62b8c50788c70a6d04f609e808100b6) (ReplayFast.packedGroup 6 0x12600280488433004410c4187800a061a1dbc01107ad003e002800e8043004401041538022054a0eec00503b904ce0088132829b00140a643b580221c321bdc01106f50dce0028372868f00141a3421b800a086a047c005011d058e0028162814b00140524139800a04e214ec00505390836002820c84e3004413842478022091a163c011058d0ece0028702810b00140424135802204d21d7c0110c7d0136008804c875b00145f343a7800a119a191c00506450e8e0088680872b00145f7438d8022137a09ec0110279051e00281468713001432541c3800a070a1c0c011071904ee008813a86ff0044342437d800a19f21b8c00508fd0dae008859c86af0044380412b800a04aa1a7c0050c4d0d1600886f080df00140374087800a021a19ec0110d250ce600286da86630044351432d800a21ba147c011051d0c960088594861700141bf42e5800a12b216bc0110ca106c600881b080d3001403442c1800a18e2159c0110acd0ac600886828527004414942af80221972155c00517e50aa60088654853f0044636429b80221872148c00518650a060028c2284fb00143984169802205a213bc01109ad09ce002842a84b300442aa41d5800a07520b0c00502c1094e00286ee848b001437a405d800a0172013c011004d090e0028708847f0014370423980220f2a11ac0050e59088600286f8842f001439041fd800a1c5a0e9c0050e51073e002873a8397001439c41b9800a1cf20d4c0050ded069600286de8327001439f415b800a1ba20abc0050de50046002801081f3096458983c6818b2fac0dc832b07820ecc1e484a8804706ec01182708167108404c403382ee02cc066839101f221c40d280cd0166074c1c880f910e20bdc05083e90ee20d84355844d0a82057c31d82bf05e213ac22e8c7b018a0744007838304e613045fc81fd0f1200cc53085c081f3074c00880a1092a174432a8770818f028411040b38142074c00887710caa0882057c0a10c4102660bb809506de1e1a045c19b04c204e428d4081864a0df202dc1ab0352256202bc573032501466078300800b2074263805119260a0416e881d00b6056c45580af03a6001417588df05ca055c04583d6800b014402d881d1926056c455828105be02640598057000a1484063865101f10016028805b103a324c0ad88ab0102072c140841b01322c8c05780050166073c02b808b065a0d9c0fa8c830c262ff4148865b025e085a103c003159a284445880030d41077e19e889480f3028403c4109802200dc2158108819b033409bc1910fc9048e3668317040d03360ef80a102ee193c0e98beb03220dc400781cd02ee01540ef80a10c9e074c09b80a502ee016402a81df03a6004405080890c42198431f85550ca2048c0664137839a02842ea81e3083604dc114c131060504de0e680a10baa078c12e819504d2077c5f581910b8604da0fec0a10c45077e0c8884a834727bc49981ad152906260c4819480c314f40304189827e09aa0bbc19106e903e61b5824301f105b6050849482d7090406b82450e2607f43e4415f8142181a09bc34503fd04be02185e1046a069c03dc33d00f504a605081d30d62236208bc011071a2dc443741078a4e0d8426482a106e903560f0825f03ed02d61f180a10a1a20f465380b4805f016c017407f81aa0b4c02d807e81ab1434045843509ee14040ef80d5022e041c0d880ca822f02840af871e820f143404580a10472344409940d58142086c11c8cf8814302840e980110866109c1ba40c581e2045c30440c3804e030c06f812e8187097434784e8814302840618463031a2d94159884a8143028416940c381420b4c21d805503a2118c23084330872074c00883cb02da05ac0fc805908320734061826b05621644308823e8187028402c805508c61184219843903a600441e5816b095205b40fc81fb099a074415f80db02620624007824a8143074c03fc07907ca10cc008842705a21184231884b0af20d3a03cc02f1989010615586ea805f0f94020802f112e0b5a017c02f0a4e14d42648284805f010417a82f9002200bc03c815707e207cc10d850d01aa18e400183f90c661b4c2704079808210d400883e50d02030c09e884a805f0104175802f166a10d400883e502ee0a12017c02f008210d417a82eb00220f940a881550c321c74168835102ee212a020c04f0b9a00bc17a82f907ca221c042804103e218ca027cca707ca10fc63982eb0022013c13e81290615013e17c82f507ca221c31c80410c6607c40fa802e80830bac1f282f500820be421f8c73002201dc59a8229014218fc09b404187ca221c17a82f90082013c1ca803b0aca01e42568277098e212a03cc2f507ca0bac0d182c101b1013e0f7863280830be417a83e5110e18041758011005e01e40208107009e03142638395067212f41988702809f00bc027807905f2094c0d283e50866004403f425385ea013c1298639072a068e24384c70e61041e17a807905d6041c032c2d1057e0192083c3e5005e013c03c8011110e0694168841307ca01fe0208573066a0aa442540798b9a00ba027c02f00b61732017c1fb005e3314027805b00ef12b41b7812a809f3314017805b009e0b4410d404f80b6004420582d1055d00be662805b002210cc21d8427020d00ae4f7802b012627b2015c07900ee))) (q (q (ReplayFast.packedGroup 6 0x24e1ed822e811b117c1678097169d00b600e802d15760ba4561402d8646007451e8ac7059e0b545018ab50f52173c2c285db003a00c40168383128602c4116408b8226156a03fc4590146071c18782ab00ea03a203cc4970a7e144a038c15f030d018624b801d0575013e1ac836f0e9100260e88008804302840a44017802e0082023c01d19c500ae01589f0805f00740454027803a184a011c0a10829007e46e85a0803b008c00e802702aa00bc050804705e60be417d80ab166e007c1f1853d05c9007e02382f9005e007401380ab05f6007c0508155110e31cc0e381d5078a158c29e80b4808f007401380eb0cc2007c0508601003a009c07880ef01d6053c01780150ae6013c1d883e507c612cc189834b0dfa030c68083d700c2011a027c155029e028444385ad087d009e017802719d200741a9852d005e008c01385730156013c156801f05a219840608422804f008c00e804f003e0284300802f004e18243e183530ac614b416880c909b20f5c05a4027803a007c01380a1078a158c5f582e6804f013c01182d1003a0d2415a82ad003e0284300802f03aa058402c81530386026c04f8347004e0c9c111404f803e0284011801d005e333c1a8872f06aa158c29a831319d20b9c62c81d504d6063c330402f803e0284017825d020a1b141f1809d005e028400f825d020a1b141f184c6805f028401781d504c62d6c291852502ba007c300801d009e0bcc17d808d0112045c080825918ad013e00f80a10c0200bc0ea826316b614940ae801d009e040458b8bb918ad013e050802f03aa098c00f860119b20e4c00f8631003a03ec68681f8805f00bc177830f009d00be017801d19a2013e0508076805f007c03880a1110e0f940c2401f8142013c00e801f09ba10d421e8beb068a075401784ff0901013e21a801d087a0d14050801f03aa00bc027853f0a120272027c435087a00740d8801f0142075422c843d086a00741a2802f07460a12017c50109ee075c099401f80f209945ba814b0142091c2a1843d012600741448313056e014a00ec02f0142180403f8023003a0ca401780a1009e131c00f802f003a028408783990cae02d605a8094821f02841318312816b131c1e58321039501fe01780a10046329c00e801f07c6102c24e829319b20e6403f82d103b60bfa03fc0a1009e0b4a00fc0a103aa008c00f84c7005e02841f188870d6e00bc0508ca7009e31ea00fc02f0142152c011801f0c02329c1f181bb037a12d405d816f0cc1007e03f80a1005e329c300854b003e198405d810e803f01fc050802f194e180405a801e821f12d40de80b587ca31ea03fc0a1005e329c300854b014611645fa8b3505be0aac35b823304f602ec0e2402f80fe00bc132825f01420aaa03fc02f014201fc184809d8626008a03fc43d086a086c1d1402f805e028421a843d00fe01e4189805280f3028403c407f892e0e8a03cc1bb00f100be050824104ca09a4123802f04f20e2400e80a1163e16e42b8809d00fe09f41b181b8813b0284185407f8d4e0c5c421402f848e028418a827d06420d8c11a401d803a008c017807f013a02d417181f90e3607fa05ac0a10c020e1c23d8312813b0074011802f00fe0284653860103760a4c1c3407f89b601e4050867f062501e621e849304e201fa017c01d004600bc03c82d30142329c05a852f09ce154c1558b23071a098c04e8c1e816b0284653855300b2015416d838080f3028430082eb07ca1d341c3402f8046028426d850904ca075459e8079031a00bc63d407985a60bac01d8055056208da00ec3910142180405a801d16f20cac0fd83910142180405a801d16f20cac1c9856300f207dc135813d069e002205ac0b5021e198401140b582860e44050860116e60bbc1c781bb0169050e1c98bfe816b0bbc271839101420e4c17a81ff04d631bc16c8637076500761c880a1194e0bbc00e801706ae0f8c1bf847b109501e61c880a10c020e4c177811100f2138c684825703ce2de405a81fa827b0284424407989ce04445b983d70715011e05082e105c9008e11880a100a6011c653860100460f8c46f829306f60c3c0ea8283036622ac2b1404780460284023826503a9011e01183710502011c038c0a10d6e014a023c4ff0a1210d421e8b7b00e22fb40e085ff039204f4192826102c203ca011c0a1008e01e40ea81430d6e2fd40258023074d050e050805280f3011c21a843d04320dd2023c07907c6011c050860103ee050c0a881550d8a0dc40f6857707ee323a0a1c04703ee028403c83e318e610fc44381c703aa0dc40a1856280f307fc023c0a10c020a7404783d300f20a041d68047009604841db83dd0a6a14bc354821517f603ea1eec31100a50f5e1778c4e87a717ec1d643d18dda157a1e5c757097e12f4587421d84fa087409542ff983e0bfa0fec69903f9086e050848f09ee09c410d42d78006281a14fc4a7053d009e15a82d708e2009a1e0c3c104a50f2619f8b0e81c3339460f403f82be02846778cd51095004600880e0804700440114005800a00fa045c005011501e60028078821300140844123800a048a1bbc00506ed013e002804e808300140204077800a01da08bc005022d02d600880b4818700440614309800a0c221e0c0050a910a160028284877700442454125800a049216cc00505b1) (ReplayFast.packedGroup 6 0x1c6001884880a7000c029406f80060752034c0030489015e001876a8093000c3d0403f80061d2a01ec003032500ce001879e8053000c3be402380061e8a010c0031051007e0018850803709dc20e8238801f00c4126400b81ea046a002c05b1215000e0e88177007e00140b680af019a203c00d800b001e05ac10885b50005006e0e68177003602bc40780a10fca212c00f8764803705dc066816100aa016401f800502da02840e68c1f010e01a4052806d02e20bf409a834b018a03ca002c0af01420734002845d006615045c3813f02be11340118099058a00a400d8653073a31f446280151742008200dc00508ba026416580a1052a010c00d82b8805315040384023970e112c01180af170e00cc05081cd01ca0aa41058021031217543f24023815e2e1c2a0815f027e00cc0508103001e32041548337018e02f401e8029004607942b98ca8807b0a8c15082e9077500160028177007e02bc0b681d1140203340c8800f042207940f0803d170e041c014403d82d609ac103402981422e1c6518360803f00fc1df8beb001d0016002801f013604da00fc177019a0284014800512ca2b1c01f8055039a064403781d10fca0834383816101890016066820503a2033404380a100520124019826b003e271c02b81f10b46001417b886115e60b245844005819a00f416a80a102da001417e4057805202844e38031162208242c185c5073e2bcc17b8b0c803f05b400f4049819a00cc0508029007a081c0e880491506067406b8191043e07ac265858d0af605cc1e6849d05190126066820480530334014803308ba00f4203882d034201241038177006e081401f829114ca02bc0b681d1101e187c007402988ba00f4203882d0092081c1d283db0142026c4a081d1005223ec46a857b0afe166c2fa842509d60334200826b03e2087c0d180750d7100a622e803d0092081c05082d5045200f4203845d074a0124103882d013602844a081cd00ae07440f781a303ea259c135821f005215ec2cd8ce700eb080c48e4029839a0744656802902ee00fc03a40578206097c02b4049880e06ac416403d88ba00f410380490356025c04e809f12ba197c1a081cd01ee101453c8195032e13b40868b0303e605b411d409f8d9200f41038049035611744168409016e0ba453e409d807a081c02481ab07b605cc2bf85f5013d025e01e8207009206ac1ed845d012e26dc0b98031105a160c2bf83f5080a15642fa8a79013e081c4ae80b51a39012601e820701422c043648a83033a01244e38ba70b06156404e872b12c9027605082f1161901260508b0d05d22bcc02488b0807b028401e8b010d92027417680af013607440508ac7101e05dc01f8122813b028401e8af3013a077c4e3409d807a02845798b010d92030c04d8807060a012615f8048807b117401e86c9012e0274061809b016e029c20485f70cbe16142ee895681870bc409440b7812e1b245398807057e03341e9409d8d920ba4176809b013a102453e409d88ba20b204bc6c908ba025c17482ed013629f4204882c812f1b241ed845d013a0bc404d80cf02ea15fc2fa8c4d14e6025c403409d8142117436883db14fa029c2fb85850bba027201ec3db157200f40d681a112ba29e40e68c1111ba087c11589b7152223542bd859b0d72080c527403d87b6117401e89b70062235441683f50af60eac2028a790b3607346338195016e2a4201ecaff08ba04c40b681d1003e257432f8405081229e42b988c4803f00cc01e8069003d02d602f88c4813f11746268b4d0852101404f82f10dba29e204fc6dd14f9027662889ac813702842f04097857e05da049c0e700590236044805301b61982041c5d5019e04ba035c06b0e8e304203ac161028d01960558089075d00b60058075005a01940258d19003a178a032c02d15560a540324075801600b40bb800b005a27dc0bd8075052a012c1d68d19070624e413c831f047e020c069824280eb002c555802d00cb026422f801d155900b600e8aab155a117c15f89f702f60fcc49c802d0c4602c41c1803111ca28da016c45f057e00b41c18c510afe049c2be402d857e0fcc49c845f0162297c05385f30aa2222451b400b805a002c03282ed00ca0ba403a803b17420f2a03ac065057e0b441748075140227e40468c0a80eb24fc0bc83f30af62acc03a854f08ba28ec43b839b060e0da41ae886c80cb0194049801d00a200740328303096e0b441508093109612ac1c884930662317c057828480cb00ec17b8097019a09cc0328176812f0bdc00e82871805024e36a83d102ce1b0a005c02d0016024c04b8ab9059e0fcc49e82f7156d025e01682ed012e024c174809b00ea0fcc49f4075803a1b044a0865f080a102403a8a6481370b3c04d409785d2025a04dc2c306462aca04bc01d050d024e00589fb14020b3c35f808d8bce2cac00e80ff14020b3c04c82d113f2023420489d9080a024a03ac075118a09e2049c075032e06d40c089d0811b280400e8b9705da17544e886710835002e00e8407011a03fc50083cf059e025c16782d50b2627e41f6816507f6174c2f3828b0a9e002c2ef408d803a02340d680930d82117c16786bf0bce24642a787a91276025e1688098812702340d5800307b6025c22f82cf074217bc2c2812d11aa0e0a046c08d0126250404bc2f71581)) (q (ReplayFast.packedGroup 6 0x10403e81c90032008c02f8091015215742b6801f04aa002a00fc379003d0086022806f00820164089805f005a21541a384c700fa0c840108049163e2bbc2dc81410ae20462024c06f003a0284051830f17ea33fc59182dd05a20a3c182404580820114024805f098e00b2024c045003a150c20b82650a2a07fc001826d03920922022c4970082017c0168265008a044c03b82c701c1011624b8041003a09b40228049015a02ba024c497003a09b4022804790960ab40574045813a1abc0564041863a02d200cc0190082004a00cc36f003101061908056807f0e4413a4025810a00940374033806607fa01ec07f02f900ce65a81f6805b00b40374021849e0082016c025019201fc04f4025807e00cc00e8025005a0b343604025807e00cc0128001097e12f4607803c807f058c000803f006e01740258bf500a500fe00e830c807b007434b8a2680670264000832106da085a010c2550041009600e8668800300cc000801d004a058c6078668804b131c01240338066009401b80011a32012c1b382948067007400082cf0709001600e805b000a06bc50b402f803a0b5c4a381ad159d0096000831b063a00f2000c0c7004a10b466c806f036a02cc00e8001053a023c1578121023e0e1401785d707aa16da017c01d14410006063802519b210b403780cb0166007400081ff09320a940178a1304a20332017c01d0f9a06d401785b71162291a017c01d006500060178025018e10b412e80b3003a058c000803f18b6176c64b8583149617141918be3148d00fe140801d0bc206641d882a5006722c4579402f804a031c66c842d01660074512897d02c6000400e8a0313aa01bc0da802f006a1264152807b142d00be3ae85e70bda2cac2e2818104de286c1918a16804b031c04c801d0066125c42a805301c2014416a802f05ba00941908376804b00740e485470836060c14780248067131c0634005800a251a011c033004500be16d80528053151c6328044800702ac0ae826316b6047406d85270006019c0b44003811201341888002802b095c00a8105078e148c11e80b1002a072408283c70a4608f445b84d3005e170c0ff4015810e00a42978c1f002a0a0409d807680670c84009402f8a86096c26e801d0a2a00bc09c819a805f137412d8029865a0422011c09d0082008c019807105b60ab45d88cfd064e1982011c0b7012a00a4011802f007e004c023861506b203141e28074805f00bc023c06f013a0104038807508b2335a017ccd9012a0db40244029813a0104014803f005e0292014c0b700ea018402080630066004c03e80fd04ca00a2009c253011601e40ad806d02ae004c0d28069013a0104040822100c2090458f85b9069e16bc023806b1a01020600e84eb01da0d7c1cc81b680f3094c034834f06da0f140d4406d80da136c129801d00f20202036c09d00820b6c59e806f018604442738257047a342415680ac80c70e4400e809d17be018a009c01300de01b4129408b84a602061b681a88027099c0e48cd30a4e030c04e804101f2004c0f3805906d501b6034809d008233441a7406b85aa0202031c2db169602f41c887f50216089461e402f805e0c3a023c60302aa2cda022c3c302fd00c62408514801f021c013400780be001c15f801d0f12003c02384bf006201b41e4816705ee1bb2018c05f000e12fc15f801d001e0b4425e8afb008e00c414683a9041202e42bd8b0b165629440c08045036a0804173806e801f12f425f80dd0ece2bd2003c05f098e07ec0ff801d001e001c168806300d6120c05f834d04ae230c0be81a705ee0ef2035c33306ca036434e89bf0f9e0bdc47c4063898e029a003c00f00c607ec00e828d057e022c00387671359001e00e82bf0bfa26bc4c183ef192e14dc33b8007034206d40358988811700741f481fb135218dc02c8beb017e0b9c06881e900dd003e02f82bf0062022c00780dd192e16ea007c01d067e00d4018828d057e0b4400783c905ee0ba44b381151605022e02f80f50631003e00781d9054d01b625e84bf16060ba4587405f80be007404a80ff00be00b415f876680bf00b414b801d057e024c19d805f15920d6c5028ac5005a10bc071894480bf00b41978093003a0afc02a805f1162280a02fc1f5005a0a5c02f824b116210bc4fe405f805a0f640f18807007200b44fe890705660cd402f808a808f0e0c25e8062805f099c1cb8047005e0074036826904d901b6017806d012d00be1cb802f149101b635b806e808f01b402a8c1f008e04e4134806503ed02ce05980ca8193032405040cb83a602d61908098811b149432c401b816a023427c8503178a006c24d8493178a125c0f9829b06622cd40e28155041d006e05a849305a60b1c281808d166a052c0aa84f9092e071405a8455061e142c24d80d50316006a05ac49706e9023627c8503092e126c04680b505ba0b1c0d880ca816b014c046c50b0a1e140c27c82f105d202340c682d2811b124c24d813316d60b7405a40038006023203bc00300ed033600181fc8193000c10e407f800601fa020c0030081031e0018124812b000c04a40c58006089a061c00303b902de0018278816b000c0a640af80060dca053c003076502160018084814b000c1ca40a180060e2204fc00306f90276001812a8137000c172409780060b0203ac0031889) (q (ReplayFast.packedGroup 4 0x340124007800e25f200ac0071449004600389d4801b003403784c7002212cc00c82d2802300b4263400f800e289401a802b093e2752002c005005d0036014805e800f0044003800f00460034191801f002a19845d880ae802b005c425400d800e003c00181c90022007402a800d075e098c0cf8073012d00360078007000600e406f80c1017601dc00e8305004e0034132801b0a8600c2007c00f00de0c8c5fa8076801f004402a800700ca001c008805f003a015401c8015075e067c0648055001e131a00ac00700220afc458806f00be007401c80df02c202ec0ac81bf008602dc19083388023001c1d6804b06e2001c01c805300220dd2003c015000e00841f382d1003a00cc011801f109612ac132803f03ee1c74359403380420054003805f00de00a4016c2d10076121424b88550e320a7c348834300e2051413f82510b6617e43cd4021804200541698047004500a6016806f007a0322010c01500b201540078006803f0dbc004400f90aa007443a842d05a6006466c8219078a0ee41da800f05790066248806f00ee0cf41874015804a0054607837103fe07ec00c8374802b0dc4140801f006e307c0b18025002a334c0468032803f00940e4801d0602106c04180848033095c014400b80420c8400583c500e1002e1908021008a) (ReplayFast.packedGroup 2 0x24000842d00260dbc1e04001802e0024000837900450006011836f012a073c210800d00020afc00e805f01ea004400a800700160fbc001829904da001416880ad0135002e00381f503de003a004c009064201d2004c00d002e002c2a38cd90012084c02740178fca003400f8022801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17847 : (runProg 6 (evenMask 217) (s17847,get4 s17847 0) p17847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h44 h48 h68 h76 h84 h86 h88 h90 h102 h104 h106 h112 h116
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u46 := (R u48 (R u44 (R u40 Z2465 40) 44) 48)
  have u64 := (R u48 (R u44 (R u40 Z2471 40) 44) 48)
  have u16 := (R u48 (R u44 (R u40 Z2472 40) 44) 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s17847 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5606,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1341,(R (R (R Z7235 u82 82) u92 92) u116 116),Z1341,Z1341⟩,(R Z2672 u20 20),Z3845⟩,⟨⟨(R Z270 u38 38),(R (R Z6186 u82 82) u92 92),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z7485 u46 46),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2956 113),(R Z4294 u86 86)⟩,⟨⟨(R u79 Z645 79),(R (R Z6901 u82 82) u83 83),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z7815 u116 116),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,Z3214,(R Z4786 u86 86)⟩,⟨⟨(R Z940 u20 20),(R Z7057 u83 83),(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R Z2319 u46 46) u47 47),Z3493,(R Z5013 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5732 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1452,(R (R Z7288 u46 46) u82 82),Z1452,Z1452⟩,Z2768,Z3943⟩,⟨⟨(R u79 Z344 79),Z6306,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u102 Z1750 102),(R Z7641 u92 92),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u63 Z3025 63),Z4494⟩,⟨⟨Z704,Z6933,Z704,Z704⟩,(R u48 (R u40 Z2050 40) 48),(R (R u63 (R Z3247 u47 47) 63) u64 64),(R Z4861 u106 106)⟩,⟨⟨Z1083,Z7120,Z1083,Z1083⟩,(R u49 Z2509 49),Z3559,(R Z5054 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5825,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1500,(R (R Z7349 u46 46) u83 83),Z1500,Z1500⟩,Z2806,(R (R Z4058 u76 76) u86 86)⟩,⟨⟨(R u65 Z437 65),Z6526,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u40 Z1819 40),(R (R (R Z7682 u46 46) u92 92) u116 116),(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R (R Z3118 u108 108) u116 116),Z4578⟩,⟨⟨(R u15 Z732 15),(R (R Z6979 u92 92) u116 116),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2156,(R u127 Z3292 127),Z4902⟩,⟨⟨(R u88 Z1159 88),Z7162,(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R u113 Z2534 113),Z3635,(R Z5316 u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6062,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1536,(R Z7426 u92 92),Z1536,Z1536⟩,(R u88 Z2889 88),Z4150⟩,⟨⟨Z512,(R Z6702 u116 116),Z512,Z512⟩,⟨(R u102 Z1905 102),Z7721,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u127 Z3163 127),(R (R Z4735 u76 76) u86 86)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z7032 u46 46),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,(R u48 (R u44 Z2247 44) 48),Z3397,(R (R Z4949 u76 76) u86 86)⟩,⟨⟨(R u90 Z1262 90),(R (R Z7198 u46 46) u82 82),(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u49 Z2551 49),Z3765,(R (R Z5397 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z5629,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1355,(R Z7239 u82 82),Z1355,Z1355⟩,(R u49 Z2707 49),Z3861⟩,⟨⟨(R u102 Z282 102),(R (R Z6218 u46 46) u82 82),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7585 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2987 u26 26),(R Z4310 u86 86)⟩,⟨⟨(R u79 Z656 79),(R Z6906 u82 82),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u40 Z1978 40),(R Z7840 u116 116),(R u40 Z1978 40),(R u40 Z1978 40)⟩,Z3218,(R (R Z4792 u86 86) u106 106)⟩,⟨⟨Z1027,Z7072,Z1027,Z1027⟩,Z2343,Z3500,(R Z5019 u76 76)⟩⟩,⟨⟨⟨Z35,Z5751,Z35,Z35⟩,⟨Z1471,(R Z7292 u82 82),Z1471,Z1471⟩,(R Z2776 u38 38),Z3978⟩,⟨⟨(R (R (R Z374 u4 4) u16 16) u24 24),Z6346,(R (R (R Z374 u4 4) u16 16) u24 24),(R (R (R Z374 u4 4) u16 16) u24 24)⟩,⟨Z1788,(R (R Z7648 u46 46) u92 92),Z1788,Z1788⟩,(R u127 Z3051 127),Z4514⟩,⟨⟨Z710,Z6937,Z710,Z710⟩,(R Z2130 u106 106),(R u127 Z3251 127),Z4867⟩,⟨⟨Z1093,Z7131,Z1093,Z1093⟩,(R u49 Z2515 49),Z3591,Z5115⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5840 u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1508,(R Z7361 u83 83),Z1508,Z1508⟩,(R u63 Z2826 63),(R Z4078 u76 76)⟩,⟨⟨(R u65 Z449 65),(R Z6554 u46 46),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u44 (R u40 Z1829 40) 44),(R Z7687 u92 92),(R u44 (R u40 Z1829 40) 44),(R u44 (R u40 Z1829 40) 44)⟩,(R (R (R Z3122 u92 92) u108 108) u116 116),Z4646⟩,⟨⟨(R u79 Z743 79),Z6983,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2229,(R u127 Z3299 127),(R Z4915 u76 76)⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),(R Z7171 u116 116),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,(R u113 Z2538 113),Z3642,(R Z5350 u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6094,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1545 90),Z7434,(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R u49 Z2920 49),Z4178⟩,⟨⟨(R u79 Z550 79),(R Z6885 u83 83),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u102 Z1955 102),(R Z7731 u116 116),(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z3175,(R Z4740 u76 76)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7036,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u44 Z2252 44),Z3434,(R (R Z4959 u76 76) u106 106)⟩,⟨⟨(R u90 Z1268 90),(R Z7216 u82 82),(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R (R Z2593 u82 82) u116 116),Z3794,(R Z5466 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5650,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z7245 u82 82) u116 116),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,(R u113 Z2732 113),Z3874⟩,⟨⟨(R u15 Z308 15),(R Z6234 u83 83),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7609 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u90 Z2995 90),Z4458⟩,⟨⟨(R u79 Z660 79),(R (R Z6913 u46 46) u82 82),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z2028 u104 104),(R Z7852 u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3223,Z4827⟩,⟨⟨Z1065,(R Z7108 u92 92),Z1065,Z1065⟩,(R u102 Z2382 102),Z3528,(R (R Z5036 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5768 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1481,(R Z7305 u83 83),Z1481,Z1481⟩,Z2781,Z4006⟩,⟨⟨(R u88 Z393 88),Z6446,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1798,(R (R Z7656 u46 46) u92 92),Z1798,Z1798⟩,(R u127 Z3062 127),Z4534⟩,⟨⟨Z716,Z6960,Z716,Z716⟩,(R u44 Z2139 44),(R u127 Z3255 127),Z4881⟩,⟨⟨(R Z1098 u24 24),Z7136,(R Z1098 u24 24),(R Z1098 u24 24)⟩,(R u113 Z2526 113),Z3614,(R Z5131 u106 106)⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z5872,(R u84 (R u68 Z173 68) 84),(R u84 (R u68 Z173 68) 84)⟩,⟨Z1515,(R (R Z7396 u83 83) u116 116),Z1515,Z1515⟩,(R u127 Z2846 127),(R Z4098 u76 76)⟩,⟨⟨Z459,(R Z6590 u116 116),Z459,Z459⟩,⟨(R u68 Z1848 68),Z7699,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u63 Z3128 63),(R Z4666 u106 106)⟩,⟨⟨(R u79 Z748 79),(R Z6989 u116 116),(R u79 Z748 79),(R u79 Z748 79)⟩,(R Z2237 u108 108),Z3320,(R (R Z4937 u76 76) u86 86)⟩,⟨⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z7176 u82 82) u83 83) u92 92),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,(R u49 Z2543 49),Z3661,(R Z5363 u86 86)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6118,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7442,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u49 Z2932 49),(R Z4263 u86 86)⟩,⟨⟨(R u79 Z557 79),Z6890,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u102 Z1959 102),(R Z7765 u46 46),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R (R Z3200 u46 46) u64 64),(R Z4745 u76 76)⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z7042 u82 82),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,(R u44 Z2257 44),Z3456,(R Z4983 u76 76)⟩,⟨⟨(R u90 Z1321 90),(R Z7225 u82 82),(R u90 Z1321 90),(R u90 Z1321 90)⟩,(R u49 Z2609 49),Z3810,(R Z5492 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5709,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1401,(R Z7256 u82 82),Z1401,Z1401⟩,(R u113 Z2744 113),Z3881⟩,⟨⟨(R u79 Z335 79),(R (R Z6278 u46 46) u83 83),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1733 u38 38),Z7632,(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u90 Z3006 90),Z4474⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z6920 u83 83) u92 92),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,(R u40 Z2040 40),Z3227,Z4851⟩,⟨⟨(R Z1074 u86 86),(R Z7116 u92 92),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R (R Z2397 u106 106) u112 112),Z3542,(R Z5044 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5786,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1495,(R (R (R Z7339 u46 46) u83 83) u92 92),Z1495,Z1495⟩,(R u102 Z2791 102),Z4030⟩,⟨⟨(R u1 Z415 1),(R (R Z6482 u92 92) u116 116),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1814,(R (R Z7664 u92 92) u116 116),Z1814,Z1814⟩,(R u44 Z3085 44),Z4558⟩,⟨⟨Z720,(R Z6972 u92 92),Z720,Z720⟩,Z2146,(R u127 Z3259 127),(R Z4887 u106 106)⟩,⟨⟨Z1142,Z7151,Z1142,Z1142⟩,(R u113 Z2530 113),Z3618,Z5147⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z6042,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1529,Z7421,Z1529,Z1529⟩,(R u127 Z2852 127),(R Z4118 u76 76)⟩,⟨⟨(R Z484 u26 26),Z6670,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1896 u38 38),(R Z7708 u46 46),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3152 127),Z4698⟩,⟨⟨(R u79 Z757 79),Z6999,(R u79 Z757 79),(R u79 Z757 79)⟩,(R u48 (R u44 Z2243 44) 48),Z3378,(R (R Z4942 u76 76) u86 86)⟩,⟨⟨(R Z1256 u26 26),(R (R Z7190 u82 82) u92 92),(R Z1256 u26 26),(R Z1256 u26 26)⟩,(R u49 Z2547 49),Z3735,(R Z5374 u86 86)⟩⟩,⟨⟨⟨Z247,(R Z6158 u116 116),Z247,Z247⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7465 u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2947 113),(R Z4276 u86 86)⟩,⟨⟨Z618,Z6895,Z618,Z618⟩,⟨(R u102 Z1969 102),Z7786,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3209,(R Z4750 u76 76)⟩,⟨⟨(R Z889 u26 26),(R (R Z7049 u46 46) u82 82),(R Z889 u26 26),(R Z889 u26 26)⟩,(R u48 (R u44 Z2261 44) 48),Z3465,(R (R Z5005 u76 76) u106 106)⟩,⟨⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R Z7229 u82 82) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,(R (R Z2645 u83 83) u116 116),Z3823,Z5597⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5607,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1343,(R (R Z7236 u82 82) u92 92),Z1343,Z1343⟩,(R Z2673 u20 20),Z3847⟩,⟨⟨(R Z271 u38 38),(R Z6190 u82 82),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u88 Z1647 88),(R Z7486 u116 116),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u113 Z2958 113),(R Z4302 u86 86)⟩,⟨⟨(R u79 Z646 79),(R Z6902 u82 82),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z7816 u116 116),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,Z3215,(R Z4788 u86 86)⟩,⟨⟨(R Z941 u20 20),(R Z7058 u83 83),(R Z941 u20 20),(R Z941 u20 20)⟩,Z2328,Z3495,(R (R Z5014 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5736 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1464,(R (R Z7289 u46 46) u82 82),Z1464,Z1464⟩,Z2771,Z3955⟩,⟨⟨(R u79 Z346 79),Z6310,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u102 Z1751 102),(R Z7642 u92 92),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u127 Z3045 127),Z4502⟩,⟨⟨Z705,(R Z6934 u92 92),Z705,Z705⟩,(R u40 (R Z2053 u38 38) 40),(R u127 Z3248 127),Z4863⟩,⟨⟨Z1084,(R Z7124 u46 46),Z1084,Z1084⟩,(R u49 Z2510 49),Z3560,(R Z5055 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5829,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1502,(R (R Z7350 u83 83) u116 116),Z1502,Z1502⟩,(R u63 Z2815 63),(R Z4062 u76 76)⟩,⟨⟨(R u65 Z440 65),Z6534,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u44 (R u40 Z1823 40) 44),(R (R Z7683 u46 46) u92 92),(R u44 (R u40 Z1823 40) 44),(R u44 (R u40 Z1823 40) 44)⟩,(R (R Z3119 u92 92) u116 116),(R Z4622 u106 106)⟩,⟨⟨(R u15 Z738 15),(R Z6980 u92 92),(R u15 Z738 15),(R u15 Z738 15)⟩,Z2189,(R u127 Z3294 127),(R (R Z4905 u76 76) u86 86)⟩,⟨⟨(R u88 Z1165 88),(R Z7168 u46 46),(R u88 Z1165 88),(R u88 Z1165 88)⟩,(R u113 Z2535 113),Z3637,(R Z5340 u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6070,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1538 90),(R (R Z7430 u46 46) u92 92),(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R u88 Z2900 88),Z4158⟩,⟨⟨(R u15 Z518 15),(R Z6706 u116 116),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u102 Z1906 102),(R (R Z7727 u46 46) u116 116),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u127 Z3164 127),(R Z4736 u76 76)⟩,⟨⟨Z811,(R Z7033 u46 46),Z811,Z811⟩,(R u48 (R u44 Z2248 44) 48),Z3412,(R (R Z4950 u76 76) u86 86)⟩,⟨⟨(R u90 Z1264 90),(R (R Z7199 u82 82) u116 116),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u113 Z2572 113),Z3767,(R (R Z5400 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5630,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1356,(R Z7240 u82 82),Z1356,Z1356⟩,(R u49 Z2719 49),Z3866⟩,⟨⟨(R u102 Z288 102),(R (R Z6222 u82 82) u116 116),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7586,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2989 u26 26),(R Z4342 u106 106)⟩,⟨⟨(R u79 Z657 79),(R Z6907 u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z2024 u104 104),(R Z7841 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3220,(R Z4796 u86 86)⟩,⟨⟨Z1038,(R Z7078 u46 46),Z1038,Z1038⟩,Z2344,Z3505,(R (R Z5029 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5752,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1478,(R Z7294 u83 83),Z1478,Z1478⟩,(R Z2777 u38 38),(R Z3986 u86 86)⟩,⟨⟨(R u88 Z382 88),Z6410,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1789,(R (R Z7649 u92 92) u116 116),Z1789,Z1789⟩,(R u127 Z3056 127),Z4522⟩,⟨⟨Z711,(R Z6942 u46 46),Z711,Z711⟩,(R Z2133 u106 106),(R u127 Z3252 127),(R Z4876 u106 106)⟩,⟨⟨Z1094,(R Z7133 u46 46),Z1094,Z1094⟩,(R u49 Z2518 49),Z3594,Z5116⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5841 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1509,(R Z7368 u83 83),Z1509,Z1509⟩,(R u127 Z2834 127),(R Z4084 u76 76)⟩,⟨⟨(R u65 Z450 65),(R Z6558 u116 116),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u40 Z1830 40),(R Z7693 u46 46),(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R (R (R Z3123 u92 92) u108 108) u116 116),(R Z4652 u106 106)⟩,⟨⟨(R u79 Z744 79),Z6984,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2230,(R Z3316 u112 112),(R Z4918 u76 76)⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),Z7172,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,(R u113 Z2540 113),Z3644,(R Z5351 u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6098,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1550 u86 86),Z7438,(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u49 Z2921 49),Z4182⟩,⟨⟨(R u79 Z551 79),Z6886,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u102 Z1956 102),(R Z7738 u116 116),(R u102 Z1956 102),(R u102 Z1956 102)⟩,Z3177,(R Z4741 u76 76)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7038 u82 82),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u48 (R u44 Z2253 44) 48),Z3451,(R Z4963 u76 76)⟩,⟨⟨Z1273,(R Z7217 u82 82),Z1273,Z1273⟩,Z2594,Z3795,(R Z5481 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5656 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1390 u92 92),(R Z7246 u82 82),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u113 Z2733 113),Z3875⟩,⟨⟨(R u15 Z314 15),(R Z6250 u83 83),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7611,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u90 Z2998 90),Z4462⟩,⟨⟨Z671,(R (R Z6914 u82 82) u116 116),Z671,Z671⟩,(R u48 (R u40 Z2035 40) 48),Z3224,Z4836⟩,⟨⟨(R Z1070 u86 86),(R Z7112 u92 92),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u102 Z2383 102),Z3531,(R (R Z5039 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5771 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1482,(R Z7331 u83 83),Z1482,Z1482⟩,(R u102 Z2782 102),Z4018⟩,⟨⟨(R u88 (R u68 Z396 68) 88),(R Z6450 u92 92),(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1799,(R (R Z7657 u92 92) u116 116),Z1799,Z1799⟩,(R u127 Z3063 127),Z4542⟩,⟨⟨Z717,(R Z6968 u116 116),Z717,Z717⟩,(R u44 Z2140 44),(R u127 Z3256 127),Z4882⟩,⟨⟨(R Z1100 u24 24),Z7139,(R Z1100 u24 24),(R Z1100 u24 24)⟩,(R u113 Z2527 113),Z3615,Z5137⟩⟩,⟨⟨⟨(R u68 Z174 68),Z6030,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1516,(R Z7397 u83 83),Z1516,Z1516⟩,(R u127 Z2847 127),(R Z4100 u76 76)⟩,⟨⟨Z472,(R Z6618 u116 116),Z472,Z472⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z7702 u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,(R u63 Z3137 63),(R Z4668 u106 106)⟩,⟨⟨(R u79 Z749 79),Z6990,(R u79 Z749 79),(R u79 Z749 79)⟩,(R Z2238 u108 108),Z3324,(R (R Z4939 u76 76) u86 86)⟩,⟨⟨(R u88 (R u84 Z1227 84) 88),(R (R Z7177 u82 82) u83 83),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,(R u49 Z2544 49),Z3663,(R Z5365 u86 86)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6122 u92 92),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7450 u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2940 113),(R Z4266 u86 86)⟩,⟨⟨(R Z562 u76 76),Z6891,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u102 Z1960 102),(R Z7766 u116 116),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R (R Z3201 u46 46) u64 64),(R Z4746 u76 76)⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R Z7043 u82 82),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,(R u44 Z2258 44),Z3458,(R (R Z4984 u76 76) u106 106)⟩,⟨⟨(R u90 Z1324 90),(R Z7226 u82 82),(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u49 Z2610 49),Z3811,Z5587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5714,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1404,(R Z7263 u82 82),Z1404,Z1404⟩,(R u113 Z2745 113),Z3885⟩,⟨⟨(R u79 Z340 79),(R (R Z6282 u83 83) u116 116),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1735 u38 38),(R Z7634 u92 92),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u90 Z3009 90),Z4482⟩,⟨⟨(R (R Z697 u16 16) u46 46),(R Z6921 u83 83),(R (R Z697 u16 16) u46 46),(R (R Z697 u16 16) u46 46)⟩,(R u48 (R u40 Z2047 40) 48),Z3228,Z4856⟩,⟨⟨Z1075,(R Z7117 u92 92),Z1075,Z1075⟩,(R u127 (R u79 Z2443 79) 127),Z3553,(R Z5045 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5817 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1496,(R (R (R Z7340 u83 83) u92 92) u116 116),Z1496,Z1496⟩,(R u102 Z2793 102),Z4038⟩,⟨⟨(R u1 Z420 1),(R Z6486 u92 92),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1815,(R Z7665 u92 92),Z1815,Z1815⟩,Z3086,(R Z4564 u106 106)⟩,⟨⟨Z721,(R Z6973 u92 92),Z721,Z721⟩,(R u44 Z2150 44),(R u127 Z3261 127),(R Z4888 u106 106)⟩,⟨⟨(R Z1153 u24 24),(R Z7159 u46 46),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 Z2531 113),Z3620,Z5169⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z6050,(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨Z1530,Z7422,Z1530,Z1530⟩,Z2855,(R Z4126 u86 86)⟩,⟨⟨(R u90 Z491 90),(R (R Z6690 u46 46) u116 116),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u102 Z1899 102),Z7710,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 Z3153 127),Z4706⟩,⟨⟨(R u79 Z786 79),Z7007,(R u79 Z786 79),(R u79 Z786 79)⟩,(R u44 Z2244 44),Z3380,(R (R Z4944 u76 76) u86 86)⟩,⟨⟨(R Z1257 u26 26),(R Z7191 u82 82),(R Z1257 u26 26),(R Z1257 u26 26)⟩,(R u49 Z2548 49),Z3739,(R Z5379 u86 86)⟩⟩,⟨⟨⟨Z259,(R (R Z6170 u82 82) u83 83),Z259,Z259⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7475 u46 46),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2952 113),(R Z4282 u86 86)⟩,⟨⟨(R u15 Z621 15),(R Z6898 u116 116),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 Z1970 102),(R Z7795 u116 116),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z3210,Z4758⟩,⟨⟨Z934,(R (R Z7050 u82 82) u116 116),Z934,Z934⟩,Z2295,Z3488,(R Z5006 u76 76)⟩,⟨⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R Z7230 u82 82) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,Z2668,Z3830,Z5600⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5609,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1344,(R (R Z7237 u82 82) u92 92),Z1344,Z1344⟩,Z2700,Z3848⟩,⟨⟨(R Z272 u38 38),(R Z6194 u82 82),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1655 u92 92),(R Z7577 u92 92),(R Z1655 u92 92),(R Z1655 u92 92)⟩,Z2965,(R Z4306 u86 86)⟩,⟨⟨(R u79 Z647 79),(R Z6904 u82 82),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R u102 Z1976 102) u104 104),Z7817,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,Z3216,(R Z4789 u86 86)⟩,⟨⟨Z1025,(R Z7067 u83 83),Z1025,Z1025⟩,Z2339,Z3496,(R Z5015 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5737 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1469,(R (R Z7290 u82 82) u116 116),Z1469,Z1469⟩,(R Z2774 u38 38),Z3971⟩,⟨⟨Z349,(R Z6334 u46 46),Z349,Z349⟩,⟨(R Z1762 u106 106),(R Z7643 u92 92),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u127 Z3049 127),Z4506⟩,⟨⟨Z708,Z6935,Z708,Z708⟩,Z2083,(R u127 Z3249 127),Z4865⟩,⟨⟨Z1085,(R Z7125 u116 116),Z1085,Z1085⟩,(R u49 Z2511 49),Z3561,(R Z5075 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5835,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1503,(R Z7351 u83 83),Z1503,Z1503⟩,(R u63 Z2821 63),(R Z4070 u76 76)⟩,⟨⟨(R u65 Z441 65),Z6538,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u40 Z1824 40),(R (R Z7684 u46 46) u92 92),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R (R Z3120 u92 92) u108 108),Z4638⟩,⟨⟨(R (R (R u15 Z741 15) u16 16) u47 47),(R Z6981 u92 92),(R (R (R u15 Z741 15) u16 16) u47 47),(R (R (R u15 Z741 15) u16 16) u47 47)⟩,(R u44 Z2191 44),(R u127 Z3295 127),(R Z4908 u76 76)⟩,⟨⟨Z1171,(R Z7169 u46 46),Z1171,Z1171⟩,(R u113 Z2536 113),Z3639,(R Z5341 u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6078,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1539 90),(R (R Z7431 u92 92) u116 116),(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R (R Z2906 u104 104) u116 116),Z4166⟩,⟨⟨(R u15 Z519 15),Z6710,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1913,(R Z7728 u46 46),Z1913,Z1913⟩,(R u127 Z3165 127),(R Z4738 u76 76)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z7034 u116 116),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u48 (R u44 Z2249 44) 48),Z3417,(R (R Z4951 u76 76) u86 86)⟩,⟨⟨(R u90 Z1265 90),(R Z7200 u82 82),(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u113 Z2573 113),Z3774,(R (R Z5401 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5636 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1361,(R Z7242 u82 82),Z1361,Z1361⟩,(R u113 Z2727 113),Z3868⟩,⟨⟨(R u102 Z291 102),(R Z6226 u82 82),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7596,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2990 u26 26),Z4426⟩,⟨⟨(R u79 Z658 79),(R Z6908 u82 82),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z2025 u104 104),(R (R Z7849 u46 46) u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3221,(R Z4797 u86 86)⟩,⟨⟨Z1048,Z7080,Z1048,Z1048⟩,Z2345,Z3517,(R Z5033 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5765,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1479,(R (R Z7295 u83 83) u92 92),Z1479,Z1479⟩,(R Z2778 u38 38),Z3998⟩,⟨⟨(R u88 (R u68 Z385 68) 88),(R Z6434 u46 46),(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1796,(R Z7650 u92 92),Z1796,Z1796⟩,(R u127 Z3057 127),(R Z4526 u106 106)⟩,⟨⟨Z714,(R Z6943 u116 116),Z714,Z714⟩,(R Z2134 u106 106),(R u127 Z3253 127),Z4877⟩,⟨⟨Z1095,(R Z7134 u116 116),Z1095,Z1095⟩,(R u49 Z2524 49),Z3595,Z5125⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5842 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1510,(R Z7369 u83 83),Z1510,Z1510⟩,(R u127 Z2837 127),(R (R Z4094 u76 76) u106 106)⟩,⟨⟨(R u65 Z452 65),Z6562,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u44 Z1832 44),(R Z7694 u116 116),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z3124,(R Z4654 u106 106)⟩,⟨⟨(R u79 Z745 79),Z6986,(R u79 Z745 79),(R u79 Z745 79)⟩,Z2235,Z3317,(R Z4919 u76 76)⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),(R (R Z7173 u82 82) u83 83),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,Z2541,Z3645,(R Z5352 u86 86)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6102 u82 82),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1553,(R Z7440 u46 46),Z1553,Z1553⟩,(R u49 Z2927 49),Z4186⟩,⟨⟨(R u79 Z555 79),Z6888,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u102 Z1957 102),(R Z7755 u46 46),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3195,(R Z4743 u76 76)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z7040 u82 82),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u48 (R u44 Z2254 44) 48),Z3452,(R Z4964 u76 76)⟩,⟨⟨Z1287,(R (R Z7223 u46 46) u82 82),Z1287,Z1287⟩,(R u49 Z2597 49),Z3799,(R Z5488 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5662,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z7254 u82 82) u116 116),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,(R u113 Z2738 113),Z3879⟩,⟨⟨(R u15 Z317 15),(R Z6254 u83 83),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7630 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3002,Z4466⟩,⟨⟨Z688,(R Z6915 u82 82),Z688,Z688⟩,(R u48 (R u40 Z2038 40) 48),Z3225,(R Z4842 u106 106)⟩,⟨⟨(R Z1071 u86 86),(R (R Z7114 u46 46) u92 92),(R Z1071 u86 86),(R Z1071 u86 86)⟩,Z2384,Z3536,(R (R Z5040 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5772 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1491,(R (R Z7332 u83 83) u92 92),Z1491,Z1491⟩,(R u102 Z2787 102),(R Z4022 u106 106)⟩,⟨⟨Z406,(R Z6454 u92 92),Z406,Z406⟩,⟨Z1800,(R Z7658 u92 92),Z1800,Z1800⟩,Z3068,Z4546⟩,⟨⟨Z718,Z6970,Z718,Z718⟩,Z2144,(R u127 Z3257 127),(R Z4883 u106 106)⟩,⟨⟨Z1129,Z7144,Z1129,Z1129⟩,(R u113 Z2528 113),Z3616,(R Z5141 u106 106)⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),(R Z6034 u82 82),(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1520,(R Z7411 u92 92),Z1520,Z1520⟩,(R u127 Z2849 127),(R Z4114 u76 76)⟩,⟨⟨(R Z480 u26 26),(R Z6658 u46 46),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1871,Z7703,Z1871,Z1871⟩,(R u63 Z3140 63),(R Z4670 u106 106)⟩,⟨⟨(R u79 Z751 79),Z6991,(R u79 Z751 79),(R u79 Z751 79)⟩,(R Z2240 u108 108),Z3325,(R (R Z4940 u76 76) u86 86)⟩,⟨⟨(R u88 (R Z1232 u86 86) 88),(R (R Z7186 u82 82) u83 83),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,(R u49 Z2545 49),Z3665,(R Z5371 u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6130,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7451,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2943 113),(R Z4270 u86 86)⟩,⟨⟨(R u44 Z581 44),Z6892,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u102 Z1967 102),(R Z7767 u116 116),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R (R Z3203 u46 46) u64 64),(R Z4748 u76 76)⟩,⟨⟨(R Z887 u20 20),(R Z7044 u82 82),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u48 (R u44 Z2259 44) 48),Z3460,(R Z4988 u76 76)⟩,⟨⟨(R u90 Z1333 90),(R (R Z7227 u82 82) u92 92),(R u90 Z1333 90),(R u90 Z1333 90)⟩,(R u113 Z2632 113),Z3813,(R Z5591 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5729,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1413,(R (R Z7279 u46 46) u82 82),Z1413,Z1413⟩,Z2750,Z3886⟩,⟨⟨(R u79 Z341 79),(R Z6286 u83 83),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1736,(R (R Z7639 u46 46) u92 92),Z1736,Z1736⟩,(R Z3012 u106 106),(R Z4486 u106 106)⟩,⟨⟨Z702,(R (R Z6929 u83 83) u116 116),Z702,Z702⟩,(R u48 (R u40 Z2048 40) 48),Z3229,Z4857⟩,⟨⟨Z1081,Z7118,Z1081,Z1081⟩,(R u127 (R u79 Z2446 79) 127),Z3555,(R Z5046 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5820 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1497,(R (R Z7341 u83 83) u92 92),Z1497,Z1497⟩,(R u102 Z2796 102),Z4042⟩,⟨⟨(R u1 Z426 1),Z6494,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1817,(R Z7666 u92 92),Z1817,Z1817⟩,(R u44 Z3087 44),Z4568⟩,⟨⟨Z722,(R Z6974 u92 92),Z722,Z722⟩,(R u44 Z2151 44),(R u127 Z3263 127),Z4891⟩,⟨⟨(R Z1154 u24 24),(R Z7160 u116 116),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2532 113),Z3632,(R Z5177 u106 106)⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),(R Z6054 u92 92),(R (R u68 Z189 68) u76 76),(R (R u68 Z189 68) u76 76)⟩,⟨(R u90 Z1532 90),(R Z7423 u92 92),(R u90 Z1532 90),(R u90 Z1532 90)⟩,Z2859,Z4142⟩,⟨⟨(R u90 Z502 90),(R Z6694 u46 46),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u102 Z1900 102),(R Z7719 u46 46),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 Z3154 127),Z4730⟩,⟨⟨(R u79 Z787 79),(R Z7013 u116 116),(R u79 Z787 79),(R u79 Z787 79)⟩,(R u44 Z2245 44),Z3393,(R (R (R Z4945 u76 76) u86 86) u106 106)⟩,⟨⟨(R Z1259 u26 26),(R Z7192 u82 82),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u49 Z2549 49),Z3756,(R Z5394 u86 86)⟩⟩,⟨⟨⟨Z261,(R Z6174 u82 82),Z261,Z261⟩,⟨Z1606,(R (R Z7483 u46 46) u116 116),Z1606,Z1606⟩,(R u113 Z2953 113),(R (R Z4286 u86 86) u106 106)⟩,⟨⟨(R u15 Z622 15),Z6899,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R u102 Z1971 102) u104 104),Z7796,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,Z3211,Z4760⟩,⟨⟨Z935,(R Z7051 u82 82),Z935,Z935⟩,(R (R Z2317 u46 46) u47 47),Z3489,(R Z5009 u76 76)⟩,⟨⟨(R u90 (R Z1339 u82 82) 90),(R (R Z7232 u82 82) u92 92),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,(R Z2670 u20 20),Z3842,(R Z5601 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5614,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1349,(R Z7238 u82 82),Z1349,Z1349⟩,(R u49 Z2706 49),Z3854⟩,⟨⟨(R Z273 u38 38),(R Z6210 u82 82),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7584 u46 46),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2977,(R Z4308 u86 86)⟩,⟨⟨(R u79 Z648 79),(R (R Z6905 u82 82) u92 92),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1977,(R Z7839 u46 46),Z1977,Z1977⟩,Z3217,(R Z4791 u86 86)⟩,⟨⟨Z1026,Z7071,Z1026,Z1026⟩,Z2342,Z3498,(R Z5018 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5750,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1470,(R (R Z7291 u82 82) u116 116),Z1470,Z1470⟩,Z2775,(R Z3974 u76 76)⟩,⟨⟨Z353,(R Z6338 u116 116),Z353,Z353⟩,⟨Z1786,(R Z7646 u92 92),Z1786,Z1786⟩,(R u127 Z3050 127),Z4510⟩,⟨⟨Z709,Z6936,Z709,Z709⟩,Z2122,(R u127 Z3250 127),Z4866⟩,⟨⟨Z1086,Z7126,Z1086,Z1086⟩,(R u49 Z2514 49),Z3589,(R (R Z5081 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5836,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1504,(R Z7360 u83 83),Z1504,Z1504⟩,(R u63 Z2824 63),(R Z4074 u76 76)⟩,⟨⟨(R u65 Z447 65),Z6546,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u44 Z1826 44),(R (R Z7685 u92 92) u116 116),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R (R (R Z3121 u92 92) u108 108) u116 116),Z4642⟩,⟨⟨(R u79 Z742 79),Z6982,(R u79 Z742 79),(R u79 Z742 79)⟩,(R u44 Z2193 44),(R u127 Z3297 127),(R Z4910 u76 76)⟩,⟨⟨(R Z1181 u83 83),(R Z7170 u116 116),(R Z1181 u83 83),(R Z1181 u83 83)⟩,(R u113 Z2537 113),Z3641,(R Z5342 u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6090 u116 116),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1542,(R Z7432 u92 92),Z1542,Z1542⟩,Z2912,Z4170⟩,⟨⟨(R u15 Z531 15),(R Z6884 u82 82),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1923,(R Z7730 u116 116),Z1923,Z1923⟩,(R u127 Z3166 127),(R Z4739 u76 76)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z7035 u116 116),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u44 Z2251 44),Z3420,(R Z4955 u76 76)⟩,⟨⟨(R u90 Z1267 90),(R (R Z7215 u82 82) u92 92),(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u113 Z2575 113),Z3793,Z5432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5637 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z7244 u46 46) u82 82),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,(R u113 Z2731 113),Z3873⟩,⟨⟨(R Z294 u86 86),(R Z6230 u82 82),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7604,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2992,Z4430⟩,⟨⟨(R u79 Z659 79),(R Z6911 u82 82),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z2027 u104 104),(R (R Z7850 u46 46) u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3222,(R Z4806 u106 106)⟩,⟨⟨Z1063,Z7081,Z1063,Z1063⟩,Z2347,Z3521,(R Z5034 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5766,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1480,(R Z7296 u83 83),Z1480,Z1480⟩,(R Z2779 u38 38),Z4002⟩,⟨⟨(R u88 (R u68 Z391 68) 88),(R Z6438 u116 116),(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1797,(R Z7651 u92 92),Z1797,Z1797⟩,(R u127 Z3061 127),Z4530⟩,⟨⟨Z715,Z6944,Z715,Z715⟩,(R u44 Z2138 44),(R u127 Z3254 127),Z4880⟩,⟨⟨Z1096,Z7135,Z1096,Z1096⟩,(R u113 Z2525 113),Z3613,Z5127⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5850 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1514,(R (R Z7374 u83 83) u116 116),Z1514,Z1514⟩,(R u127 Z2840 127),(R (R Z4096 u76 76) u106 106)⟩,⟨⟨Z455,Z6566,Z455,Z455⟩,⟨(R u44 (R u40 Z1835 40) 44),Z7695,(R u44 (R u40 Z1835 40) 44),(R u44 (R u40 Z1835 40) 44)⟩,(R u63 Z3127 63),(R Z4662 u106 106)⟩,⟨⟨(R u79 Z747 79),(R Z6988 u46 46),(R u79 Z747 79),(R u79 Z747 79)⟩,(R Z2236 u108 108),Z3318,(R Z4920 u76 76)⟩,⟨⟨(R u88 (R u84 Z1225 84) 88),(R (R Z7175 u82 82) u83 83),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,(R u49 Z2542 49),Z3651,(R Z5362 u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6110,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7441 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u49 Z2930 49),(R Z4262 u86 86)⟩,⟨⟨(R u79 Z556 79),(R Z6889 u92 92),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u102 Z1958 102),Z7758,(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R Z3199 u64 64),(R (R Z4744 u76 76) u106 106)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z7041 u82 82) u92 92),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u48 (R u44 Z2255 44) 48),Z3455,(R Z4979 u76 76)⟩,⟨⟨(R u90 Z1320 90),(R (R Z7224 u82 82) u116 116),(R u90 Z1320 90),(R u90 Z1320 90)⟩,(R u49 Z2598 49),Z3800,(R Z5491 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5692 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1400,(R Z7255 u82 82),Z1400,Z1400⟩,(R u113 Z2739 113),Z3880⟩,⟨⟨(R u15 Z320 15),(R Z6262 u83 83),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1712,(R Z7631 u116 116),Z1712,Z1712⟩,(R u90 Z3004 90),Z4470⟩,⟨⟨(R Z692 u16 16),(R Z6917 u83 83),(R Z692 u16 16),(R Z692 u16 16)⟩,(R u48 (R u40 Z2039 40) 48),Z3226,Z4849⟩,⟨⟨(R Z1072 u86 86),(R (R Z7115 u92 92) u116 116),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u102 Z2394 102),Z3540,(R (R Z5041 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5777,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1494,(R (R Z7333 u83 83) u92 92),Z1494,Z1494⟩,Z2790,Z4026⟩,⟨⟨(R u1 Z414 1),(R (R Z6478 u46 46) u92 92),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1808,(R (R Z7663 u46 46) u92 92),Z1808,Z1808⟩,Z3071,Z4550⟩,⟨⟨Z719,(R Z6971 u92 92),Z719,Z719⟩,Z2145,(R u127 Z3258 127),(R Z4886 u106 106)⟩,⟨⟨Z1141,(R Z7149 u116 116),Z1141,Z1141⟩,(R u113 Z2529 113),Z3617,Z5146⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),(R Z6038 u83 83),(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨(R u90 Z1527 90),Z7412,(R u90 Z1527 90),(R u90 Z1527 90)⟩,(R u127 Z2850 127),(R Z4116 u76 76)⟩,⟨⟨(R Z483 u26 26),(R Z6662 u116 116),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1894 u38 38),Z7706,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3151 127),Z4686⟩,⟨⟨(R u79 Z752 79),(R Z6998 u116 116),(R u79 Z752 79),(R u79 Z752 79)⟩,Z2241,Z3375,(R (R Z4941 u76 76) u86 86)⟩,⟨⟨Z1247,(R Z7189 u82 82),Z1247,Z1247⟩,(R u49 Z2546 49),Z3691,(R Z5372 u86 86)⟩⟩,⟨⟨⟨Z244,(R Z6154 u46 46),Z244,Z244⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7459,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2946 113),(R Z4274 u86 86)⟩,⟨⟨(R (R Z586 u4 4) u16 16),Z6893,(R (R Z586 u4 4) u16 16),(R (R Z586 u4 4) u16 16)⟩,⟨(R u102 Z1968 102),Z7768,(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3208,(R Z4749 u76 76)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z7047 u82 82),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,(R u48 (R u44 Z2260 44) 48),Z3462,(R Z5004 u76 76)⟩,⟨⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R Z7228 u82 82) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,(R u113 Z2634 113),Z3817,Z5596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5730,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1447,(R (R (R Z7287 u46 46) u82 82) u116 116),Z1447,Z1447⟩,Z2753,Z3895⟩,⟨⟨(R u79 Z343 79),(R Z6302 u92 92),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1737 u38 38),(R (R Z7640 u92 92) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z3018,Z4490⟩,⟨⟨Z703,(R Z6930 u83 83),Z703,Z703⟩,(R u40 Z2049 40),(R u63 Z3238 63),Z4860⟩,⟨⟨Z1082,Z7119,Z1082,Z1082⟩,(R u127 (R u79 Z2447 79) 127),Z3557,(R Z5048 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5821 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1499,(R Z7344 u83 83),Z1499,Z1499⟩,(R Z2801 u86 86),Z4046⟩,⟨⟨(R u65 Z434 65),(R Z6522 u116 116),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1818,(R Z7677 u92 92),Z1818,Z1818⟩,(R u44 Z3091 44),Z4570⟩,⟨⟨Z723,(R (R Z6978 u46 46) u92 92),Z723,Z723⟩,(R u44 Z2152 44),(R u127 Z3291 127),Z4901⟩,⟨⟨(R u88 Z1158 88),Z7161,(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R u113 Z2533 113),Z3633,(R Z5314 u86 86)⟩⟩,⟨⟨⟨Z194,Z6058,Z194,Z194⟩,⟨(R u90 Z1533 90),(R Z7424 u92 92),(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u40 Z2871 40),Z4146⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z6698 u46 46),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u102 Z1901 102),(R Z7720 u116 116),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u127 Z3162 127),(R Z4733 u76 76)⟩,⟨⟨(R u79 Z792 79),(R Z7023 u46 46),(R u79 Z792 79),(R u79 Z792 79)⟩,(R u44 Z2246 44),Z3395,(R (R Z4946 u76 76) u86 86)⟩,⟨⟨(R Z1260 u26 26),(R Z7193 u82 82),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u49 Z2550 49),Z3763,(R Z5395 u86 86)⟩⟩,⟨⟨⟨Z264,(R Z6182 u82 82),Z264,Z264⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z7484 u46 46),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2955 113),(R Z4290 u86 86)⟩,⟨⟨(R u15 Z634 15),Z6900,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z7812 u46 46) u116 116),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,Z3212,Z4765⟩,⟨⟨(R Z939 u20 20),(R Z7052 u82 82),(R Z939 u20 20),(R Z939 u20 20)⟩,(R (R Z2318 u46 46) u47 47),Z3491,(R Z5011 u76 76)⟩,⟨⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R (R Z7234 u46 46) u82 82) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,(R Z2671 u20 20),Z3843,Z5605⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17847 ok17847)
