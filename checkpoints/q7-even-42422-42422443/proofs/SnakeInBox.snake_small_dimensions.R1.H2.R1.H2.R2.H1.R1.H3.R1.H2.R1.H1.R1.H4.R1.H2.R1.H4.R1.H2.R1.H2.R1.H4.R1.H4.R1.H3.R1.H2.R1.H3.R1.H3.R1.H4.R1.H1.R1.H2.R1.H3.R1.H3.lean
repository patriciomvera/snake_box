import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s32910 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212584779800) (lf 8707691956389057855526) (lf 57349)) (node (lf 1035927981061849222) (lf 1116976278525034520) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7583948817) (lf 981902372551442496) (lf 7583948817) (lf 7583948817)) (node (lf 9445854497302812360920) (lf 846766893925957640) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5033271307) (lf 138549404860468) (lf 7305793459875714990136) (lf 5033271307)) (node (lf 33538930286643) (lf 1116978477548290076) (lf 33538930286643) (lf 33538930286643)) (node (lf 1126020317460381850) (lf 108864469516296) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2023615) (lf 1098959682334261260) (lf 2023615) (lf 2023615))) (node (node (lf 85772108734596) (lf 981896882039767116) (lf 8707809069770579001418) (lf 85772108734596)) (node (lf 138001260109979) (lf 918836583665713198) (lf 138001260109979) (lf 138001260109979)) (node (lf 6912794663) (lf 134151425220644) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 6936714443421567451156) (lf 3424567) (lf 3424567))) (node (node (lf 10537361557) (lf 138546786975760) (lf 10537361557) (lf 10537361557)) (node (lf 127008023109831) (lf 113257214492724) (lf 127008023109831) (lf 127008023109831)) (node (lf 70926084186217) (lf 134153573490756) (lf 70926084186217) (lf 70926084186217)) (node (lf 3195245) (lf 7231871364596804927524) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1204359) (lf 89620667023388) (lf 1099005863568146470) (lf 1204359)) (node (lf 15771984011) (lf 7600878297068635340824) (lf 15771984011) (lf 15771984011)) (node (lf 5973368853) (lf 1117005970708299854) (lf 5973368853) (lf 5973368853)) (node (lf 16846315739) (lf 846774590507466760) (lf 16846315739) (lf 16846315739))) (node (node (lf 81000833945388945089052676) (lf 1135007172595253302) (lf 8707908139066776682552) (lf 81000833945388945089052676)) (node (lf 30239992635415) (lf 7527091322972686172188) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777825) (lf 860290892316508172) (lf 1777825) (lf 1777825)) (node (lf 3227907) (lf 7231889365801174908940) (lf 3227907) (lf 3227907))) (node (node (lf 31337759301653) (lf 117660831318102) (lf 31337759301653) (lf 31337759301653)) (node (lf 68723570810909) (lf 1135019264605519918) (lf 68723570810909) (lf 68723570810909)) (node (lf 1621361843598311524) (lf 860288695306485802) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3547567) (lf 7231889370199221420052) (lf 3547567) (lf 3547567))) (node (node (lf 516123) (lf 1116994970222805008) (lf 516123) (lf 516123)) (node (lf 50033081294923) (lf 1116992771199598646) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224480056519836713138) (lf 134153975357514) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3375485) (lf 8560090981101837107236) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630618117) (lf 981874339434151964) (lf 1098997067743428650) (lf 4630618117)) (node (lf 1941645) (lf 963880281621315608) (lf 1941645) (lf 1941645)) (node (lf 119311441649815) (lf 9150548943038434689100) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067245757) (lf 909830483788398600) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1140973577) (lf 13423108160) (lf 1098989372369879100) (lf 1140973577)) (node (lf 1515577) (lf 918844285615964188) (lf 1515577) (lf 1515577)) (node (lf 1925351) (lf 860285395295158292) (lf 1925351) (lf 1925351)) (node (lf 3293461) (lf 7748479264659274694668) (lf 3293461) (lf 3293461))) (node (node (lf 972865490711134356) (lf 702645106632753168) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11806492703664705601592) (lf 100063074762804) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906726091) (lf 945860937054306354) (lf 15906726091) (lf 15906726091)) (node (lf 3211601) (lf 8707691946493453205524) (lf 3211601) (lf 3211601))) (node (node (lf 2214830097) (lf 927853678659469328) (lf 2214830097) (lf 2214830097)) (node (lf 7315497035) (lf 963872580610555962) (lf 7315497035) (lf 7315497035)) (node (lf 16712130803) (lf 1062977068226936936) (lf 16712130803) (lf 16712130803)) (node (lf 10939662403) (lf 7969840206738331500580) (lf 10939662403) (lf 10939662403)))) (node (node (node (lf 11208351879) (lf 10939662382) (lf 8560172053591711318066) (lf 11208351879)) (node (lf 63225878470707) (lf 8043744270026546003992) (lf 63225878470707) (lf 63225878470707)) (node (lf 119311441666201) (lf 9298276023513268551766) (lf 119311441666201) (lf 119311441666201)) (node (lf 1007735) (lf 134154512121864) (lf 1007735) (lf 1007735))) (node (node (lf 14161240211) (lf 112163609141324) (lf 8707809066472044118084) (lf 14161240211)) (node (lf 16711622809) (lf 963856089681149980) (lf 16711622809) (lf 16711622809)) (node (lf 6778560549) (lf 860278799299035172) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 8560199054298754662412) (lf 3326245) (lf 3326245))) (node (node (lf 14698111123) (lf 85766202163216) (lf 14698111123) (lf 14698111123)) (node (lf 125907571875973) (lf 136347495432244) (lf 125907571875973) (lf 125907571875973)) (node (lf 13429788191944845590604) (lf 909832140706365500) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3440987) (lf 8707754996888236507156) (lf 3440987) (lf 3440987))) (node (node (lf 1466531) (lf 702645108243398680) (lf 1466531) (lf 1466531)) (node (lf 13758931085) (lf 117661166649408) (lf 13758931085) (lf 13758931085)) (node (lf 13872496543862660726840) (lf 1062926485121237000) (lf 13872496543862660726840) (lf 13872496543862660726840)) (node (lf 117658683621392) (lf 1098993768805842980) (lf 117658683621392) (lf 117658683621392))))) (node (node (node (node (lf 90119) (lf 927831143637172248) (lf 8560136018197622521894) (lf 90119)) (node (lf 1908903) (lf 83567179104280) (lf 1908903) (lf 1908903)) (node (lf 1513271052682756112) (lf 136347495825472) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 9445854497302006923448) (lf 972867685371379720) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10403029131) (lf 109963377926198) (lf 8560172056890246201400) (lf 10403029131)) (node (lf 33538661834773) (lf 85766202359836) (lf 33538661834773) (lf 33538661834773)) (node (lf 16980336845) (lf 127556167467016) (lf 16980336845) (lf 16980336845)) (node (lf 8658067569) (lf 6936714439023520940044) (lf 8658067569) (lf 8658067569))) (node (node (lf 5838921751) (lf 1117004870861127756) (lf 1099005865984065610) (lf 5838921751)) (node (lf 9224227824150619963546) (lf 112155286831150) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15638257831) (lf 860290894061338662) (lf 15638257831) (lf 15638257831)) (node (lf 3440955) (lf 8560027921910960783380) (lf 3440955) (lf 3440955))) (node (node (lf 10805813397) (lf 13422198800) (lf 10805813397) (lf 10805813397)) (node (lf 8486466154191170060422) (lf 1135024762163740724) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986896947) (lf 972886383981690950) (lf 7986896947) (lf 7986896947)) (node (lf 3285391) (lf 1098969579549671460) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 878301993364799516) (lf 6936804527508742930474) (lf 1335435)) (node (lf 1400973) (lf 7527109335172172431384) (lf 1400973) (lf 1400973)) (node (lf 186922882973716) (lf 1117010368754810966) (lf 186922882973716) (lf 186922882973716)) (node (lf 16846119099) (lf 1062947375842476040) (lf 16846119099) (lf 16846119099))) (node (node (lf 13758472331) (lf 109963646361658) (lf 7748515319844572790844) (lf 13758472331)) (node (lf 93696104730989123407855638) (lf 7527109337371195686940) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876645) (lf 909832137485139980) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 8560090967907697573900) (lf 3350935) (lf 3350935))) (node (node (lf 48932092846089) (lf 119857707090010) (lf 48932092846089) (lf 48932092846089)) (node (lf 16980091067) (lf 117655261069358) (lf 16980091067) (lf 16980091067)) (node (lf 15638257865) (lf 909832139498405930) (lf 15638257865) (lf 15638257865)) (node (lf 3293509) (lf 7453286327881157722132) (lf 3293509) (lf 3293509))) (node (node (lf 1319067) (lf 113254932676624) (lf 1319067) (lf 1319067)) (node (lf 99740291233316286277107722) (lf 981894682144096310) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1135043461982863588) (lf 1062964973599031378) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3506557) (lf 7231952429390097743908) (lf 3506557) (lf 3506557)))) (node (node (node (lf 10000375941) (lf 1116982328255512604) (lf 7305739413381651562546) (lf 10000375941)) (node (lf 25841409253391) (lf 1135017067461705752) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108004270019068054) (lf 9298276018015710412876) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17249050869) (lf 134153035546632) (lf 17249050869) (lf 17249050869))) (node (node (lf 5570207763) (lf 113262784528448) (lf 8560262131081817030716) (lf 5570207763)) (node (lf 35737953558553) (lf 109961632677916) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990891) (lf 882810540257738772) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 1098981672567144460) (lf 3391773) (lf 3391773))) (node (node (lf 972878685320454292) (lf 83567178874896) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 565315) (lf 109963645501492) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 134153237839922) (lf 16846250187) (lf 16846250187)) (node (lf 3162451) (lf 7453331363877431509012) (lf 3162451) (lf 3162451))) (node (node (lf 4362346513) (lf 1117004865827602448) (lf 4362346513) (lf 4362346513)) (node (lf 59928551710733) (lf 918844287629230138) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880279) (lf 134156257845356) (lf 16577880279) (lf 16577880279)) (node (lf 10939170832) (lf 7453367401470543560740) (lf 10939170832) (lf 10939170832)))) (node (node (node (lf 13356032135) (lf 100066497314868) (lf 1098997068280299570) (lf 13356032135)) (node (lf 92487031301390908245950482) (lf 1116976278525575192) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16711884953) (lf 127556167467103) (lf 16711884953) (lf 16711884953)) (node (lf 974959) (lf 134155988697096) (lf 974959) (lf 974959))) (node (node (lf 29139004497941) (lf 119860190535770) (lf 1098997069488259140) (lf 29139004497941)) (node (lf 67624059232307) (lf 100059182432302) (lf 67624059232307) (lf 67624059232307)) (node (lf 15638241445) (lf 860290893927120932) (lf 15638241445) (lf 15638241445)) (node (lf 3326247) (lf 8707809035685718540300) (lf 3326247) (lf 3326247))) (node (node (lf 8043618171440365453450) (lf 963856087935844368) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8412634141899923931268) (lf 117661166649396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980484325) (lf 1062954528037240892) (lf 16980484325) (lf 16980484325)) (node (lf 3318163) (lf 8707773011286746021908) (lf 3318163) (lf 3318163))) (node (node (lf 1315106069256880132) (lf 900805697581842456) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1695823) (lf 138551887888448) (lf 1695823) (lf 1695823)) (node (lf 136905775554777) (lf 801722100888010760) (lf 136905775554777) (lf 136905775554777)) (node (lf 13087146000) (lf 8707908128071660404772) (lf 13087146000) (lf 13087146000))))) (node (node (node (node (lf 548883) (lf 981874339165716504) (lf 7969876236634862157862) (lf 548883)) (node (lf 1908921) (lf 963853888912785432) (lf 1908921) (lf 1908921)) (node (lf 102158438020456222074355730) (lf 963882483865796684) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389615707) (lf 801731996492808200) (lf 8389615707) (lf 8389615707))) (node (node (lf 13624270987) (lf 927841589735833654) (lf 7969903268128231079992) (lf 13624270987)) (node (lf 31339638464533) (lf 963856087936040988) (lf 31339638464533) (lf 31339638464533)) (node (lf 1679517) (lf 16375341064) (lf 1679517) (lf 1679517)) (node (lf 8657969217) (lf 7748371178268217606156) (lf 8657969217) (lf 8657969217))) (node (node (lf 14429659287) (lf 981897979403911246) (lf 1098997070427783250) (lf 14429659287)) (node (lf 35738222026781) (lf 138546787123246) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577781927) (lf 909832139229970470) (lf 16577781927) (lf 16577781927)) (node (lf 3244349) (lf 6789149498030877360148) (lf 3244349) (lf 3244349))) (node (node (lf 12684861589) (lf 119852807651344) (lf 12684861589) (lf 12684861589)) (node (lf 128107668906183) (lf 136347495825460) (lf 128107668906183) (lf 128107668906183)) (node (lf 16846332147) (lf 134153706922054) (lf 16846332147) (lf 16846332147)) (node (lf 3375481) (lf 8560054952304818077732) (lf 3375481) (lf 3375481)))) (node (node (node (lf 7158066364012550996100) (lf 109962102800412) (lf 8560136020396645777450) (lf 7158066364012550996100)) (node (lf 15906201765) (lf 918817891968090136) (lf 15906201765) (lf 15906201765)) (node (lf 65426780905495) (lf 1135026966287581274) (lf 65426780905495) (lf 65426780905495)) (node (lf 1711438235534573676) (lf 891813885987192840) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 918820095354028164) (lf 927843788759089210) (lf 1098986073834946620) (lf 918820095354028164)) (node (lf 135802102669491) (lf 9297996768450533867548) (lf 135802102669491) (lf 135802102669491)) (node (lf 843843) (lf 1044940126306500620) (lf 843843) (lf 843843)) (node (lf 3293449) (lf 7453313345080875483148) (lf 3293449) (lf 3293449))) (node (node (lf 84628054252196339615170568) (lf 1135026963804553306) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564735) (lf 1135026961187029038) (lf 1564735) (lf 1564735)) (node (lf 1117020816129425608) (lf 1062954526829281322) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227975) (lf 1098976175545794580) (lf 3227975) (lf 3227975))) (node (node (lf 1269911) (lf 138546787123216) (lf 1269911) (lf 1269911)) (node (lf 129207314800843) (lf 7896125297933001785398) (lf 129207314800843) (lf 129207314800843)) (node (lf 138555110105316) (lf 134154512228434) (lf 138555110105316) (lf 138555110105316)) (node (lf 3408255) (lf 7969822192339821985828) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221798021) (lf 10939170862) (lf 1098979476093993010) (lf 13221798021)) (node (lf 1466419) (lf 918817894384107544) (lf 1466419) (lf 1466419)) (node (lf 8120901719) (lf 9150566958536455831630) (lf 8120901719) (lf 8120901719)) (node (lf 16980549869) (lf 1062957271447273480) (lf 16980549869) (lf 16980549869))) (node (node (lf 5570453523) (lf 119859854393408) (lf 1099005865044541500) (lf 5570453523)) (node (lf 66524816023605) (lf 7896125283639350624284) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990819) (lf 972858889278578708) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 8560172032700990390284) (lf 3408159) (lf 3408159))) (node (node (lf 3959644179) (lf 963853888912556048) (lf 3959644179) (lf 3959644179)) (node (lf 1614019) (lf 102262098051124) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 882810542673657912) (lf 1941613) (lf 1941613)) (node (lf 3539285) (lf 1098981673104015380) (lf 3539285) (lf 3539285))) (node (node (lf 1335331) (lf 981902372551442448) (lf 1335331) (lf 1335331)) (node (lf 59928551661581) (lf 9298077849736501100602) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577650871) (lf 801717702841434120) (lf 16577650871) (lf 16577650871)) (node (lf 10939269136) (lf 1098986072224333860) (lf 10939269136) (lf 10939269136)))) (node (node (node (lf 1188959098322862084) (lf 10939269172) (lf 7231970454783723536440) (lf 1188959098322862084)) (node (lf 133603213631667) (lf 819740897712652316) (lf 133603213631667) (lf 133603213631667)) (node (lf 12765570287405265141786) (lf 105013292728328) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2105595) (lf 6789068428839538032652) (lf 2105595) (lf 2105595))) (node (node (lf 83417800140907063963435012) (lf 136352864952440) (lf 7748542346939895201862) (lf 83417800140907063963435012)) (node (lf 67623924883483) (lf 112155286732846) (lf 67623924883483) (lf 67623924883483)) (node (lf 16443547845) (lf 909832139095752740) (lf 16443547845) (lf 16443547845)) (node (lf 3359023) (lf 1098997065730162700) (lf 3359023) (lf 3359023))) (node (node (lf 33537050976269) (lf 100059182383120) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736550504854511682) (lf 927853678659469364) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1957999) (lf 909834889686761540) (lf 1957999) (lf 1957999)) (node (lf 3309923) (lf 1098993767732101140) (lf 3309923) (lf 3309923))) (node (node (lf 1876133) (lf 702645112269930520) (lf 1876133) (lf 1876133)) (node (lf 113813078204559) (lf 112157702848576) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303956283625) (lf 945837291111350280) (lf 141303956283625) (lf 141303956283625)) (node (lf 138551552344080) (lf 6936777503711955402790) (lf 138551552344080) (lf 138551552344080))))) (node (node (node (node (lf 1204357) (lf 1116982327987077144) (lf 1098987171870195750) (lf 1204357)) (node (lf 10994736874783047434250) (lf 1134990677303001112) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1089988771729391762) (lf 1135019269706186828) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599027) (lf 846770192460890120) (lf 16980599027) (lf 16980599027))) (node (node (lf 7453250302387237781643) (lf 981884785264377910) (lf 1098993770148020280) (lf 7453250302387237781643)) (node (lf 1499191) (lf 1134992876326256668) (lf 1499191) (lf 1499191)) (node (lf 778331) (lf 860278797688422412) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 6567788564747913576460) (lf 3162371) (lf 3162371))) (node (node (lf 14429905047) (lf 1135020368882270286) (lf 1099005866923589720) (lf 14429905047)) (node (lf 68723570860061) (lf 963882476215304238) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642343) (lf 1062954526560845862) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408193) (lf 8707610881700160389140) (lf 3408193) (lf 3408193))) (node (node (lf 270359) (lf 100059853537296) (lf 270359) (lf 270359)) (node (lf 1044953874296258756) (lf 109963377115190) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16577880243) (lf 1044946171204460618) (lf 16577880243) (lf 16577880243)) (node (lf 3506553) (lf 6936777502612443775012) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2483101701) (lf 927831143905607708) (lf 8560172049193664806954) (lf 2483101701)) (node (lf 1351821) (lf 1116976278525181976) (lf 1351821) (lf 1351821)) (node (lf 119311441748167) (lf 8043708269816829296716) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711436586065690684) (lf 1044936275599491080) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 5301985295) (lf 107214866874426) (lf 1098987173346590780) (lf 5301985295)) (node (lf 9076653869361651925158) (lf 963856087936139292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925349) (lf 134149814607884) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 8707691942095406694412) (lf 3244301) (lf 3244301))) (node (node (lf 101715631349909) (lf 138549404860528) (lf 101715631349909) (lf 101715631349909)) (node (lf 516143) (lf 837769590141796404) (lf 516143) (lf 516143)) (node (lf 8255266859) (lf 846774592856358962) (lf 8255266859) (lf 8255266859)) (node (lf 3195211) (lf 7453313349478921994260) (lf 3195211) (lf 3195211))) (node (node (lf 1564823) (lf 119860189937680) (lf 1564823) (lf 1564823)) (node (lf 8634004080183119200394) (lf 9298276005921082507318) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121147479) (lf 1062968266563772504) (lf 8121147479) (lf 8121147479)) (node (lf 3539327) (lf 7231970443788607258660) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4764803079) (lf 13086752814) (lf 8707709977384637136946) (lf 4764803079)) (node (lf 32439150206995) (lf 8043708241229526974488) (lf 32439150206995) (lf 32439150206995)) (node (lf 14564384969) (lf 9150566962934502342742) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345131196) (lf 134153975185416) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14161191059) (lf 136352529055808) (lf 7748542345840383574084) (lf 14161191059)) (node (lf 11511308765289750364184) (lf 7896134290838605381660) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 7047258181) (lf 1062954525352886292) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 8707754992490189996044) (lf 3195173) (lf 3195173))) (node (node (lf 10537361547) (lf 1134990677302771728) (lf 10537361547) (lf 10537361547)) (node (lf 1613893) (lf 113254932676660) (lf 1613893) (lf 1613893)) (node (lf 110016824881924623630630988) (lf 1062954527768805432) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3490135) (lf 8560172037099036901396) (lf 3490135) (lf 3490135))) (node (node (lf 417827) (lf 136347495825424) (lf 417827) (lf 417827)) (node (lf 15906480331) (lf 1135009369001164858) (lf 15906480331) (lf 15906480331)) (node (lf 66527500640313) (lf 891789696731021320) (lf 66527500640313) (lf 66527500640313)) (node (lf 112161125400592) (lf 8707773020082839044132) (lf 112161125400592) (lf 112161125400592)))) (node (node (node (lf 1138699) (lf 117658683621428) (lf 7969840217733447778360) (lf 1138699)) (node (lf 1089973376620322978) (lf 927827290380156956) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16846119123) (lf 105015306240008) (lf 16846119123) (lf 16846119123)) (node (lf 2056439) (lf 7748299120674179547148) (lf 2056439) (lf 2056439))) (node (node (lf 702645114753925252) (lf 927853684363739212) (lf 1098997069622476870) (lf 702645114753925252)) (node (lf 103916399648923) (lf 981884780365135918) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892455) (lf 1044940127917113380) (lf 1892455) (lf 1892455)) (node (lf 3227955) (lf 6125057704176870785044) (lf 3227955) (lf 3227955))) (node (node (lf 10478020867438799962124) (lf 112155286683664) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 118211393167559) (lf 1117004865827602484) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943823) (lf 1044942878508122180) (lf 16040943823) (lf 16040943823)) (node (lf 3228009) (lf 8707908119275567382548) (lf 3228009) (lf 3228009))) (node (node (lf 56628003266567) (lf 83567179055128) (lf 56628003266567) (lf 56628003266567)) (node (lf 130855776895118) (lf 981897974504865856) (lf 130855776895118) (lf 130855776895118)) (node (lf 136905641238713) (lf 134150350864392) (lf 136905641238713) (lf 136905641238713)) (node (lf 878301993096364056) (lf 6936804525309719674918) (lf 878301993096364056) (lf 878301993096364056)))))) (node (node (node (node (node (lf 90117) (lf 109964250251288) (lf 1098979475288686630) (lf 90117)) (node (lf 1368229) (lf 1134990677302951960) (lf 1368229) (lf 1368229)) (node (lf 7583932433) (lf 117655261069376) (lf 7583932433) (lf 7583932433)) (node (lf 9445854497302812360888) (lf 882795691481792520) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2885902347) (lf 837769597188259894) (lf 7453367412465659838520) (lf 2885902347)) (node (lf 31339638579237) (lf 1134992876326207516) (lf 31339638579237) (lf 31339638579237)) (node (lf 1794253) (lf 111063492804616) (lf 1794253) (lf 1794253)) (node (lf 1958079) (lf 6125057699778824273932) (lf 1958079) (lf 1958079))) (node (node (lf 1237015) (lf 112161125695564) (lf 1098993771355979850) (lf 1237015)) (node (lf 7010609527555859234970) (lf 981886979388424238) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16040927463) (lf 860280998456541222) (lf 16040927463) (lf 16040927463)) (node (lf 3277113) (lf 7231862348601457147924) (lf 3277113) (lf 3277113))) (node (node (lf 10537361549) (lf 100059182432272) (lf 10537361549) (lf 10537361549)) (node (lf 8486466157489772093634) (lf 1135020364117164084) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584194665) (lf 134153572704324) (lf 7584194665) (lf 7584194665)) (node (lf 3244397) (lf 7305658340891777351716) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1335431) (lf 89620667072540) (lf 1099008062591434790) (lf 1335431)) (node (lf 1053944578863022218) (lf 819738702581776408) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5570600981) (lf 1135020369217814606) (lf 5570600981) (lf 5570600981)) (node (lf 16846315707) (lf 882803388063301640) (lf 16846315707) (lf 16846315707))) (node (node (lf 9887797105876965343236) (lf 1135014320695902262) (lf 1099005864776106040) (lf 9887797105876965343236)) (node (lf 65424633258023) (lf 7600878299267658596380) (lf 65424633258023) (lf 65424633258023)) (node (lf 2105505) (lf 882810539720867852) (lf 2105505) (lf 2105505)) (node (lf 3252619) (lf 8560054939110678544396) (lf 3252619) (lf 3252619))) (node (node (lf 31337759285257) (lf 1117010366271782998) (lf 31337759285257) (lf 31337759285257)) (node (lf 11658630518499585720348) (lf 981897974504865838) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1621361844068098150) (lf 860290894329774122) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3178821) (lf 1098971777499217940) (lf 3178821) (lf 3178821))) (node (node (lf 778267) (lf 1135009369000722448) (lf 778267) (lf 778267)) (node (lf 99740291233317385855918146) (lf 1135007169977516086) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 139104933028083) (lf 972892981051457618) (lf 139104933028083) (lf 139104933028083)) (node (lf 3391869) (lf 8707664933691781955620) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2483200005) (lf 981891931620196380) (lf 1099005863836581930) (lf 2483200005)) (node (lf 15906152589) (lf 981894680130830360) (lf 15906152589) (lf 15906152589)) (node (lf 135804116164807) (lf 9298122895628379537484) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599021) (lf 972880879511109640) (lf 16980599021) (lf 16980599021))) (node (node (lf 1140957193) (lf 112161125400640) (lf 7969939299124273365052) (lf 1140957193)) (node (lf 35737953558581) (lf 927851484870721564) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990887) (lf 860288693830090772) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 7969840193544191967244) (lf 3424537) (lf 3424537))) (node (node (lf 7969822190145161576596) (lf 83566373568528) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 96718788228421268288241696) (lf 1116992771199516724) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726059) (lf 972882534818578482) (lf 15906726059) (lf 15906726059)) (node (lf 3244369) (lf 1098979474080727060) (lf 3244369) (lf 3244369))) (node (node (lf 4362346525) (lf 963882476215304208) (lf 4362346525) (lf 4362346525)) (node (lf 5167996941) (lf 102262098100282) (lf 5167996941) (lf 5167996941)) (node (lf 16712130791) (lf 134155988697151) (lf 16712130791) (lf 16712130791)) (node (lf 89620398407696) (lf 8560136017098110894116) (lf 89620398407696) (lf 89620398407696)))) (node (node (node (lf 13355835527) (lf 136350381572142) (lf 1098986073163857970) (lf 13355835527)) (node (lf 63225878437907) (lf 963853890657894424) (lf 63225878437907) (lf 63225878437907)) (node (lf 136903762043033) (lf 1135043453861691504) (lf 136903762043033) (lf 136903762043033)) (node (lf 1007727) (lf 1062968266563715080) (lf 1007727) (lf 1007727))) (node (node (lf 14161436819) (lf 112163609403468) (lf 1098993770953326660) (lf 14161436819)) (node (lf 136351858475160) (lf 9150548916650155622428) (lf 136351858475160) (lf 136351858475160)) (node (lf 15906709733) (lf 860280998322323492) (lf 15906709733) (lf 15906709733)) (node (lf 3162407) (lf 8707773006888699510796) (lf 3162407) (lf 3162407))) (node (node (lf 12550627467) (lf 109961631989776) (lf 12550627467) (lf 12550627467)) (node (lf 125907840311429) (lf 138546787123252) (lf 125907840311429) (lf 125907840311429)) (node (lf 13429788193594314358860) (lf 945860937725395004) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3473755) (lf 1098987170662236180) (lf 3473755) (lf 3473755))) (node (node (lf 1351717) (lf 6715317487938654404632) (lf 1351717) (lf 1351717)) (node (lf 130305886822541) (lf 119860189937728) (lf 130305886822541) (lf 130305886822541)) (node (lf 113643749955258445145505848) (lf 134149813927944) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 119857706909712) (lf 8560262117887677497380) (lf 119857706909712) (lf 119857706909712))))) (node (node (node (node (lf 155655) (lf 927848735823216664) (lf 8707709970787567370278) (lf 155655)) (node (lf 1515685) (lf 109961363750936) (lf 1515685) (lf 1515685)) (node (lf 1728595) (lf 138546787516480) (lf 1728595) (lf 1728595)) (node (lf 9445854496202495295672) (lf 1044925280483049480) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 11476770955) (lf 109964250497078) (lf 8707746009480191049784) (lf 11476770955)) (node (lf 29140480991253) (lf 109961632186396) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698520733) (lf 129755190755336) (lf 14698520733) (lf 14698520733)) (node (lf 8658067521) (lf 7231862344203410636812) (lf 8658067521) (lf 8658067521))) (node (node (lf 10268893331) (lf 1135019267223158860) (lf 1099008065007353930) (lf 10268893331)) (node (lf 9224227823600260169882) (lf 119852807749678) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911047) (lf 846767995786592294) (lf 16040911047) (lf 16040911047)) (node (lf 3473723) (lf 8707601874500905631764) (lf 3473723) (lf 3473723))) (node (node (lf 10805813389) (lf 112155286732816) (lf 10805813389) (lf 10805813389)) (node (lf 8486466157489704943750) (lf 119854284357684) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255332403) (lf 1044943978019749958) (lf 8255332403) (lf 8255332403)) (node (lf 3482023) (lf 6567806592340562624548) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 837759151358033948) (lf 7231952432688632627242) (lf 1597579)) (node (lf 1941675) (lf 837753101091291160) (lf 1941675) (lf 1941675)) (node (lf 186922882859028) (lf 1135024767264325718) (lf 186922882859028) (lf 186922882859028)) (node (lf 9298289549712696230074) (lf 134152364376072) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537246853) (lf 109964250529850) (lf 7969876248729490063420) (lf 10537246853)) (node (lf 93696104730989123407757334) (lf 7896044218846057807900) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 827459) (lf 945860934504169484) (lf 827459) (lf 827459)) (node (lf 3178761) (lf 1098976175008923660) (lf 3178761) (lf 3178761))) (node (node (lf 84626873552489231146975240) (lf 119859854573658) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 139100906021021) (lf 1135024762163740718) (lf 139100906021021) (lf 139100906021021)) (node (lf 16712016101) (lf 945860936517435434) (lf 16712016101) (lf 16712016101)) (node (lf 3342661) (lf 7969795161945964691476) (lf 3342661) (lf 3342661))) (node (node (lf 1319063) (lf 117653516058640) (lf 1319063) (lf 1319063)) (node (lf 120410416455883) (lf 109963377508406) (lf 120410416455883) (lf 120410416455883)) (node (lf 138555110105330) (lf 1062964968028889170) (lf 138555110105330) (lf 138555110105330)) (node (lf 3539325) (lf 7305739405685070168100) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13221601413) (lf 1116999920441557020) (lf 7748461271151486107698) (lf 13221601413)) (node (lf 61026049810471) (lf 7600977376260437671960) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108004270018969750) (lf 8043744299713359953998) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141304224719037) (lf 909834881834975240) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3422740499) (lf 117658683621440) (lf 8707836083671761879100) (lf 3422740499)) (node (lf 66524816023607) (lf 1117002669220626460) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925315) (lf 882786897200971796) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 7453367388276404027404) (lf 3490077) (lf 3490077))) (node (node (lf 1269787) (lf 109961363521552) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 918836583665713204) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 134152364744754) (lf 16846250155) (lf 16846250155)) (node (lf 3391829) (lf 7969840197942238478356) (lf 3391829) (lf 3391829))) (node (node (lf 10805813401) (lf 1135019264605519888) (lf 10805813401) (lf 10805813401)) (node (lf 7315497029) (lf 109963645943866) (lf 7315497029) (lf 7315497029)) (node (lf 16577880247) (lf 134156257165407) (lf 16577880247) (lf 16577880247)) (node (lf 100066497314832) (lf 7969876235535350530084) (lf 100066497314832) (lf 100066497314832)))) (node (node (node (lf 891803995751956615) (lf 100060054863924) (lf 8707908135768241799218) (lf 891803995751956615)) (node (lf 92487031319405306755432466) (lf 1134990677303492632) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 136903761928345) (lf 16376127583) (lf 136903761928345) (lf 136903761928345)) (node (lf 974943) (lf 134156257165320) (lf 974943) (lf 974943))) (node (node (lf 1946361877) (lf 119860190797914) (lf 8707908145663846449220) (lf 1946361877)) (node (lf 33539064422427) (lf 102258474123310) (lf 33539064422427) (lf 33539064422427)) (node (lf 16443613413) (lf 846766896274964516) (lf 16443613413) (lf 16443613413)) (node (lf 3162411) (lf 1098993767195230220) (lf 3162411) (lf 3162411))) (node (node (lf 1286173) (lf 85769423388688) (lf 1286173) (lf 1286173)) (node (lf 1026930679425286276) (lf 119860189937716) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676941) (lf 134153237921852) (lf 15906676941) (lf 15906676941)) (node (lf 3514795) (lf 1098989369685524500) (lf 3514795) (lf 3514795))) (node (node (lf 10773348927598900822020) (lf 7526974227183351070744) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5302214727) (lf 927853678659469376) (lf 5302214727) (lf 5302214727)) (node (lf 136905775554745) (lf 828743699054886920) (lf 136905775554745) (lf 136905775554745)) (node (lf 136350381572112) (lf 1099005863433928740) (lf 136350381572112) (lf 136350381572112))))) (node (node (node (node (lf 77978150488493595035746308) (lf 981891931351760920) (lf 8707745999584586399782) (lf 77978150488493595035746308)) (node (lf 127555698213028) (lf 981868287690702872) (lf 127555698213028) (lf 127555698213028)) (node (lf 120410953375891) (lf 981896882375311436) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389615675) (lf 828753594659684360) (lf 8389615675) (lf 8389615675))) (node (node (lf 11476885643) (lf 927848737836482614) (lf 8707773031077955321912) (lf 11476885643)) (node (lf 33538661720085) (lf 981870486713958428) (lf 33538661720085) (lf 33538661720085)) (node (lf 2072733) (lf 860268902083624972) (lf 2072733) (lf 2072733)) (node (lf 17249050873) (lf 8560027917512914272268) (lf 17249050873) (lf 17249050873))) (node (node (lf 12282159251) (lf 113260637323342) (lf 8707908153360427843666) (lf 12282159251)) (node (lf 68723839311931) (lf 112163608428590) (lf 68723839311931) (lf 68723839311931)) (node (lf 15503777959) (lf 945860936248999974) (lf 15503777959) (lf 15503777959)) (node (lf 3277117) (lf 6936723450620822208532) (lf 3277117) (lf 3277117))) (node (node (lf 12684861581) (lf 7516618768) (lf 12684861581) (lf 12684861581)) (node (lf 128107668906181) (lf 138546787516468) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443662547) (lf 945866985240674378) (lf 16443662547) (lf 16443662547)) (node (lf 3408249) (lf 8707628904894762926116) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1089541) (lf 109964250284060) (lf 1098981674580410410) (lf 1089541)) (node (lf 12684976269) (lf 927825091357048856) (lf 12684976269) (lf 12684976269)) (node (lf 103367511432038939215151174) (lf 136352864600176) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020102025499227553852) (lf 909828284765110280) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1171471) (lf 963872585778118714) (lf 7453376421863937851452) (lf 1171471)) (node (lf 100617327796375) (lf 109961632284700) (lf 100617327796375) (lf 100617327796375)) (node (lf 942187) (lf 1062954524816015372) (lf 942187) (lf 942187)) (node (lf 3326217) (lf 7748461250260765179916) (lf 3326217) (lf 3326217))) (node (node (lf 84628054252200188107194376) (lf 1135026965952036954) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 532543) (lf 136347495825454) (lf 532543) (lf 532543)) (node (lf 1925227) (lf 134153237774378) (lf 1925227) (lf 1925227)) (node (lf 3293511) (lf 6936804515414115024916) (lf 3293511) (lf 3293511))) (node (node (lf 1269903) (lf 112163608428560) (lf 1269903) (lf 1269903)) (node (lf 129206509461643) (lf 9150503894947532996662) (lf 129206509461643) (lf 129206509461643)) (node (lf 2023543) (lf 1044953873624399960) (lf 2023543) (lf 2023543)) (node (lf 3441023) (lf 8560118002699601379364) (lf 3441023) (lf 3441023)))) (node (node (node (lf 882795696851353733) (lf 100066497314862) (lf 7231970451485188653106) (lf 882795696851353733)) (node (lf 32439284441139) (lf 9150503878454858579992) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973401625) (lf 9298140911126400680014) (lf 5973401625) (lf 5973401625)) (node (lf 139104664527037) (lf 134153572483080) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10134659219) (lf 10939662400) (lf 1099008064067829820) (lf 10134659219)) (node (lf 66524279119897) (lf 918820093407363100) (lf 66524279119897) (lf 66524279119897)) (node (lf 8929278100447367282850) (lf 972882532805312532) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 8707745985290935238668) (lf 3490079) (lf 3490079))) (node (node (lf 3959644171) (lf 981868287690473488) (lf 3959644171) (lf 3959644171)) (node (lf 1630403) (lf 1135009369000722484) (lf 1630403) (lf 1630403)) (node (lf 68727060930667) (lf 891817741928415288) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359063) (lf 7305793440084505690132) (lf 3359063) (lf 3359063))) (node (node (lf 303139) (lf 117655261069328) (lf 303139) (lf 303139)) (node (lf 13758980293) (lf 927843785336537146) (lf 13758980293) (lf 13758980293)) (node (lf 9150697582724241866934) (lf 828739301008310280) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 13086752784) (lf 7969885242734605287460) (lf 13086752784) (lf 13086752784)))) (node (node (node (lf 1188963496369373188) (lf 4496818228) (lf 7305757431078695960632) (lf 1188963496369373188)) (node (lf 133602945163411) (lf 837755296490569756) (lf 133602945163411) (lf 133602945163411)) (node (lf 12765696389844703002650) (lf 105014366601224) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2105591) (lf 6936642381429482881036) (lf 2105591) (lf 2105591))) (node (node (lf 86321931657363) (lf 136352865214584) (lf 1098989373040967750) (lf 86321931657363)) (node (lf 94905178124558541550665754) (lf 138546787024942) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443547813) (lf 909817291058266148) (lf 16443547813) (lf 16443547813)) (node (lf 3457327) (lf 8707908114877520871436) (lf 3457327) (lf 3457327))) (node (node (lf 85835946946058649289785356) (lf 102258474074128) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12027664488512300269574) (lf 963882476215304244) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584211023) (lf 909834883244310596) (lf 7584211023) (lf 7584211023)) (node (lf 3342691) (lf 8560262109091584475156) (lf 3342691) (lf 3342691))) (node (node (lf 1368103) (lf 9150287705672744402968) (lf 1368103) (lf 1368103)) (node (lf 131405532684431) (lf 1117004865827602496) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303956283609) (lf 972858889278226440) (lf 141303956283609) (lf 141303956283609)) (node (lf 878287699444989976) (lf 7231925408891845099558) (lf 878287699444989976) (lf 878287699444989976))))) (node (node (node (node (lf 1335429) (lf 1116999920173121560) (lf 8707773021182350671910) (lf 1335429)) (node (lf 10994736881380117200906) (lf 819738699360550936) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1089990970752647314) (lf 963883583377424462) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599019) (lf 882798990016725000) (lf 16980599019) (lf 16980599019))) (node (node (lf 1155085) (lf 981891933365026870) (lf 8560262128882793775160) (lf 1155085)) (node (lf 31339772796967) (lf 6863008536317934354460) (lf 31339772796967) (lf 31339772796967)) (node (lf 778327) (lf 860280996711710732) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 6936723446222775697420) (lf 3187075) (lf 3187075))) (node (node (lf 7896026202252887867526) (lf 981902377450422358) (lf 1099008065946878040) (lf 7896026202252887867526)) (node (lf 35738221977629) (lf 981896874993221678) (lf 35738221977629) (lf 35738221977629)) (node (lf 66528037642341) (lf 134153237741606) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440961) (lf 1098969578475929620) (lf 3440961) (lf 3440961))) (node (node (lf 778273) (lf 109963377033232) (lf 778273) (lf 778273)) (node (lf 127557845983430) (lf 918834384642506806) (lf 127557845983430) (lf 127557845983430)) (node (lf 16846315731) (lf 1062960575552520266) (lf 16846315731) (lf 16846315731)) (node (lf 3539321) (lf 7231925407792333471780) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630585349) (lf 927848736091652124) (lf 1098986072626987050) (lf 4630585349)) (node (lf 1941669) (lf 1134990677303099416) (lf 1941669) (lf 1941669)) (node (lf 135804250415315) (lf 9150512914241415659596) (lf 135804250415315) (lf 135804250415315)) (node (lf 1711438235534458940) (lf 1062950674377408520) (lf 1711438235534458940) (lf 1711438235534458940))) (node (node (lf 13892706443) (lf 1116994973108994106) (lf 7969903270327254335548) (lf 13892706443)) (node (lf 9076653869361651925142) (lf 85769423683612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990885) (lf 860277698713649172) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 1098979473543856140) (lf 3293453) (lf 3293453))) (node (node (lf 119307817394325) (lf 138551552344176) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564859) (lf 100059853537332) (lf 1564859) (lf 1564859)) (node (lf 7181262891) (lf 882810542271004722) (lf 7181262891) (lf 7181262891)) (node (lf 3244363) (lf 7748461254658811691028) (lf 3244363) (lf 3244363))) (node (node (lf 1564815) (lf 13422690320) (lf 1564815) (lf 1564815)) (node (lf 8634058123378647646346) (lf 109963645550650) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121147447) (lf 134154914824255) (lf 8121147447) (lf 8121147447)) (node (lf 10939293712) (lf 7305757420083579682852) (lf 10939293712) (lf 10939293712)))) (node (node (node (lf 2617368583) (lf 112161125400622) (lf 1098981675117281330) (lf 2617368583)) (node (lf 63225878454323) (lf 927825093638864920) (lf 63225878454323) (lf 63225878454323)) (node (lf 16711885015) (lf 9298140915524447191126) (lf 16711885015) (lf 16711885015)) (node (lf 1056891) (lf 972892974139195400) (lf 1056891) (lf 1056891))) (node (node (lf 12013723795) (lf 138549404860480) (lf 8560199085085080240196) (lf 12013723795)) (node (lf 12416639129) (lf 8043708243428550230044) (lf 12416639129) (lf 12416639129)) (node (lf 7047258149) (lf 1062930883168428052) (lf 7047258149) (lf 7047258149)) (node (lf 3227941) (lf 1098987170125365260) (lf 3227941) (lf 3227941))) (node (node (lf 12550643867) (lf 85764994203664) (lf 12550643867) (lf 12550643867)) (node (lf 5167947781) (lf 117653516058676) (lf 5167947781) (lf 5167947781)) (node (lf 13429788193594314408036) (lf 134152767397944) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3539287) (lf 8707745989688981749780) (lf 3539287) (lf 3539287))) (node (node (lf 1351843) (lf 138546787516432) (lf 1351843) (lf 1351843)) (node (lf 13758980237) (lf 9298276008120105762874) (lf 13758980237) (lf 13758980237)) (node (lf 13872528070710259417176) (lf 945832893064773640) (lf 13872528070710259417176) (lf 13872528070710259417176)) (node (lf 112163272884240) (lf 1098989370759266340) (lf 112163272884240) (lf 112163272884240)))) (node (node (node (lf 1006739467) (lf 119857706909748) (lf 8560136028093227171896) (lf 1006739467)) (node (lf 1089971177395601554) (lf 963856087935991836) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14698569883) (lf 105015708942344) (lf 14698569883) (lf 14698569883)) (node (lf 2056431) (lf 7969660049559096819724) (lf 2056431) (lf 2056431))) (node (node (lf 85772108734610) (lf 927853686511222860) (lf 8707908146763358076998) (lf 85772108734610)) (node (lf 138001394393267) (lf 100063074762798) (lf 138001394393267) (lf 138001394393267)) (node (lf 7047274567) (lf 1044925280483532836) (lf 7047274567) (lf 7047274567)) (node (lf 3375413) (lf 6272631656766815633428) (lf 3375413) (lf 3375413))) (node (node (lf 10478020865789331144716) (lf 119852807602192) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 127007486189767) (lf 1135019264605519924) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911055) (lf 1044942872669577284) (lf 16040911055) (lf 16040911055)) (node (lf 3309929) (lf 1099005862360186900) (lf 3309929) (lf 3309929))) (node (node (lf 10847144912192639614982) (lf 109961363701784) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130855776862350) (lf 113257214492736) (lf 130855776862350) (lf 130855776862350)) (node (lf 136905641107641) (lf 747687700647411720) (lf 136905641107641) (lf 136905641107641)) (node (lf 837759151089598488) (lf 7231952430489609371686) (lf 837759151089598488) (lf 837759151089598488)))))) (node (node (node (node (node (lf 155653) (lf 918823944382414872) (lf 7231970444888118886438) (lf 155653)) (node (lf 15637733541) (lf 819738698689445912) (lf 15637733541) (lf 15637733541)) (node (lf 184725470298188) (lf 1117010363385823296) (lf 184725470298188) (lf 184725470298188)) (node (lf 9445854497302812229816) (lf 891802890870751240) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5033517067) (lf 100066497396790) (lf 7748515317645549535288) (lf 5033517067)) (node (lf 31339638579221) (lf 819740897712701468) (lf 31339638579221) (lf 31339638579221)) (node (lf 2072795) (lf 115461539381256) (lf 2072795) (lf 2072795)) (node (lf 1153058960071049406) (lf 6567779557548658819084) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 3691192343) (lf 112163273179212) (lf 8707836091368343273546) (lf 3691192343)) (node (lf 9224227824150620029098) (lf 102262098051118) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16577798375) (lf 860285396503117862) (lf 16577798375) (lf 16577798375)) (node (lf 3359035) (lf 7305649324896429572116) (lf 3359035) (lf 3359035))) (node (node (lf 12684861595) (lf 102258474123280) (lf 12684861595) (lf 12684861595)) (node (lf 7896134315035445444742) (lf 981902372551442484) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13577380161132323242088) (lf 909835989198389318) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3309933) (lf 8560036937906308562980) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1597575) (lf 107212853116956) (lf 6936777505910978658346) (lf 1597575)) (node (lf 1400997) (lf 9150404799263056248856) (lf 1400997) (lf 1400997)) (node (lf 5973254165) (lf 981902379933450326) (lf 5973254165) (lf 5973254165)) (node (lf 16846250203) (lf 972875381952888840) (lf 16846250203) (lf 16846250203))) (node (node (lf 9887797112474035109892) (lf 102265520652346) (lf 1099008063799394360) (lf 9887797112474035109892)) (node (lf 65424633159703) (lf 837755296893321244) (lf 65424633159703) (lf 65424633159703)) (node (lf 17181638816) (lf 882782499154460684) (lf 17181638816) (lf 17181638816)) (node (lf 3293443) (lf 1098971776962347020) (lf 3293443) (lf 3293443))) (node (node (lf 48929945329673) (lf 1135024764781297750) (lf 48929945329673) (lf 48929945329673)) (node (lf 11658900734477227950108) (lf 1135020364117164078) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1621361844068098148) (lf 882810541734133802) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3195205) (lf 6936777493816350752788) (lf 3195205) (lf 3195205))) (node (node (lf 778263) (lf 13422297104) (lf 778263) (lf 778263)) (node (lf 99739700883462732043010058) (lf 918844287360794678) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 139104933028069) (lf 1044950575089516626) (lf 139104933028069) (lf 139104933028069)) (node (lf 3416479) (lf 1098976176619536420) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630683653) (lf 89620667564060) (lf 6936804531906789441586) (lf 4630683653)) (node (lf 15906349197) (lf 109961364242456) (lf 15906349197) (lf 15906349197)) (node (lf 1108004270019068102) (lf 1117004865827897420) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16980598973) (lf 1044938474622779400) (lf 16980598973) (lf 16980598973))) (node (node (lf 1204243) (lf 112163272884288) (lf 8707809062073997606972) (lf 1204243)) (node (lf 31339772813337) (lf 963880281889751068) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892547) (lf 860290892853379092) (lf 1892547) (lf 1892547)) (node (lf 3490073) (lf 8560136003903971360780) (lf 3490073) (lf 3490073))) (node (node (lf 972878684850667668) (lf 819738698689216528) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11806492703664705601568) (lf 1135007169977434164) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040943819) (lf 1044940128856637490) (lf 16040943819) (lf 16040943819)) (node (lf 3293521) (lf 7231970434992514236436) (lf 3293521) (lf 3293521))) (node (node (lf 2214797329) (lf 981896874993221648) (lf 2214797329) (lf 2214797329)) (node (lf 59928551710789) (lf 1116994970222854202) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712130775) (lf 134155989409896) (lf 16712130775) (lf 16712130775)) (node (lf 89620666875920) (lf 8707709969688055742500) (lf 89620666875920) (lf 89620666875920)))) (node (node (node (lf 11208417415) (lf 138549404860462) (lf 1098987172675502130) (lf 11208417415)) (node (lf 92484965266054652776169490) (lf 9150548914451132366872) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16711885001) (lf 105015977697340) (lf 16711885001) (lf 16711885001)) (node (lf 1007711) (lf 134154914824200) (lf 1007711) (lf 1007711))) (node (node (lf 1220629) (lf 113263121031246) (lf 8560262135479863541828) (lf 1220629)) (node (lf 1531963) (lf 1134992876326748188) (lf 1531963) (lf 1531963)) (node (lf 16443580645) (lf 860285396368900132) (lf 16443580645) (lf 16443580645)) (node (lf 3211559) (lf 1098989369148653580) (lf 3211559) (lf 3211559))) (node (node (lf 14698111115) (lf 918820090991050768) (lf 14698111115) (lf 14698111115)) (node (lf 1026932878649893058) (lf 112163608428596) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16980484331) (lf 972882535489667132) (lf 16980484331) (lf 16980484331)) (node (lf 3490139) (lf 7748542319452104507412) (lf 3490139) (lf 3490139))) (node (node (lf 1315079680977813508) (lf 6862891440528599253016) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 15906480269) (lf 13422690368) (lf 15906480269) (lf 15906480269)) (node (lf 13872528070709319761976) (lf 738671705165299720) (lf 13872528070709319761976) (lf 13872528070709319761976)) (node (lf 119859854393360) (lf 8707836070477622345764) (lf 119859854393360) (lf 119859854393360))))) (node (node (node (node (lf 548871) (lf 963859940656201752) (lf 1098981674311974950) (lf 548871)) (node (lf 1908901) (lf 918817891967991832) (lf 1908901) (lf 1908901)) (node (lf 6107619411) (lf 1135043453861691456) (lf 6107619411) (lf 6107619411)) (node (lf 2056315) (lf 1062939679260966920) (lf 2056315) (lf 2056315))) (node (node (lf 13624254603) (lf 918834390481076278) (lf 1098986073566511160) (lf 13624254603)) (node (lf 33538930286629) (lf 918820090991247388) (lf 33538930286629) (lf 33538930286629)) (node (lf 16980336797) (lf 129749620613128) (lf 16980336797) (lf 16980336797)) (node (lf 8658034801) (lf 7305649320498383061004) (lf 8658034801) (lf 8658034801))) (node (node (lf 10268893319) (lf 1135019269370642508) (lf 8560262143176444936274) (lf 10268893319)) (node (lf 1548349) (lf 7516717102) (lf 1548349) (lf 1548349)) (node (lf 16040911015) (lf 882810541465698342) (lf 16040911015) (lf 16040911015)) (node (lf 3506491) (lf 1098968478964285460) (lf 3506491) (lf 3506491))) (node (node (lf 12684894365) (lf 113254932578320) (lf 12684894365) (lf 12684894365)) (node (lf 119310502125765) (lf 1117012562409111604) (lf 119310502125765) (lf 119310502125765)) (node (lf 7718199347) (lf 1062958376529264710) (lf 7718199347) (lf 7718199347)) (node (lf 3539313) (lf 6789167521225479897124) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1335443) (lf 89620667170844) (lf 7969822195638356869162) (lf 1335443)) (node (lf 12684976293) (lf 9297996766251510611992) (lf 12684976293) (lf 12684976293)) (node (lf 1761367) (lf 119860190117978) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 846777889042399240) (lf 2072701) (lf 2072701))) (node (node (lf 13758472325) (lf 918836589504331834) (lf 8560172059089269456956) (lf 13758472325)) (node (lf 101717107957927) (lf 837755300114546716) (lf 101717107957927) (lf 101717107957927)) (node (lf 876647) (lf 972882532268441612) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 6936804511016068513804) (lf 3211529) (lf 3211529))) (node (node (lf 84628054144109948558278664) (lf 1117012565295038554) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 16980091037) (lf 119854284357678) (lf 16980091037) (lf 16980091037)) (node (lf 15638241481) (lf 972882534281707562) (lf 15638241481) (lf 15638241481)) (node (lf 3162439) (lf 8560090972305744085012) (lf 3162439) (lf 3162439))) (node (node (lf 1319055) (lf 7516717072) (lf 1319055) (lf 1319055)) (node (lf 129206509478091) (lf 1117002670965456950) (lf 129206509478091) (lf 129206509478091)) (node (lf 136355885498596) (lf 134154512121919) (lf 136355885498596) (lf 136355885498596)) (node (lf 3359103) (lf 7453313358275015016484) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074183301) (lf 1134996726765027356) (lf 8560118010396182773810) (lf 11074183301)) (node (lf 11142328850567594852366) (lf 7896125281440327368728) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1108003719927611542) (lf 963883577471844430) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249050861) (lf 945863679390810120) (lf 17249050861) (lf 17249050861))) (node (node (lf 3422773267) (lf 117660831105088) (lf 1098997068951388220) (lf 3422773267)) (node (lf 66524279136281) (lf 1135017067730141212) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925283) (lf 891817739512496148) (lf 1925283) (lf 1925283)) (node (lf 3522845) (lf 7748515293456293724172) (lf 3522845) (lf 3522845))) (node (node (lf 3959660571) (lf 918817891967762448) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 927843783054671924) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 860290895269298232) (lf 15772246187) (lf 15772246187)) (node (lf 3424597) (lf 8560136008302017871892) (lf 3424597) (lf 3424597))) (node (node (lf 1319069) (lf 963883575726948368) (lf 1319069) (lf 1319069)) (node (lf 5167947789) (lf 1135017069743407162) (lf 5167947789) (lf 5167947789)) (node (lf 16577781975) (lf 666609712007053320) (lf 16577781975) (lf 16577781975)) (node (lf 102265520603152) (lf 8560172045895129923620) (lf 102265520603152) (lf 102265520603152)))) (node (node (node (lf 13745036271623) (lf 102265520603188) (lf 1099005864373452850) (lf 13745036271623)) (node (lf 92487031319406406267060242) (lf 9298275989428408090648) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1117012018962432152) (lf 105012755791880) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 909407) (lf 6051198665889813790732) (lf 909407) (lf 909407))) (node (node (lf 3556974613) (lf 13423108208) (lf 1099005865581412420) (lf 3556974613)) (node (lf 32439015923739) (lf 4295393326) (lf 32439015923739) (lf 32439015923739)) (node (lf 15906676933) (lf 882810541331480612) (lf 15906676933) (lf 15906676933)) (node (lf 3244331) (lf 8560262104693537964044) (lf 3244331) (lf 3244331))) (node (node (lf 15944730714125) (lf 1116978477548142608) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026932878448541828) (lf 13422690356) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16980484301) (lf 134153035833404) (lf 16980484301) (lf 16980484301)) (node (lf 3162467) (lf 8560235087493820203028) (lf 3162467) (lf 3162467))) (node (node (lf 10773348927598900822020) (lf 7600761203478323494936) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7449731147) (lf 963882476215304256) (lf 7449731147) (lf 7449731147)) (node (lf 136905775456473) (lf 846758097832804360) (lf 136905775456473) (lf 136905775456473)) (node (lf 136352529055760) (lf 1099008062457217060) (lf 136352529055760) (lf 136352529055760))))) (node (node (node (node (lf 1106053) (lf 89620399128600) (lf 1098986072358551590) (lf 1106053)) (node (lf 1400875) (lf 83570400329752) (lf 1400875) (lf 1400875)) (node (lf 1089990970954113218) (lf 112163608723532) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255332411) (lf 846767993437601800) (lf 8255332411) (lf 8255332411))) (node (node (lf 13624369291) (lf 963870386754863158) (lf 1098989372101443640) (lf 13624369291)) (node (lf 11363464596172608782356) (lf 85769423585308) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 16980222109) (lf 666609717040283660) (lf 16980222109) (lf 16980222109)) (node (lf 2105597) (lf 8707601870102859120652) (lf 2105597) (lf 2105597))) (node (node (lf 14429642899) (lf 113262784806990) (lf 1099005866520936530) (lf 14429642899)) (node (lf 33539064504349) (lf 119860189937710) (lf 33539064504349) (lf 33539064504349)) (node (lf 9076870068535266164902) (lf 972882534013272102) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 7231871355800711905300) (lf 3350935) (lf 3350935))) (node (node (lf 6936696433977169445004) (lf 136347495333904) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118760746303684) (lf 1135043453861691444) (lf 118760746303684) (lf 118760746303684)) (node (lf 16443662515) (lf 972888583004946506) (lf 16443662515) (lf 16443662515)) (node (lf 3424633) (lf 1098971778572959780) (lf 3424633) (lf 3424633)))) (node (node (node (lf 872488965) (lf 918823944650850332) (lf 7305793452179133595690) (lf 872488965)) (node (lf 15906201741) (lf 963853888912883736) (lf 15906201741) (lf 15906201741)) (node (lf 103367511432038939215151126) (lf 138551887888496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1711438235534573628) (lf 945857082320945160) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 3154255887) (lf 981886984287633466) (lf 8560181066288524214332) (lf 3154255887)) (node (lf 135801968418983) (lf 918820090991345692) (lf 135801968418983) (lf 135801968418983)) (node (lf 106994141370981130044981282) (lf 1062926485121916940) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 7969822179145682452492) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462613) (lf 136350381572208) (lf 101715094462613) (lf 101715094462613)) (node (lf 516155) (lf 138546787516462) (lf 516155) (lf 516155)) (node (lf 7315742795) (lf 134151827873834) (lf 7315742795) (lf 7315742795)) (node (lf 3342663) (lf 7231952420594004721684) (lf 3342663) (lf 3342663))) (node (node (lf 1564827) (lf 113263120072720) (lf 1564827) (lf 1564827)) (node (lf 8634058124478226456770) (lf 9150512902146787754038) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8121147507) (lf 1044953867785855064) (lf 8121147507) (lf 8121147507)) (node (lf 3473791) (lf 8707691955289546227748) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1105927) (lf 102265520603182) (lf 7969840214434912895026) (lf 1105927)) (node (lf 30240126951443) (lf 9298077831044803428376) (lf 30240126951443) (lf 30240126951443)) (node (lf 66526426882073) (lf 1117005965339525198) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980549821) (lf 134153706717192) (lf 16980549821) (lf 16980549821))) (node (node (lf 10403094675) (lf 13087146048) (lf 7969885260326791331908) (lf 10403094675)) (node (lf 66524816023577) (lf 9150503880653881835548) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876069) (lf 1044940126843371540) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 1098986070613721100) (lf 3522847) (lf 3522847))) (node (node (lf 6107389979) (lf 83570400100368) (lf 6107389979) (lf 6107389979)) (node (lf 1663171) (lf 13422297140) (lf 1663171) (lf 1663171)) (node (lf 68727060930661) (lf 909832140437930040) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408215) (lf 7453367392674450538516) (lf 3408215) (lf 3408215))) (node (node (lf 319523) (lf 1117010363385823248) (lf 319523) (lf 319523)) (node (lf 130305886871749) (lf 9298086856935755857978) (lf 130305886871749) (lf 130305886871749)) (node (lf 2039929) (lf 846753699786227720) (lf 2039929) (lf 2039929)) (node (lf 13423108112) (lf 8707755005684329529380) (lf 13423108112) (lf 13423108112)))) (node (node (node (lf 1188963496839159814) (lf 13423370292) (lf 7453331383668640809016) (lf 1188963496839159814)) (node (lf 133603213598867) (lf 85766202310684) (lf 133603213598867) (lf 133603213598867)) (node (lf 12765696389844702937114) (lf 105014500835336) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2105583) (lf 7231790286609372577804) (lf 2105583) (lf 2105583))) (node (node (lf 86321931657349) (lf 138551888207996) (lf 8707809067571555745862) (lf 86321931657349)) (node (lf 94905178124558541550600218) (lf 918834384642424878) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15369543845) (lf 945860936114782244) (lf 15369543845) (lf 15369543845)) (node (lf 3162419) (lf 1099005861823315980) (lf 3162419) (lf 3162419))) (node (node (lf 10477894764999764770828) (lf 4295344144) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12027736546106338197510) (lf 981896874993221684) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584210991) (lf 945863686705791044) (lf 7584210991) (lf 7584210991)) (node (lf 3178857) (lf 8707836061681529323540) (lf 3178857) (lf 3178857))) (node (node (lf 30239724199943) (lf 9297861658262689251352) (lf 30239724199943) (lf 30239724199943)) (node (lf 130855776895174) (lf 1135019264605519936) (lf 130855776895174) (lf 130855776895174)) (node (lf 141303956283577) (lf 1044916484389896200) (lf 141303956283577) (lf 141303956283577)) (node (lf 89620398587928) (lf 8707664934791293583398) (lf 89620398587928) (lf 89620398587928))))) (node (node (node (node (lf 1597573) (lf 1134996726496591896) (lf 1098993768940060710) (lf 1597573)) (node (lf 12550758539) (lf 900819991233216536) (lf 12550758539) (lf 12550758539)) (node (lf 8929206034056095482002) (lf 981897981886939214) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599003) (lf 134151827439624) (lf 16980599003) (lf 16980599003))) (node (node (lf 42333143965709) (lf 100066497790006) (lf 8707836081472738623544) (lf 42333143965709)) (node (lf 31339772698647) (lf 819740898383806492) (lf 31339772698647) (lf 31339772698647)) (node (lf 778319) (lf 860285394758287372) (lf 778319) (lf 778319)) (node (lf 3195139) (lf 7231871351402665394188) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 981902379597906006) (lf 1099008067020619880) (lf 1253401)) (node (lf 68723839311925) (lf 112157702848558) (lf 68723839311925) (lf 68723839311925)) (node (lf 13282196226605860044900) (lf 134151559438374) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506497) (lf 6789167512429386874900) (lf 3506497) (lf 3506497))) (node (node (lf 221207) (lf 1116992771199516688) (lf 221207) (lf 221207)) (node (lf 127557845983428) (lf 927841584031465526) (lf 127557845983428) (lf 127557845983428)) (node (lf 16846315699) (lf 1062960569982378058) (lf 16846315699) (lf 16846315699)) (node (lf 3187075) (lf 7453286336677250744356) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 963859940924637212) (lf 1098989371161919530) (lf 1409392645)) (node (lf 1548429) (lf 918844285347528728) (lf 1548429) (lf 1548429)) (node (lf 119311441748119) (lf 9298086866831360507980) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067245805) (lf 134152767078408) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 13892706439) (lf 1135009371618508858) (lf 8560199080687033729084) (lf 13892706439)) (node (lf 9076653869361651826838) (lf 1116978477548437532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876163) (lf 860278798225293332) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 7231970430594467725324) (lf 3326221) (lf 3326221))) (node (node (lf 119309428007061) (lf 1135043456478969976) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564855) (lf 109963377033268) (lf 1564855) (lf 1564855)) (node (lf 16040960235) (lf 891817741525762098) (lf 16040960235) (lf 16040960235)) (node (lf 3293515) (lf 7969822183543728963604) (lf 3293515) (lf 3293515))) (node (node (lf 855771900466610318) (lf 136352864600080) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1679437) (lf 918836583665762362) (lf 1679437) (lf 1679437)) (node (lf 7986896983) (lf 134154915668056) (lf 7986896983) (lf 7986896983)) (node (lf 100066497421366) (lf 7453331372673524531236) (lf 100066497421366) (lf 100066497421366)))) (node (node (node (lf 2617434119) (lf 112163272884270) (lf 7453367409167124955186) (lf 2617434119)) (node (lf 63225475784723) (lf 9150512885654113337368) (lf 63225475784723) (lf 63225475784723)) (node (lf 14564384921) (lf 1117010363386036310) (lf 14564384921) (lf 14564384921)) (node (lf 1056887) (lf 1044950569250865160) (lf 1056887) (lf 1056887))) (node (node (lf 14161207443) (lf 138551552344128) (lf 8707773037675025088580) (lf 14161207443)) (node (lf 16711622839) (lf 927827292662120476) (lf 16711622839) (lf 16711622839)) (node (lf 7315693637) (lf 134153237594132) (lf 7315693637) (lf 7315693637)) (node (lf 3260709) (lf 7748542315054057996300) (lf 3260709) (lf 3260709))) (node (node (lf 14698127515) (lf 85765396856848) (lf 14698127515) (lf 14698127515)) (node (lf 11953940561512599404548) (lf 119852807749684) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13429734148749317144652) (lf 882810542942093372) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3359067) (lf 1098986071150592020) (lf 3359067) (lf 3359067))) (node (node (lf 1368227) (lf 1135043453861691408) (lf 1368227) (lf 1368227)) (node (lf 130305886871693) (lf 112163608428608) (lf 130305886871693) (lf 130305886871693)) (node (lf 13872528070710259417144) (lf 972854491231649800) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 113260637044752) (lf 7969939285930133831716) (lf 113260637044752) (lf 113260637044752)))) (node (node (node (lf 1812045835) (lf 10939662388) (lf 8707709980683172020280) (lf 1812045835)) (node (lf 1089973376418857106) (lf 981870486713909276) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16846119115) (lf 105015977410568) (lf 16846119115) (lf 16846119115)) (node (lf 2056383) (lf 8559955859918876213260) (lf 2056383) (lf 2056383))) (node (node (lf 83572884127876) (lf 963882483530252364) (lf 1099005865715630150) (lf 83572884127876)) (node (lf 102816351084699) (lf 1135007169977434158) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274535) (lf 1062954526426628132) (lf 7047274535) (lf 7047274535)) (node (lf 3424565) (lf 6567779561946705330196) (lf 3424565) (lf 3424565))) (node (node (lf 10478020867438799912972) (lf 7516569616) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 113812943986823) (lf 963883575726948404) (lf 113812943986823) (lf 113812943986823)) (node (lf 131407344877774) (lf 1062957277017636932) (lf 131407344877774) (lf 131407344877774)) (node (lf 3342697) (lf 1099008061383475220) (lf 3342697) (lf 3342697))) (node (node (lf 12282290311) (lf 981868287690653720) (lf 12282290311) (lf 12282290311)) (node (lf 7583948877) (lf 1117005965339246656) (lf 7583948877) (lf 7583948877)) (node (lf 141303956185305) (lf 765702099425329160) (lf 141303956185305) (lf 141303956185305)) (node (lf 878304192119652376) (lf 7453313359374526644262) (lf 878304192119652376) (lf 878304192119652376)))))) (node (node (node (node (node (lf 548869) (lf 918841536568459288) (lf 7305757421183091310630) (lf 548869)) (node (lf 1515687) (lf 837753097467363352) (lf 1515687) (lf 1515687)) (node (lf 184723188580368) (lf 119854284357696) (lf 184723188580368) (lf 184723188580368)) (node (lf 9187586568371679461560) (lf 909817289648668680) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 9597722763) (lf 107214598045750) (lf 7969876246530466807864) (lf 9597722763)) (node (lf 33538661834789) (lf 837755296490618908) (lf 33538661834789) (lf 33538661834789)) (node (lf 1794205) (lf 118760074313736) (lf 1794205) (lf 1794205)) (node (lf 8658067577) (lf 6789140486433576091660) (lf 8658067577) (lf 8658067577))) (node (node (lf 5838675991) (lf 1117004868713644108) (lf 1098997069890912330) (lf 5838675991)) (node (lf 9224227824150620029082) (lf 1135009369000722478) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638257863) (lf 860288695038050342) (lf 15638257863) (lf 15638257863)) (node (lf 3391803) (lf 7969732111551181389844) (lf 3391803) (lf 3391803))) (node (node (lf 88521223348365) (lf 4295393296) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486430125394151096454) (lf 117655261069364) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990771) (lf 945864786217418822) (lf 1990771) (lf 1990771)) (node (lf 3342701) (lf 8707610890496253411364) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1204363) (lf 819744752848519196) (lf 1098976177022189610) (lf 1204363)) (node (lf 1548459) (lf 837753097870065688) (lf 1548459) (lf 1548459)) (node (lf 1531272257321074708) (lf 117661166862422) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 16846250171) (lf 1044932977064558600) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537246859) (lf 107214866481210) (lf 7453367414664683094076) (lf 10537246859)) (node (lf 93696104730989123407855654) (lf 900822190524940316) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 843877) (lf 891817738975625228) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 6936777489418304241676) (lf 3318163) (lf 3318163))) (node (node (lf 48932092846101) (lf 1135024766928781398) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685107357) (lf 981902372551442478) (lf 12685107357) (lf 12685107357)) (node (lf 16712016103) (lf 891817740988891178) (lf 16712016103) (lf 16712016103)) (node (lf 3227973) (lf 7231925398996240449556) (lf 3227973) (lf 3227973))) (node (node (lf 86441664369572614215221262) (lf 112155286831120) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291179273090748661770) (lf 963880283634581558) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1135043461982863588) (lf 1044950569250971730) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3441021) (lf 6936804524210208047140) (lf 3441021) (lf 3441021)))) (node (node (node (lf 4630814725) (lf 107212853608476) (lf 7231952437086679138354) (lf 4630814725)) (node (lf 1062952877562298508) (lf 1117002668952191000) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 972895731106496662) (lf 1135019264605814860) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141304224719085) (lf 1062952873400696840) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3422724115) (lf 113260637044800) (lf 1098993770416455740) (lf 3422724115)) (node (lf 66524279136309) (lf 981894680399265820) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892515) (lf 846758100181942292) (lf 1892515) (lf 1892515)) (node (lf 3522841) (lf 8707709956493916209164) (lf 3522841) (lf 3522841))) (node (node (lf 972878685320454294) (lf 837753097467133968) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 11806492703664705568800) (lf 102258876825652) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943787) (lf 1062954527366152242) (lf 16040943787) (lf 16040943787)) (node (lf 3342673) (lf 7305757411287486660628) (lf 3342673) (lf 3342673))) (node (node (lf 4362346521) (lf 112157702848528) (lf 4362346521) (lf 4362346521)) (node (lf 42336231399437) (lf 1135009369000771642) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130743) (lf 134155988697183) (lf 16712130743) (lf 16712130743)) (node (lf 10939121680) (lf 1098981674177757220) (lf 10939121680) (lf 10939121680)))) (node (node (node (lf 13355901063) (lf 138551552344110) (lf 1098989371698790450) (lf 13355901063)) (node (lf 92487031319406406334308386) (lf 9150566928849641881624) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14564270233) (lf 107764958093380) (lf 14564270233) (lf 14564270233)) (node (lf 1007679) (lf 1062977062656868360) (lf 1007679) (lf 1007679))) (node (node (lf 29138736029715) (lf 117661167542358) (lf 8707836088069808390212) (lf 29138736029715)) (node (lf 33539064487979) (lf 9298275991627431346204) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638241477) (lf 860288694903832612) (lf 15638241477) (lf 15638241477)) (node (lf 3309863) (lf 8560235083095773691916) (lf 3309863) (lf 3309863))) (node (node (lf 14698373275) (lf 927827290380009488) (lf 14698373275) (lf 14698373275)) (node (lf 918844288368394372) (lf 113263120072756) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906726093) (lf 1044940129527726140) (lf 15906726093) (lf 15906726093)) (node (lf 3539291) (lf 7969903248337021779988) (lf 3539291) (lf 3539291))) (node (node (lf 1315106070263537698) (lf 702645109048705048) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1062962225558880396) (lf 136352864600128) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136905775554793) (lf 747678904554258440) (lf 136905775554793) (lf 136905775554793)) (node (lf 10939662352) (lf 1098997067340775460) (lf 10939662352) (lf 10939662352))))) (node (node (node (node (lf 155659) (lf 963877532842246168) (lf 7453367402570055188518) (lf 155659)) (node (lf 15637880997) (lf 927825091356950552) (lf 15637880997) (lf 15637880997)) (node (lf 6107586579) (lf 927853686846767180) (lf 6107586579) (lf 6107586579)) (node (lf 8389615731) (lf 134151424737288) (lf 8389615731) (lf 8389615731))) (node (node (lf 11476787339) (lf 918841538581725238) (lf 7969885253729721565240) (lf 11476787339)) (node (lf 33538930286613) (lf 927827290380206108) (lf 33538930286613) (lf 33538930286613)) (node (lf 2072781) (lf 16376127496) (lf 2072781) (lf 2072781)) (node (lf 8658034753) (lf 7453223273088327909388) (lf 8658034753) (lf 8658034753))) (node (node (lf 12282175639) (lf 963883583041880142) (lf 8707836095766389784658) (lf 12282175639)) (node (lf 35738222026805) (lf 136347495432238) (lf 35738222026805) (lf 35738222026805)) (node (lf 16577781959) (lf 891817740720455718) (lf 16577781959) (lf 16577781959)) (node (lf 3522875) (lf 6567788569145960087572) (lf 3522875) (lf 3522875))) (node (node (lf 10537312397) (lf 117653515960336) (lf 10537312397) (lf 10537312397)) (node (lf 128106595147973) (lf 1135026961187029044) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577896691) (lf 134153707708486) (lf 16577896691) (lf 16577896691)) (node (lf 3252619) (lf 6936741473815424745508) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 107212853215260) (lf 1098979475557122090) (lf 1597587)) (node (lf 11476967565) (lf 109961363849240) (lf 11476967565) (lf 11476967565)) (node (lf 48934106587207) (lf 1117012567778066522) (lf 48934106587207) (lf 48934106587207)) (node (lf 70926889492541) (lf 882806686598234120) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 13758603405) (lf 918841538850160698) (lf 8707746011679214305340) (lf 13758603405)) (node (lf 101717107957911) (lf 9150422815860589019164) (lf 101717107957911) (lf 101717107957911)) (node (lf 942183) (lf 972854491702034444) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 7231952416195958210572) (lf 3227913) (lf 3227913))) (node (node (lf 84628054252200188107210772) (lf 1117012567442522202) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138551150198940) (lf 1117012562409111598) (lf 138551150198940) (lf 138551150198940)) (node (lf 16712016073) (lf 1044940128319766570) (lf 16712016073) (lf 16712016073)) (node (lf 3211591) (lf 8707664924895688933396) (lf 3211591) (lf 3211591))) (node (node (lf 1564833) (lf 136347495432208) (lf 1564833) (lf 1564833)) (node (lf 113813212455051) (lf 1135017069474971702) (lf 113813212455051) (lf 113813212455051)) (node (lf 138554908754148) (lf 134154513014866) (lf 138554908754148) (lf 138554908754148)) (node (lf 3383707) (lf 7748461263454904713252) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 1135014318951071772) (lf 8707691962986127622194) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 8043699234030272217112) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1777753) (lf 9298122896727891165262) (lf 1777753) (lf 1777753)) (node (lf 17249050813) (lf 972885277557686280) (lf 17249050813) (lf 17249050813))) (node (node (lf 5570256915) (lf 119857706909760) (lf 8707908141265799938108) (lf 5570256915)) (node (lf 35737953542169) (lf 7600977378459460927516) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990851) (lf 909832138022010900) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 7969876222341210996748) (lf 3359007) (lf 3359007))) (node (node (lf 6107144219) (lf 927825091356721168) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 963872580610506804) (lf 680003) (lf 680003)) (node (lf 9224444023324234301610) (lf 846777891391242296) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490133) (lf 8707709960891962720276) (lf 3490133) (lf 3490133))) (node (node (lf 1319065) (lf 1117005965339246608) (lf 1319065) (lf 1319065)) (node (lf 7315496973) (lf 7896125300132025040954) (lf 7315496973) (lf 7315496973)) (node (lf 16577781943) (lf 738667307118723080) (lf 16577781943) (lf 16577781943)) (node (lf 107214866432016) (lf 8707745998485074772004) (lf 107214866432016) (lf 107214866432016)))) (node (node (node (lf 9739988966106397196292) (lf 102259078152244) (lf 1099008063396741170) (lf 9739988966106397196292)) (node (lf 102816619585683) (lf 85765397004316) (lf 102816619585683) (lf 102816619585683)) (node (lf 1794139) (lf 76972189384712) (lf 1794139) (lf 1794139)) (node (lf 115457138689183988937637950) (lf 6124985642184786214924) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3557007381) (lf 13423370352) (lf 1099008064604700740) (lf 3557007381)) (node (lf 67623924949035) (lf 13422198830) (lf 67623924949035) (lf 67623924949035)) (node (lf 15906676901) (lf 891817740586237988) (lf 15906676901) (lf 15906676901)) (node (lf 3309867) (lf 8707836057283482812428) (lf 3309867) (lf 3309867))) (node (node (lf 33537319477269) (lf 1134992876326060048) (lf 33537319477269) (lf 33537319477269)) (node (lf 1630279) (lf 138551887888436) (lf 1630279) (lf 1630279)) (node (lf 1135037413930598604) (lf 891820491177246788) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3195235) (lf 8707809040083765051412) (lf 3195235) (lf 3195235))) (node (node (lf 1351813) (lf 7895909108658213191704) (lf 1351813) (lf 1351813)) (node (lf 131405532717255) (lf 981896874993221696) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905775325369) (lf 882786895388639240) (lf 136905775325369) (lf 136905775325369)) (node (lf 138549404860432) (lf 1098971778707177510) (lf 138549404860432) (lf 138549404860432))))) (node (node (node (node (lf 1138821) (lf 107212585173016) (lf 7969885243834116915238) (lf 1138821)) (node (lf 58827831894059) (lf 1116976278525083672) (lf 58827831894059) (lf 58827831894059)) (node (lf 981902380672499858) (lf 1117004871196672076) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255135803) (lf 828755793682972680) (lf 8255135803) (lf 8255135803))) (node (node (lf 13624500363) (lf 963877534855512118) (lf 7969939296925250109496) (lf 13624500363)) (node (lf 11363464596172608667668) (lf 1116978477548339228) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 138553096503452) (lf 860277698176778252) (lf 138553096503452) (lf 138553096503452)) (node (lf 2105593) (lf 1098968478427414540) (lf 2105593) (lf 2105593))) (node (node (lf 12282159239) (lf 1135020366734786638) (lf 1099008065544224850) (lf 12282159239)) (node (lf 68723570860085) (lf 138551887888430) (lf 68723570860085) (lf 68723570860085)) (node (lf 1908841) (lf 1044940128051331110) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 7453232284685629177876) (lf 3375425) (lf 3375425))) (node (node (lf 270363) (lf 138546787024912) (lf 270363) (lf 270363)) (node (lf 127556839325892) (lf 7527109351664846848054) (lf 127556839325892) (lf 127556839325892)) (node (lf 16577880275) (lf 1044946177043005514) (lf 16577880275) (lf 16577880275)) (node (lf 3449251) (lf 6789203550022498926628) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 918841536836894748) (lf 7748515309948968140842) (lf 1409359877)) (node (lf 1548453) (lf 83570400428056) (lf 1548453) (lf 1548453)) (node (lf 103367511432038939215052822) (lf 1135043458961997944) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020102025499227553852) (lf 972878680487821320) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 5301739535) (lf 102265521045562) (lf 8707755018878469062716) (lf 5301739535)) (node (lf 7010591510958326464662) (lf 927827290380304412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892581) (lf 134153237528588) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 8560117989505461846028) (lf 3195149) (lf 3195149))) (node (node (lf 119307280507029) (lf 136352529055856) (lf 119307280507029) (lf 119307280507029)) (node (lf 516151) (lf 1135043453861691438) (lf 516151) (lf 516151)) (node (lf 7315742763) (lf 860290894866645042) (lf 7315742763) (lf 7315742763)) (node (lf 3162443) (lf 7305739396888977145876) (lf 3162443) (lf 3162443))) (node (node (lf 1237135) (lf 117661166649360) (lf 1237135) (lf 1237135)) (node (lf 8043708269824413548682) (lf 1116992771199991862) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147495) (lf 1062968272133914712) (lf 8121147495) (lf 8121147495)) (node (lf 3506559) (lf 1098979475154468900) (lf 3506559) (lf 3506559)))) (node (node (node (lf 2617319431) (lf 10939269166) (lf 8560136024794692288562) (lf 2617319431)) (node (lf 63225610018867) (lf 7896134288639582126104) (lf 63225610018867) (lf 63225610018867)) (node (lf 8120901657) (lf 1135020364117442638) (lf 8120901657) (lf 8120901657)) (node (lf 16980484285) (lf 1062960569982205960) (lf 16980484285) (lf 16980484285))) (node (node (lf 12013707411) (lf 136350381572160) (lf 1098987173883461700) (lf 12013707411)) (node (lf 11511056563710617616408) (lf 9298077833243826683932) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 7315726437) (lf 1044916484390510612) (lf 7315726437) (lf 7315726437)) (node (lf 3178789) (lf 8560181039900245147660) (lf 3178789) (lf 3178789))) (node (node (lf 10537361555) (lf 1116976278524854288) (lf 10537361555) (lf 10537361555)) (node (lf 1728707) (lf 112155286831156) (lf 1728707) (lf 1728707)) (node (lf 68727060930637) (lf 1044940129259290680) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424599) (lf 7969876226739257507860) (lf 3424599) (lf 3424599))) (node (node (lf 352291) (lf 1135024762163740688) (lf 352291) (lf 352291)) (node (lf 112713566560397) (lf 9150566947541339553850) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528440295513) (lf 882782497342062600) (lf 66528440295513) (lf 66528440295513)) (node (lf 13423370256) (lf 1098987171735978020) (lf 13423370256) (lf 13423370256)))) (node (node (node (lf 1188963496839159812) (lf 112161125400628) (lf 7748479288848530505784) (lf 1188963496839159812)) (node (lf 837769598262853778) (lf 109961632137244) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14698569931) (lf 105014769303560) (lf 14698569931) (lf 14698569931)) (node (lf 2105535) (lf 7453151215494289850380) (lf 2105535) (lf 2105535))) (node (node (lf 702645114753925252) (lf 138551888470140) (lf 1098993771087544390) (lf 702645114753925252)) (node (lf 103916399648939) (lf 963870381587218478) (lf 103916399648939) (lf 103916399648939)) (node (lf 9003074085041038983332) (lf 972882533879054372) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195187) (lf 1099008060846604300) (lf 3195187) (lf 3195187))) (node (node (lf 10478020867438799962132) (lf 13422149648) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12027736550504384708614) (lf 112157702848564) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449731119) (lf 972885278027612228) (lf 7449731119) (lf 7449731119)) (node (lf 3211625) (lf 1098997066267033620) (lf 3211625) (lf 3211625))) (node (node (lf 56628540203047) (lf 83566373748760) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813011087502) (lf 963883575726948416) (lf 113813011087502) (lf 113813011087502)) (node (lf 136905641238745) (lf 1062930883167813640) (lf 136905641238745) (lf 136905641238745)) (node (lf 819744752580083736) (lf 1098976176753754150) (lf 819744752580083736) (lf 819744752580083736))))) (node (node (node (node (lf 1138823) (lf 1135014318682636312) (lf 1098997067474993190) (lf 1138823)) (node (lf 15772115115) (lf 7527091320773662916632) (lf 15772115115) (lf 15772115115)) (node (lf 5973368901) (lf 113263120351310) (lf 5973368901) (lf 5973368901)) (node (lf 16980598971) (lf 828760191729549320) (lf 16980598971) (lf 16980598971))) (node (node (lf 9887580933094851559428) (lf 1116992774085738550) (lf 1098997068682952760) (lf 9887580933094851559428)) (node (lf 65424767508519) (lf 900819991501651996) (lf 65424767508519) (lf 65424767508519)) (node (lf 2105561) (lf 860288693293219852) (lf 2105561) (lf 2105561)) (node (lf 3219847) (lf 1098969577939058700) (lf 3219847) (lf 3219847))) (node (node (lf 13745439023113) (lf 117658683834454) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723839311901) (lf 1117004865827602478) (lf 68723839311901) (lf 68723839311901)) (node (lf 1621357445551800420) (lf 860285396771553322) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3522881) (lf 6936741465019331723284) (lf 3522881) (lf 3522881))) (node (node (lf 221199) (lf 102258876825616) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 100063074844726) (lf 1663051) (lf 1663051)) (node (lf 16309182643) (lf 134153976143946) (lf 16309182643) (lf 16309182643)) (node (lf 3219847) (lf 7969795170742057713700) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 963877533110681628) (lf 1098993769208496170) (lf 2483134469)) (node (lf 1941693) (lf 927851484602286104) (lf 1941693) (lf 1941693)) (node (lf 135804250415303) (lf 8043744298613848326220) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599029) (lf 882808885621522440) (lf 16980599029) (lf 16980599029))) (node (node (lf 113259295359110) (lf 1135014320964337722) (lf 8707773033276978577468) (lf 113259295359110)) (node (lf 9076653868811560468630) (lf 1134992876326354972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876131) (lf 860280997248581652) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 7453331359479384997900) (lf 3277077) (lf 3277077))) (node (node (lf 828750302635278484) (lf 1135043458626453624) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11806208975238779568160) (lf 918834384642424884) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16846266603) (lf 909832140035276850) (lf 16846266603) (lf 16846266603)) (node (lf 3178833) (lf 8560117993903508357140) (lf 3178833) (lf 3178833))) (node (node (lf 2214830105) (lf 138551887888400) (lf 2214830105) (lf 2214830105)) (node (lf 5167996997) (lf 927843783054721082) (lf 5167996997) (lf 5167996997)) (node (lf 7986667575) (lf 134154914881624) (lf 7986667575) (lf 7986667575)) (node (lf 10939293760) (lf 7748479277853414228004) (lf 10939293760) (lf 10939293760)))) (node (node (node (lf 4765048839) (lf 119857706909742) (lf 7969876243231931924530) (lf 4765048839)) (node (lf 32439284424723) (lf 9298086838244058185752) (lf 32439284424723) (lf 32439284424723)) (node (lf 136903762043081) (lf 1135024762163953750) (lf 136903762043081) (lf 136903762043081)) (node (lf 1056863) (lf 1062964968028782600) (lf 1056863) (lf 1056863))) (node (node (lf 12013756563) (lf 112163608428579) (lf 1098989372906750020) (lf 12013756563)) (node (lf 136901614297241) (lf 8043744272225569259548) (lf 136901614297241) (lf 136901614297241)) (node (lf 7315693605) (lf 134150351478804) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 7969903243938975268876) (lf 3309861) (lf 3309861))) (node (node (lf 12550627475) (lf 837755296490422288) (lf 12550627475) (lf 12550627475)) (node (lf 112713432342661) (lf 7516717108) (lf 112713432342661) (lf 112713432342661)) (node (lf 13429788193594314408012) (lf 891817742196850748) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3391835) (lf 7748524305053594992660) (lf 3391835) (lf 3391835))) (node (node (lf 1400995) (lf 702645107840745496) (lf 1400995) (lf 1400995)) (node (lf 15906480325) (lf 113263120072768) (lf 15906480325) (lf 15906480325)) (node (lf 13872528070710259286072) (lf 1044912086343319560) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 113262784528400) (lf 8560235096289913225252) (lf 113262784528400) (lf 113262784528400)))) (node (node (node (lf 2885787659) (lf 7516741684) (lf 1098981675519934520) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 85769423536156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14698504347) (lf 107764957872136) (lf 14698504347) (lf 14698504347)) (node (lf 2023663) (lf 8707529812508821061644) (lf 2023663) (lf 2023663))) (node (node (lf 85771907383428) (lf 981896879892283468) (lf 1099008064738918470) (lf 85771907383428)) (node (lf 138001260109995) (lf 102258876825646) (lf 138001260109995) (lf 138001260109995)) (node (lf 7986798631) (lf 134153237725220) (lf 7986798631) (lf 7986798631)) (node (lf 3359031) (lf 6789140490831622602772) (lf 3359031) (lf 3359031))) (node (node (lf 86322065875085) (lf 136347495284752) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023060679) (lf 981897974504865844) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211053) (lf 1062957271447494724) (lf 7584211053) (lf 7584211053)) (node (lf 3178861) (lf 6936723459416915230756) (lf 3178861) (lf 3178861))) (node (node (lf 15503646887) (lf 83570400280600) (lf 15503646887) (lf 15503646887)) (node (lf 5302231057) (lf 1135020364117164096) (lf 5302231057) (lf 5302231057)) (node (lf 141303956054201) (lf 828752495148040200) (lf 141303956054201) (lf 141303956054201)) (node (lf 89620398735384) (lf 7969822193439333613606) (lf 89620398735384) (lf 89620398735384)))))))
set_option maxRecDepth 524288 in
private def p32910 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcd417942f5866a0bd2239c49908e510ce24d8432886b126c21a4437893610da1d2c34d07490ea61a683a887470d341d1514f86a2453a902c33b240945a61a89168a3d70d448f551ef83be47ba8f0c33b23c147a61ab91e8a38714ec8e151a586aa46928cdc3552335486e26f9180a3330cd48cc519d86aa46728c8c34b232145ae025916aa32f0d448cb515d86a245721b5c4e706d5453619d914ca23f0d5488f436986a20da21b2c35106c90ede1aa83b6876b0d541da45b183c216c215cc33d05710af619e82bc857f0cf415f441586ae1052185c33b06150c1619d830486070cec181420183ba080213bc1e104ed09ee0f0827a883b0d5c20e441786ae105a1c4c35307110ade19e82b685770cf415d427f83c209fa13cc1e104f109f60f0827c8447077c111438b86a60e2a1c3c353070d0e0e1a98382870b0d4c1c243b986aa0ee21ddc3550775106e1ab841aa4170d4c905519583c2465239bc33d0e6d48660279144a42f13942d45215832203ea361c7970d851b4636881a68eb31dac3ac47018f2e1c02909c15b0329484611c81948a2314442848602a29f13b48a7520f839e119c0a3520d80d20e62905c0690a260e2a89ac163226910661ab8418a413070c188814d02ed1b3639086cca40f055430b840d08e5481630f8304a4070cf408782b68f2b1e5c3ca52019c8a377c0b88df4980f300c2068c06a3ff0f141e88ee4a3fb3d74874842121c510662cf8418a3f70564053819486ff17341bf844aa3f33c6c80e8423202947de7a891f5a18e108c85851f3839e119c0a1441981c610628f8ca53013a255a8f7c3550a9a134a8b4c04b22d10c1e19d8306a3db06a40d8813e86db0f4c1b651eb80a20db28f4c0d908351436288850d0d0909a60ec8268a3cf10842118e4ea3cb072c09f51e386ae036420c51e18c3e0c1a8efc3570831477627d80590a42476e03991d98ef61ac63b486b0a1af435c1f590dea3af02d412751d589fe162415184b503f61aa43b9430986760c228e9c33b0c3e0c228e8c6870c692d0e26c8520942f075c03f821a940b286c5028a1716760b545a14a1785920b345b04a059436285c50282cb1411473e33c86710c1147363448634a397044422451c9867616442ca830a8e7b0d3429d873d2385471e0d481b10281471619d85910b2a0c128e1c1d7010a086a394c7690e5147060d481b1028d1b063b486c0a37f19542d551bd8982130c31551bb81de05da8dcc575067202d412651b78d160d0a0c3c0af014e061c0308030a36b0d241e584dd06b946ce03f9184a363137c29b81d700fe460410c91afa2b61b5a8d6c61b0d261a128d5c08504311bd63ce86f482933f4426f90ee828b05140d5814885530cdc15451a98c161c928d3c03b06b909ce0188ba104e60aea8d2c08d076d468e38b86f18f5e1bc2364c7a50d91468608881468c37186c30c84d2a33f15142be519d811a0ee28cdc08d0775466630b815505e5465e0278368a32b167c071827aa327163c26985c30b5907ae26d81eaa323140402f8376a31f07a4356c0710d3f1b64305c79f0d59181e30586730c0d10261f481e90db21a7c3a083cf081146363c186daa2e745cc84f518b8092063c0585189809a03fa204c0c30b0610228c3c1e90d471b6c35186b9230b00d41e780c30145460e1208eb483cf074c0f3518183a600fc0f6517f8a6a15728bec5370ab945ee1ae856122f31c9c3c1c78f0f0545d62c1851ea2e713ac84e917509e63ec42789087008e45ca353c7290d4e45de36f81e8a2eb1b7c353872909e63ec42789087008e0d2426a83cb06b945ce26a81e88e6f174408c82ba8d371cdc34d86d703d145c639b879d0e4545be39386a30f0645b62c1855ca2d7133c25d916987c20db28b3c5d10232112235fc6dd0f121afa8b2c7370f3a1ad28b1c5e70be21a128aec04b06d10406362876b0f3103ee080801901f5001e1e080068ac70d548ae455f8ac612a42af515d8a9a025c1dc436b86a20e4c1b5514d8c4e0c1289fc4ad0a3d449e06a80d303791b8e290915d0dc50d9e1a88366830f05fc0c380a7037a034c0ee80b1006205fc0c391268dd3078489f4007800e000c8a646a98d521ba28a4c6e70e671da439946eb8ac2452437551618f3a1cda8afc35106d91cb634d872ca2bb1e743ba514586a245128adc79d0dd5456601380fea2af1cbc39c5155822206f28a9c0070002454627d8374a29f0f7c1b647778d3e1dda397c69f0e5d453629a83a68def0d441b546e58dca1e7c37b473d874e1cf4377514b8ac21cdc8a4c79d0efd451e3cf86e4a28b13c41b6514381ae03fa39ec6a70e7945063ce86e28df31be4376c78f0dd92e8608b811300612896086810b00610d1619983448b63035c13d45ab8b6212ec2d54a1b944a2e8416982c714352e865128ba1058a28e2512c2d105860b3c512513f81ae165413d513d839644ee0878146a27344e484983d1210544e61e483c7211544de1e890a683d3074c0f4512f83ba130c1388200a25b44b48978fc70506416a89ac6770ce20874184512da25a0a041468fa4a2672404898c40d11f944be83f912d9f6e0a1c828512ba0f6160c83e512980c2449e03281bca24b0b6c0878144a23f012c88f5123809203fa890d121224600d401c8e6ca24744846f2803f1b99448601b803d0086373a88fc3d706d9) (ReplayFast.packedGroup 6 0xe408e8d1b25fe06e434181bb0d0213c42d692fd0986164c0398c990892015402c911f1a1e0fe41c552ff867a04f4973c5fb05c52a1e9738211150d496632985aa9a27344c1ae4a87a5ce4b846828d1709b62a1c686804703d61b7c36086b10e524bfc19d833d06ba2d5459e8b4904be346c6898d1505820cf42fd899505c61a3c2dd811d027a177c63a8cbd0f3201dc07886cb0392027492c4d13884a107c65e8d131a3603642c991e908ee34441e38c99260b063c89152ff9a1a0cf497f930105c54c0e32885aaa603119c1ce52ffa36a346423286770d023454300841f09d6344c977c5930ca216ba543cc75150e34649778d1709b64b9c33b81af067a00e40f586df0db21ac43bb92ff0baa0b8c08e807300b2343c1c684a4a5ff160c29252fd818601da543d14f009e012c543823f1a112a1e65e8c9925c2341419d81af036a0c340b88195150e0b9c1158d02a5f72a24543831315314be60618988a5ef175417152efa5de4bd627683df06c94bce27d805906ed4bbe68c8d170b062db2973d2e7037206bc977813ea5e313ec5a152efa5ce078c97492a91a3617dc27285ad0986119c29852ed8872478a975c50707114ba60dc81af028d4b9e68392e7067a281429792e4a5cf078c10952e5867a4b8e59e8a0b05922d52970c33b067a09e42ca8d1aa5bf08ec68c52dd8b2647a296dc5fb02814b0e22a92c2a5b30c743b552d7866a184c3b752d5a5aa2d541898b48a5ab0c5c18e8bbaa5a71c7c3d8525f8b3a497a153c5bb04a60b1c15352d1808607920bcc09d038205e2967c1b109014b360888140a59701cc34f81eca5931a5c30252c78652474a962c5bf02120aaa961c1070b7210d2383c7070f594b0608c844c82af16e42ef40e182ae065206ec0e101ba06f295fc105020e2ec295ec61123994aee0e3831d0d160b3c1a152b98676056c0de52b782b60c2295ac9bd186610046105269a25e49a2910c0bb24414a3e084928ea5674a5489652b1809e03f25bccb7906b94abe0ad91e0a55b0b0c4ce52ab8b2a16b2954c13d04254a9e0e491b90d221bc438b8346a54b053c8dd52a389d616a2950c05703f54a7e07481bf02ed4a763088636a537044c15b5299856e172c13e529784a6466294ac0d704ed4a4e08c844aa5230444225528f8b7e0aa2946c1090b7e1ed2945d23502f14a2609e80faa50f015c27e87b6a50b48d431a528382221eca940c14f08e549fe3bb84b4a4fb028c5cac6bd0e552de62908a978eee1c924cac995152e2de25c8c04b229d2e36313821f06112a5e2488a9696c31b0c38d8346952f2a5c4ca848f16f12a5e5ca8995152e2d840e1922d0e321e24345831f171a2de65bc8403172149ee25c84c90b5949be10e926ea4f313942d652778972466a93ac34502f249ce365871ca4e31cf423a526f84de00c2936c15702b200c2935c59323c549a6159827aa4cf13c42d652658d7a1e1a931c223048d49862e48684a4bf1664342525d8a42496e3bb86d8a4b305341888178a45b0c7c916525789e21bda92ac68b24a70d14928c637249f1e2438c524d81ea03cc018524b88ba4682924c7770f01491e0258366a48b1b843955243836e04fa920c617074211d291fcba1057948f63148480a47716fc0848436a473043c15d5237809202c291ac6cd0f5548ce0d681b7028148c608782bca45f13b41b2522d8d160d125c6c483171a184431a522b8a260e22914c14f244f184423a52258e2a1ea2911d21b231a1582910c3af0131487e0758176a40f04b43638766a3af070c8eac69106891e3638f878ca36f073c23384a48d8b1b1438e51ab829e18448d3c40d08e545ee3088472a2a306dc0a346d38e521b4a3dcc107025d1ede00986d28f6b069c3b947b386f2112a3d7c0e30b3e09f23d2c015004203fa3d1c7890c75061e024818684e70cf4139479f869245ea3cec1d523a91e5e01c918e8f1f1264903473d810a1cf21b6c35506d91e2e19c91d68ed70ccc8db47698692469a3b2c53b23551c861a5915083d7074c0f5426583b209920f2c1d303c90d1e1998346849b0ce4126421b83ae086a10cc1d704310dc61a5837086ef0d2c1bb42ab866e0aaa0fdc1d503f5093e19c824e874f0d341d342a7866e0a9a0f6c1d303d909b60ec826c84d70764135426783b2099a1a1c33306850d061998340867f0ccc19f435d86920d721b9c34b06e50dd61a5837488230d3c2084471893211c223ac49908e91b3e39086ce8e3f1c8438f470f8e421c3a363c7210d8d069e3b581a68e9f1dac3a746cb8ed61b2a38ac76b0ec91b163b586c48dc31c5437046bd8e2a1af2359c7150d65004e3b480128e8b1da43a246bb8ed21aea379c78b0de51d363cb874c8dfb1e5c37e47578f2e1d5a3c4c7a50f451d7e3d2875e8e971e943a547078f4a1c1a3b7c7af0edd1a963d786a48ebb1ebc3ae47538f5e1d4a382c7af0e091bfe3d786fe8e271e2438947038f121c0a3a1c78f0e851cee3c7873a8e231e3c38846b98f1e1ae23a0c79f0e811db63ce876c8d331e7434c47498f3a1d22337c7b50cdd1ec63dc866e8f5b1ec433747738f6e19ba3b8c7b30cdd1dbe3d6866e896b1dbc25a476d8eda12d236ac77309691b4e3b884b4834f1b4c0d346cf8daa069a352c6cf034d004e35280128d431a84009469d8d3a004a34cc69900254876027915e85e7)) (q (ReplayFast.packedGroup 6 0x4cde19d8d6b19ba064432b832e972f4cfc9898d49172e351402381e925e31b643bb92f10baa4c0a353c6a71a7a4cfc6728d47008e07a499b8c78a67f0cec19e933984f209dc26193358042080269ec33b067a36046818d3a972f0cec19e8d3d1a06363a353cb971af233e46e0804719124cd465883d10d4e1da299ac047266a365c1e287690e561b8410381ed0506355a045c08b04454cd69898d8b00b2011c19e933903d2005436b82010e5a4cd299cc08d2626362c02c8047040e07a46ab86df0d6201cc09180b1031e335299ac4c109f246741f48374a66701fc0514b97a6664cd463f8c8b172e320c99493390a6e31da99ccb9719064cfc2c3858d008e0cf464281e90dbe1ca41ae83d1267231b299fc04706924d040ec9342972f011c1a4934103b20f1429a933f172e4d0e99686d4a6834c4c27d8c80a67f0f1402381ed267b1b7c394835c972f0cec19e825b04ae2e5a99acc7326674c4c9998d6f19de4cd46c6533b8d4e0d7299ac047266a07a2999d313266633b467e83970b060f2c60a533988ee023420d83bb00421304100533780764cd636f872923694cce27d805900724cc60f486d70dbe1b6439686b10eee4cbe39080710802147a996c6e103d14cae01c84fb00b20cf435586d70eea01cc0f58521023a0b4c2ea82e31ab14ca619d93278a9a025c11153238eb21dca4e0c6eb26260cec19e89c1096e135425c84bb09ea139c27884ed0402015400f8021044609fc6478d8f1b8a352467f8dc91a660d2c27d81d9007214dc0f486d70e5a1db41bb858d085a477c6d7527f878215725e7d27f0a41270637589c1179e1a0498981b9089e112c19e915f002a0064027820118e2130c8ef842119094c6e10486ea979f2704375833d190e2f3c2848393040200541b44bcf8dd606e40d78bcf13821bac98d8207262619dc3408c81191231ec27d93270baa180c8f5915f243231cc0198c7109b60a449915327a62632040dd868307f60cec19e8a1b23d6457c6398015002e00cc025820103d631b426086d70772088c8b08c8318ee0fac04089c38a760e9a4e0c9c113854c665299317a64e2eca6c3c039006e32ea4e2c01922bd270e33b81af0949270637593130d0606ec19e83fb1382457c00a8017040213041dc49c18dd64c4c0dd868306ca0fec1c989c3085a4c6c33e833b036a0cf48f5915f002a005c00c8033009e012c10084c10986088c13f91df262e120498c89c11b0e030c20689c493871bac4e181b9035e2f3e8af804f1763081c09f49c397624c6c375931306761a0c0dd833d23d6457c1b28015002e0064019804f00960e4c10083fb0982130c1dc822304fe4c5c98c89c308be081c5028bcea64f0b241668bf2979f06ec34183fb1aa6270606183eb1381270e06189c297631bac19e8bb10a12080400a915e97634c6c34086eb262606e42258bcf149a2ec46d98d8909f601641bb87350dc247ac8af8cf70066013c0f580ed19a52ec63758bcf06760cf45d8915f002a006410084c304fd2f3e0dc81af243a05025d8c33d26361a0437593130372112c5d8833b179e2934092915f009e33041298b72a6374c6c375532589b64c8e92e81eaa6431a7c0f440b9893a02e40d3531f8e5e1a7298ec9450596252298dd31306761a0c0dd833d07f647ac8af8365002a005c00c8033009e012c10084c1098614a411183b904fe4c5c1e19319999e36146948c8319e234fc1a581d700fe016414580c7262a4b4298bccb11926329c64e8ca918da325c64d834b03b20a2c0638059010a07ac98ac0130dbd4c4e19e93118a2601a4100530f8a82466a986c01f01614c2e36b86df0db6458435d8783074e028c200855ca61349cc0bb5307825201ca96fc4e72439484604086df1a371aec052437189f60dc268cc4772335345606180709a2313c48b44d0f87260d92686c3cb0ac134262c985a69a0f0e4c682c4e706c9338619d833d01c6167c13f4cbd8a8215ba63ac4e707264572543c4e70df3012c8af436b809e0daa2adc7830ab500161f183688007000c002821b0df209aa375c6eb150e338463a8035260d1bae3758cbd1a1e34246828a8719c206e419d81af036a082c63a813f1a0e048c5048a07062248444f04d0586760cf41448d1b1a0a340e2ca827896a70c445a946eb8dd6346a64cd26501491bae19d8a8719c2345496f8d191a1a1bac0b593091a0608bc64c80a500f20204688530982d6345c0c78c989a2f01fc05246eb950e338419e833b252a34140dc81af01f61bac1708d07028e11ac11b82251a12340c173828116911bae5438ce1009a03fc01392df1a323434279833d06764a5468285ab0b5a13241118d031a3214dc3168a8719c208e464c820d046e345c68484d70dd64b82686ca8719c20ef490c8d0d07a24c1a96fca870476338268aca8719c24b7c68786b522b62a1c6708d15260f08e464c4d159a120cf419d92951a0a4b8468a8d02a5fb18b42d752e185ce496629b8a169a2b2a1c1128ce09a1f2a1c11b8ce0950f4b846828a8705160a0c1438cbd1a0e342468782e12429344e35c86da9a2334442a682229a1f4b846828a871a360a1c6848c750072343c36f81e909be496468c4d0fa5c23414543828b197a0a0c6838c750072346c97f8d150d621ca46878d0d09c2344a687d2e11a0a2a1c1458cbd0506341c19e82e318ea) (ReplayFast.packedGroup 6 0x22a375c4fd0db21ddc8ba46a38dae1b7c36c872d0d621ddc997469ba31a15721f1c05925b50d6e390869b09b61a8c37581e90db21ddc6538bd306b632041eb83e31b16322a375cbd306b632041eb83e30d461c8434d84db077a1bac9898d8d1b0a160c29a931b8aba4cb43c34c81a6361a8c390869b09b607a436c87771902329e27d917499031c84351869b09b61bac0f486df0d761ac498d93131902329c8c280c3001201c298dd32b0d461c8434d84db0dd64c4c6598d8d2636322a995cbd307be0d6a98dc059231f030c8c7515780e2476428f4d8b8d361c8426d86eb262636349958d9b09f601641f5872d06e935be367875b25852f4e3518bd318fe1a6c37593131ade13ec39084db00b24cc25e9c6a30e421a6c26d81e90e421a6c26d835b077a4cf2351c721008e00fc01c8c6d18fe0d6c1f18721007200fc023869b06b61bac9898c7f18da320464583d7000e320a34dd31b0dd61c840f1835b191200e435193590d3637041f193368d374c6c64486a326b21a6c6bc91570e561b849a987208d374c6c5e986a326b21bac9898d8b19121c8401c835b077a0f5c6cb83eb26b634bc042869b074d4d6e11486a28d371a6c39053598e42078c98d835b25e2137c1f18dc08d474c6c6448cb10d4637049ac84a926b54d6698d86a31b821c84644803903c60d6c3759359045634bc29d8d9707aa4cde99b8d7903da49148ab535ba6361bac9898d8b00b21c840f1835b077a129c97883d51b2e0fac040935706e94d6698d86a31b8232c43908c89007207a498d86eb2626362c1ad83bd0dae1b7c8b0872922ae35e41ea8d9707d602041d351578e4200e41ad83bd06b91a8e98d8cb11912455c6cb80810d461c8426f9353807207a28abd31b0e4232c426f8c8900724ca469781e900fe1a8a8a9c6bb23092f4e29b85351a5e4ca46cb47218e424d4a001c2e700051c869ad8720800f0fac003915722a51c869b0872100024c6c1ad86eb26260cec34181bb19f233bc6a98ced26b20f5c67183fb19e208cc2c183eb015e33a45e98bfb06222b729b0c72106b64d6c9a98d5326cd4d4e390935b192e00d4639472186b61bac9a9872126c2080c9b3cced07c633f29b0c6eb04061c849a9931b06b60ef4375931319f233bc67683d726c11c8637582030e414d9664d932919514d8e27d851e8e431c8467e835b077a4c6c67c86eb262633bc9b18ce326bb14dc9ae5363a63633e4375931319de0d6c1de932926c333c49afc53526bb135c27d85830a3e49242ae47218e424d6c1158ce2a6b7080c37547218dd6080c9a9931b06b60ef4375931319f233bc6768c9707aa01fc67883eb0a760e9c39c872f0e4201646395359877a0f5c1f18cf119fa14d41f580850e424d5e8ab83a6a6ab005437b46efa5c21bbc35d8d16a6a74c6c3759353040633e29a9c4d906b60ef4375931306ba1c943bb872b0d661c8c396820319de31cc997c05909f64cba9a8c69f25a14d3e0218d8718e14d362c991dea6970b9c692435b8dd608241ad4d53808e354a9a4c4c904454d1e06380c919ca338467a533f80fe020469293291ae10d6e375820306b5270601d872b0e4a1acc3bb8073059a2d0a1adc9c106b64bc697884db09b233b2978cd7909c233e21adc9c106b61baa972c4c10add4b6e1f58374a597034434c4d8f89d64d2a6c4c6510add357e0838157020304040974d53807631ca666c4eb0ca24d2a5cbc4eb0ca2169a353c47708290d6e3539337262619dc3408b9719da33e46778cff199a17546a9811d1abe18242358b6506b647746394d5f999a06e40d7934925b5354e3538b97266e33fc66693131aa64d242fd8c73197633dc1cc81251415354e3538b97266e4c4c673839725c9333699b84eb262633b499f8ce506760cf46668cbb2692339c2d685ab09861324329820119d2007c9ab822319c5333621185ad0b2633d25cbc6a7266e4c4c5cb8d8f269e33346a98d5f008e07b436f86b1023a349c6444d5f867a28141718d569aa719dc34082070c05349e02c8072999b13ec0238c8f00b207b436b86df0db21cb4394877706ea0d741fe851e972f1a9c99b931326a2333402186a7266e4c4c5cb8d5f03da1b7c394835d26aa10946938d892596354a6afcd5f25e232226afc0591abe36946ab84251b664b2e2fd93029b4b010c09192ca999b1a9c99b931326a62e5c6668d5f19aa369497f8d57268e08ac6974da583721a0422583991b662da4217926b1b494d1e9ab823f1acd357e0238651269933365cb804709d64cdc9898ccd03da1b7c394835d26aa349c9a38d53a626354c9ab823f1abd4d5e19d833d05ce2d1c59c8b4905960b241cc899508d6281a9aac2352652329c1e38d84a5e3011c97881eca6a74c4c9a8cd6f269f35e463f84fb067a00e402c81ed0dbe1b64358877700e6148408e85d5140a0b8c6a8534d89f613ac0f686d90eee14842ea934b8ade4d1626485a8a66f4cfc99b8ced1a760a1c14582831b0235746648d5109d6194c9a2534180fe4c5299bd337268233fa97bc11d25ed4d0699b933f19ca4d04673934919760a2411f8ce8a69313ac9a3c65126894d0619d8285050233fc65d8ce90ca606441975337972e0a1c1458283266e13ac328823f26814d1619e85af0b56130c10082e12687005401080fca683353466292ff1aca107c2d785931ac5))) (q (q (ReplayFast.packedGroup 6 0x30c03b8071001203ac036809e80f7032425d84b909aa12dc1a7911d1fd63bd47348d1f00f501f604083c9014501ee90d86dd0e261b7c36086d703a60324019834f02da408402b807d0d3201fc03d90431b8e370c019801704460b9411390d102e20c8c0788325038e047c091862f034e1c741a3416d802a486c36e87030dbe1b0436b874903a60324019834f04020a6410390a302460b5c07882d903861a3c0b8816d068a1c6c38e87950e2a176c33085b90b6a16dc208876d0a6a11d2067c3771ef501f61a780cf00fa1a621bbcdf90972135425b8e8106ee3df47868f6b08120ee20aec15d09010dde7be8d6106ee45843bf8d5486ef0f2429a8081069e34a41d483e9081a103c1c38f0509f601641bb88df263d358604091869aab14d42c1927e9a53020429a8d289a9302041e480a49a8313ec02c837487c713ec1f14d3f89fa4a8269bc4fb0a4134ae257917485ef0a2c1498e2b1c9209f417282f71a463872694c3c9074d347e0e9803300320a2c14982911a3e41b486890a3055a09f481082f700ae410c9a081e89a4714dc0f491af142d347e145827b20d934361e8835c999f17449604cc5810214d41e4914b074d1c460f683250e221b6a660c03f0072375a634c21d02c60c0a27cc0d1050e09ac63481ec801f3274007828709f1003e00784f989f23282390d1470db113e619d8265832202e2007c4e1008e07b436b86df22b61bd4394826526ca003c97f8cad083e32ac2c9872119660f141ae400f808e13840f686d722b61bd41328c9b26ca45848a0835b193e0a6c0078269096612bc2c3858d03f632ac00491e908de0ea41de83c5196613ac2a18d88801f077c1ad800f001603440fd8cab095a13e427e83570b2647a4658846f09ca0ea426983c50a8632ca132c35b05ce470c65482650536327c97f8cad083e32ac133c59308ee47a2132c26704ca12cc007821a98cb138402381ec8dab4cf42ef408b81161b546324c698dea1b5a632c23d19451b56045932b19020d6c02384e1047a3274649828b018e319436a8c9e98cb10946568765196d281e1e28cb28ecb17ec8df46d5853607b436b91410dea09a425781fb00ae31b2130c1c324e907de14d8d5882df138402381e882430cec0c980b98caa0cba045d32b1902022c6ae8ca1017208a469140b9998a09846b4804709c234dc14581ed0db61e0c29b8d0d0c5a14dc6b584231ac6164c2128d65008e138414581ed0db61e0c36e87030dae45848ad86e1069231941ad81d506620cf42d785ab097213942ea85fb02de359c6a68d6109fa0a6c042876523860f140fb86d516760b6412582ed05de0e9c3458589038e048405c87728e431944299c4eb0b5d0986662804709c234dc063828b03da1b5c63e87211a460d241ad81d500ae1a640428d610a8205be2118d191ac5022e9958c81035e06d40458ca3193a324c0ca804709c20a1c0f686d70dbe1b84360816e83ef0f1429a856082df031c1a4835b26620a6c1518c9f18d205bc17381f7193505be19d8b47084a03ac0b78a0683ef0d6c0ea833b04c20c4457681f703ea1b5434c853300f2088a634c0c7067a03c4212811d196e4b9c656408ba65632040458c811a760a1c1ad833b067a08a469282e716720a6c6a88241042235f49ac8d788a3b0494039408b98d233046a484231a82164c2128d430526138402381ed0db61b643c187770116147431686511a8e32fe29b8d0c8a3b0d6c2d585af0baa17dc2758d451a8e13f42c1851c811735246a085931a3e34ac994808b1a8e34fc29984b9078a16bc316856098d30d6c19d833d050e31a465f8423084a333c14d8b3916764cc418984931689333e69584e1008e34a46aa81ed0db61e0c6674d2b8e4234cc69584eb25dd35566e48d591b5236dc69885930bf64bf40454ccf8a6a0f146674d299a524ca40458d9f1b2a355425c84c90bf616b2694cd331a5634846968d290b2634642fd92fd897216b2667c5610c5a08a46998d211a5a330e2fd85aa997f13840238cbf26521c840458ccf19b214cc25c84c9078a07b436d87830ac24bf466e4c69850e1384023835b06760cf417381ed16721b5c36f86dd0db20a6c36087130eee31a466182110482335466c93598b062d42634c2e722b6470c19d833d16720d6c57582a305420a6c12481f5069207540638699010631a46aa824107b635641e58b4a98d3109419d833d16720d6c57581f7168e0cc40b782e3140e17540e380eb064a1a2c1a3871d169214840d3852f18d105be08e82e101e226540b79352a67b1c7c3cd532b990233b464b933d19ce4cac65d80450846109467a8cff19ee164c2fd85ad0b56135425c84eb0c5a022c68c8cfd19c633c429b83c50f3d4cae6408ced192e4cf46738cff25fe33dc024841f265534661ed8d18a6a71a3c2ef879b0e3e0d1a9a2c68f068d4cf664b8ce5047a33a4140835b05360cec19e8b3905ce08a4671532b99ea0364995533789724d12998c33b067a2ce459d831115094cae0c780fea62708e465b530f898612ec29852db86760cf4681518d80ae048c037408b8676022a6c6cd8d06b536be02b807299030cec19e92951901362e201851e990332046c54d8d83e6084a6c5c33b067a340c66e4d858032009c0584c8197a6338419d833d04f216542118dae97a7094469e43dd87ba4c3a390c33b0a86) (ReplayFast.packedGroup 6 0x127492086170f5904be0df812f0685505607581c7063e1dac097c71b0e3a1b0c365812ea46b05dc91a91d0a82704142dd8100a8230b3c4ca540f83561122a05c67b0cfe09c4a0582be8dab0b5436a92baa81b16e496b540b83620c2aa04c0eb02014eee0ee81e1057104be9dd812ea80f115c96184290e961d52a02c7a10c69500e24d91ab0c221eb63af87aca803140c29853ff80721ab499453658af64d929c8d0bf272242ba9fecf6f083e3d6a9fdc0ef013a3a029fcd09d210e0f4475a4b43838e2d0a9fbc0ed02012d0e074831b16854fd602480f8a7e70d5c1a98444a7e307841ab859f09a5197629786088bcb164c2d645e18bca19742f053ef802a08029f6c3130c2618d29eac44b27aa11129f5c0ed01d629ba9f4c611029e4f9e31a93e5a46a05da9f1c68725760c743d153e181d605ea080c1010bbd1c1e24c87068233046415f53df821210d29eec0eb01da2a52383c3370e0d4dd69ba8feaa5ff4bfc0384df59bea383a9edc0e9025d4f662068434a7af115c61953d5822a106a9e9c1b1057d1a76038860b0d394f463629370886f16e421b539d80b24e749b146c180721b023d1c7a30e3144e689c8eb91d5e0f1475853cf82ce057c20d53cd80724ca402c86aca797046415e53c988b618222c5c58b0ed94cee023933a8ab7156c36d53c78356112a9e2c1ab09494eb606f93aca787070c18f876aa7831d7c38c42d7807e0b5c99953bf9bee0a2c7144e11851638429dec0e9025537d66fc828b1c5504ce0998df49c4f03bc0bdc17b032e05f20ccc04303d104ce1458e26826304cc0cc8130a77706740bb53b981da3cc29dbca3d17ba0b5460b531d93320b1c4c34bab97ca2eac1648a44933b267498e82cd05a6260a4cec99d132a0b144ab4a23944626545a082cd1429288e9db82d3058e288a9dbcbb7058a29a29daca3705a630229c9d3931f9e0f3474a53b382ce0c2a8d4d1a900ed4ec602b939aa75f119423382e28883019c2208388a75b0be413e53ab8d5601c29d4c6870bbd4e9e1e28768a74b18443b7529188ba4a429d1c0371c054e86076812ea73f04bc0ce8172a73b4764038539b807601c49ccd1a90ed146761ed919ca72f0b4483f53959d7e0f1475e539387960f3c7455391878e3b1a9c7d0ef22160f1c77b440988120d72934c76f23471e442ef418783ba061a5bcc4d916f113e62c684f886c70f041b14d5f88aa357a139c4cf04e51e7e26e879e990307248d1400f9902003a6d2c2911b4901960329268a6fb140c9be534180864d02653c4d7194d355626b8d54a4830554920537989c24e3a08bc11726f1103e087840e9983011c660534f83c64d3a916c1c32459492e0e7924aa71f011c1ae538d89b21da210cc07f0a6e08629c5c47707754e260c880fea70f449c07f5385875e02ec1fb52938ba24a4a9c1c5030a0a1a129c0c5bb05514dfe1488e0ea6fb14f427184d2a6f7018c0de537983fa0af29bbd3771e560a1c783537785260a247cf51a3867e468c3c55375a0da0a2c7bd400f801e328a9b9d25f04f94dc60e3812e901f203440784d2a6df070c0e481c712814dae9b5936d81de03ac504536b93ce03b454453699c1238941438e42a6cf0c3c1888a90a6cb15e4269447f812a11fc1dd53618d2618024e2c417097627128f5c4f523d54d6e27886f8a6b316542d45341852207b2996c5d5237d1cce39986dea5df13d402892eea65300e419253218072461e8c3877c8ab31e0c2ac531f8072015c985d32100e54bfe3598734800b13b40258004a5fb012c37b516fa2de0d72977c38d0ded4b9e1678b43825e1b141a14a97952e2d0a960c02701ed49fe02b8796a4eb13ac3298748a4a7035c07b522b87d638725cacb95014945d626b9174a35f13f428f518789b64cb268ac057006a0d7439586b31a2945de1b7839aa2db00fc0f4514b8b2a3c1606b827c9c3b017c28083749b871a8439dc73b1a51362e02680fc9b130f7c6b1c4ed24393586185832e9a5718b41974d1f8b2a09f246fc0d701f91d262ca85ae8e271ae435747078c2e1c1c94b47038d220d0236ed24f0c691b0699080768c5f036420b45b78c52059c18444758d161844929441180d248aa207c2db0579102654b851e86ef0b9492c40cf80a200cc06783bd1c1e0f7c1e98e6b1cb2137c0f48363810214d498543238a0e0e1a16bc6bb22ed033e0278df9019e01b41b280510066383c16b8e6909b61084732838d064a1b7c36c86bb0eee08fc7248171064608ac70e43239caa13ec03f83231b16027a191cd1702e20c8a192c4db03d10c8e11f8e4885b315041dc42d780da0b5c1b240cf80da0d9406782d787261084732416d8a9a0eea067c06d06ca01440198e6b1cd2383c2108e65071a395403dc4d7194e496c0f4406d8096014402780330032005c00a84b709aa12e425d84f109da0d8c1b084e7019e108403d806d1cd6383c6f182f724361b6c3c1816d09660f3c8b6416da4361b643bb86db0f061b5c3a480c91aaa39641dd846f082210b41c48ca71ca901b600a80170066033c210807b00da3bdc26a8e97097207a436c8777096e34ac0f486d70e5a1b7c35886d90eee4cbc76d8389085a1b6c3c187490192104423783bb1aaa3b92036c015002e00cc067842100f601b47f6811f879e160c60a406d802a005c01980cf09aa07a436f86b10d76)) (q (ReplayFast.packedGroup 6 0x27041018d1caa571384a9580c319724cec1e5952d8482372aa95c4e124fd54a68ad80830436054434c5527a9d20d140e3806eaa4b176429255238a6a0ea2a90c03500e1547e39a86e12651270627e80570e4627048a092a0aa3b4c9c1fc551b867a171c342416d812e05b2a8bc0692a2d54668948200aa2f144c1c34d0f87be343a2cbc59b0b2e1a12a8ac4ed06d154469bc95110809039e03780e725a1544e0df81c1129954463a18726aa1f16442c78684aa1b0724a7d550b89e616baa84c6110c61541e39b845d22ce1214071550589c614c2a81c6c90e320cfaa80c5c30b82134aa7fc65928d71594a3542df85be48c2a7ec5c522cb0de43d981b707f534a603e91651a5153ee2dc9352886f041c22a8436a9f311641bc839a8d8b1b14a46407780520eea03ac31f04c1000603b800100e953de02594f589ce1bdaa26c383289a53ce2878684a9e34e0c2984bcda5aa2f32a77c4ed0ded53b627a86f696cf2db44c4840116cd53ae16d913ca9d307241a24bcd97d20c3c5e646bf821e04fa078c04303da1afc07854e7842204faa6fd4df07e953962c98414a9c7130c29854e18a0e14c2a60d4c121d9537e1c4806307f153762bf8630a9b7013c1b354d9863a1a2c36e92baa9af15241da547d8e361c5c380870528fa0aa2a6ac207057d534e0e7846929a31a5c25254cf83a6015c98ad31503c93b8e27683df0add2ffe1a98ee2956f2adc5df831917fd2b961898ae4a31b00dc8c6406581b60192a56c4e1295952662a89498a8e30714a3854cd807207aa9e5c4df22d94abe2e893ca86570cac95742f7807e0bdaa65c3cf07823ac2771c50b09a53b2e77183cb079e0f047654eb99d720f2c1e78eae9d73422c1e68eb8a9930f04841416988f605a2a63c921081a24aa86ec54507693b8e77183c3079a4372771ced3077e3b8a281c5030af953168fe8425083e3dc2a61c3bf1d1d530688a84231ef53ef67de8e88a947528c78654bf8d1a357a515c311145552f6075812e9dbf0f3c1e08ede938702144e154bb85ce13e27decfb9078e3ef202fc05f0f6d52e634f81e4a96f107c7f054b580ae01647c154b389fa45d2922cc65248a4de2a58c4db223952be1df83cb1cad52b626e84d91fd152ae1df83cb1fb152a626d84df09c243aa80dc3bf2035529e8468423213152966fc8e5308463982a51c4231fc150f61e5943c94430b2c51046ad80ae1ab2a50cf0702463ec2356c0390d5a07b28cfc3ef233d527e5128146a93b107c73051a98ed200ec8d4459fa1de446c20f911681c7167c071549b808637baa4cc4dd0291525e51e8457182d2e761668b9ca92b3ae41e19092a8270b34a0945e18d1e17841a354938d06524606e8416a8a3514422b845318514ec627093b0a91f136c16b548d8d220d1aa45c4e12675508e16582d5143d1fe63fc82d5284552260e3812c8f1b13f499245858d2216143c691d4a90f0d4c1a88398a7cb0d4c1a883948c6f184c0a6863697b718449404637a7ca18da573cae706260c7c5574ae795ce0c445ed5485863a1e8ca0f548389d64d624d8c99f136152060d881b701322892a3fc6830a8e088ca27808f03794e069c0947d833a0bca99ec3171779178699e85e0a8f726c41908986a8f3017c0fd4b4388aa2d0a4cfd47912c20c644cf4abf862a0c5c55f495f86360c3c4af5075a0e241f41e29074a46b0c8491a417d81d205f2a3cc313063e257aa3bd41b287e16b2a3ac68703920b4496c933d02ad51ce1bf87b30af951c60e381bf12c151be29e856e97472d8c1638ba2a8db3ccc822828b1f4d51ae2b484d2a5071184941545fa8be28ba071c0e308354c7698e9469a8d226bc1698948a8d30b3c1688956a63b26544c382d512854ab6956931d135d4ab695682d10596260a956d2ad13294f1e9e384a4a8cf519c18e831f12b9519e4b7831b132d5196347868d13594e7e0df80e9273d518e0e684a4a8c3006c01480b086fb0df4035530d802a4c32a2fc2d316a91e7e29b879e8ff3508c16587f8a8bb0c545dd544f8126513aa2dc68f06852f561888bd4a1773b0c85d83c7215551661e38f5aa8772d6c5a3878f16b92f0e2ca827a957750ec5af8bc3062a2aeaa2bc0590f2d515601c86ad03c9405e02c8057202d514e5f28c3305aa2912a06c49b281951465208451148d513e2a38222a76b4ed45af544d8a160e0aa1fc4b7287d302e6058abb06322f0aa25c68f038e357aa24c9e7064228ea5d3c107020a2e9a139c11704e52ac6187831b063a2ac25a1c1071685511e16a82d114152eb61688baca88b1a3c3488c32a8872f842288be682fb0c6ca0f927302f951062719400a87f12e42be4bd7829e05345eb543d89ba4e6a9cbc31d272d2bce0e1831b283e49cc0b94a6f94de0c7c579543ba8762a541888b50a8770c6c1878aaca8730c6c18e8a82a85f1a0c33d8675285d50de0448087037950d600a8017017d50ce06f82f904ed50c6129928ea85f14341005427859a509aa16c1df03c2233c9d988a4a82b0b5422b9414a8571034a0352358c22053c91a53f7820e16e422b82d327ed509e3439426a853115c9fb5427837e115c0759412a84b16ac88d542390020b34443542186364a92a0fc1c306360d0aa0ec1c3063e1dac99e93a8a837130c264857ca833071c347845725b20c7436a94178e3219843c491d0a483) (q (ReplayFast.packedGroup 6 0x36845cb4cfbaa1e164c6b943b1848a0fe41d583fb06f233cc1d8820f079633ea1d8c3fb07020de41fc83b107560d54107847711c2134c91e8d738b1e06e42244cfb87f20eac1fd837906ca319ca87847d0d0a17142d64cf3841e13c427584e5074633cc6bb8d7b0b0612940e78477148a36849eb4cf3841e13c427583a309ca0f2c60a85831b6a11dc20f8da6874735fc6dc841f08ee36aa122cdb108260e8c23b82448e730f2c254c5831af50e8e1078db10b2619fc9f985790af649442694245841e13c427984e522e209141b88d731af6160c254437186e20e8c6cc8cf30b0654421b8d1610e461ce43a0837126f233ea122d171041e13ac27884d51b3a35fc6dc8425048a336c9828cb4a2e3083c27584f11b8f45c46ce83bf1afd36c633f8dc71b61494633f801b24a20ef48af9463094a1214a3081ab28de112c1f78ecaa4a34f1433f87b30906238291ec6210d0a0fe42e483b109a545c61e083cb1ae5459633a867322c9372e24d89d718bf310c2018c5e82c305840184dc78cf60fbc6dfd2cf089136c62238445036e19fc1fd4da1a9a21714a074d91a4a20d0a6c1d273068501de03b84d29ab7126c24c8c0128c62b7c18f8d5b0d921c649164d5b8932126c8db8a610346066c90f4d4b813a098268ccd19185934d624c95331a33304c20189b89a030eb4269444d87ea0fdc33f81b70899337e1b1921a9973059c91e4625890a126c61546218c4218942694c91809e1bda635c49909363092543c01725811d1e21c84772716132420a472f8e5e10123a1c31f24a91cbe3a18730848b0104122917106b913be02580b0895312741e083a3080a1d0439c43a58b8a18021b9c3e1248d0dc624e83cb2a81091624e84990749083e107824519be0dc46c183cd07960efc65c8dcb1b42150468c84231b610dc610783bd048a337c1b984e7150e32e41e783711b9636c468784211b7d0dce1b9820f077a12a42768dcb079e491c65c44a9841e0f961de836486e732446e3820f077a091466f83731b6210846df838d2a72364439a83e500b21acc8af804b197210ee061952087cb13d4a8f8d0086e7083c1b984b909da372c1e783c1197234646d04373841e0ef41b886f919710dc610783bd079e0f0c6e58da10a824e2c00b915e841f32441b88d5b048a337c1078dc7041a34041489351024600dc039805704123472107c3711ab6091466f8123006e083c6c183730e8e1acc370800100e6030c02b8cb91a3a2e441018dcb1a02135c9a043dd810e02341fc437186e20f721d1c49d093214d41d143dd8422371c6488373841e360c24e8405080e160c061953086e30dc41038d1c86e308446e3873f0e5a0dc46c887450ef61d1c359824519be324401b820f1b06015c27e807100e645d406181251b9632e46df838d00090dc624e849b06e1083e1228cdf041e10946df420f86e6356c1228cdf008a0f749bc835d1a0213641078dc687bb0dcc6ad83dd048a337c2118db1093a126c391872b0e5a450437083e51b8e0e4469a43e584163404648824519be53341458d4b232a081c14c8d3f1a390dce1228cdf008a10946df83731b8e13641ae872b0dc24d04680952f19210dce1ee849d09360e446c88c9100b20dcc396872326f2083468043dd848a337c02283e51b7e0f7426a835d0e561b8421d8dc709d2340410893411ab510ee24e824519be01141f28dbf07ba13541ae87250e8210142c18dcb09de4cec68043e5848a109466f43dd848a337c2118db118d6127424c849b09521c8c392872d22c21d0420283e51b96160c6e383dd0876364421c8483184910ee24e849b06e6016464843e598d6126424d83e51826304423c8485093e10eca37868487cb127424c83d907ca368465c83a581020e92254c24519be108c6d8804518d6127424c91b506ba372c25484d91b8e0f741ec83e51b4232e41d187390e8254f21eec4990936304c6088479093e116ca784245848a360c1ee952d1b4254ec39f849d080e1cbc6e582451b062e4464880c319711cbe1228d832a7e371c273952d1b420f74027849d0932126c29a83a30e721cbca9586f6aa7f09146c183dd2a5a3684a9d873f093a54fc6e595418b061012a9fc2451b060f74a968da12a761cfc24e8b91197254f620380c3192154ee24e849922c20e8c1d28535010254c66e58b91197154b61228d83009e36241e98dcb29b647aca968d010db24f2ca988cb8aa73126c1c68c9125e63642a9bc72d25e554d616a8100aa671264616552d87ba09146c1849d09361cbc3a084050b06371ca95c38f1a6b32446c8805906e51abe02784ed07aa457a1eec6af07ba3682357c2451b060f0435743dd9a6a0f7465c4d35848a360c1e786af9b12372a1eec08d031e0ef41228d83009e02c2122c49d09361abc68084e1192209146c8805906e61cb4391952d0ed109163578d0109c24cec3578d01192254ac68e806906a6077402384e1079a0f2c1df8cb91b963684024808d07ba00c423b8245046a035c6d88d6d1a6a52ec6a5552d879a0f2ca968cb8aa63063c04680b0aa231274a8846af992200ec24e95310d5e01c402b8d1d2a6632e41e69534aa6700eca9886af00e2015c68e849d2a6654d620387410e4a4e341028dc6aa670f2c1218dca8d5f127435786b30e861cac20391b5079a372c1218cb8aa63030c11c8cb8aa5f) (ReplayFast.packedGroup 6 0x1a6c9e547398e723dd48738423221d1ce69fe842508424382332c5370ac1197e9328d168c4b0144a76405f83aa017a2c7c3bd05af030c16b44efa4fa1da2251c03f231d0ed621792f2870313b465e437f87ae13ba107c4db2652496c69b419b8c261a1c12982c7280a1bfc382938082cb1d7c3aa410182ca126c24c8101093a066c62584591839066e0b281010cca12740d1819b0cbe126c2438485041e0e0422d8c1a841f11642338ae282cb0ed424183b5090e121410781010cca12740d1819b0cbe126c52b820f02ca13c41da915f002e04041bf84a50e7219cc33884c90b260ee46df437f82ca083c27883b522be006c00b83a31a224864243848506a20404332849d0346066c32f81a9035606bc0e784a306fe163c3d9862518511ece31082d90902164c5cb84d30b8a14f4342458f93da253c5198a5f14960c7c04e8ade876b083c0b284f10202199424e84990346066c32f849b189634441da8c392432163c34a8651094a18940e78a588b1f059410784f10cbe066c0d18499093a1994080849b18960ed490c8c391a222fe4629849710123004a688a591b1e18921dacbf9091e12446298adb10121ecc25294d114b219cc2d38593239505960808665093a12640d1819b0cbe126c2c78c4b17f230745618c5310125344628816509222b6c18f87b327ce298452c80e5058204448f941658202083c24e84991872363c6e383bd02020ed48d2854102c92b0e080820f093a126424786511872371c8d281649013073c52c81cd0f662b6a2c7c20f0b1e1394080849d090620241ce8c0e9013083c27584b9020245c48ce81648b1f121c080820f093a126c2c784c30e7206ac0e7880915b20dfc5614809890a0404332849d0346066c32f880906fe308c5ef87b3147d202624281010cca12740d1819b0cbe126c630458f890e1214080820f0cca12740d1819b0cbe126c404858f14af2fdc56c8c4f0f66295ca6985aa8b1f083c2c785930b22132424281010cca12740d1819b0cbe368422491cb036212042438483233a363c0b28c2998b62b3a404c4850202083c332849d0346066c32f8739039e07346148917107220243d988c69853126c32f819b03461274332820f020230a41ab84850c42134c24d865f0336068c24e8665041e04046148739039e06bc2d3869708ee120c62c8c5b1b8e14f434285c518c32fdc62787b314ad316e5f58c3d0f66292a62cc1cd020212744b38acf187f100c56e4c298e7207340e784850b4e3684571cbf7189e295c3d98ad88e731294a6886490b4d059657187391afd05860b2816095c70f3c1e58ca48c4b2b8c3124c0182222ea60e5814095c72b8c1e78c6f024a32ba571cdb9024a323256fd28b0c692996071916694c318d4927945a91d30e341d141018202083c0bec6490d2e16aa080c8e902fa040424c849b14ca121453091b71849298624c849b18020b545304a6591d2040424c849b14ca12146004a658cd605f432f810111d229942ef879b0e3e066c1a34a658932126c2278457094a073c2428a6093df1e9c3ca93a893a30b2ca0e48e982fa083c2ea85aa8c4b083c66d83cf079632546888cca86e3059c3148306848b1eac38f834482fb040424c819b0cbe126c12291b70c4a518c1b88d5b14c2300456f89d118b6123c61f8b85013a0b3c0be4371a36e040433281a30cbe126c24184851b960dc452689ef146a254418f928502f10dc608086650346066c32f849b06e22b444b4840315c10dc61b88321063e2d6a312d1b70932126c2328c59090e121424d8ae314ca19940d1819b0cbe31841b8831f180909160808245090e19940d1819b0cbe126c6148ac529a629043128371063e2f823d9c31f06e109166358101893209140d688e90202129422c845b185d0ec62e2845f0f65040612281ad094a113c22e845911d219ac24c819b034a197c52183b1020203ac56384911a6923a612281ad094a116c1c0c48507011ce61e68cb4895313ac2b74371a50a487a122c4a906e2120c122845908b61174243844f0cd6066c0d2865f11d21ce420193b71582502451e47399592291439c8be491d3258c4a589a50e7303aca9a44a986e2120c122845908b6305c619840313790e8e2788364870316ac107437187020914107849906e212a41fc83f70af20d4c1bc845b0e720e8c617473989e21bdc00d84d28747116c22e844f09320e8a254c24508b2083c1b8838119e60914227849908b6117461783a394860ec41d18c2c87630b545f143a3893230bc107866b0cca066c0d2865f0202177c0758793158e1e2424984910b4e30c460984e50e7218c21c0c57b07020fea1b8c245041e19ac24c819b034a197c22c859508ba116c5218c2f06e250a45b5437185820b3439b8ba8848b083c12283b10cfe0dc42c993c508910dc633f93f30af2083c9ea837907de0dc427886f700362ffa1b8c20f093223a49b284f309d613948b883a306e212a461643b1848a083c24c83f907f633ec1bc838119e60ec44748d0109ca518c25281cf1a32123c24c8a4317c62b1c6168c3101d6160ca0a8cd7185e47a46d04d0186aa126426983ad1a3123a624c88e899e70d5427886f706ca006c68043b186aa083c1d184eb0a820eae1ec8076874735fc6dc8425083e336c8f48daa848b083c12283f907f60eac1bc8cf306ca0ec41d18cfb08ee))))) (q (q (q (ReplayFast.packedGroup 6 0x99e0e7810f05b6051a12dc5c705bd096622885e2846b0c448eb41b9897213242d741218242359412c825b1b6e08d467b81b9007e099c696807f04d61b7c35d83cf014909ae11a8cf704b64f2c6db42678242089c6b2425b824208fc6b24259847a32b211ac121185106e60b5833b0242359419786551b790486090800b0372334c6de823502e23444656423584b208d46de81b919a60c34090800b067634443288cad1b6e00f412d8cf7048e486c99386df1b2a1aec6a4425b8242002c11a848f23d509666de81b919a60a2496d8d42846b36f40dc8cd3061a0484005833b035e06d46888cad032a05c410cd2fb15622afc55241f986322d1a0dccdbd037233dc090800b1b1236dc0fc84d7183907e6090800b1b1236dc0dc8cf709ea013c1b68d950a6a0d3490c8d11195a53b419d81f90c5a12542b08cc501f62aec3c28401023a1ac40008c8683f30d6c0ea950b0b56161c2ea852f1b6613f45e741b986760cf494a8d430242002c0278dbd09e248641de8d891a220db46db8cad1b2a137c01f83a8824304846db823b024236dc11f8dbd19ee06e46a1804709c204846db8d65043207e414381ed0dae1bd48ad807f05ce086c27c91c30966368c6ca826b0b2611dc062841a8433086467b81b91a8635940908db71b7a13ac02384e1195a08d469682e709f2368c117c5930b5d08666de81210ca236da0fcc22b1a5906e696d8dbc82430cec19e8dbd0242340c6a14121837208640fc915b0dae1374023812103d907e60dc81f9043308e467b41f98372026c1ac81e30116063c1178d2d09ba011c09081ed0db61e0c0dc809b06b2078c0458dbd197e18b40fc8d6505ce13e48e18da304ce36520fcc33b065d04860dc8dbd050e04846b241b9845e34b429b84dd06920d6c65683d1008201fc0dc8cf704b205ac68b86b50d76456c36f9259043207e40f64259845e34b465681b919ee30e46b2807f00820f4429b84dd06920d6c19d877f22b6496410c81f91a56488a0fcc1d504b609643b681f90d311dfe19d877f1a56199261cd2e1050e456c36b921a837332b402083d1045e34b40dc81af187205ac11b8d6502e2334c07d820b028d30e63778c29846e3592117cc290082011c656822f19ed30a61138d6506764c9c6ca83c51b7a13746148229195a0ea41128cf68753020429a82872436488c36b86df22c21aec1d480a508de0c6496e84f91b4530a61138d6506764c9c6ca835919a6031c614809b045e022a614c3c506920d6c0ea8cad010205c405286b50d32015c6434c1d841a36ca60dc25320892fe625d856e97a70cac18386230b5d158629a83c10ac10986345814f04c12d8633082f296a312dc26185ae83370c5c0cd4b3b8b8e182223cc47908290cc626f833095d7529c7a14ae994b23bdc1e58ed4900f23144618030900b201c402803095c72b8ca088a5295c70b4416a8a0c826304c456fc1c716c12b6e1de835104ca3b2a561c3c3079a3f2252cc3cd079e43ba52bc541077521fe5188b9b058a2d5a439c5270a56134a007c00f192d21be4378eaf077e3ac2437c3cd0786420a435d06305163d723c6c4dd09b2447230ac4d91fd5162620f8eea8a7300fc0f68d13013d12be843909708463cf2198c03f19bd0bae76f8eef07864412174c2e91882114c52942e988a2115c5264269899a12fc2b74265899612f42b74263898212e4298425f85a20c7414a41fb8cf60c1a0f3d26d0329032e233814480b7014427a836880172964676835b03aa319c19d8331067a34f4005805b1aba0a1c5758b39168e21bc14d82a3054207d46a8821125e231fc4c28b5103ce00e40e480b5291a15d495386910dae1c7438b81a70ede14e4a94405b801629646768227047a08fc6928ca31afa004692c915b0dae4f2a005cd3d14b233b419d8011194600fc005828b050e33246c082651ab90046114823d14ad002e69e8a5919da0cec00582e71a4a4c9c11582291ae235f465185350792137c90d933f24461b7c18c8d1a8017004419e833106b6319c52c8ced1a7a002c6a881d51aba089c11e823f1a4a328c6be82ef267e486c8d886d70dbe092c358805b054607d434c8873042235e463f887f0b024b4ca93405b94b233b411e8ca3267e0d6c19e886b1585004619e833106b6319c52c8ced1a7a002c6a8805b03aa004412f826315d2032c6ae8227047a08fc6928ca31afa085c26f921b0dae1db427e82111af1032e69e80d11aea0cf412f8b3b0cfa19dc18682e706264cc46928b450456123496e865880170a6c0f28ae916761b5c8a086f513062d040e480b50aea1a4417582690016054406581fb034e1b3c27f871d0f620ba4a7442eb816a072425786150b1207ec337876f0f620174175405b9a7a2964676835b03aa319c198833d1992022c063933f1b021e346a8829b25a22ba459d886b0dae1a6437a805d00b6260c5a08269039215d434886150b121dbc33787b105d71c5c37986cf29d20bac126478d9a7a33240638a59011633b419d878d15b617e497880f102d605c405c8d5c95b734f466480c714b2022c67681b9035e0cf417194e725e203c40b891bf1ab91e3652c8ced06b60cf408e82e3042217543c68d789587533c63f4a5997a634ec1ad820b1aa20a6c19d833d046e29646ae82811671296611b822514af4d2c6ae4809807a05c405247b389be) (ReplayFast.packedGroup 6 0x1d4346848f09261f9430b8499066a0d4c1aa8357123a20dc69289370ee6490438a883b0f1e113441f493786a60d542b8857307ea20ea48ec91d086124be346835306ae23243b985b90b7634ac47e491d80ea1a3424784930fca055430b84cf00560d4400e835503860c44058892f1d96195c5cb891d0e3a475248ec31106a20d5c48e492f838600bc012802b003a1f6ca748d730e3a03ac38a88051a264a0248ec6cb23ea4822484c57324811f9603a892b0d1a124c421848f1202053421887e50622352a425c40d27bd1fb61a983570b7216ec6bf474386a60d541ab8f6507d63d7a03ac909077a212c241892f091e24fc308835106aa1fb40e0807507ce15443a1843080eb0ef44258483125e053c247893f123a026c03a8430921324dc48484030fd936061a983570b72360248ec6890d0e24da487c49b093224723fec35506ae1ff2449c35306ae224c667890e8da30d4c1ab8107020a1b426c0c5bb0da134961a983570b7216ec6924d7f923a333c44d4d7785864b62130c31f04c13596846841f213134d62b883f484d70b84135481b889e4f9440d48f3839e35da40dcd6510361144a6988f295b70d5456d481b9036114c401481b88a2206c2278d349acb113c6b2844f27ca239a6bec5570e7135ee1e390c09af31a5c8db484b909612444844d778d2a129240dc453103535d62108425215135ce98494e89ae300bc012802b003a1fcc24888049acb4fcc339835306ae35769e284469ab7070c0a781769aa3184434586349a9319cc9e24d4398de3b3a69ec5c7057134ee0ad830298cb0a346324d13890a204c247913299ef0c4c2184ca385263dda5a9ccb9092d2ac6625908691bb2d4c55848d98056007405848d18072137c98d488b8402084a3ebc4fb152d1d8e4e0938c86574f941a8835306ae21d446e87631c9e3f2c1958ccf11ce0d441a990d508621f5c44590e5041e22ae168950c91170d44108820911b2421a195c35110ea133c017888b04f6417c145825321d23d5c19588aa8ec74f9446e8875099e00bc1a883571a761d8c445827b1f3e094c45588d11f82328c017801d271123469bb832b1fcd1d8e9f288dd06a634ec7e98d1319ee21d44688431059e236416882090ec63f8a468c8dd1f620d5c7ee842311a134ee9f2948b11de100c3eb432b899e00bc25e801d0b5e0cac07f4d13a7ca21d4267802f097a344c13d936911aa3992689ce091a7638dc9f288751a26389414588d09a274f941a98357199e239c72d84cf005e09f41728d129a770d5c72d93e510ea133c01783530506389413d827d199e0b9468dc8e71a2710346964cf78076011c70448dd90ea0d441a98355041a082c1018239047610c446c909d27f2426c848935f211d236616782c305a2200c445825b11e5235632a85ae91a30b041a98357199e0b7416d88e711e610c4a258802919b13749d348c98aea2172462d39900e5229e33c86710c09221e16288598a0251e2417cf7708464442400c6030fa719e432c476389b24772368c8a3199e249a218c43111ba23543e9848f080623122bbc44f298910c6218882f092234ea218c43103821f4a218c859067210c446c8d130d0e1d8c69d8577114e1ec4400814d0da21b3c44388cd10020c6421888d91a76120c67988d0914f126424188d0900323240df8801114e2334409c1111025229e21888d90d0e15dc42c83391a260d5c1aa88a71972500c46848c98ec60d5c1aa88a7197223440a7843111b21a1c6898859067215dc24c87b10da21b3c44394031199221e081835306ae333c4098887020a20023b1c35506ae184c67b457790b20d4c1aa85710aee0fd446446d190b202d43e944319a76235467d88cd090623443e98611029e12640e08859016a15d43448d3b077a0ce41a9835506ae46ac20694030ec61d7c68d86d10de60c6421891b908021cf48784d3b918a235420187d29a6b14bca43481386a60d5c22e84468ffb204c65c87fc9a5b0d541ab88ab197223aa695cccf111d34964148ccf107d346e3ae87a12399346608884469a270d4c1ab85bb0b72221c66788cc9a0303bc9f34cfb8b8a116c9f94cf7914e184465c88d099e718448d586870eba5012676c1cb25712d4e18f8218956308645588b5299bf3f4466dd08d05223d7266bc2df1e1a0a247d24cd38c9a190c3424ccb864e484a664cdc107a232c2662c3d1078e366a29ec53d0a7e1a1265fc28d219932d62b5856709a5302e9ee89f101de28525ecc6710b412b963498608955b302c5728aad063e2f62572c31115c932be6578fcf077e3f62657c3cb07823f22656c7830abd329634b946299473f2c7ee84231e0d316e08a8c5a992b164c20d4c8d8cfe19d430443b381760eca643d4a9295a3f3c26b8fcc947728ec18b8a2698ff43347a8842521612f1e1908bc698df16247784c6b8eee46ba633c3cd00820d72630c3cb0782436a62dc5c50891316604080a298a73c241448fa098a3073c2524c4b8796427261cc4d909fa1022614c0a7150d0ece1d983f8983b0f6465e4bcf8ca212a2036c36700da0d9208cc5d102312a5e54b938c90d721ac7e84aa588ee038a3c2c1291a4d1dfe02b93068deb144c1038737040111f62a4847d077515862cb841a896713c42d7446b8e5a35021d4c47708350b7e16f828b0526416a16fcf51050e3cc2135c46b0289)) (q (ReplayFast.packedGroup 6 0x2dc1d08493106e053c26288fd090a243c03a802f004a00ac00e835306aa0fdc42e87db01660ce40e088e31a2620140838d6e898b0e8489880b7874202dc1aa8357115e32e4480444d90360caa1f6c40d086a06748bd4337899e12f42d380b700ea1d843d683370da20fb4241844d07d61e3c68d8d13016e01d42628843126615c43fe44c5899e12f403a84cb098a1034493883f101e15c6a0a8430889b108c05b881b005e00741a990f90c6a3d8a1f6c07507da1a1c3d68353099e12f42d3835721ee1d841f58dad1036444419b86d1016e0d543c7844d08ce34b4472883311ce0fd42dc857128051b461d080b706aa0d5c3e7444d86ae00bc00e80f91ee2011403a868706a643dc1f58dad074202dc1a8835509061b44308844d08e61d743d095090aa246d41f3872322c2270c114903e8da3210c07587fc889b1a1c080835306aa053c308883b0fe6349441f83f5258615c499143ed86a6133c25e85a706ae43dc3b083eb066e02dc03a8355117e213c47b8cb91266053c427810106a60d543c78919124e0fdc1fa88670fe202cc33a8339038246dc40f86d11add0cde0b587ab09221d8408084cf097a169c1d0807510360d4c1aa8357121a240434386110fbe103447e8ccf089a204c44788fb1ae20cdc2dd82cd07da49a23efc101074201d440d835306aa0d5c88890f71b5a127c1f588fb11c611348db890511fa35c4497875925851eae1d080b706aa0d5c3d547ad874202dc1aa83570f5a1eac3d684cf097a169c1d0835106a60d541ab90d721c61f7c20687e511f6113447e47e589221eb23efc3a1092224023d6c3a1016e0d541ab87ad0f9f2d4c45747ad899e12f42d3835106ae438c40d8351099e12f42d390e906aa0d4c86b80b700ea00bc00e84830f1e1f3c20688431a5a119c07c87ad0ff91f3e40d835121d2133c01784bd0996131400e883f11ce119c07c880f0f5b03ac7ae478f86a60d541ab842d089a204c44989191076509c4054761899e12f42d3835106aa437c1d080b706aa0d5c3b0878f0f57122c65c88ae8f1f133c25e85a706ae0d54881881b220e1d841d084911202238c206845911f91d8626784bd0b4e02dc40d802f003a0d541ab9103220e108c7b5863581f2204c2338d1a8ae70f3477244718b760b2c2ef43a188e20d5c1aa80b70ae622e465c83bd099e12f41a883a1298e124c2d38265222e0f2c87143a18ae60e8431a8914874311c42b9835706aa02dc45c8cb91256206c26784bd07421d84a6387ab0926169c883476188e20d5c1aa83bd099e12f41a890d90926169c13283cb221511c62b9835706aa02dc45c8cb9125601d440d8847029e1e3c48a83a106561eaca63892108e21d84477875708ce4b0c40b47ab88b223ba3c7c57306ae0d5405b88b91972211c1de802b06a200741aa835701621fa404e8635298e3b341df8edc8c6b0d4c1aa8357089915ce31a8573016e0d441aa8ecb045608fc1fe840306a60d543c791d303660fdc3ef478f88061f3a31ac573077a00ac00e8493016115ce1de84cf097a0d441aa85a704ca15cc2ab910b077e43ba2b9c3bd016e0d4c1aa8357117e32e424b8adb03260ff448c83f50cf608a495b415da71e47fc86f83c91da902de03a87e5016e057431a85730f56121c26784bd0b4e1e3c343861306a20d4c1aa83570b7216ec3f6889702aa1eb486b844d11251e3e218868710364fb43d3879527520b2c3fc889b10261e3c44b47ab8d0e206c692882908620b2c4f793ec8ae720943d5835306ae333c0ae80750d0e184c05b8335090e20fc24d85730ede24dc42348258f5601d405b84871a491eb61df92270eba1e841e586308f570d5c0ae8635077a133c25e87e50b4e0d4424b8adb0326063c67b91f68ae71a1c2b9478f8c260d441aa8357081a1e3c87191030eba0f143d086308c6b01d40ae8613066a0d4c1ab8635090e1eac48084990f5a333c47e878f0e2a24bc48247ad8f56057431a80b700ea206c2438901111e16ec24e88fd102612643438613066a35c416693a90f221dbc46489048f57124431ac15d016e133c25e87e50b4e0b940178351003a0d5c07f8825062e23622b9c7a127da10c224ec84b02ca1e3a0aec0b70fca213c0ae8491121905763f2835306ae12746678927093602dc427815d00ea360419a83550c6a24cc3c7871512761a342b987731a6a246231ac7e5016e121c4274573866a1a34484449d8fca02dc42784870fca228c05b884f00ea24cc2b98867093a12640ae8d81066a206c3b987591096249c195845911ed05761aa83570c1a185c0ae8932893b15d449d40b780ea1f943d58635093a02dc2b9c68d1275127630b8483126502de03a83350fca1eac31a8d8106a60d541ab80b71232120c433893b089a243c49985750f5a249a05bc7e50c6a24ec3f286350fe2127403a87e50c6a360419a8573029a070405b87b50da2207c47b8d1388ce4f9231ac4cf097a1f942d3831902d60b941a883570c6a236619791f68c6b184c03a8687063218d43d486cb01ca482421847ab8fca1eac30988d912191eae3f2807511b2243434383190c6a1eac38f922d0861236646c87e515b523660b588d88fcb12143f24b978b721eb63d6878e927f071ca46491d8d1e0b54a5e47e5891e2474482891d0926211c48e87e500ea10c4188868f02aa10c46a587e8923b) (q (ReplayFast.packedGroup 6 0x1f943f087cd281a1faa0a8c0af0d160924160834701061c740a881530f861eec38b87050e3a1b2c057824904221d743e487f10f9a1b1494f87c482a70d1c38b863b067204043fa876e82a318ec19c866d0aea1f9c40a80b5020a069a041c7170e0a1c6c38080af04920844160863b03c2076c0ef819d02960c0c04186690aea22dc3f387c1102a0c4c0a88153019a227415587f104963e3c3f68e18819b07840ee81190fca247c49a887d08aa51d2041c1e103be052c18181a3033e1c643c487170de202bc3458249042218ec19c824f049a1dbc27f8083053e16fc2dc85bd0eba033413682ed1c424a8439082a284db220c3f288ba819b07840ed8e011f324a8437282ed019a09b2151c68b007207940f4831d09be18ca14fc7170de2067c31d824d03c2077c0a583030fc222cc14f891e81071c5c378819f0c760934041824f03c2077c0a583030e0a076c0ee811905461eec3e687cb0626054417687f11f321fb471042a383c2077408c87170de2067c31d824f06721a2c0d1876f09fe077c0a583030e0a076c150889d116e1f042dd82a306263e6471090570fe200e499242a18e2e1bc40cf863b049a07840ef814b0606100414f88a929f222c214fc31305da388482b80c30b063a9c1209058815f07840ef80af02960c0c452814d02aa20b424388ce815f092414f88d30d1218ec2ba87d1016a0a7419c81e103ba02bc44281190fca0b6c46588d70ffe126c2dc81070f6902be4388249053e234c34487d1053a02bc41683211a0102be0f086c5015e229418b82531c42030c753429f8fa20cac0e2882d0ffe1b1416d82e1114a2214438819b11ad092626881e103b612fc1248802853b183430886132859092615082490c7607840ee81df0d161d743f487c910f221f40e494e9093615d438e87170de20a740a5829f06060ae43e7886c853b18ec3e480b5067207840ee829d0fb6069a3f4c4d103c2076c25f87fc842f1c142ba861305e64b5c10b86330aaa1e72124c1e103ba077c08c880b101e09240a583031026220445088bd061e1fa2409c1e103ba0464405880f0492065c26881db097e1a2c3ae83450e2e1ff414fc6f103c2077c0a583030c760ce43e4886910fa21b48dc85750c260bb43b7878b053e4112407c1e103b60774150875d1a72342c6a78ceb05360a0c43442a183c2076c44086dd2259092640581e103ba046431d833903be0a8444089390fde22842ba869103920b0ca46871d0e2e1fd4124876f061e183418288bc8543202c0f081dd023213440ed84bf0eba203c0e1922d0e3a1c5c37887fd0539092631d833903c207740ef82c3208a3fe481482a10492069a14ec63b067207843e4886910fa02d42ba81a7049e0a8414e9044901f202c3ae868b03c2077408c863b03b61b7489687c910d221f441194e90aea1b1438b87f525ae21b23aec31d0eb9202e26881e103b612fc401c8710ffb16bc89647f98e2e18ec19c85750d221dbc3fa85bf0fc11fd638b86f10e3a0ce405a81c90f161fce15281a6815f02bc3eec40311850bd617987dd05e91fc631d81e103b607440ee81df04a640947cc8ff120ae0bcc710821703ea4ca401c95290dad1fb601c94ce8fd30b0c60d475d8eba1b1418e831f10451f960f081dd05ba34f2266c0411a2d0eae00e84d1097e133426383aa8007163400184f88fbf07840ee81df060a0c0c33c93d28fbb085c3ce47db82060ada3e7c5b325ad1f1e78582851f4519760ed81dd0cb91eb617782a105461ed23d5c7d10f9a0c443e247a1839252323c7c11908d91d863f387d10f8a1fbc3e691d7249e4fb23aec87111020c4c43646d187fa100c3ee449d8b7e127231dc63b0da11d0e0f081df06524812368c74310ae21943ae882103860c7c42886d10e3a1b2c3c7885f066e2154197876101ca18d23c7c85703861b4438c87890ed70c7c6a84761a412215a3aec75d10a2215c0ee82cf05a20b0c3fa886304b6214a3aec75d0e321e2443286c510aa21843098857062647323aec86510ae1b1442a83130e0621823a1c63b0dbb134425f85ae8da3215c18e81e103ba1dac95d82c105861fd490188528d8b07840ef83271a751976170865b8a5e084a31dc8610f8e123c201885a8c732d84154463583c2076c16fc2df1f8d0cde0b383368aef18ec32d86388ae303ac0768a8c899f17a42f986848997063c0469236898b13f426d8520897b19fc33a8600889b47f42bb882e88631a2c36e834086af48dc9664355863a2b5a1a9c2270615017e280805e86a30c645b1433783c2077c314830a8657070c0e087d084cb100c05bc3fd129d00be271856e803b0d5400e8874804b071c3629370803b206c1958025016e119419b8025099e00bc25e801d08d2121424180fd100623dc2d7826511c603b42ab8f7c816f0d4440d832b016e0094017801d06ae119423488e711d603f440180ed081a3cec2fd8f7086a333ec012433786a600941a8833711dd0e862df884a816f02dc1aa8803004a11a4226435586a60d4401283378a5e0e5a05bc431059e02da07cc69708ca197205bc02510360cac232887480eb171c15e402b80762312012c35306ae009419b8695005611646ae402b866e0e8424788e2804b0cdc1d0848f0926131403a88fb004a344c4714025874220dc01780250056007440280f901d61d0a03ac337091e) (ReplayFast.packedGroup 6 0x76c0ee865b0fa917763e286dd005a006c3e180f701d23d0a0fac7e701060c3416087d10e061c6c38e87190e021e54365878903ea1fac3f282e10f961f0c2ee87cd066e0c9c3f187c50ec3053c94f45dd8f861b740f0802d0036094c153c0fd277107d63e88691058218ec36e80830ec20b6c3e585bb0fb21fbc19487cd04a60a9c0fa81e103b617747d293ff1c551f66041819b0f9a0cdc19387e30ed61f123b0c5d50fa2020c0f081dd0f860b8c08c87e10b721154150824d102e1f1236ec0830caa1b72368c7610da2234a3b0c7d90ec21b440e4891307fe240c248884501060c34077848f090624e4494868b27d11f66368887c8ec31f9c368c6d110361f643b0848f0fdd1d863b084910f891d863e886890c5a020c186816b245a1d8438c83370f124af43f1481b880223e424789170d12231c247891701060c34a7487190f12124441c84830ed6244240bc32d0fdd204e22a85b905a64ea2290c52125ee01ca407c3370e8624c2292c0c70a49202e3198140900713942d747fd80ce4dea3fdc1cb23da06523fcc27d225902f605e80308fe319542c993cf23c11fb60a7917b27824f0a3f4c4e700960f5c1c783688fbf111494985c904f51f7633f86750c0514960e993148a4703b41678453020e4f4419f44a78a4a129c291451d806e14723edc50b29e5007600e8cb48f9f0074a3547bb803a21ca3dac01d29fd01de00e80768c4300743104161803a05820f3c01d03cd1eb600e926c8f570074a80475d803a48fa390c01d293d1bd600e94808dcb007493746d5803a4d92336c01d26f919a600e924c830f00740c34639803a46b231bc01d2325186e00e861a8c6b00745d04633803a2892018c01d0061134e00e84d28c2b0c7c9e1924f0aed16f638d87170e021c1431c457981061d0c196882a82a307840ee8151110913fe0da868488f30c3466b43b380d21bd21d8c45f29f90a8634782a084e7134413943ab8b3611e2133c46704cd0e06270861486ff136c9a0437d811a0dfa195c45b1b410c5e1ea838085ef13b468742f58af20eca177c4db05ed0bb618c863685471a2ca4242a185aa2d0a14fc1bf243d09ce2e58272849b1a2c36a424985a6506211ac30f157d067e05e837c82f3070ca10408382f2124c041417982f21f1404188450806123c41a417982f207840ef8083240a1f343f387d1046a1c5c31d86910f5615d40cf814d0f761f240778249049700b400d80fe84931c1431d833903c2076c0ee81df1e3e331c7928f131e023d346f682ef09b6015c17a876e833f05e43e4819f09a2078401681db097e006c07f80ef1e4a3c04141863528da17e42d6419f82f207840ef8083240a1eaa0bcc249033e020c0bc824b049a078431d81c1016a020c0ef9205067215d434891d50e2e040437891b90f160a84352814d053d0a8631d857503c2077414c833902060adc15f85b30ede0a840f081db05de3e6410890571c4234fc3909328854307840ef8083240a0a7e24288b4849707840ee8179023218ec124819f038202d4041869503be481419c8499029e092c2ba869123aa1c7438b81a702060afc2d9876f0c2e22cc08387fb236e22a2125c63b016a07840ee824b29d20cfc34782c11a7a24d2125c1e103ba046448f84990c760ce438e81a70206041c15b82db102905e6124819f03c2077c041920504960a7c0bc88b7113a24d430b868f059616eca74947d04a621f20bcc63b038215d434891d50e3a1c5c36586f10e0a46e43c5814f0932070431d80b503c2077c04192050672123c0bc88ad111a1eb48cc429f8492067c0e081e103be020c902829f23aa1c74365848f090a23fc45a814d02f10a7e041824d890a24a2125c19f010607840ef9205005a006c125824d116e227407f887d04a603bc792424d8806123c24288fe8497092c124819f0106053c12686910806534c0e0802d004600a400d848f1ae603ac402424d88de067c041801b091e453c1d594611206027475e83bf1d7d092e0ef808303b6092c12342498106234c124824b891e5182124c08303b6077c123856d0fb9067e0f081df010648140cf88a5063621b20cfc311062a21c20a9c2871e1d054690187fe819b122445a40af914a0534416408383c2077c12482c10422020c46d89390fde1a440e483470202100447a891729f202bc45e830506061f7c306814b0ff22282057c0830492084449c87ef11b618ec2ba86910392100448b88f529f22494201890b090624c408080b50672055430b928d033e0b6c4504083849202bc04181c30392071c3e287c30d8a0b6c17087cd0f961f240cd87ea810707840ef80830c1a18443098305116a22dc3e68403090622b2041c0af0d16092416083470e2e084431d833909a212fc04182db05c21d742d480cd049605440a987ea849718ec0ee81df2066092c80641518e2e1a2c31d833902a224d40a9c5bb1ada1dba0a8c7170d1618ec19c81010ede1fd42dd85bf0542248a066c7190f121a2c44e86330b064342041c0af0d16092416083470e2e084431d808302a2054c0668575033f18ec05a82c1068e1c7419c819f0202100416e81a70fee22244488103020e0ec444a40cd902a033444e419f8c7602d438b871d067207840ee810108021dbc0d385b302060afc44f8889112216e4a7c889482a718ec0f081dd0fce1f2c2ba81190fbe)))) (q (q (ReplayFast.packedGroup 6 0x2d41f48083061a21f443885750d1207248ea871d0e2e1c7c38a86f123721e2c016832710da184c02e848310f5017631d833903c2077424c81550ede069c0d185b302060afc434402d8c5a020c197882305ca0cdc39e922910f5008e0068877080621f2006c1f50046017442281c104aa227412e8151001a1b7436883e901060c340f088d3067e1c6c38e86fd0e2a00b412687d5116e0cdc3a1892912720984914809d0e7900b64228083061a078401681db00360844170881501ee03a46fa9375094e1df43709329052d017612a8023113a09740a886dd01060784016801b064e22dc129825705c20a9c40a402384aa1b7404181e1019a008c3488689110a236c129832d105a092c0778f308047033431d857504aa05440fa802d004600a400d805d110a02bc2018806815f094c172808303a20cb4057882d09120704467861703490746172808309220cba0d2c63b016a020c186833905e61c24386870b0e1e1c04379878b0346069433582a883471fcc3d8405d819a0b94041863b0aea09540a881f5016a0c3419c81c90e064a9c640871d0e2e1c64382878903460744197826d0f7a2284201888d0916226424c8155034e017410b426d8106033417286dd03ea054412a825d061a1c0c38b870503460744197871b0dfa0784016801b04a64a5c201826d0916095c17082a7102109b6041830d04a600b401180290036095c170880501da0a520e8c083061a0cb44139297090a21020d1c15101060c34381871d0d9607d40e4814d01060c348dd40cd810605440fa830d03460ca42bc88a508061c0c45680cd0e3a1b2c0e08083061a4a920d1c63b0aea097412a815103ea02d4041830d067207840ef81a311b6228445e81c90d221c0c362880f0e3a1c5c4268499029e1fd40d3876f020a0424306881d124a0c2c17084632381068e0fa808303460cbc20184911159068e12e825502a207d436883e903c2077c19b86c503a209b40a5830b0c1a19ec0d188cf029e20b20d1c1a30d1218ec2ba8083061a0ce4268802d0e061c5c3b785bf053a246c152c41b06550a760a7883d076220c20e8c083061a18ec4428899104e1c0c0e892a684db1b1419b868904ba05440fa86dd01060c34136829d105a0704680426d8c7615d4041830d0e0609b433587f484db020c18687030e2e1c7408081c90d1218ec2ba80b50672069c3b781050212184448d88110b8a118c17092c884bb09540a8800d03ea020c186863b067224d444f857504ba09b445d8337125a126446b87430d221c0c49e87170fea4e92136c25d04aa003444f893502a207d4129863b0aea020c18688d70d221c0c64087170b7a1c140d282a5252e4b5c496893d08061224483425d8c76003449a857504aa227c0a886dd0da2020c186819d0346052c13688d70d221c0c38d87170e020bc4491825d1176094c15485b3250623c2178c63b067207840ef85bf0ede50c4306830b117509b644f82e304ae22ec12ec3370d8a24b40a7884884af07843ea425582a2003431d81f5016a1b441f48083061a0ce40f081dd02321f9412a89351246235c2ba849b03921a4438192a70e3a1c5c12b81a705e21dbc2d9840f0a46206212bc1dd03c204643f289230206041c15b82db1031095614c8083061a18ec3f2826d126a235c19b86c50e861c0c953892d109224f40e8c71d029e100c308871524e1054600681e103ba0b040a88d3d2406206416788d682a3054416282cf11090546006815104aa19740e888c084ab1ffc16187f683a30b0c4444151913e0b0c46b40138b8a1812006c00d05820b4416382d302a1003631d81f5016a1b7436880830bba084411f823d0f861e74006825704ba1a3431d857503c207440ee81df0a36146412a85d720823bc488d9069203e015c009400d8c7615d4041830d0f7e320412b800d04bb030c77a400d896212ac00681db0f82030c74b42579cd6160c734425584ae015c12a42578c760ce40f081db03a207740ef8fef1fee3e24811824f1a3a14dc99486f30dae162c337425583c2076c0e881df0f823e9474b8fed1f2a004e01a807f0a6e004c69f825504ae1eda009c6e7228e004c12e84b48f834ca401c86d70dbe1b648a086b10a431ddc69f82990a411e76041830d0f82234c34794e90e361e543ce88ed29f2114448f479d83c2076c0ee81df2082399488d9069203e3f9c2ef84df0a6e015c3ce47c381060c340f081dd089e1f0c469868f29d2543438d891f0f2a0464238889c8f871a343e188c108ce17540f081dd05c61ffc08c81c527ee232a3e1c68d089e1754041830d03c207740e487032a1a1c6c36187950bbe11c42d987c305c6046415f880d02064e823e1c2db08ce2222383c10725cd196e74380c31bfd177636e81f5010608f475d80c31c7909360ef902e83eb07840ee81f50cb61fac38387cb02320ae490187e10b661f0c22a82d3049a1772383c7c50fc61f9c32d87eb0d1a18ec2ba8083061a0b1c2dd87070f9a020c18687430fa21fbc30884308f8b196c3f581f50dba07840ee83370f9a1f640fa865b0fd60cdc3e68817089e07840ee87c30f8a0b4c3e585dd057216cc126c083065a1f4412687ee902f1b740f081dd102e1f0c3e282d30f9604643f08455213d205e36e81e103ba1f6690187cb058e1f5612990508f8b094c36e81e10f860b14828465b83ea) (ReplayFast.packedGroup 6 0x22de4338fc2916b3c042128fb89167429c1e18ebc91632b9c55e48afa37a1f6a432c1b110c906360c68185037922b60b084808a9f19fc2a748ab84fa506c9b9483b877a522a06dc0db107522a689380fc914b1a0433b8608914703b40a848a18d2e2cea3cecf3f1f660a2c826476d8eda1e741e483d11ea9227e26d925d03d1227632085ae87534e2c26483a8902b037c06d881504f1226e2a483ba910751c444148998d26180a44bc5af2836543a2a4c5450a91225618e847491270f4c8a2489188ee105a447c88f08060ff44c6488f93260ffc5c044c5a30e1312446c1b90951222616a9410910b0fdc1fa81ad036e51fa441c0e927d1220619e85c70a7921f625b92e490f7327c1e88d5890f33a641e78ff48e171a4c38547bf867a1efa416c569105921de23e868484ff0bf49a4827e90eb05b41b893268b4319fc33d85a10da920b6349882c90e706bc0ca48718daa0fea436c5cf0eb9169e15c85cb0b4d21a62648bf890cf219c14982871e59219e82b828b1e9921960d58194854f0a4c153486388a222aa42bc1ad22a1079e04181e69057071c42b44718d1e11c2265c59d10550f6e1ed84ca90c311dc1e984b90776009c25d841a90bf0034018450d83e6143242ec1c11ae513be01d84ee8ae70efc2b9485b82b62f4a42bc45129f5215622b891c8dcb07843724853a01e0f0c74e48519d6a0f0c848484f85263d0a13ac3cb077e424a0afc15f04e921364268f3508424212426c41f084a3cea425c2bb277618d2424c0830cd21c323f3c7e703ba0ada423c68714c121168f184808ebb4eec3ae4843859e291a398c73105862eb2420c2d1058e2e6a116c22d1ac120fe97182c3059e287241ed07d079641c213ac08304ea0c2241dc0df037901f603e926522fd20e684391971e7920de71783d11c7520d65b28c17179230640cd8ba49063071c18e8830906749cc0bd48318d16364213ac21f04ea0c1a1a8c351168d08d611a8bc684b316e412c482f95162d5418f8b6e8b9b1734342482d8f561f4431e868490570bec13c48298782392a413c1c3068d2096a879278904738049228e3e90431a3c1a0481f87960f3c75e450d86b6143240ec7db0f89206e30984308a47071c29140998362026431a48198612057c2bc8304801f003c045481795863a2c56194c2902b0cec0de481180924e1a033c06702220e2a407c3c11dc1028635a80a0901b12dc26185a6900f406c809453b8a7602141f59357245520169aa83228fff016402b90068fef0ef4682405f8696017a3face9507863f623f9d4cb29291fbe9ca83c9226d1fae83e8ead07a241c22e9c5050ba509865248a2f13d2098452142cda6320b34a118a30859b0b3498b47e78b9e0aea3f2c5cf24711f8e2e782be8fc34fac4ef80ef13ed1f7e27094991fd91eee31186270f751f66311830a8a9f19e42a747d5a086270c88447d18f5618022a7c54f0b9d1f3631493b28f97170c10047c9aa1e4a8a39ec01f0e791f163fe83888f87009c05f4645a66a09ea2ddc5bb13a1134632284d08f7f173c34247bd8cf20bec15d446188c230023a1cfb50e863d02016d19500591ede29f862309a5173693085cd09a514e629c8fe68f63261c4a182c91305193e2118eea81bb03748ef44d18c9e1a12166c4d105991e76a2c8f688edb39d473f83c51ced0b361668b9a8b9f173c2e584d28a93152434247438516413a2f5c5eb0bea1a1239ec02702351cee2f785ff0d091cc65cc82c717cd1c0e09487028e1f41fc86885d921991c360e581948ab315643bc470b8f56180a384c137027606f2383c5c70c051c0e0918f4a8de707cc1ad925f056a14f426946e78d2619620c5c18b030606f213ac27509a51b76a8784d28813136420446d180ae13f48ab46c581ae00c2117c4f1045d19be337894301de2502337c0eb01da2572335c66b1d2a135c749466b89b6137c779465d933626f416589a48c770b2c4ca460585223f9a2eec5950f76520a2ebcbfd05922ed203ac075057a1414298436386c64f2a154c6a9055228fa2dec4df1ef9162e01f8c588b0b2f7c2008be48af3497c13d45399eee0a2c834451982c6057c0184095812a0eea280c4e31839134616482d5176512d60d6924289630cf408781bc89570b84234849b839e44ea245c0c31c91122694e922522f5068e01d83cd0345118e01380fc82ff4e1c0bf81bc88bf024c0de442f83860b3c9de43ed85c205121d8c5c508be1822093c3b1024e04a40928efe824f37fc0938de48763528470443a7a9c6169a1d2c1c30622360c904435383860c6ca818178866f1ff41c342f38d2e116c1d242f1895a0e9a154c2cd10b10a9e0b88538854714043b6429d831e03ea136d22b07d61cec398425d8bee16aa12bc6d90eee4d8a12ac52909a5094e26185ac849b0644944424b87a2522a10bc0391b5d07d64a282c312910746283838a834f0d4c197400385ce000a0d2c42f2321068e06184ee82ab015c28e4151838e1c1a081cae317e628c41698b5681ef0d9c1b28015096e0e1a066c7a90e2a1e9c3ab83ec815f0b4402ec557054500b63ef8115088d008e2ba8584801b00343e4800d004618ec05a8083061a2204196832910e2208c43681c910fa15d434891d708061c7438b871f10ee1bc43c5802d091221ea016c61700b9008e00687c90046003436883bd0c76)) (q (ReplayFast.packedGroup 6 0x117422d8169042208ac11d823f040e04645e383f314c21544944849110d23c1495b860d086e15cc3a6875903920c7492a475997ba100c5f2474d97d630622b9c9a5129626f49f189be886f32045b643f3847e08ac1038119178e08ec1088493251229820b4c169184507e608c81e5978e459a0b4c2dd040e084416d839708b2127c250833d045608ec11f824105820794530859b178e0b7c4ca840702d21244070849310d2477a0b4c995067a0eac3ed808302d20e2c1f985df0916086446e81f887e70eac2b48565090a1efc1f9949283cb12841b7844f045608ec11f82410aa20b0407292890922121c0c084930c5e1ff443e886907160fa42318a5703ca3c1495b860d0ae610dc3ac879b0e9a28e45338a6d039222523a6c4031812318c3a68c5c8f372f7c5f9831d18911d664d789d513ba255c3a6c31d0a4510de21b874d0eb2218c5188403146d1d66526840314c51d360e2874d10c64fdca03868d180d1d3662f93e317da100c6014437886e25244ac831d086110de3cd8831105610dc4d64573932a177c34386310f4e1d343ca842b02ae15cc5b945df96c62e244158a18880f250c4c3882b131d079669d81e50bbe101c40b87590917122c7644759850e15cc831440797be2ed47ca84071fa1177e2ef894912b2251c18e881a8bbf177c4188759135a4f8c4ed48318cc216e43cdc9d7106226aa3acc4370bbf26bc4d08bd113a910dea3285df0f321e6c3ac871f086e24fc4d541e5932a079440b8b73131654345ab4463802e118a530d1f92982529446984fd00ae2ff43e049ef8c9e5294469948b174a22ce061866e90a7141466947459d863b0420f8ebc890321f465e84808d5b030c639440787023f6c4e191610e46319c4f741e5998207945fe86d70dbe45843a28cb50d5a101c53089c3214e4174a5d90d88d5b33040f286d90eee22cc4298cbf09fa147c20186ad1c463934a5d8e1a997f436c1e18ed0996b15cca454c819312100c5b24c5988a2115c5084c2384220e7260dd2950b6230362ce92b6860306f418088f8980b18d415f4bfd8702136c8764bf9937e30d42008c2297d726fc2018c3497ab2f5456a4bdf9f8e522c8584bd593d620ac5684bd381863a222e6c6730b99166e2db80e3060a0c0c2cd93ce97a30c3c29145cd8cf219fc2e64bcd8b6209ec0858140978f038c2db87ae978b0a1c832906d041e38aa5dac2872916418a5d0c8691742125a5d6d14910b114ee1498f231ec63dac29d8f1a974b3c547908f550a763d4a5d1cba3175a2e925d1c29317452eb6145948b20a52e96780948b1e892e8e143948b1e4d1a0633c867f0d02173204ac5410129205640a827a974316dc13e4b61a6ee42aca458fc085ff025c17f822292db2684188896c96a719a48f24b4795da2c3c16989f8927324e42ae4a51896e13042618f050fc9188652887fa8903188424048c58076015c4624b4397463032327ce810c9e3b5259ec3cb0782429a59dc1b303762072573cbdd182e0b445b2492f80ae13f4497408f811e1c2235fc1cf0d7d2b8e30d8658866f1ff40de8337017600c256dc7fd037a023c018406b8c6601aa56bc5cf24612b0e5ee89b3182e30444318b64957f0b2c59f4a619d42030c70d4a518156029c31991e48e631cc4528484197e621045ab445f811e117a528c995167a0b2c5aa4a4b81ae4dca521c9b3147a2f7460981c508e928fe2e293c883eb07d43d84a359d760f348464a25967e2d2c5b9849d16e927be74587691b9d274674b92451da9263601080bf01b524162e18904907f4b8c41f8a2f058a2e624c1c16d2271152e17f854a927b14dc34d4843927a511c421899492c30f147194945a8ce51ec4b0482f91c620ba41bc8371ba524f6a2f8be6927702441dd4939a2f20d7204cc1b7013124de04881bc926b4adc2db94d6926700ec0238dfe92633e9c9229070925f476c28f492d9b0a4fd23aec0ab014e1d72495d437016124a66b2909e8d37137c34d81ec924f38b40618eac924b457c00c85608b2f165c20a47d99c560a0c70742338fb208cc1834923843e134a490c0150711156e2ad81e884eb09d4a64908a923f421ca458fb0923b41c4a458fa6923713740d148b195ce22c248cca51122f25342008a4a8a97152c3154915890a0eea489c04f270d244647d909e921f013c390490d802e03fa485c5070f8915f634293830af923fe47f908c9213160c2534907a706134a482c5c5071105a600f802102d21ff2481c5cf0571240601d80451bd523fe2128f429007013ca7a46398be2179c31c950f100523f606f830891f732fc7f348f981b609f247bc5b7233523d613d919518b523c636a83f491df3a540b88f0a91db4cf45fa48eb861e0c745e848e7879a42ba458c8b1178a0c6460648e391c62fa41908ab291cb3c8c7ca828b204d238e18e831b159922be457838891b71f34113837091b34b545e68b6e8fdb2dac5b78b5516d22a2c20687ec91af3c641458ff491a7528c7e848cfa22a10847bd48cb934e10045f548c98a7a00ba463c45318b9230e461845108a628e2461cc0508ae28d2460c72d1c3922fe73983c31e9122f678f8f131e8e14ec7a448bb863e2f5245cc0ef01da27aa1aac35516ae2a3418f8b7a85f30abc17c81bc905b160c7e644798aca20b216fc47905bd0d561aa8bf506422ad21aac31b06a9) (q (ReplayFast.packedGroup 6 0x482c28986f309a60fbc3008abb0f4d251e4ca8403117d24565a382d513ed231e54482d513c122fe5af82d5142915be11d82410456119c07d80b70ad21594006861d08b2457c1c980170ade040c98e821303fe134c300848514ae100c55d8947117d15be11d8241045603ec05b85690aca00342b7907f042607fc269860111022aec20188b91e8515be07d800d0426231c0ff84d30c0215ba166c2cd133a100c511461d847618742338459140a03ec05b822b0482219416f919515d522f61cb93110425219607d8995118e101c575859b15762fec5a7461d88ce281405b84590ad2159434a915f071a0e4c00a80170032084c0f98201285e0d6c28685790c3a44b41dd83f51229050606d8276816f05a41ef80b702d213b41b28141057f119465241959432114c5c44141816e073411f8241090e08ec0b482c11ac613fc4328ccb032a124c0da886902820b8c47c820705be0afc08c89950b662ed420385df27521e6438a943b2a1a2a9a05bc16907be02da29dc9b1133e268c188896e816f02dc0fcd22f02d102de0b483df045608ec11f824102d213b416081f9071a119422c93af08ce4a248af8207002e14ec18b946f07ea245405b8355128e22f229dc00d0aca28ac24283bb0a7628b44a3c48b0cdd231e4ca8407135e231c04e8e730fa3100c605453b801a14ec90282710daa245405b88cb06362f5205bc9cf139a02dc9fd83ff187d02de05b94650fa124564ca888f118f2f445b9453b957615bc44084030a7622e4786488192be25b44a3946513561f46a3893f68adf301455d41f98fa207e40e7886902d213b4006921d22be00648e392cd23be1206240849683f31f44434816909da15bca378317045608ec11f81f90d2e22044ec8bfd04f2487416f8bbc83f305a43e8822b047608fc171820709da15bc90e915f03f200645d082df229a2ed410c90cc8fa323cc0b484ed0aca003446382110fa1231e0b484ed22be005c2b2822b047608fc12082c105c6081c108839b122a07e4276800d0b9e0cf48af8019243a121420b8cd317fe502c60388c705d1301e8668abb1fce328c602c995169e101c5fdc40317a328344158b56922f245c20183ff18ad27c620183ff18ae2b7418f8bfa922f311c2008c3c9197232c5f840b7816e2552132c265122d231e5e889f10806231a601cfe108423c325fec53f0676453440c833d056214f251cd0cd19463f9a2bdc3f907ee15ec1c449d988ca28e41fc49d3987627242008c44939f273c20183ff18a9273e4ec83fd139d27364e6840307fe31324e6c9d307fa27325e8c8bf178b10848634141839e119c0a04bbd911e290a5a7cb4f26ce2d6a4d7ca9113c220ac544496d92da26ba4a3c94712920c444a0438197fa0e047e842fb85620bec3424bb598b226525d2c33b04ed2e8e0e6819496c306b42524a2b8aca15a419e85cf19a527c64f8894908ae26ba4f8c96d08ae25041888946918f27c422b88c693e328ac4f84b4988a225423f6c7ed1ad520c61388830910b4c9c4424b3b80c602fa553cb73131e100c5c348dd8c7a191ca78419f91ba18cc0cf406b80d600c2515ca2b146d0bb64a1895d132e261433781bf0d0e0bb2536c0c323511f0e3d293870f8603fa530c4670731290e5b88b770802262a51dc491105d1e9e3d390b08fa31a5c3e84a39835a534243bc49f10ed268685d89a1216128b645f88bc93df00ec0228de493b7029c055803093af029c05588dd839619a440548b596922d541888a8a906331a4602481b98fe11342cd821889ff06cc0d6819485b3024416c4301855e0ac418084ff03791fb619d821886a32f9461a831f159108d651d830f063a28b210cc3510432237411a435191ba0d4410c40bd817602f23cdcb57156a0c545de4745861e2a9a300c271240917e65ee831b158105a60b487450c0222341de85fb0bf20e74115823b047e0b0429991c50b2a23643cd94d3194a03ec5d188b516c11e6e46c8b551692206c5b7478f82e23c223a2c1690b561806328816887e71e3c171416987e620c40b4823f010608ac11d8241040e08443a282e10d2e329430080fb0b82170c00e89da8e8b154416082e318a219cc326879b0fda275c8e594430e8a0ef42488a668e8b1d34561831d0e8a0f3485849d78b3623648588bdf079a3b223f6cb5516de185421b849115151efe5658451158911ee340844887570eac59d881d08f652421f9c3f3027a20c4108822b047608fc1208207147229842cd8bc711b20b7c76492f91c910fce0b48a3905c620c4108822b047608fc120820707e6116c4eb849109064a2416087bf0fd9275e43e88690712005401080fd04f6275a4eecc1b1a750fce2ea82c108b60fcc1de83d90922120c94487ed13de2f1c16f43f38aa221a44ee8487082a29842318c1b14ae34ec46c843707e6290c60c4a67905e2f7a51cc23f047608ac41882110ada081c24989dda512276e5308bc713af0b7c21b47598eb205024d0cc6f083e0f1c8814895827a1c32418c16904224ebc1ce47bf85be2f1c53047a79af63b221f9c3f31d9242c47de83c7216642f41078e4087e72f147e88fdb078e3a5a0b4c21107e605a4115823b047e081c16e82db03f251443cdd119203e39948748fe709fa015c1c087c08eb306240c081bc87e70b741f9457397ba0c7460c43f382d20fcc16d846c87e7) (ReplayFast.packedGroup 6 0x382c0928f088a17142c8cf49af8b061b4202fc0810a6a017a21ec5c526c1037621e80dc8a97497c2a586848d3b0d2c02c869c82132e9c5208109143926ae6e883cf1c51257e2fb895e922b19d433d8658909b24547f344af909a12ba4d1c1b3289e54724d0cfe30b063f924cfc61f12df1a5432c45af8c0e2b942d7496d905e478445a4915a96e3f423edc7db071122d645a8745922a0c6c3a2495fa61e49e2437c0571c590b6675c82d910dd17e62fc8b64928f0204a91493790d60f2c3efd06f1fda0a2c7be41498fbe052249ac1dd00d200c2498c4f119211206041848084a712dc12949298f1a43b426b90ee922b517455948fd9c1e0a1c71548eda3b20002475c2c305a22eda473cb5f0c7718ec5a048b790ce314c45b47ef8fde4e4206dc1b50366036c5e1488b898612ec298888a918f104410948bd9fd6229626d84d71fd9000e29b800290e323ac476481f903e21c2414c8291ca121c64738ec6805b4a4c0164579974a15e2436d36f13cd20c65108a32871708fc1c5482b8ce203fc06a830a904706c48f0481b8a1a0802402c38d07ed057e013815f04451ede46389948f6b30a48c5473d83a20e52379c69708ca18221bdc37b10e1150e3798f4c87170e2c0b483df0a851bce7808f1f1bda39cc26d82d68a870e2c1ec80b688f32ae418a8bc087b31944446438b87b20f7c1c58ccd01c10e2e1c5800d0a5e229464686f308f222321ecc54307b21cf42b685aa8e7b150c66683d88a8714bc1c5839c87b308ec1c586f3003a150c109852901c20e5442b83d9236e483c33a83f900cd1bce29786068a870e2c2a145f39b1e12a42f985e90a791b1607d87a5247250ba1c5c46507151886146908c87174c0c1c545d7871a20120b1c1630bad1876959841c8467188c119427f8ac624d2049c09304fd177616a882a85ff153417f45cf8d2e28fa0f0c1e10d89172634385da8b3707842ee456b83c21bca0bfc04902fd000e14380028acf020c3da438b88ce0072176c5c923d109e61099311073508c620e92532259007611580e10ada0f7c00e849101f6206a0b1c2d51739056613d88fd04f1007607083df003a038424880fa803b05640b480e10ada0ef4115823b083a00745028931092208c200ec169047609040298209001a14a400e8391093e166a0acc23b02d210744ca845901c20904115841d0ad6159c2b683bd0aa2003445e83970c4218742e7811707160074139922102b2058c10c88231d92030c176459b8ad6159c2cd46f5863a41fa310c0ad00a5166e19e886d0b9e20c4013938511560ae2280c0950e7a295a23ec27b04f2037c8e94407841a0e5a04ac095126e295a0f2c041172a319a070c0b70476166c0f2800d01c218846b1800d0c4203d41158241241e4c0428086f4830f07cc1ad818681c309040f284870f6e265423e80e10b3621a46c491e908c6295c4948e3d08b2101c43780c313a11ede2cd886901c244b4782887d001a079411592b70f6e13b42db824108fa118c52b886f11033edca45908c88fb11f444048fb922a265223ec1e50b3621a4070912d1e0a21f4006822b04824adc3db84ed0206118c23e87a7051a205a070c1e5048213fc20e859b10d2073424391fb01c2295c20d888115d613b4a3783f917790c4e5bd8b5706262d2a440c995263a22fc2018102883b220420e8fc7051e3c32440d07f109f213c7db46818ce61a022cdc49303c914562e784d30daa14a40ff837b0a29150e104839c89031edc184441d85220a347a842318432166c57541e58476107411880fb016e0794434800d04560904440848109da0e3418b88f10a8641fc4a289f106a912062408a35090203ec22c931d128e0b7c20c8ba104de08648fb488190fa2204276839322be4fbc1094881940a28d4240c35517bd107611d81e5016e1074240822b11020b7c4ca839d0e1e3b8c8a68218910323ec24080b703ca08c420e824104560e7418b854312be22022a1c103263a251c432937f051e0a445e9448183ca23ec05b820909020ae46a482b6890300bc2a1852d0902257e1378ba089030034434827d0f5e037c24048fb8462079450280b710fa23ec109931104020e6400a914e91f702dc434887d0a5a00bc29f8543108a4534440c21920fd211613d815f04f1107611880fa84870824957423184ce119c0e781e510d2003405b81452496215c97481472382449c13d91b70ce20c1c10c841d03e2090c11881ef197a1bd220ec85725d20514893886904f647040a3800d225a2654387852d005e32f42a18845083a090437a804f13422f7a39bc695236d15be026938683cb1a540f2856f18a107962b285690ade02dc1158241047623ec39b912d01f62f1c0f28aeb0d2a457c00c827723a606a425241e5a0fe427c00681e511860c6c187861d09a618044408aaf10c62aaa39bc9950d2a003407d895f0d021a542528643035606bca39868483cb079439b495f98b226bc75a907902e23cf247dc103263a251c47d912d140a03ec5e3916711860b3c16889f323e203bc18d8e7290cb3dac1e18e808c3b14a40ff82128adf119c07d80b7045608ec2b7861d10ca0b7c5e38aea90cb18742b782410456119c05b845910c918762b7846701f602dc006861d08b21a54081931d128e08ec120822b0ad2159420182df12be14a426986011576122a4afc3970426)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaa41eb8e810186548430586d92796306a154cf631ed60fd491583eb0e6a0aa46104c59873e37e427385310a0e3d8c02c8c3d077a00141ea8e8118ae3daa62ac211073d12c61cf8211073e37e47a184b523da53d40258e810186073ca6984b10cb930f6682839e92df34a47be4865984e30442ab8c2a90a70f5c243927722bd1c2e24391a4873f37e47bd8c591e1a214c0ee896f1d0230f47be8c55058213b41cf8f6b0a820c5c11f870b083a26542ec8f7726521b643bb86df0d621b5c39684db006a030c99786c11ec604741c68842873f3dec62c8f0d26521b7c35d896f1d020e7c4324c59987a08ec7be4c57810200d406182f1275531566268f42987b3dec4b78e81187a3c34629d329187f1b643bb87b2987b3dec4b78e81189a08947918c3d1ec64bbc2c18c3e987b01645d3496f987a25bc7bd4c4d8416081c4298f0c987f3ddc7bd8f43028a181c2ec812914d130f60258c3d000a3df411482391e463c3429b88d1077a0d9a61ecf7b187a3d8c1c68f77048208e478688a52652214c36c87772a4a081c7a14c3d9ef6095c11c8f0c89df4e6c00484ee987749948be4c1b8c4a3c32107c0590072023c0f48797041e095c0e286d70d1a357ca9b4bfba9163c32432c09b1ed621942c580c31bf11ece26d8583079e44fc3d9496f8b062e447be47ed89b600e402b93ff0fda0c92429cf1b00ae214c5fd8e8090a73c6c27e88531efa4c848ba48539e36214c5c88f5c90a7522c5e08e81079609047be47ed8db2100c63547b5850601a2271c4e3288214c4429887c8d3b01fc34e47258cfa462c024818f0f8230a21bac13d01f6124c66142f1a2c21cb402c83eb05e20dd20ecc1d925951486391872b0e4a450435985208cfb063c11e87b50cfa09044b787ec8f6b08e468882410016026c995948b09c20d6c3da811d263e0f2c64547b5877a1ed2371c6e31a7d2d164ca8b4505962d8a5fec1ff15ad237627588dc89f33a4c7548ec509f23b9a4ebc00d13ad233e46791188e1b471c386414383962ff423482e10286303e0e5800d064e332c8fd80ab0c652ff61708bfc980f30645ee831d16c930161e4917f010232625fecbfd08d244f419389dc97fb072c23480f5043a2f6600687208a232d44288486f90de3fe25d0c5831d250c0692f8300972f0a1c9224b4b8b063eca554c03f09892a3620e899489333e347da935d1f550cd619a84988af319cc15885788c2f0e2c91744998c2e12645cb479b8f362d2c554830f15192d2e188831b169520ce08381bf147e03ac90345cd81d620ca222c5cd08891f0609d81371255153e27892fc813302642a782bc8d3f0ecc208437f86fe048c34f80008d5f13f426d80570f8101a65d08fa500d23fdc357906d1c56015c5ec8eab17f7030c9ff4bd997423e94357906d00d23fdc27e8e2b04824ca48378bd58db21ddc8ba4bd1847e44b2357c6af17aa41925e0c3cd01864ec2357c0691fee38ac02b8ba11f4a00e45e08bd120c6139c5ec80710d56182c39686d92456419c357911f20de4f2c7554bd997822f44831836b20d2139c7158ba11f4a00e40348ff701863aac10890510efe1aac396922b223e419a5e8cba11f4a2f445e04bd597423e945e08bd520c62f465e8948a97ab2f04273838f19212f461df83cd20ce0f6c75546998186039e1a6804303a602042c586b50d6e1aec34c860b0dbe039a5e0cba11f4a3cc402180691fee08448288e2b02460a4445fd4b9042d1ae602c952080d338ac03482070d724142034c069041241b475582410b0641ba034c069041241b45d08fa5040e414471593290dbe1b64394877717823aac253823d225a22fa12bc4db04ae4ca25a9c4db00b2023a034c11d041241b40ee8ba11f4a081c8288e2b00724ca436f86b11a4e41940349311076610440879239071619e435c8eab047a08a482d87d3060a08640538b528d73030c5d08fa5041241b499486df0e521ac49e690650d7241a40948000978308248368ba11f4a136ca9290690d724d8c83246b997423e94104906d09b60ecc208838d0d712ede2e3889880df1c4c0374ba7818646cc5d2c7132a412e86106906d1c5608ec83782391d56080c7fb8b9d806a135c06189ae8ddb13741e589388d73319c831431987ae4572052c07f0dda1ae43c19259014a0c64332451f89ae147c924917c8f5f1ebc08c4b4788c647ea47dc8fb168e0b441678a00972b020c34985270a562b8a572c20d048d2ae64758b7690e715b491747d38ce61f4a0dac1b510e5241e324863f2a1e241a557c229258d156e26f855a92430d941b384b712411b7612984f30db90f1679483c51e4d037606e81bc954f53541714a65807e48448b64a578bf64aaa2c4c5891a8528b67db85d91fd50c0618088148ebf28b43af4a3f829e469a2c2c58513491dc62298f3c8ebf11641bc916516c20fea0d0c5b90c22103496187550eae1d7c3b881a122f528b61bc86750cfe11649e3473d8e7a0e7215cd3bb05721654269457d8a9215f210dc5370435281e6628a07195128ae75d908d078e4252510c2c9059e2cfa1d3c4e5074d27de97588c6921f05140e7890e8f5b0cbc24b8cb90ac61f32047c039261500c607a80f303be00c43d6808e93b330544d98401181d16262c48ed493a319cc5ec44138826125a4e7ca65023127362c18f0a8c8b12dc25d86449363) (ReplayFast.packedGroup 6 0x31cc00a83f919e24d1c02b83230af20fac6774579869a02046e143a9801607e41e98d04867b002c27381f925f9058e0b1883114b90a6e6388291042231ea0fcc1f90cee002c0d784a5072611948db833d275e002c1ad81f306760cf410991eb0922123c50282191a9907e633b800b035e12941c9835b03e607e411b821283f30cf433b81af275e12920ecc057174d022e0fc947110d9003e1e983a880170764045800b047e322a005c1d9053631cc007824b0015003e007829b846e022a0ecc08b046e0764007c00f0d69076600581d925e2022c14d865d06b613f402b833d047e1ae467e83d1152e4bdc015429b85360d6a045c00b03b2022c2bc867d02d209046738d57193e011c19286df0e520b9a33ec579058219760ec8d8c8af308ec04542e789b2319a045c1d900160d241ad81d50cba022c6b38dc11912137401d805705ce08e411292db196233246978d4500fe1bbc052816b02e21a8466a80c523110b9e005835b001e0a6e5e08cf8811719740ec800b06b607cc045821300161974045800f01360cec1239327140e13641ad833d05360b8ca45811d118a31ca0fbcc7318fa31c40fb8c828537002c6a9835b09fa17545bc408ba5b6082c112823906b60cec19e808b1942327464d829b193d022e112823909b2022c33e82e70af231ea173c35b06760cf43b18c7718fa31e414dc28105ce0a6c59c467d86b6322c3b18d5881170cec19e887b07a235a46988d4701160a041738b3883ef05c4532408b86b607dc6a3400f801e19f4045465d8cba4c4c35ac08b0cfa32da32ec33b0cba4c9c112800b0136281ca458cfe8cbb026c123800b03b21e346e48c8f1b8a15e61e8804106b64e343b18727041635340528d2083b3083435a835b03b231cc02b821119ce15e4005833d0d5a50f432e838b19f91ad60ec821119ce0cf4297883f03b2084497485f719fd15e60ec820d2655076644181e30d6a084444a800b09c2076463e8c7b18ca1b7c3948c670015076600581d9041a15e4441824b0d69225600586b997820d6a35ac00f196d15e6005888303b208fc1ad8cb31782322a0ecc895041a002c4418c97079a1ab4113820d00820d6c19d8c7319c633fc02b807f266608448a586b50d6e339c672860b03b215e435c8cf5024233bc2c992ec912b2254106808b0422002c1ad8cbb18e6339c02b8123047e33f426e83d10055225611f800b041a022c4418211291613841ad887b07a2322c66c80571b49220e04d867d041a022a413c691104d21c60a483931179188e311861f0965218605e83f69093072c44a88490ffa0e6a42cc59509650d2e21c834a8e8f11dc0b6434b9122009c3a3407d8b06030c03e42a386960a8a423c3d310e9093e2ba824e8e770b74265873a903301fc48d44f9879e000e1de800323d63a4a001c547077a000c77383a990c2457c00b80190751000e40c8e7d0a8e0ef477a800308423bb2001cddf09e2102c02184df03c623a476b80591b4a3adc3b285fb1d8a4aac75484f900060b949938ea290330ef490c8ef48007137c00145478782151a3e5cc5b22ce09ea1abc111286e0d5a2a3cc610f96151a407ca8701611f2e68891088a8f0f3c407417f8cfa05fa0ecc34f03b1140e2a385028af300ec3bf41518ada054206fc67f0af1036e0d480da8127037c04946ab8b562f7a31cc3211105182627286388bb3137449c41df83be2b6a2ebc33b103116f6a4e8e64898f131c528458181062b8a189c871062515a65d68e1c8acb100c1ff8c1e88e73a1ca458eae82cb11cc0b292c28a1f1a5c30488a10f9512c6308884684ab14b412a44478d1a1a2461b41f9837e07040e18948804707240114151871607e4223849315822f7460a869111c215a42b2850f0f561a4ca698a3d096218242e78b65089e304407481508a1f090411f89b30a1e4edc493450fa9a623cc22e8ac28963111c5ee84931582070c28b8c150aa2008c5894447892617e21c3c449088e143c1c3444188821a443458c4688832fc43448bf487ab2ae45f842a99bf20f547bd84411eee31347a18607028a17640948a4708820aa41ce43d587aa3df41548f5d079612c2220c3d51efa0aa47ae83cb08823dec258c20d17f511061ea8f7d05523d741e58df9089e12c42be84411e1915f602b803b09ba4e3427e872318724e6c0158a97228216040e294131a7d12c6154948b1eb90f5611d83d48883080c78d43d59e1a0aa47ae824129160f3474042a998aa0e7c6fc82a9071e3d8c02c83931eee3d0c09486ab1e1a0f542de808e87ab0f541208e8087ab0e7c154838f1ec63d0c1c98f771bf21aac78680390f0a182c36c805901864f2c7be823f083a515217fc03903d249fc36b840111810aa63128f0d073e37e41548f7705fe16f462a8f430252082498f8f1a85ff0f7c61e42a9987a0f4c1cf84e7055217f42f682ff1ec6175c1f48507088231547a184b11bf23dac1ea80750afa3a0401a80c30d5625bc11f841d0f611aae106839e8afb53dc1cf43d584120e7a17fcc551e8630f41de839f1bf2139c02c82ff1ed6315c97e8e8085ff0e7c6fc8c3d07ae3a0406183d51efa016466e9521174e1aac3058f230e5a450436c93cb1e1a0bfc1028f1a85ff387442c83e9053601a417f857c855331547a184b1187a0e7c6fc84e70a62500428385091ec63c6c02c8c591efa)) (q (ReplayFast.packedGroup 6 0xe163b48384870f18bc919876280c7121c031838702220bb62258d1905da30021c3c89b05c2510a031c4870926072c1c394430d2e050c3fe810d00c61d621c3c487066f044400681cb17521d6407980f50302018c05e8337070e130c8f4489b9136534ca21489b8396468244bcd4100b24bfa44acfb7110f0aa414580689107137c7db478f92ca2b3c2008ad286af3a4c3c78fc2800b00141ab473b800a1cea424c005109121ee00288dc89c7001427147c1800a1f0222fc00508bd1b7600286dc90ef00144834445800a1112436c00512491f6e00287da8603001418042f9800a0be2018c005006120c6002891290230014408456f800a15ba2a5c0050a951d660028758828300140a042fb800a0bea04ac005012914060028500904b001449543ab800a0eaa40ec00510ed1f0e00287c2901300145254597800a165a0c5c0050315077e00281de866f001419b47fd800a22ba3fbc0051191182600286088fd3001447c47dd800a242a3e4c00511350636002818c8a9300142a447c5800a2072268c00509a11ece00287c48f1b00143e44709800a1c222f5c0050bd51dee00291288ed300143fe44cf800a133a29ec0050a79158600285608ec70014a484735800a4dca388c00529e11c0e00294368def0014a8746ef800a5132371c0052a311ae600293868d6b00148aa46ad800a458a354c005224d1a160028684837b00140de40dd800a0372350d07120f2107c83b469980b200aa341c28305223cb233ec2911eb119de00288ab004e263223ec47d2409197600b91588be706b45d840bf800a4d0c05f88a88b1f07040e189a68af328341618a1e8a9f288443f4543820616ac83f452582d603ec251850d8b560aa2251c16b01d622e450644138826112221dc01904de212a1f2c005112d077627581dd0b2a520c269863d0c8e14321eec2e5142d0e7e5378aec86d319ec1ee435b884a0aa21a6c29300861c4217bc287230101461a68f4d04120d347a6835b1e8a0da417b8f4f00a23c0426f8f131bda00e402b839f0fd23d1c1148f1f0a6e07a43cb82ff85fe1b5c468872d07fe38721cfcf13069a3d341ad8f451bda015c0288f0100720bdc7a784df1e920f941c78f4724561cd435486b30dc201cc1cf81ec87cb0d347a6835b1e8a53dc1b4ce731bda014478082f71e9e4f2c36f86bb05ee3d3c0288f01230a002426f84a2869b01446f68f0105ee3d3c1a68c531ce50d361ad8f451a220aa2028c35b1e8a13d4028915f069a0bdc7a7835b1e8a37b41b483e5071a3d1c02c8ca70eea1dec39686b107c63d241eb843b1ce50f9617b8f4f0b060d6c7a2820b1e6637b426b8f4b0e0654943bd86b10002030c1f08e7286d30d6c3128f4486b737b401d82f71e9e46d41b48f01041a3d341018f1313820d6a1d4c00510490e7e10882091e66221c789436985ee3d3c26e816f0dbe1ca43b482f707963d3a1b1c4e722bd0d6e1058f32869b08347a6433da5e6349c22a8d3685ef0bdc7a6823b1e0237b499486df0e5208ac120838b067a13b41f28542867b39cc1738f4485ef0bdc1208e7285ef0cec7a283cd041a0bda19dc38b25e90c8e439831685ef522c780429b851a0a041478efc83f3286418f89e083ef19b43ee41bb8652267a0daca2d1fcd048627e86e281cf23dc12340cf873e108480e8e61263e3f8205cc6cd0ea1002e00286510be500161ad81f301ce001410981f90c4a002a002c20b000a02e400581f9019e4bd467e40cf819e325c00581f9126231cc6c380e719f2135c639835b0d5a26ba067c00b03f2153a05cc0cf000a4b6c00581f9126213c4073833b25fa0e8c644934f18e231e463683bd09b60a2c0f686df0d7602e463b9327044e07da05cc00b03f224c4638833b00fe345c404816b017231f2067c00525b6002c27881f925fa0e8c06793290db21ddc36f86b10dee005c1ad805712620cec1ef81b50a3a04842fd8765048e49ec11141b599261ecc66c40cf801607e449880e719aa3514658828b01ce002c1ef83d31b820cc46cb40b780721312002c0b719fe323c00281b51b91001606781f9001613b4115800506d234cc2c78cb6836b039c6e293290db21ddca59835a835f2b7c9b840cf81ce136c6e240b7835e02dc0678cff03763384005804b00660d6c0da8c8f196e367c0348057069a0204145852483770f4c00541b58016013c01980e706b6335466c84fd17aa0c92067c00b009e0aa4005804b035e02dc1de83d3036a32dc0678d9f06b6015c34c41b58016012c01980e7192e31cc67e8cf119f222f403e41af801607e4917801706760d9425c82230096091c0d78487090a0cba0d7c00b03f20d9425d84b909aa01b4917804b0066006400b841b077636a46558cf506c6364a067c0cf0015039e19e800b036a06ec0d780e718da322c17b83d319060a6c19842f7801607e468240cf819e3212073c2f7067a06ec64981b501ce137c1ad80571b4a084464f42f7836a039c26f835b00ae128a073c1af067a07e40058cb30fee039a0d7c00b0cee06bc17b84a481cf0d6c0da80570376002c061832307be0f4c66c80e71b350c8e0fc89b2837707e4401800a836b07e4005862503760cf40fc800b0676325c67e86ad047e33a4439853b1b1206d20ddc33d0016139c0fc835b03aa1a0c0dd8677035e12941b586250dee0ea465d9121192e) (ReplayFast.packedGroup 6 0x2b4416a83b10d1e12c44f5896503920d1c38d87951582119c3ab85b90bc648ec28b917689630ec424e85dd15a10b5655a83b105aa27ac2588ac0893b127456045218f76473a24ec75f0f1d0ec656a94d313d62b4c1d882dd154204144b28ac10a42114c568875f093914861608ab529a627ac2b8802487632b54560852f08ca534c4f58ab50d2e0ec44508ad115420b244f580fb0ae21dc2258c2cb04ce2a8224ec401159d125620c92af2329118607580ef14150fde1fb91e71c9a109472d441181d603b454543f79bde37cc20f8df0878f0e2c12343c5a432013c2ca9143092a12ca0bfc08702fe118a1d5c3fb036e112a1d0c3c51e5d0616024818512590e1e01c949a80a702ac029438585220aa21c1c04901ae061c929437b81c61fc2074c0e9063601421a1c9f313ce0b444f041a1a28a00649a641018202068219bc1010d490cd608086ce862704043b9430182021dba176c64b0c821a1216cc1e1109509ae02b84fd0a4109a624985aa82ff04d409c817e8467236469d882e833f0c0416f4083833e194c11980830cd9067e134887d033d08ce43d863d0d59067e33684e52a0a067c26941df8f4a00bc9a1419f8a7e1ab20c2c0b1026a04e438141838f82203a0c0c7332999056e39687751a6d004e22d86970025051e02084dd1a19050e01f8d2281e70e2c10f824681e34ae43f440c59c760f3c6e940a79d0e0f3c7da40779c5e522c6ff405f81020f0c178405580a22f148664031938a1052017c05508d2119c22e8491158600c402a846708d201dc248849304c600bc68283a715d100c6248848700aa119c234807704c6466c249805f0062064c234846708ba0e9c108820d096a10741fb888f158501de243805f00620154233845d08d2124c24881cb02d6003408e80770286029c20c8763082e1054a7281b3036e031401384c9097624a41dd85f30fc603cc11e823904660b7c154883501e232ba079c05508ba072c248846700be124c234803100ee03cc0a1c03102d208fc12087fa814f029c02a8493022311a42d540a7822204740e5849109260154234845d08ce00c402f8077001a24a40a180ab014e18cca5288d3263e2ec48fc4143847204460e5849109260154234845d08ce00c402f807701e716ac068cae9158501de02d924706ce0d94036922f2242005c00c84b90776105c03b88651996033c60a8c13182e2f24223857f0669033e1e783c11db901de77491131cbe440487a80c307d6225a02fc05508ce12440e5845d00be1ecc25b83650fba11a4249880d00ee05a4494849f08220eac018811d294a47e4105931f11a501de03b81b70062479203bc05508ce072c22e805f093e124c24387690ffa00c46078cec80bf00c40d881cb00aa119c24f845d0926121c0ad87fd027e124400a836700be268c0c1818502d2018e105824680bf0e141c186ef02b646f2018c1810922015423394db01ea03cc09e845d08d2124c0e5800d0e1202f42438191031e018c02f86690062024495b8ac30b5623643d3405f803e1dec1db805f09c608ec109406380aa04f40c780f301ea003438480bd0922119ca6d849308d211740c88679090e535c031807700be2b0c16c85ab0456277491882030f4e205c146888e80ef18ac434805e80c714fc02fcecb1585015602a832700c6124c24881cb04ce01dc230923304d605040a18487070e033c154806900be113414591eb04fe3f9a067c077028a0844031826701a2124403b8ba908c204344eb84872622072c1c3849302860e2c08e839d23d6233c4528111019e3bc480f83cf263e398a088cfed079e3a5a068c06300ee0514108839a80ef064402a405f932a2dcc2288a2480ab018c02a81ef00ee017c8db4077839600348fd880a80bf19d402a81ef03e2018c133849103960034079921d02fa121c1058857028e46845ec810d070e44d413b873d07f2274417a837b00ed015602a818f001a015405580a70c662ea202ac70d0922018c1c58247039603d40c0805522be4b7c25b82ed00be044422f405f80c612440e580f50302015496f800d10921c8202ac05500c61244249838b048e121c0b687ef1af21aaa02ac0630922124c1c582470302121c0b6805500be0874765831280bf03d403181cb001a1c8433482110ed2298202ac1cb00c612441c58247030203d48af84b705da03cc24384bb0836135496f914502da03d4079849100c60e2c0e5800d023a099c10985b1026a117c0ef8669033e015419b80690686017c1438a4280bf383c7f08fdb1d2e3f5c7c480350b1a034402f4337823a0cdc1a1cfed011e39aa19bc11d0a8e0f3c6f18e9716a63b6a176c2670dc509fe154806908420a2c7f0414384d616aa088c1350425018e243806302220cdc1764063a9a6050c0318487092653ac398827f08a230ac4db8b69184a072418e84b084ff265461789bd186e0c740e4868b0686493c6a841438286051417081430396121c1c38493092216ac888806d0899050e24984910396003407980f5031e0644a6d8143026a1d6405e82e10b562b0c8748ef1219a0f1c46c827f220d050e24988a880c7121c2498063113605146008ba90582043c5f08be917c62e641d0849d0b7e1d4c5dd879102864ea45f3489b80c6124c44d88a9a27a32942d58731213d226e07980f5001a072c09a8759017a12444d2856517b9))) (q (q (ReplayFast.packedGroup 6 0x3ec24984870fee1f24123857b0a06152a254c5c70cda1a5c1608603009e012400b845b08d2119422780fb0c02124c24384a90f923b2c5b28c070b411a960e181c912b91a6e24985788cdb32942bcd4d301f5153e43f854f0af119a64f982cf157914ce37b85328cbf1a5c383464d8cf21ef440482ba8c8f50d43e1464396ba2d8c5ed8a888c8323fc02d463d843e0c120dec135027206f2315c00d10c1183e65280fa893b12746608e03006a3a2a2f2c8a70bca473a304c30724c5180607d8493037116be25b84c30b8616ba2f2c5270c11178e251805083cf005c00f846303cd177e149828b1c5a101470f45b583920912012c107004916862208a3d1822228c5ee458b8bee485a122c68b048a35422a1c16d078d14fe1fa886101ae168226ac4f10bc912fe387860715190eb61d688f0887f05f424786f7096510c6028946d05220a147cc44058b2a2352147c63d0bc5047e09e811e81c30c8c00e81511756100c4a589a50592266a00ec0e10cae1944147801d10860c8a147c0e1092615b432b8651176e101410680fb051d03862b6822b01c216fc08786570c9a190c32885670482180435f8d89090a124c0e7809502a222d43d340e18ada195c32880e1080b14bc5db43e381f610441da432387160544328824125ea28d218cc3fd13690bfe07d936b07690a3e20e843683db19cc33c867f256e1cd20d1c28f0551016e02d8e368107020c98785a310d1016e0d1805b213607b4a7b81a305fe090484e42ffa10e016c84d820d0796247a0f6c05b213608340f682ff0632421a17fc1ed213a068c114902d0a6e016c84d820d1f62137c01c838f0412423c80b81e90f2e0bfc7ff43199896247a0f6c24103470c641c5831900b6426c0d18fb11d6a08247ff81ed17820c8c843431983463ec475a83b1213907b675a81a31f62030c02b909110a22e942c541a380b6083484d405b8a2e016c0d1909d09ae0e742c181ed1d6a00d406183cf00fa4244180c3d3138d07b611c81a3213a145c02d839d22e63ec462993291d6a1b6c3c18d5503d9016e0d1909d22e6016c7d8803918a64ca475a86df0db61ca43c191b51aaa421c18c909080b7068c18083bd00b62ac2180c3010c4a421a180c1a3213a135c01d938d0e4e08e411282371d6a40b405290788347460c1c59173018608ec115823f1f6240b483c84db291e068c03f82a7077a20e212bc5b50c1e1a1c18091a283db447c848419f8a5e22820c9c5471ef1060e02389ee808b011402193a28303281417183b482c303ec028411f81ae4ac206ecb5f142a17745c3408784ee303413d40378bba2dca003c0dd000e127c25084970096060c8b48b91228a47ac07b823d0972466c025891507ea02c40438bbd033e1072003c193031e03748b484b9233613545c8804b228a47ac63a80f70552047c02180371c0a383470580071c0d047e8cd811f22163fb48698e6b223a43fc149818107c5047e08f81610a8e0f042c18fdb21e6095c72c416182c244247f590fd05260fac0f686d722c208a43ea41618b06058420284311fb6095c87944318a6a0fac7eb82930d35101672c83eb1ca905862c184050e7e1d04396878102c235046aa8e5882c33554879411fa182434485c8e4907820fac2c1872f07c5046e19a876681bb121c8b484bf22d6012c8a291eb248e08a40c1930d01620df46c2823d02c2021c40285b70942209406e8459115a119c23284850c1a046c08f82af05820b7c4ca821900a24dac21885de823f107410c888f0a8503de1c69247071a18ac08f8367002a005c1b2806d01ee4bd425b8389087e397c774853f078644041f7881c8c670a4c154462b871a10e4490456b83aa4a1a29fc0c31365047e1c6805b11d2491c1b2836700da341c25b8015071210e429f8e91023e3f7a29fc53f0ad6376c2f9cc3f279515ae6298eea8a7f3b9c1d88e5c84cb24641328a5b07fe2552289c40307fa259a276c65f22f90f267da8fad07923a1a1dac53f1e6a0ed427384ed22d239c21dac4ed1ce214fc79a8b911e820ed429f8f350ad613c42898eff1e7e3d042c184ed1ce237ac114823d00723c7420e893c8ad713b4738853f1e6a1be429f8f3509da0f8473845138c6613b66f585131e8213b41d88efe89db13b42f945138a7e3cd42768f3f0186083477f838b041221cc788831700ae3ce4a9083c30e26162a276c0c30c563d04276838b137513b628b8641042614fc79a862b1e8213b406180350c8e0ef41e183fd1e72225c2a08c1d1e6e08fc23f84930c9a0e2c28993110a163ccc2b5896c8c8f190477f84db0c563d0416b822b1e391906315823b1e8118ae06180350b06314c26b8eff0da218aa29fc53f1e8237ac115824104763c7473881a31dfd14fe1ac8551079614fc79f820d29163bfa319c2391ce118ae1018f10834701fc27081a28be7083479f453f9e8214fc79a83cb0b06080c7888901187114fe79a83cb1dfe4de439586e10a7d178e32386848b7f003425b84c117f9163606189c68a7f3bfc0b78f34876b0ed415483bd09e21be41e78e70876b0f2c79a415b82b60ed2258d28905bd1276020803b008e373a230c461070a38f2230cdff26fe3792208c41108c227a21d8c0c309be45b43cb86df0012454a1a3c10727b106fe0df82d327b50b5655a83b1096227ac24e8ad11582099c5508451093a) (ReplayFast.packedGroup 6 0x83403b40a584da029468885de84db1d9c3ac40a589ca0ef41c58e3b04da141c1c78e2f0ece0f9c0528e2d046e01da052cdd3028e1c9c02084dd014a385c8f785951c3e2e5c3b7426d8ee238bc718838b1c760f4c6888e331ba609b41048e128ee30e2c71d83bd09ca0d6426e8767072a374c2fb8041028e1c9c8df92ab1c5a387c0528b971c2e1dbe1128dfe8ed338ec06283cb1a2238ba3b3c3bd047201da3b0c20d1bfd1d66041820d1c5e374c71d8755849637fa2efcdd309ce1d5497a89311c76341431283b507a637fc71985df06611d562738dd31a0a0f7c1e98e3b1c6632443128dff08c20cc2354c0fb02761aa23a9d4af105100160e7845d00091d2e11b8e0e82eb207c8cd81748e8303ec60583b48e7f00bc8a14169867605a22f8c4fd16f115962b289d88bcf18b4286411b8182046a2cdc4e7071e538229ec693172a2002293c0fb0cde0ed215cc1cf08ba4b32005c3bd0015020e11f820d07161cfc1d385f10bce14f4293821109ca166c04183bd041208ac15c94d325ea20fc119891c8e7f15b4041473d89e61d2239aca0504e9138e1c584e28e670e2c75c472f829e0a7a390cbe7063e2b2a15dd4d505751c7e399871f18562fa4a698c37137e218c5b7471f8e66534c38f94430f7e0c7c39085b5136d1c861e391aa8e3f1c7c4b18ab315962b14a3a8a8a8e3f1c848d5872f0ece2f9c4de871f0d160c7ca74473388ba4a443398c508e5f20bc679472197c21c360e18707863e0912381cc27185a33cc6194489805e1222377c4eb07c91b8e8a1802f11bd1b76264827104451b461e68d1482c72674511840102c513ee27e84fb20311b3e26f94b08a0b1414a82400380063bca362c0d7256200bc07f46ad8c0e2652355c45d11e5090e10882428cdb0c8c32c451f89fa147a05cc40d017105d659e90bf077e42ba05cc0b902e916f62de8e528c7b42b480286af1c7d18ee94c9230851f0a3c15e4639a3821b8a2e9cb4516860b0c1688bb88a9313242e98548875f0ebc1f34627879630e22f1d0030bc638f22fecff920f638b45ce907c8bc742945ce90a28af312442bc434786421d82151c453068d07560ea82a28b97068c42745bf8c4e18f21c3c047070d10ee013843a8b670b6c2df45a18cfe1b122c7c16b0c71159e025885283b7076c36e44d989b245ba2a7c7b52119152e27288768a87114c419452b80761bb2288c0490f810a161548069050a2252254cb4b1f69128e75d87b51d2d109e7b785831ed902e605c8428853f48b418f9273053d0ea621382c1147a10d4232852f0751109e2138a5509120b54518922d0e3a1b2c38d86fd063e544c50684a9065e128c9528295149e140e12888da8953109c52a848905aa28c418f83d587aa0b52244ca31129a28340e4842714aa0c742438245149d065e23a8197091111f6081832d85aa03ec196443594a6283451e894d146209943af88631499109e24982d5141a03ec251842700a20c6c5184427884e0ca45144427884e283445c80fb0551109e16a8a0d01f6128c18a865500a10f5607d85e2878f4f0491642ed824a0ed2084c10908ca0bb43039219028a329445082d50a9e0cb21d4c8a10a9d0cb625183b485db14bc084c2ed0746113c1ac846908b61a5c682806d0c0616cc2e38a3d0212304421a87550e96109c0768b6485db34141d18606858f13c452b425b80b610941da41b7932a2f9c18d8aca8287100452f40f5a76a222450a82d114d1006e24882c1036e096c104801b01ea4c745028103255e100c9da8889142a29a44318a628037006c12d8209058203ec0a19231051f480c2e58f04828706dc956814305da0a3c16342ed85da0b4416184031765050e956899511ce050c176c4031081050e1658403167d03ce2018aba8037096c10481b70582013c02481ef05ca006c11f8227065216ac07d814901e61cc4176849508ce21342c4859f0496050c81d42ed91b6125a079c5ab04ce2ba4573401b84b606dc160804f009207bc07980fb00360bb4115881e85db091c1e3832d10fa4c3c2df847c803703cc12d8209036e0b0402481ef00360bb491885bf0ce619e433f85cb0752159c196821f04aa20ba196c247078e5412176d2ad05da100c163cb9f16be0b1c60442ed88060a3e475863a81e7096c10481b7058201240f7801b05aa03ec196858f15ce0f1c079852d042a2b5c42083d5255a1a448dc86f10e2e0d1418d8abf1329096e0db825b051e0bb414781b702050cb658f8b0905a22bc2147c25b0a06043c07a828f058207bc0db804f0092006413381cf0a5612a42d5822b10d20cb42db85110b5620bc3d3432d858208643fc8a8b065a2622295c04f009207bc00e8247090a05b47654511812a05b41234503836e01240f7828f01f6121c4218543009e0124421838b1d950cb604e8ec8851f0a3c11f825b036e0cb4254c5ab009e0124574432d82060bb61338ae6851f08fc12d81b7009e012419680fb04ce2b9c8df8ae884b70b040f78213262206dc0278a0514c21cc20dbc2c103de00540db825b0426080414786970a210a3e00a81ef042608042e184c1285e012400b869311320a3c176881b0c3e498a12dc66d08d217b42fe81b7009e012400b80fb0a9e124c24387f70f923b2a0dbc66d058201240f78017002a171c25482090a5614bc2fe8075255e096c69e81b7242a)) (q (ReplayFast.packedGroup 6 0x2340008e010b06135c5e98084822700042c189ba811b02947e34085806a4e72037c4f5192100060378fc30002433c19d90ad29160ef41df90bd0a822f3c86840019c8a13a4000806f1c8a402402b81231f86137c01c81e90dbe1ac404283d706fa001c0c790c90a3a0142042c54700de3f0c26f80011c8a00e40f486db0f0642f48bf86d722c2402493f8401138608a481840019c8a13a4114806f1f86137c722803903d21b6c3c186df0d621b5c274812320624584722820720f6023485e8547010a270c8bf82f108020fac85a8001071a04a4864408d840e41ec0258e45011a0f5c1be84cd000e43243c290b5262224d41f88113031513a60378fc307623b12266c3d70e160df2091c06f215a0f2c266406f89d2391411c8ec501860cec86784f9041641ec037811d02464c740288579021101be2748e4504723b1406180350676433c1018225201240c402b806f236513a6274823b219d13a685682031c8a137480486d104723b12266d48b1f850fae1f483eb2a2e42d2256c70f0d5912767e190cf1d8a0ec472244738bb21026256840883b749ec0ed4431809e1b12131c6950cd90816131820509d22b5a15ec84308e61cc4160802f105e0af416889bd186e2b2c0e4922d0e3a1b2c21884cd182d10c60178acb09064a9461742bd88e60af424e89bc857b0b043988473005e20bc218898916de1a3c0e483450e321e2438b86f10e361e5401791d1048a15dc3308663057a19cc2e88c510906113c2ed85830e062b1a15ec10f057a07cc3c58aee899b02740bd80e50d7d12760e4802f186e1c84565868b068a1c643c4849d182e120c3b58c2e893b100c619447388e626f4168898888e71cc416088432a0e123c2398403158511ce619843185a210da0a8c40302a102fe23180be862f07040e48ab283ff130c0ff85b0851305a46c48289047e10c214dc43105130a6c1da829305123e5a173c38b062e0b9c7d081690ada0e2c27194d301c10b9e173856d07160c5e115823f04663e62173c38b05ce090474242e7862e185c7cd82e70e561af40a8831717ba185c7cd8c19047e08ac7cc8f8b063e133218bc3bd02d23e5c1208e85079a0f0c7cd8f9d1b120c5c239838b086d11ce0b482850536194c7cc4471879652ac9c983db1e1511ae0b4922f14550ede21082a8875f300c7f3426d84da3f9a1d5c41100a10e9e197821900a10e7ea1c839e80cb08cc41788d900ca4ae21bcc57107510d8e45085c7003e4b221adcb510c050d0e26b913f0ab50bd6027873e85d31b74491827c85a7208438d879508e109b61ad8fd084c31f1c7da424385220a0c79741d1a6c64e743ba83ff08d5069602d83b5084242620ccc0ed0551057e15482931c1d028e0518a8913c20b2454240a38146279c16189e281470b3c1628a9c80eb1edc1a182d30cd101c65a48956803f01c4247800d00ea057c10880a50332016c03b801f034a0ea417484570146274a0d2c00d09ca01c431f80750c921c440528199042201dc00f8395010609d4285927b0a95007e052821100b601c403a86490106007c0af859b1a2248641da812507521fcc24284a507760edc0d6854507f506660af807502c7040c054d31d080603d203cc00d00f1028e03a80a509ca028c1ca826328021a041d540a38a0e0de42984079a6b24cdc0cc407180ea16aa014c45308ae275200fc01f00ea1394a00826300520e9a00fc0a5003e005c03a839503aa0d8a00fc21100ea166c283808300f201c4272801f0a620de40af80a5034a02a41d7407980ea1394283801f02be084401482f50412134c2ca819880e309d40468eb8803f01d4283801f03a2090c104820d01061394298859b02be0844052816300ee016c03883b5024a09942478d09095d01c613080791852127423980c301461adc305807100ae3fec48d900084c31ccc046827480eb01d40af80a50c1d01d6297826104da082403a426d842202942a4426184c20824297807582be084405284e529a206ac03a883e84c30844297815f014a09b46528a451296100c06183a9091e120c130454984da0bb402d415f841a057a1d3c54b074d057e0af80a529a623cc1d342cd807222fa0afc5630a9214bc166802f001a084405284e50b16020c294861b255649ec8f085a715ca057c48692628b4f215c01781cf1021162e10880a52381158e29791be8a9314bc2d544358b5208642c88306859b084412ec145014b02942fb81d5891e16aa0ccc903140901160228f02814b257c1088529010602941c984e5033207547658ae523de165443a41d58bee16ac052849f0106119c22c800d07220e4c2fb84e5090a075412e84c90a9223c40b1827484bb466c39a41d58412003427281d50992165448141d58bee49e20ccc5f70caa020c23380a507261394104823d03320b3475c4199a6b2169a052c5f70a2e029412e844f08b2119c249843505aa022c07581990bc22fc4a5f8bec83333114620802517e502962fb8467020501de052826d071638ec03b839307221da47178e3109ba177c39187270e5a1e0c1048e132456387471983e90ac6385c29b866503aa18b42c3858a80ef09b41c5876900b6066403b41a585d2016a0ccc26d071e38c40529219076a0e2c71d8209041a384c6ff84df03321b5c3969191034a10b40d08e348bbf4de43b0426d814a0e8c041876900ef) (q (ReplayFast.packedGroup 6 0xcec90c80071a0e03dc8f580330cd600fc7498ed71bbe000c73e805903060b54075808e807f486419d80071a0e03dc8f581bb006600fc890834900be376403d8dce80bf19ac316805f1d1a160c65381d1195a1de202fc5830c5a4ca492d8342807f19ac8908e951cfe3b647798de11d8e0a4c35194cc806706ec8a28017069218b48f580f7000e0cec90c805f010200cc0058df71c1a060c0b884db069a0b5417283c3048e221472b854d077100ce040805f037647ac1d180f7067648640618033007e136c3cb93cd00120a9c7b0408180be06ec8f580f71a0e0cec90c80011cce3de47f490fb01860a4c02c945480bf06ec8f58d07000e48641e7805f03060b541ab83b12401017e1e785830b1a160c26b83cf060606ec1a4862d23d613c490c800b0306157c16a878702e21b846f282f7255637a2019c1bb07460e3419d8fd501864514019935b243202140db88ef02963f64040805f014106ee32a8348836f0d2419d8247090a05b20c1c4930691052e657935b0fea0f3c1e08e8e81732e8c24b409b813608f424981bb0a41026e247823d0d2a001404d849318a212940ea81a9155e22d204dc6490c7e123c249930d0fb6121432886551a22029409a844f1b0a448c04d80b902961044234927b233605d411c8caf052610da0a5c14b1ef20f2c7ac414b8b06100c6fb8f5b1ec208e49e6847081730b545b28c111366304c07781c1029e02e208cc82f03a9033e0778050808b060c1c38044815b159418c89d8800b001411e8119092608a49638089029616dc6c2859504f6037c103840f054a0b7433a87c9192a49eca3b875f015a17e41ea40ad847a05a4067823d01360b040568411086e06dc201868d134a2bcc4b142a5847a001408c84931b0a037c30f86950d09046630f8229060900162498005090a361468f820702320b8c2d182a48a4322d40ea420593da10044a0400d801a0812174c00d05d101ae006806a8a33003429f4515801a17921d6c00d075913e6006852089eb00344ed41f7801a07da12ac00d04a913a600685188133003404c4445801a111226fc00d121d1366006851489a7003448140bd801a02f223dc00d08f513360068ad6891700343f2445f801a1f3a212c00d0f550efe0068bfe8757003436a43a5801a18da1bfc00d0c690dce00684d2867f160c27c407189220f8a009c33f002500a6014807086a739ec1e78f7486a337741e78e6286930e8c130c4650b55090e3a1824304c10c5e2d583038bf604220f5c0c306fd058602686e280170c0c0058e3f000205841a48e46801707ac00083510016380418b8239079e37521a4c3cb0016380411c834886a3002c70083030002160c11d8e468693375402084d90a6e089470c43178406089470a851f1c310586005823b1c01002e181800102c2002c19d8e47045217cc6ea400b9c7e0c5c0058e46862f38fc1e5948a82c3000470c81611c7e011c0058e470b0614dc376400ba91605a471683cd077e375472083db001505860b081eb8676391a0b0ce190a6e0584724800109b6160c2ae87870dc234440f54161879e37546888e48813f0f2c26c408d86921b4c0a3403f8be60cec01f809b09b6391c06181eb0d824ffc9e686df023a002485b86bb013e0e340b5808d024a05820f5c4db265245b46ea400b83c60144160800b1c8612fc2128d111c7d002e0218291000207ac36f872909b639246888e3f236a0d740058e468607007c7244223838a0c5c0178a2e83ab03ec1d540cf82ea0dcc03680cf2189071e22987b8826b2f941818c3516da088c52281c7026a0b3c18e87410a460754613907f067f007c2e7430397ca124c1118a45026a2db416787408447534c0e3c223038e04d4a29874084472db45f289bb186604d4431924b184d071e0179453186629149eb8493186a2f940e3831d16d9071e5228821038e505c9a9413597ca04d434b8223148a11a46284223815a0b040ea8ac916da0d4c6168351090a30d20eac02f09260c9c5228c3517ca2f2c5b6817f8c26536209acc33026a30d45b6817f005e29141248be482ff04d46198b6d015a0c341608ac901de2f94197882106a61c6c61686fd02e7140c14a413596da02b41608493159203bc1948be5179651141d240ad815a2b2401780ad15922db45228be5092630d40e3831d090e124c6168245186902b65b680ad06362f92056cb6d01de05ac0b48051137602b404d809d0416091c09a804f17be05ac5b680ef00a203ec4dd80ad013a305417081d4826b03ec09c813508be26ec35c914303660b84245927b0b56478411140ad96da05ac077805101f6047405684df099902b65b6816b01de014407d89bb038204e43d282c102fe20440c280ad045207840d98303179605340b986c90e320cfc5f244df9baa082c0b48ec709ae3a2498f82071d351336108800086a3071c345862d06a20d1438e86cb15924f8456484cd0e5e30b2266c4831592305404e89ba87d7007c10943d78b06129c26b855885e3178c75d418b8bfa3ab2091c5830c4d023676190cb18a6390a042c08d05e2048c00084d7010a3f047008bd30b06062c7d3812911da54920c5c12300020bc47448e01173a062a178cd111f8d062e1038f7e8247007c7e34085810a3a24089c3e1000d0216042808d86763f12042c08d1c02026c5e980851f760e3408940858136) (ReplayFast.packedGroup 6 0xb5406080ef08ca03ec1d4810117da114c7ba8bf10a5e160c7b941018ebe232a060c98716be10045af898716b2100c5aa8b570ebe120c5ad8b5d0236265434685b9018200bc2498a0916c6230c066c61102020334a6e40c195122d645aa8b5f130e1d7c5ad811b132a16e4346840316ae120c5ae8451081a03048db8467091e05f45b186430c22033438a86311b7615fc18940c196b22d545af89870ebe2d6c2018b5709062d74206811b132a11440a781c10b7228249b68107054605943ad86670d8e0cd4060812c82372d7c4c38b5908062d5c2418b5d16aa1d7c5ad846529a60afc247857914122a240458b6326d6041c0a7861108a646ac668811b0a85052e0d3830681e7139c07940838146020c0b482dd0fa62e549b093af0106028c0b484930dce187c17085208107028c29e838b29a6020a079c48f06c9028e05186550926534c07d8051181603ec028866f0806123c1ea40a3a9a6123c2d285a301460eac24290dd0296087c07680f3092603ec32885d50c5a098c2fd82111eea3dcc7b3853507820f5a131c5a30b4a028c24783ab0cfe03e4056421f8b46169405183ab091e09920a5c5a30b4a028c1d5814b091e223c4c5414b8b46169405183ab091e052c4478b70829716942d180a30756123c2008b8107fe2dda079c0f30b46169405183ab091e087c4a1814b141d087e24780f30b46169405183ab0926087c54a8a8f07fa0b5210fc453043e168c2d280a301e61214227867f0caa0c4413b827d07fe263c131898484fb16942d183ab0cfe19545be8263169909de242848f014619fc32a85a30b4a124c5b9879b04c74f541bd83bf0f9616fa10fc485091e03cc22785a50b46028c1d5827d16b20ffc4c340f3889e168c2d280a3075603cc18d848f090a087c229827d04c626a41fe89ac84c70c6c2d285a301460eac33f865504ee0ffc1bd826317ed09f6051867f0caa168c249879b17da0dec131c4490f96208a10fca331292052e1ff83a881e7124c2d285a301460eac24782d501e62b741ff896a81e7124c24782d50b46169405183ab0a25028e2d2863f0d26195410f94d30c7e1a4c34285c50146124c5a7869b0b4a133c2f5951b091e12143cd94e504c603cc0a5426380b612bc1da852708a61be421089e1013a3aca051c5a50c7e1a4c34285c5099e17aca8d86550926028c187831b043e2aac54d82c300b6114ca698262814718fc2f584cf09261a4ca8d85a50caa087c34285c30b4621142e2847929a6028a13bc31507fe2efa051c0fb05fe4dac14080a31e560c542298a26843f546c34285d7043e1092131c30f06362792087c10f0c7509060d68646833f0b740cf406382d2018a0e8c67103a1088e0e4822280ef084403b41838972060a00ec169003906160c78184846700bc288422b85ce3e8a0fbc169064501f61e7807c83eb12c489641dd861a08ca08ac1150825075633d851483a319ec32641bb8fb238f20dbc56706f904063438100830713241d640e1871601960328023030611a44468491105e03820c1c5ab00c9054620c88d280cb1544032898916de10dc5aa81c909062dac51d847480cb008c0a8806511c611a4070c23f03a901960a880e1004605a4248869708b611a40e6887d10d2121c03281f70cbe1404a6f415182d206dc15e8183186e0c740a841b7826a111c2a88be9134a088c2018bdd09062f8ca8487a90d96124447192a51565060e19d8169057a08fc9cb8beb047622020a8c23f20fd03860b480e107162d9c0a892b50b5608fc5fc93970b0905461c580ad01c2534c24886970af21bbc20882a881c315b41c580ad815a04d2041c16901c101962f687f68047020c0c1838b036e01940b4823f225a08ac28b8551026a2d54577898902a2008a0dbc20d03070e2c11f8183045601940418169095a054609a898902a208ca0c1c23b02d2020c0328bd082b33b3c7e590e515524042078c01f0739020e32885ab003e05a464686970a65019611d8169010603c413d8277178616640c1838b259206dc434822b02b20ef411f833b036606a48e08065140a24720dbc183010603c413d84c302d206dc0e7863882b312ec26181588307020c078827b0b32130c5e18169030506de04180f104f62f0c2ce81690b324b24502848f02d221a411f826283070e2c964950504250566115823f090103c606b8169010603c40c18145004246541009339285e130c115856d047e056433884f90f1a28140d2418381e208240788021010605a428780d702d20e2c0a280192a2a465450284ae81e30e2c00c94ef01ae05a404191950426007c22640958c0a0e147834083871605a404188a1036e02540e781cd037603c4115823f245e2f1c0c140f18b2a4a8c0ee84c108bd02560b480831142025427592aa812b05a400e809503760acc0db808310d203c40b4823f105e12fa078c0f1047e090427f409582d2126c0dd82b3036e020c450809501c221a204ac241047e08ac06b827d0b6e02540b4884300b611aca4b41bb82d2020c10941b7891e05a404188a1290612440b4848307be038c24d8182810705a41b184e32a0a05a428485b3010612441ef8495030703ec226414b8f6207d416782c5133102860428fb881030b2c169407b8b22227202fc0fb0cde179a01fc02f03c2217c06a8d6080671a9c7654007900e0f2c1e0900e8007))))) (q (q (q (ReplayFast.packedGroup 6 0x1214227801d08fa0b04097c3a909260b5408080ad133e0c3442a812f0d2231120d0c4930262121416a8c13029e06fa0c5c695090a007424986ab236e053409f82110342062c15441a1a9ca04d40c58c1318221034213401d8cae0072056c3a905aa03ac080879b10aa31144e48bd70341001600280ac800f1fb400342b389d20c2a153c8bb15450a8e7c18f87194e3e120f9c82d1f9d074e0e981d71f2504c62478378816b02d45248be902620716a6982bc826304c45f480b5149200bc4df81350f421c6c3ab8beb29a6306461b84831862492c6158451081a16e4219836f0e3d04c65f489bf026a0b043d08b6f0e9a1c743658be9016a29240178acd090605e461840b5816a2fa41678b6e816b0a9c098844f016a329456640b5826a26fc5f48b1703e60a9c16e8baf020a1e8438b81c5066602d41518336854f30dc22b813083e707cc5f58491183107ce3a68acd137e04d45f487a10e2e1bc419981c5090630c40a78b17016a093c19b81f3020a041c5d792af18550a8e0a78c310906100c60c4131854604d45f48691026203b45b742a397d22dbc4df81350f421c74365871b0d862fac0618c1905460c349cf849115990a8e5f58c19023a124408c4281989204044e58917005e0ea43af85dd1885009607682cf08a600920fbcc0b055100761c5806503ee020c00e873080770f2c01d84090a55001605186490c7e0a040138651091e124c1d18c8705463b2c6578753261a001408e814d0d564c7c2bd84b5054b081c003400589260e8c765930d014600142368b610af5001676580a3000a210c13a42a38926123c242863f0c92194460982d5029e0a8c1d480eb037d0a8e60981350926028c140814d0d565394608840d0316109a140c4e50e2109f670585831c19062e16a80ef16c9009e32486550ca2028c242848f092605b413e828124f611fc1dd91d3002e009c4498d1f048e13cc0ed850b15ca080c20384d30e6222d40c54281891e1214051828084fb123c24280a304fa0a0693d919a84fb123c242865502da018a13bc37f056d036631580d90a3101a6143806884cb48641608c8d087d098e1138efa84bf0e147f642599cc2030c77541db8dee076c041950a84830c34041835481a303440a2423391fa002a10fc7af22cd05c64fc802f14e9042674c828b1cdd03161e78c3b2365027e100912f2471025e8448fb32142092c75b4091873204d203bc0911675010600f8eba807b027c0208e2f067638ec71e8d1100ee374c71c84d70b0603141da803d043e002c0b884ed180a385c71980970a9a0f4c1dd810905aa12342d5421f818a0ed40208e2f1c7a027c32a821f1c660f4c00783171c6a108402d421f808238bc71e84f1080a387c06283b51a22374c19d8e3b046e37fc1458330818b38f4062800b242a048ea6991be818b01047178e3d09e2013c1b68e33078a387c03b8e391a22374c19d8e3b043e37fc1438330813f0104717833b018a344471e4041808238ec0fb806500820e2c71d404182460d6471e8041013e0f6c4b0404186b208cc10180411c7908ce1ac82411bfd048e1ac8122808301dc0204123876a08cc71e8e2f0796027e03b8041024638cc29a8e391c5e08e4499809e824738bc1ed83b5040608f46ff800b05264912020c2130472384c71c8dd31c5e0104091423381ca374c717804109ba154441b842304b638f471a859306ba1c8c396916104b210b421c8e31232208cc7094259882a1a9c23789471c6509066e9824b1c5d08ce7178dd304061d5210fc4d70b0647ac1e98e331aaa1e043bb8203235e384a03ec4d7006a030c1e78b9d0b0601f41808ffc829b034409e88f3043e00bc197814d0466236c37484ab0b5508ce0178496829b0344a6d8185029a05a4574421fa9b603440a68185027a00bc10f88f3105d087e0b4881e829b034410f80e5026a00bc16081bf05aa0404413871b0dfa2d9460b814d029e2f2460984851832140c12f421f85c203420dfc10105aa04d44d985f903431a4442e417d8146181a068d24b005e534c068849b004623cca6d8731105e2b0c75c823d1079034611994db089e534c92580e5005e03442428ac302af04d421b840312c626dc4dc840d08521d44366817913490346a69924b0b56038406841018236124c16a816517da04045f9815708aa041c0be875b0d8e06fc060417d82ca2fb40ab810117e6046c2dc82a3090a2fba0abc3a902361cdc5ee411b934e046c16a8489038a04040b28bf317ea1a1c5f693f70181033634385b90199046e5ee810117e605945f6845117ea05ac34385250b56119c1338e65173621040ab811a82032f742328ca5020105960b288ca825b1d7c09641658ebe2f720abc4510baa2fd416a81570f321e443c98355018216ac3a786ff0f1215dc0778e65085615f4962412d82ce073c01782b904821ad208dcbf3005e0b5408d89a71196030c3af8bed04b21e6436580c106aa389a08dcbf10d1a534c5f9410188ca14bc08086f30c0e170405184b30739045673d8e750eda107c23b8e78820314bc08094d301f64dac2328115092e0e9c31482a90bd6046c0d0885919720dc43d683ef0735046e232839c822b534c07d936b01460aa2080d4d326d60404297875f0b8a03ec232838b05e6028c24b83a7022a067c5e183710f9a08f43d68747045e1db2080d4d30716) (ReplayFast.packedGroup 6 0x6498e941f0e3a1b2c0bc4027803a2504002895900320c844aa8689090625241d4922d0aae1e8a00ec00512b2009c4aa84910752155c243895307fa00744a7840d12961d7c4a8402792920c7400c401d92aa1a240cb89488033030400c8027005200740028b93152a0c7c01b871d00661b2c5bb809d27c100de0028b9300522a5418f868b29d20072019c029152a00145c98027023a00cc2418b8a80671c74365831f1816356a013c019004e2654a698a14804f00a4013801d03920014019801917262e1c54a875f063e2e041228b8b07fe120c5bb40338052009c00280191726285454a84510b76099c5a04029804e00a415f89950ebe00bc00c80dc805312445de4027803204d200ec9930033009c00e899500320302013c027000a265a013c01d132a26241c580271322534c23282bf128619bc07d84831316223c2ab875f1eea114c4c74027931200744ca94d3057e03044a1872f12b90076013801d0052263c0028997131603842ab8989006617542289424806700144cb85d5089e119c4a180cd1322121c02f4029803a009c4c5888f0ebe2622013c01d000a265c248894501821a942418245132100762018029004e00740604027818200dc2418033000a17542d5806d0136119c01180a9171e2e1454985b908a248b488d871b0f2a009a054c00500da026c2ea80a917121144a86800504ce174a054c00500da026c23385b5063e2a4420684512a1a4444160862f0195026e50981f913c228446798a1880db17745488b890e5e2e12019c0050802100c0198b8316e203042488a8f0e1a120c5bf403388061d7c014cb6509062dac0608005016a00dc41785b4803b00644ca80370d221004201800516f610dc5b882d506aa1d7c9168b730e361c643ca87890039009e2c185c8803b16e42bb84510b06176a00cc0370802100c00294d300da00741d48b7b16e20b54120875f245a2dcc38d871d020e1b0c365837900310076241806d29a600dc0e48401000a007450c81f913c2283c50991d50ebe184438e8a110e2a28fa00ec57900da11941c594d3006e1004002801d17062a643af80eb032a3dd42c18032803b120c036846507161a5c01b8401003a00a439785170b062a3c3af8a9108a61034013910e80db534c01b8403000a282c5b28a8b016a120c3978b6a806f100c01b82bf00d900de01784010806265404d849107522dc43af80368137100c036c49116c900ce07d800516de2e0c54c84650ebe03ac0ca852f1ee500a6200801d0e5e2a3c545869708ca1d7c5488453081a14bc8868027a9ca12f42cb401d95262dac5bf922d063e03ac14f875f0e361c740ce8b850d861b2c00cc45327c2030ca44400f8066062a003cecb03ce1f22002c48f0d2a124c00e8007090a23cc25280fb035206ac002800f014649ec9ad84f109aa195401385ad074a11ec2ca91e1015a0bac01487d105760602007c007092623cc07d806d0136001c0028695094a06ac24988f301f6121400e80190cfe24540078449047a02a41db8259005102a607d8ef106a222cc1a9400fa3d600c4071800f0896166c07480a905d636148b5841a81d303ec3ef9375047a0f041e78583181639da054c99508ae285420189428033001c00291eb0d2a12940d6849311e603ec24280a90062038c007856110da0fe400c84e706ce0e6c22184d105be223a054c09b000e124c47980fb0152459c50282e3034902a6003800523d6124c47980fb075e026c05481a505c603a45da863300aa1344158827e81d3001c479809b05c600148f58695094a06b424980fb003a03a451c853905621342074c0fb111e10dc1fc83fb036e0e3c1a980e91815026e002800701e2026c0be40f1892604bc00388f301f6121400e8695042210f425e859703ee03a607d80e9080619bc1a940e981f60edc21384030cdd026e2978d04800b007400280e915d204bc249801d000e23cc00280e915d203ec078809b01521902078c695003a001c00280e915d20e741ca8507047a14b42c040e9800a001c24988f301f601b609882a8800b001c24988f3003a028c32a8027000a3b2c08183d5065a308c2fc4005800e08e40788004800f03a400e80f3000e47ac089800301ee341c24980fb03ee03ec201833f0cde37dc7858f610d9e515a003c49301e603ec074801d000e12145748d85047201b40718417126e116421b406d89260074074806d01e603ec003848515d208e434a8157233632bc11c869501522bac11e82e3013647dc32c86330c32223c12a84f709b1055e26084b9047a1602003c027003a03a42498ecb047232bc3a9848500da49ec32a8175014a03cc07d808b015209d41718157050e0a4c1d08193055a001a0abc2750ea6113c4ca80c10bc21fb415240f38d2a12148db86ab01d2113c2498135080610dc4b180ef02ad01b6036849329a603ec00e80a3090a116c074812f034101b624994d301f60074242845b08ca03cc0368031026a104421341a19d9612840c580330ec6132449d418b94b2193a097c23d010503a6250869501d204bca6986ab236e2b0a097c485089e00742498131034211940c58103025d062e0d08465092604c4242865501f606c408180ad03020ed415791e081d3121424982d503160ea409880fb0342116423281bf0caa04040748b75132a50ac5b941bf8316068423284930262)) (q (ReplayFast.packedGroup 6 0xea202cc1d5005e47040d3403799be0e141e88e96801b47040178145006e4c3c02c800d0b62001462886710459016601b801f261e008c00c811d005a08f402c8145093616c201bc02d072a141c0118857005e0514907924b18a2073c033810b237e19d41fc83db0ade22442cf85bd109a0ec42c4402d805a0e4c1088037009301240a2404d86be0f4c04c4037805a14bc1048037047a08dc00f821107260e3c90a801908c20134030801d01863aec035c01901ea28141c2840105323a0c2b48e8c809300bc32e84de806f00b42978211005a0e4c00f820d0052037406b803710ae4ac201bc01f0422083406e8029005a0e4c1c5804915ca14a42738209071e0d640358221043a4fc4442844500de1334002861d005e047404980370142002c3ff9455059a030c74d4037955a22c429d8451080200dc627831f17ed024e02d90cd155a22c429d8401156e0b2c153406f88c600a2035c0d7009e01ac07e40498472084400f8049005100fe0a18a6a806f25a4570840115b100b600f8211026a200c01f8145006e01bc0308a2f0d220074111862500520c341a2871b0e0201b4128802d00260d8c5208a1d107e4a3a037c8030c4a118400c4037805a00fc4018211028a00dc02d40638aae02d2030c12905d900b63128211100600fc00c802d009b025402d402d8c4a200c036803f0b3600b40a29450807f08440528803041a00a41138065003202b423081130412341401f8385009a3e2474b8f95018646cc389918c809b3be413181d91cd900fe1de81131f6e220c81782d71d7500de297821106c620fa00bc06303be00fc0378017046e485422e89f6802f01bc0318005007e062c2d580e1009a024c05f849101f6018401b8016817f00140a68103180e41fa049c005007e062c2d580e1009a0ef43928ae880df018c002803f031616ac070804d08ce485407d8491031e2ba400280190206046c37a828080c7001401f818b0b5603840268019251209340c78491090e082c03181a102da3b2c5ef8c07063a0a0201bc03707cd005e09d802f10221c2435c856f0d5204dc09e8019048e07d417e8093034a3c1426384bb002d0186002803f031616ac11c92890091013601f80f7009a1244944404d807e0e34218869f25de0dac109403f80c205d403780a900c205d401f80fb03e201340c4836d01b202fa0bac175007e0184105820d046e080c112823b030e4a6c07d8493072e04d40ee883f2255061e01f8d8b00c105d60b0806180c200fc90a409f8d9e07a2030c1ad00320184896843101ae00fc04f80e1030e08240ba808704521b8c00d8194835f3aec44083d12149021e572808703da1d720c3c1ad00320184896821303fe10c406b803f01c213dc0c3823127ea005c1234187835a0064030912d0862038427b821303fe035c055c187048e1b8c00bc015002e0ba41004061835a00fc072801f0c0203ec2319343092616ac5a880e10baa17a41f5820101560b642188383003600f475c80608157039442580ab0036013c1239263007a236c03083bd1305018604b80611f561f5c7d441ad86ea00140b48175031e091c0d6803f25620354218804f0312211c05f888503f60fd20d6c16902ea063c1038211032e00640d6831d072e02d20d6c2470343121c248816d1d9604020cbc00b00023f1c0c9c6af2019060e59a831d161905d601f80fa813f124c07d4065800a0192030cc87012e522c107908080b303a40cb83cd094500fe233813d003200fc027806f19220dac92b8431032612dc8968213036604dc09e802f00c2074400281a6807f06841048469007d012611e804902e900fe0d08203013600140d6823f09ee08f41c0813d032a05341de8227005e1e9432e81a1026e04f408e8019065e1cc42d981d1007e027c15a81bb01d21ed401580591fad027e09e809f24720dcc9d68709030650d20d6c02f000a05341de8a66834306840d6801f027a04dc0d28469261e16c491886730cf214140d783290cb106be0d081ad041a007c09e802f029a0ef44408483038a1c7c5f141ad82c24aa20d2c28f2529068609e81a1042604f49018225046e069401e800b0e62020c0ee41a588d200bc09e81a1046e089411d82392406047400c8731034a48143a280010ffe41f43f590710357135c01541a5827a06849018731046e089411d8239023a16ac0ee892921621ffc3f5802a8343083400f813d240611a40a68731077a22020cbc1490376128c53680e8832b3aec852908d04963eda0c9c02f027620c20c5c46908b6062c2328697000a077c9758389120a0d6a0c5c24d08ca0a742f781690582113c34b800501ca128407d8579090e536c00383a9020211040d782dd257d06069ac843482eb1b8c06e40f1803216ac07890a282af48d400c414f8c663faa098c019015a08447358fed223a081c3579022825f030c13e4111998622f2083c01901f603bc2f340f388ca2282078c3851fd503a62a78fd081bb44b400c40cd8f6a4292065cfc520fa03061488050815b097c85240a9800a098204dc005022101de14d801880db0a1400c406180c2080202fcb33166a2c140cd8afa806f0fc403b403391a618cc8fb4029883a0062013c0050b550076014800512b2252400e802712a625040a783c722f500a6014802712a6102c206832b12a100a64aa89490d2200744a0802712a6) (q (ReplayFast.packedGroup 6 0xd0a00ac021012616c42619433232a4a5437480170032008c0f180150422321c06b80df058203941868251004a0c9c07d87a5023a06f48e580b3073a0e2404882950df61bc4127931f0b79024e00a82db242a008200ac021044e08f400a8209092a005c04a929505ca007c01180932916167c1e88588812b00541048021092a035c104823d1982005c01181e3003e05240f486df0e52485408782e50126167c0a38588812743bc76a80112075005601086e3002a078c10981ff040200840c88043802e126c07d4021812a19542d580af040e025411382110126165432a92750baa0b742fa8bc31a06465426588f500420b941ce87db012202d404e823d008502766be948a8087078c0228c8703d21b5c8ad809d02b2010c92c9035206e386c0ad9038815f08f404a8093003e0e7404a9275044e024c32a85ab03c6011400f8c8703d21b5c8ad81451142340c41f82e504b640ac84592591d5d024e04a86551986024a04eced11bae1abc74e4093847a024c04a865504c1024e04a80930032195493a948b026a02d475c855705220f3473f4093847a025493a80a503c6011464381e90db21ddc00c809d01264cb4253409d83c619f404b4095847a02740b48095013a394c10890ed0d5e081c80a409d813a0e2c057809589c2078c02281e929161b7c394815d154a0252057ccdb003102760f18019070a0194056908d04963aea04acc670c9d024e2c1908b1eb63b4c0f58e5081171354051822e80873d6c875901300861312037c28d018101860f186830f39017e028828b1fe100960128975161a017c012849114ea2c340028b110d1201844fc84831616163c00c4061804a25d42488a75038201840028b1129a6120c587815716150186012806f00c205c2037c0ed00310186077801880bf100c080405d8b8e0b7408b843b09e9009602e80611112006402f893f0e361e540458005004a256c5408a83102629dc53d875f080229e2012c491004a25dc0378b12804b017402f802512fe100c58f4025804a01841248018804b0014030801900be2c841fe8b250ebe0094595408b80320174030888900be24fc38e86cb000a022c4bf8b3708060d1c58f8483165d022e00280610032017c150808b13022cac58b875f017d022ea0a806180ba017c04a80930116277c47d801d14024d1438c80050f12280c030876b090627f2049c095012600141cf895b150601bc16a84830b6a29f2049c05f0d220254002839f0032027416883410e3a1b2c04980af1642120c0bc8b30815f001403789808127017c3488095000a0e7c00c809d05a20d0438c87890e361c04057876b01b22c6c589826715ea066c049812d1632140c94740d980be1a4416883410e321e243b580d9090625ea06cc05f0d220b441a087190f121dac06c848308022c8a06cc48312f6218c58a875f164d0276002805d00be25fc5408b370392100c58f84830e0e2cba04ac02f0032017402f88fb003a1e8438c8789000a280c18e80051406017c24392bd13f9017602e809d012a1244589409580ba29dc02f80950392017400280192872475438e86cb0e361b0c077817b02ee067406194d3085e27ea05bc1a929a10276037809592ee0176a69805d00be027403080950106280c02e81c90922120c4ef870713f9027602e805f00320b3c3d0871b0e021bf4361802501da11940e48095010614bc2ea819f01b22cac57b831d013a041400082970cc204ac05b82aa81b31a5c02e805f012a020c29785cf0ebe0bcc1f2943f0bd6183404e80bf88022c9204ed4d900310176232819f12e2006416180950106260402e82bf12b5017602f8691283e1c643c4876b12f6120c02e8978812b0254232819f12e200144c0830d00be1a4400c82c3013a0c9c4ad81c301de18549f4855712f6120c4bc409d80320254002898101260cbc309802f29b2007204ac005061a017c34894e90e321e2404a809d064e024c30991cc813b534c002809508ca072402f819f061a01bc04e801905860cbc34894e90e321e2495e80bf16361c6c37e87e102e502fe0028095061a017c34894e90e321e2423292bd0392067c037809d090629f434b91b708ca120c002809500be1a4418694e90e361b0c0e4852f0e0e27f407582c9038e2c9c1ce82f3045e0caa04ecaf514e2120c3838af8812b017c348830d29d21c5c382871d0d961a5c232819f15fa02540378a831642120c8db8b31140603ac6ad4095861a0c9c243809300324a5c598406f8806017e02f80051669017e02f89ff012a29fc0378327012605fc00c406f80be27fc316806f1666115c00c85ab030603b41548017219901be04a8a7f0c5a25f40e4806f05ba2bec00c8d7703061c643c484871aa22cb2037c05f13fe006407682cf00de114c0098b28812b017c4ff80bf15f60b244be8135282a02745998095163902fe05f8b3305ba171c07c8134817f017ca0a89fe80bf017c57d82670269017ea698b33059618b40178a7f27861c643c4871b0e0204d414c801900be1dac596862902ce04b4594928f04a2052a04ec31f013a17349e140958d2e1a2c4be81c9092246dc2418a7f13fe2cb418f80eb27d1024e0028b07012629cc2488973160a100c580409392e62c1457f8403160207242418707160501be02d80170769019e00c8911002e00a202ac055041618cc1d740618806) (ReplayFast.packedGroup 6 0x4400a8021002e008c11e80450012485432a8059237d011600481e30946033412580e88043006400881e3002a002411f824303c6011419286d90eee00640048285004246fa00ac01100320024016801500be0206000828d050e413202fc019001200b4008801500c20204278804f002e078c008802d00be084a040c0090f6a428a00ac1e3002200b4109801503c6002400c912d09e201dc0278017005a023c0418080811f078c0048019225a13c403b85ab04a649ec24980fb0f4a122c10040578012016c146828320a900560168011003200240f18015007a1f6414182911bd2005c13291be802b0054027801703c600440168213003208f402b84f100bf017c0be8081a9a616bc0dc934308c60e9416c820080bf00242d592670c96124c2d086f680af078c00482890946314c066401583c6002400c82890022090c99486d90eee0054010c5d5121100560f1800900320a14144824326521b643bb80390b5618b40104011840e084400c80090022015c047805f0016005414381851076388a02fc0190012078c02f88b70002061414383bd2916418202fc05f030a0ef4357948b0101017e02f8018811f08f402bc011040e08440b480190012015c047800b050e388c4d5948a811f05a400c8009011e000414380919d524184125906a811f00640b480090d5e0204a458879050e3a6c125900a81030064004863d050e3fca008c0111a220044108820700ae020427881690012078c04780fb0c02118c42d9262811f05a400481e305c204e4017926724f620c432e859103661822040c0190012219c00a805f8d5e002402f829302a5017e004805e80af015c90a81230021015e103821102d20064004808100ae023c0488093279637341458dd08127136c375409180124efa047c0091c22379a040c207042205a400c8081001202741458ea9076241aa040c16900320024357810918a6235a034c005237e534465281a9096647241974057801204ca00ac00900160a4c1438de88023006402b8207042200240f180110422005410381690121005600c8057040e084400481e3002a004611e80110465005600c805702d20844103800903c6005424e81930465015e0048068802b005490a8227002a005c02780090272015c0ef82b30ce2129202bc02f000a0cba00ac019110e0026047801501020054004804b03c6023c02b86e30051015e04780150012012c01682070dc6015a047c23d001300242ca8047002902062788040808f12cc05192668013002400a802d008e081c2188057803218cc02b401183260002004c015086202040238207002a00b40b481e32242027c36b86df22821ac4004829901260042004c04702d2005401681e32242027c36c87770dbe1ac40048081040e0b8c2ea8011098a129c2c1902280230aa488c8e6902aa4082004c01505ea011c16d811d0102089c1038169002a00b40f191212466027c36b86df22b61ac4002808f05ca0aa404a80a50022086c6f18ef100121472052cea50be6410a04ace6b042e408a047c32f03960502040c30d008e005408f808f05c20b6c233802f089e0aa400c80ef15962a7c0408ab2811f011c0b48015023e089c103808f05c60ac41578094813b39f41d88f78812b005414c8005005a078c890809f0dbe1aec36b916122821b3c00c80a5065e1244049911d039a121c0b58015005a127c0c6867701760fa43e485470139024e04985f30129029614c8015005a0b9413782710149023e0b48015005a047c2ea873b05ba17fc1798465286602ac00281e32242027c36f86bb055202d409a8411026205ac2ab808e815719ec25087c4814b029477a911d0022410a052c2a90126025400882ef1a7e3fba047c08f1dea345c821409d83c644843ea809514ca345c81e40959bc634fc74f40939cd634fc811408f89f6227a023c1e3002a011c2188028808f006400a823f086200b40f18461015a0e1475d8c532145010695580830e9100560208169040e0844023801501ae4c1404991950dd216242cf824b011d024e00a804101ae4c14108820702d20b7416d80fb04d202460478ae92915015e0f18196802b011c0208211040e024c020816903c6321c02291950e72005400c809503d21b7c394829307ee02442ca8d0301b6015ca458147119a027417181cf179902761de8b8d03c601142ea8083013a08a40738547098a3c5a04ec3bd022a02e204ac0511aea42ac21190c28127005400c80470122010416e8026812318cc63f408fa1da394c3579014808f010400a804700df001466140579e2a3d643578dee808f078c00b81690422321c10380190c66002c028900d00ae03b404740418082005403780470dd20054037801706c609a2023c01500de035c020849301c200640f180670126011c0b786df01220824043809504520a340d74091802a035c020849301c2078c10984f703fe02aa021c44f014a019a020c091002a010c37480410122010c37480d703c6084c988801704f6181c1cc87a51115010610480190126011c0f180170046052403381e90dbe0254146803d20064294440931f04960ef408e892d00810256358800b201a1dfc83f404380860242049c6212161024600a806f83c600a400f801900de00f41da829320e200040f18029123a096c0768423077a0f645a9907720ea0d2c83940218b06)))) (q (q (ReplayFast.packedGroup 6 0x21450d807503e2080c0b1804d002e001403c81a3019d0136026839c810b008c11c838b002a080c00285ab05e1012601e800100923ab403e907c80470e2c00c803f0062005405180f500ea286c0b18023089e009c0334023873a008c042835f0636230c118808b22cd028e04f8740801300240f940a1801209f2042c0090109027e00484a8813b0024136409780120f2204ac0090369024e0048b4a81230024426408f8012049a044c0091459020600494b480e700247d4406f80123a1a034c0091f4d018e0048fb480c300247c6405980123eda02bc0091f7d015600480a0807f119c01f4049807a000483e87eb20e221bc0d5403f873a00540244031800a08dc0188465002a00fc018404b801200f47d98fb51f1a3a1c5a584d701890116004803d1f66016c7d5815b1f5d00c6113823d00320054022801708ce11642d580f10082005c056838d0062160c07a4045803208f400a8279093646fc90a8009024e06d40568a69008a2e82020c00902a201b201fc0f304f100e60048dcf1d263a5401d8e8a803b0024093865b003900ce004803d1f561a647d4403180123ecc0538498804700244d0401584160052003c1cd090e12440038038802b005409a8023002e00cc0028487016a00c42fd84910072155c0984031801200140188033002a16ac7f68fc7002212446034023804632940194039816a301c4d98bdd0b6a304a011c0150062008c01980190416002400280b50b563f9c7f68fc728a2004418e849102c900c6004803f0032005c019820b004608f424880392726081c0184039807e005c1058033007217ec00a823d02621244113813501ee081c031403f8066329401cc009002a04d401182e30532081c10580330582001405a823d044e00e4012844f002e044419c85752242121c13483f301c614347f58e0f1f123fb474b8f951fc204842a9807f069e032412b856a807300240028023040e0b8c1058033002a0c9c10f85ab28a23f9a019c02301f6002400a81350416008c2088f0b0b063c22011c009002a04d4105800529a616ac01c8fea804300249c94015802a124401180150926330c0118465003200840118017002a11640cc80328073160c7f64033803a12242018a6914c6218c51b402380460e72018c03901da0ea2011c0150922082c00a8021040e008c02788df01fa034c65294630ce62a9a011c005194a121c2d582e3139e00242438031075d008601780158042082c00a8019047a01bc089801705be116420c80328043082c1038015002e00848908c87004500e60048c872242379477c8f0b1e1239b4781826b028d00860048019002a005c8908021040e0e340428039058e21c40a7815f007e160c02080ed1df22e747364041801252d4039892f0d661df4151403f80123fb201cc0150032005c01080a905bd00861058021190e005400b9121040e008e03080808043081c00c8021044e082c00a803900820b1c00b8023001207dc07689cc8047005c163800508ca4ebc197827104de008c250849f05f20bec05e83610755008e00e803f03ee041c10240218416006400a8021044e001400b91211986002474b886b0fbe239401181470c5a1c8c197915b06ed01062338014804700240118e968043005400c820b040e089c3b28009002e21c474b87df1bea239402c80c4802b308c00480150042082c027808501fe0354002804f0dc603ec10c814b0ce246da00ac005002900e6004808f1fd1005601080fb00420054218839c802b308c19782270042013c00a40218042308a011c86b0fbe23941e8879e804300241058023010a008401c80a3004d00e62788041043216ac31180b7060d008e010822700d10086004820b00460214010822900960f8405880050112251410c835506120da44f84021801200641058023010a057c51c8055040e015c01c8020804701541058207047a089c011405780123a5a011c0091d2e011400480231d2e015c0488e6b1bf609f46fe83cf0a3d0116022801c812300244d88fe280ab002402a84f1238e0fb41058091010a00140c0409180aa0fb48df4055a24a082c00c809105be465402a4091801208f41138091001222f49ba87df1bea3a5c4728583018902468ca83ae80c30024643939300c1023e0048e931c163e140ec8f908077160c01d406180c2023c0048e931c161b447c2408180120202047c58308e5020674a8e0d1f0e1b447e740618012380c7c08fcd173a3a2a02cc00922420e3413e80631d2a3c2c0e98f9304563f5402c806080c700242c18e930012382c7c894b5174d0186063869c80bf04044e492a718890166004812e808b030c0224057801200e40928e6c807300244d8812500723c2a022c0090e9500e65ce8ef8804700247f340218186007200ac1cf10561292008c0630269002600880190012078c0108015225a007c0404015803200440108039002e008c00a800903c608f4022801f012e0a0c04840398012078c142801f00c1008600a8011003200240f1802100ee005c011803900160a3401e403980ae078c004912d00ee145c10984db00724ca436b86df0db21cb43588777067a0164143828320e61a841d9926a80b300e40f1851704264ca436b872d0dbe1ac426d86d90eee0cf43948009225a01dc02c828d20a646d482c40598012412482383b3083e49ac82540218032) (ReplayFast.packedGroup 5 0x1a403885728013002c00680030026003c1b1883f026a001405a806500c615540048553002208f4113806f000e0182004c5d500e600b430388c701160112003c07f028e0794391816b22b60f741974003801a113c0018067004e002c032800d0006010c2278067002e01dc2ca8047000a003c34b80130bd210643a48119000e002432282128013002c02e88d90045000e00c8017001601940028135001e0034004802d000616ac42180930159000e004802d044e08f40058065000a003c006804b107e197c00184f10372124403d87490fce06c40d34009844e08f40058065001e00340108009108601cc037806100c601fc26e81e502d60f8a004c017047a002c0328021026a00340098041003e321c01c80090142030c277400fa9a6003c016800b00ca007c0a4800d0036005c8e0811d0936034400a8731077a00ca007c01b002e002c032800d0936003a00dc00d028a12d4005809b039e1afc036813f102a04344454015839e492c3ee400f826a1cc404f400d82d2084400a400b80360034007800b0716007c012820d01ba082406b80290452021c9fa40298032006c005800f0a5e0e2c006801f004a083402c8a1b01ba035c2968529048e118c17440258016007c006800f041a00a200dc00b041a003c006800b0086470400d801f01ba035c2968209004a043c5c684cc804b003c06e800b008600b48ca809080370974014400d801a485400d400d8016006c00b800f0a5e003200dc2370016007c00c800b001e14bc016838b029202b42308227047a082400d803719be0094a34809d0722030c0354025823a051401583910101006e01e806300e6018440c806e801f0844005c00b001e0e2c2328031002a181c646869703b5002e007838b0062020c00a801b0426002c00b860708c62d449a182010b8e0b64027839c8017003c232800a8047014402a842300ad002e00c838b0062005401480770b2a084c007808300360754047800b004608d495b84b30732483402986e52621002e005800100aa00ec0654023a8920c7418d89f48037534c007c38b002a00c401f8023004a006c11c8225140a07c40f782030132124c0f88079140a4abc0f78239071607345a3849106da09cc13b810302c2003a00dc023004a0e2c00a803f0062006450d804d092607345a385ab005244b400d81e0809b07f41094025871600540118493004a08e42d5820305e100961c580150046124c018804d0716005401880690032008c24984910b5600940c785ca809b113c2d58066804b0e2c00a805b0046124c0188247090e0854012816d012e017c2d5808880470e2c01f8031002a00640118239044a)) (q (ReplayFast.packedGroup 3 0x60018237001a002c002800109260f8a000c00b001a000c11b8019000a07c41068203044a08e411d800111b2001c4714001816a00f409a8ead000241f48148ff9001201f428d855303ae13f42ea9071011a41fc2c385a8801300f4756800120fa3fe403e8035002217c48384005907e210c0418004800f073469d81612425001610682030cbe1cf469e4003801e0034005800500320194004884300c60044009800b026a001405a800d00ca003c004884300c615542a98011000608f4113806f00c2001c039802d002a24c400e4015812a01c460b40098006002c00c8065000a003c0068363107e018c00880090027) (q (ReplayFast.packedGroup 1 0x64101820d0002047401780050092238c3a292c72382005c8f6400580060034000802f03de002c00287310d7e005c24d4005839e11a40a2865d17b1) (ReplayFast.packedGroup 0 0x18225047208ec11b800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32910 : (runProg 6 (evenMask 217) (s32910,get4 s32910 0) p32910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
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
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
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
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [30] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h42 h58 h68 h84 h86 h88 h90 h104 h106 h110 h112
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u46 := (R u110 Z2348 110)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s32910 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4080 u96 96),Z7341,(R u1 Z3 1)⟩,⟨(R Z969 u87 87),(R Z4964 u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u40 Z2040 40),(R Z5738 u96 96),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3118,(R Z6753 u68 68),Z3118,Z3118⟩⟩,⟨⟨(R u1 Z201 1),(R Z4418 u90 90),Z7643,(R u1 Z201 1)⟩,⟨Z1289,(R Z5100 u87 87),Z1289,Z1289⟩,⟨(R Z2347 u111 111),(R Z5994 u68 68),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3259 127),(R Z6900 u58 58),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4604,Z7806,(R (R Z511 u90 90) u106 106)⟩,⟨Z1492,(R Z5445 u87 87),Z1492,Z1492⟩,⟨(R u49 Z2610 49),(R Z6231 u58 58),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3575,Z7042,Z3575,Z3575⟩⟩,⟨⟨(R u110 Z704 110),(R (R Z4812 u72 72) u87 87),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1808,(R (R Z5563 u90 90) u120 120),Z1808,Z1808⟩,⟨Z2870,(R Z6566 u58 58),Z2870,Z2870⟩,⟨Z3811,Z7178,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4130 u87 87),(R Z7396 u58 58),(R u65 Z25 65)⟩,⟨(R u86 Z1059 86),Z4983,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u42 Z2140 42),(R Z5766 u36 36),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3162 127),(R Z6807 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z269,Z4466,Z7685,Z269⟩,⟨Z1355,Z5118,Z1355,Z1355⟩,⟨(R u112 (R u110 Z2493 110) 112),Z6058,(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨Z3321,Z6936,Z3321,Z3321⟩⟩,⟨⟨Z568,(R Z4684 u120 120),Z568,Z568⟩,⟨Z1519,(R Z5480 u87 87),Z1519,Z1519⟩,⟨(R (R Z2671 u20 20) u36 36),Z6302,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3620,Z7072,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z733 15),(R Z4847 u72 72),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1873,(R Z5606 u96 96),Z1873,Z1873⟩,⟨Z2961,(R Z6627 u58 58),Z2961,Z2961⟩,⟨Z3873,Z7224,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4170,(R Z7482 u58 58),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5015 u36 36),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2224,Z5805,Z2224,Z2224⟩,⟨Z3210,(R Z6831 u68 68),Z3210,Z3210⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4514 u36 36) u96 96),(R Z7711 u58 58),(R u40 Z360 40)⟩,⟨Z1394,(R Z5148 u36 36),Z1394,Z1394⟩,⟨(R u113 Z2530 113),Z6118,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3418,Z6986,Z3418,Z3418⟩⟩,⟨⟨(R Z613 u68 68),(R Z4733 u72 72),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R Z1628 u24 24),(R (R Z5518 u90 90) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2732 113),Z6426,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3690,Z7116,Z3690,Z3690⟩⟩,⟨⟨(R u15 Z760 15),(R Z4868 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1927 40),(R Z5657 u96 96),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u127 Z3045 127),Z6702,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨(R Z3963 u120 120),Z7243,(R Z3963 u120 120),(R Z3963 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4358 u87 87) u120 120),Z7594,(R u65 Z126 65)⟩,⟨Z1248,Z5042,Z1248,Z1248⟩,⟨Z2277,Z5862,Z2277,Z2277⟩,⟨(R u63 Z3237 63),(R (R Z6873 u58 58) u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4554 u36 36),Z7757,(R u65 Z450 65)⟩,⟨(R u84 Z1440 84),(R Z5180 u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2551 49),Z6170,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3496,Z7013,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4757 u72 72) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1754,(R (R Z5540 u90 90) u96 96),Z1754,Z1754⟩,⟨(R Z2778 u22 22),Z6502,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3737,Z7143,Z3737,Z3737⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4907 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u110 Z1968 110),(R (R Z5711 u36 36) u96 96),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R Z3095 u58 58),(R Z6729 u68 68),(R Z3095 u58 58),(R Z3095 u58 58)⟩,⟨(R Z4026 u72 72),(R Z7282 u58 58),(R Z4026 u72 72),(R Z4026 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4090,Z7350,(R u1 Z8 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4968 u90 90) u96 96),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u40 (R Z2053 u36 36) 40),(R (R Z5750 u96 96) u120 120),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨Z3122,(R Z6759 u68 68),Z3122,Z3122⟩⟩,⟨⟨(R u65 Z225 65),(R Z4430 u36 36),Z7649,(R u65 Z225 65)⟩,⟨Z1294,(R (R Z5104 u90 90) u96 96),Z1294,Z1294⟩,⟨(R u110 Z2382 110),(R Z6018 u68 68),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u63 Z3266 63),Z6906,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4616,(R Z7816 u58 58),(R u15 Z531 15)⟩,⟨Z1497,(R (R Z5455 u87 87) u96 96),Z1497,Z1497⟩,⟨(R u113 Z2624 113),Z6250,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3593,Z7050,Z3593,Z3593⟩⟩,⟨⟨(R u110 Z710 110),(R (R (R Z4816 u36 36) u72 72) u90 90),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1815,(R Z5576 u90 90),Z1815,Z1815⟩,⟨(R u49 Z2927 49),Z6582,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3823,(R Z7187 u58 58),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4140,Z7423,(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4993,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R Z5777 u36 36),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R u127 Z3166 127),(R Z6816 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4474 u36 36),Z7691,(R u86 Z283 86)⟩,⟨Z1364,Z5129,Z1364,Z1364⟩,⟨(R u49 Z2510 49),Z6070,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3328,Z6968,Z3328,Z3328⟩⟩,⟨⟨Z585,(R Z4698 u120 120),Z585,Z585⟩,⟨(R u86 Z1535 86),(R (R Z5496 u87 87) u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u84 Z2683 84),Z6318,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3639,Z7099,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4851 u72 72) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1896,(R Z5612 u36 36),Z1896,Z1896⟩,⟨(R Z3013 u90 90),Z6666,(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3878,Z7228,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4182,Z7569,(R u65 Z66 65)⟩,⟨Z1141,(R Z5020 u36 36),Z1141,Z1141⟩,⟨(R Z2238 u111 111),Z5816,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u110 Z3215 110),(R (R Z6838 u58 58) u68 68),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4524 u96 96),Z7724,(R u1 Z415 1)⟩,⟨Z1400,(R (R Z5154 u36 36) u120 120),Z1400,Z1400⟩,⟨(R u113 Z2534 113),Z6130,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,(R Z6991 u58 58),Z3452,Z3452⟩⟩,⟨⟨(R Z617 u68 68),(R (R Z4740 u72 72) u96 96),(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5522 u36 36) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),(R Z6446 u58 58),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3697,Z7120,Z3697,Z3697⟩⟩,⟨⟨(R u15 Z766 15),(R Z4874 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1934,(R Z5663 u36 36),Z1934,Z1934⟩,⟨(R u127 Z3056 127),(R Z6710 u58 58),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R (R Z3994 u72 72) u90 90),Z7249,(R (R Z3994 u72 72) u90 90),(R (R Z3994 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4370 u90 90),(R Z7626 u58 58),(R u65 Z130 65)⟩,⟨Z1259,(R Z5054 u120 120),Z1259,Z1259⟩,⟨(R u112 Z2287 112),Z5943,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u63 Z3241 63),(R (R Z6882 u58 58) u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z471,(R Z4570 u36 36),(R Z7762 u58 58),Z471⟩,⟨Z1454,(R (R Z5418 u87 87) u90 90),Z1454,Z1454⟩,⟨(R u113 Z2571 113),Z6190,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3506,Z7025,Z3506,Z3506⟩⟩,⟨⟨Z669,(R Z4762 u72 72),Z669,Z669⟩,⟨Z1761,(R (R Z5545 u36 36) u90 90),Z1761,Z1761⟩,⟨(R u86 Z2797 86),Z6526,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3756,Z7150,Z3756,Z3756⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z4911 u36 36),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1977,(R (R Z5716 u36 36) u96 96),Z1977,Z1977⟩,⟨Z3100,(R Z6735 u68 68),Z3100,Z3100⟩,⟨(R (R Z4040 u72 72) u120 120),Z7290,(R (R Z4040 u72 72) u120 120),(R (R Z4040 u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4102,Z7357,(R u1 Z16 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4973 u90 90),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2109,(R Z5755 u36 36),Z2109,Z2109⟩,⟨(R u63 Z3127 63),(R Z6766 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4438,Z7662,(R u65 Z233 65)⟩,⟨Z1302,(R Z5109 u90 90),Z1302,Z1302⟩,⟨(R u112 (R u110 Z2389 110) 112),(R (R Z6027 u58 58) u68 68),(R u112 (R u110 Z2389 110) 112),(R u112 (R u110 Z2389 110) 112)⟩,⟨(R u63 Z3273 63),Z6911,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4630,(R Z7836 u58 58),(R u79 Z545 79)⟩,⟨Z1503,(R (R Z5463 u87 87) u96 96),Z1503,Z1503⟩,⟨(R u113 Z2635 113),Z6262,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3601,Z7056,Z3601,Z3601⟩⟩,⟨⟨(R u110 Z716 110),(R (R Z4821 u72 72) u90 90),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1852,(R (R Z5584 u90 90) u120 120),Z1852,Z1852⟩,⟨(R u113 Z2943 113),(R Z6599 u58 58),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3858,Z7199,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4150 u36 36),Z7441,(R u65 Z34 65)⟩,⟨(R u86 Z1109 86),(R Z5003 u96 96),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2209,(R Z5782 u36 36),Z2209,Z2209⟩,⟨(R (R Z3198 u46 46) u58 58),(R Z6820 u68 68),(R (R Z3198 u46 46) u58 58),(R (R Z3198 u46 46) u58 58)⟩⟩,⟨⟨(R Z295 u72 72),Z4482,(R Z7696 u58 58),(R Z295 u72 72)⟩,⟨Z1371,Z5137,Z1371,Z1371⟩,⟨(R u49 Z2516 49),Z6090,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3357,Z6974,Z3357,Z3357⟩⟩,⟨⟨Z589,Z4706,Z589,Z589⟩,⟨Z1553,(R Z5502 u87 87),Z1553,Z1553⟩,⟨(R Z2694 u120 120),Z6342,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3645,(R Z7106 u58 58),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4858 u72 72) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1911,Z5619,Z1911,Z1911⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6671 u58 58),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,⟨Z3882,Z7233,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4314 u87 87) u90 90),(R Z7577 u58 58),(R u65 Z71 65)⟩,⟨Z1235,(R Z5026 u120 120),Z1235,Z1235⟩,⟨(R u42 Z2245 42),Z5830,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u110 Z3220 110),(R Z6846 u68 68),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4536 u96 96),(R Z7731 u58 58),(R u1 Z426 1)⟩,⟨Z1407,Z5159,Z1407,Z1407⟩,⟨(R u113 Z2538 113),Z6149,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3462,Z6998,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z630 15),(R Z4745 u72 72),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5529 u90 90) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2753,Z6454,Z2753,Z2753⟩,⟨Z3715,(R Z7127 u58 58),Z3715,Z3715⟩⟩,⟨⟨Z811,(R Z4889 u72 72),Z811,Z811⟩,⟨Z1943,Z5679,Z1943,Z1943⟩,⟨(R u127 Z3063 127),(R Z6718 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R (R Z4006 u72 72) u96 96),(R Z7256 u58 58),(R (R Z4006 u72 72) u96 96),(R (R Z4006 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4378 u90 90) u96 96),Z7633,(R (R Z164 u20 20) u36 36)⟩,⟨Z1274,(R Z5089 u87 87),Z1274,Z1274⟩,⟨(R Z2317 u46 46),(R Z5958 u68 68),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3248 127),Z6889,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z480,(R Z4582 u36 36),Z7770,Z480⟩,⟨Z1467,(R (R Z5422 u87 87) u90 90),Z1467,Z1467⟩,⟨(R u113 Z2575 113),Z6202,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3536,(R Z7030 u58 58),Z3536,Z3536⟩⟩,⟨⟨Z688,(R (R Z4800 u72 72) u87 87),Z688,Z688⟩,⟨(R Z1786 u36 36),(R Z5551 u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2806,Z6538,Z2806,Z2806⟩,⟨Z3773,(R Z7162 u58 58),Z3773,Z3773⟩⟩,⟨⟨(R u86 (R u84 Z903 84) 86),(R Z4918 u120 120),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨Z2016,(R (R Z5722 u96 96) u120 120),Z2016,Z2016⟩,⟨Z3108,(R Z6742 u68 68),Z3108,Z3108⟩,⟨(R Z4048 u72 72),Z7321,(R Z4048 u72 72),(R Z4048 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4114,(R Z7369 u58 58),(R u65 Z21 65)⟩,⟨(R Z1046 u22 22),(R Z4978 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2133 u106 106),(R Z5760 u36 36),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3151 127),(R Z6782 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z244,Z4450,(R Z7677 u58 58),Z244⟩,⟨Z1341,(R Z5114 u90 90),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6038,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,Z6919,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z557 79),Z4648,(R Z7847 u58 58),(R u79 Z557 79)⟩,⟨Z1510,(R Z5475 u87 87),Z1510,Z1510⟩,⟨Z2652,Z6286,Z2652,Z2652⟩,⟨Z3615,Z7066,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4827 u72 72) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1868 u68 68),(R (R Z5598 u36 36) u96 96),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2953 113),Z6619,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3863,Z7216,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4158,Z7450,(R u1 Z38 1)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z5010 u96 96),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2217,Z5791,Z2217,Z2217⟩,⟨(R (R Z3202 u46 46) u58 58),(R Z6826 u68 68),(R (R Z3202 u46 46) u58 58),(R (R Z3202 u46 46) u58 58)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4504 u120 120),(R Z7704 u58 58),(R u15 Z320 15)⟩,⟨Z1389,(R Z5142 u96 96),Z1389,Z1389⟩,⟨(R u113 Z2526 113),(R Z6099 u58 58),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,Z6980,Z3375,Z3375⟩⟩,⟨⟨Z603,(R Z4726 u120 120),Z603,Z603⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5509 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2718 49),Z6407,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3663,Z7110,Z3663,Z3663⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4863 u36 36) u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1920,Z5652,Z1920,Z1920⟩,⟨(R u63 Z3024 63),Z6683,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3886,Z7238,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4328 u87 87) u96 96),Z7586,(R u1 Z92 1)⟩,⟨Z1241,Z5031,Z1241,Z1241⟩,⟨(R u112 Z2273 112),Z5855,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3225,(R (R Z6862 u58 58) u68 68),Z3225,Z3225⟩⟩,⟨⟨(R u65 Z441 65),(R Z4548 u96 96),Z7742,(R u65 Z441 65)⟩,⟨(R Z1418 u20 20),Z5166,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u49 Z2544 49),Z6162,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3489,Z7007,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z646 79),(R Z4750 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1712,(R (R Z5534 u90 90) u96 96),Z1712,Z1712⟩,⟨Z2774,Z6486,Z2774,Z2774⟩,⟨Z3722,Z7134,Z3722,Z3722⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4901 u72 72) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u110 Z1958 110),(R Z5706 u120 120),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨Z3091,(R Z6722 u68 68),Z3091,Z3091⟩,⟨(R Z4014 u72 72),Z7270,(R Z4014 u72 72),(R Z4014 u72 72)⟩⟩⟩,⟨⟨⟨Z194,(R Z4398 u90 90),Z7638,Z194⟩,⟨(R Z1283 u90 90),(R Z5094 u87 87),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u110 Z2327 110),(R Z5978 u68 68),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3253 127),Z6895,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4590,(R Z7790 u58 58),(R Z507 u106 106)⟩,⟨Z1479,(R Z5438 u87 87),Z1479,Z1479⟩,⟨Z2594,Z6222,Z2594,Z2594⟩,⟨Z3557,Z7037,Z3557,Z3557⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z4804 u72 72) u87 87),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1796,(R Z5557 u90 90),Z1796,Z1796⟩,⟨(R u127 Z2846 127),Z6558,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3795,Z7170,Z3795,Z3795⟩⟩,⟨⟨Z936,(R (R Z4955 u87 87) u96 96),Z936,Z936⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5727 u96 96),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3112,(R (R Z6747 u58 58) u68 68),Z3112,Z3112⟩,⟨Z4072,Z7332,Z4072,Z4072⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4084 u36 36),(R Z7342 u58 58),(R u1 Z4 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4965 u87 87),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u40 Z2046 40),(R (R Z5740 u96 96) u120 120),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3119,(R Z6754 u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z211 1),Z4422,Z7644,(R u1 Z211 1)⟩,⟨Z1290,(R Z5101 u87 87),Z1290,Z1290⟩,⟨(R u112 (R u110 Z2376 110) 112),(R Z5998 u68 68),(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,⟨(R u127 Z3261 127),Z6901,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z512,(R Z4610 u120 120),(R Z7807 u58 58),Z512⟩,⟨Z1494,(R Z5449 u87 87),Z1494,Z1494⟩,⟨(R u113 Z2621 113),Z6234,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3585,Z7043,Z3585,Z3585⟩⟩,⟨⟨(R u110 Z706 110),(R (R Z4813 u72 72) u90 90),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1812,(R Z5565 u90 90),Z1812,Z1812⟩,⟨(R u40 Z2871 40),(R Z6567 u58 58),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3813,Z7179,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4134 u90 90),(R Z7397 u58 58),(R u65 Z26 65)⟩,⟨(R Z1075 u87 87),(R Z4988 u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u42 Z2145 42),(R Z5767 u36 36),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3163 127),(R Z6808 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z270 u22 22),Z4468,(R Z7686 u58 58),(R Z270 u22 22)⟩,⟨Z1356,Z5119,Z1356,Z1356⟩,⟨(R u112 (R u110 Z2496 110) 112),Z6062,(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,⟨Z3322,Z6943,Z3322,Z3322⟩⟩,⟨⟨Z579,Z4686,Z579,Z579⟩,⟨(R Z1521 u22 22),(R Z5483 u87 87),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6306,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3632,(R Z7081 u58 58),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z734 15),(R Z4848 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1892,(R Z5607 u96 96),Z1892,Z1892⟩,⟨Z2992,Z6654,Z2992,Z2992⟩,⟨Z3874,Z7225,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4172,(R Z7487 u58 58),(R u1 Z43 1)⟩,⟨(R u86 Z1121 86),(R Z5016 u36 36),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2229,Z5806,Z2229,Z2229⟩,⟨(R u110 Z3211 110),(R Z6834 u68 68),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4518 u96 96),Z7718,(R u40 Z366 40)⟩,⟨Z1395,(R Z5149 u36 36),Z1395,Z1395⟩,⟨(R u113 Z2531 113),Z6122,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3434,Z6987,Z3434,Z3434⟩⟩,⟨⟨Z614,(R (R Z4737 u72 72) u90 90),Z614,Z614⟩,⟨Z1629,(R Z5519 u90 90),Z1629,Z1629⟩,⟨(R u113 Z2733 113),Z6430,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3691,(R Z7117 u58 58),Z3691,Z3691⟩⟩,⟨⟨(R u15 Z761 15),(R Z4870 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1928 40),(R (R Z5660 u96 96) u120 120),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u127 Z3049 127),(R Z6705 u58 58),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨(R Z3974 u72 72),Z7245,(R Z3974 u72 72),(R Z3974 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4362 u87 87),(R Z7596 u58 58),(R u65 Z127 65)⟩,⟨Z1254,(R Z5044 u120 120),Z1254,Z1254⟩,⟨Z2278,(R Z5872 u120 120),Z2278,Z2278⟩,⟨(R u63 Z3238 63),(R Z6876 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4556 u36 36),(R Z7758 u58 58),(R u65 Z452 65)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5181,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2568 113),Z6174,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3498,Z7014,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4758 u36 36) u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1757,(R (R Z5541 u90 90) u96 96),Z1757,Z1757⟩,⟨(R Z2779 u22 22),Z6510,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3738,(R Z7144 u58 58),Z3738,Z3738⟩⟩,⟨⟨Z864,Z4908,Z864,Z864⟩,⟨Z1969,(R (R Z5712 u36 36) u96 96),Z1969,Z1969⟩,⟨Z3096,(R (R Z6730 u58 58) u68 68),Z3096,Z3096⟩,⟨(R Z4030 u72 72),Z7284,(R Z4030 u72 72),(R Z4030 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4092,Z7351,(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R Z4969 u36 36) u90 90),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2083,(R (R Z5751 u96 96) u120 120),Z2083,Z2083⟩,⟨Z3123,(R Z6761 u68 68),Z3123,Z3123⟩⟩,⟨⟨(R u65 Z226 65),(R Z4432 u36 36),Z7650,(R u65 Z226 65)⟩,⟨Z1296,(R (R Z5105 u36 36) u90 90),Z1296,Z1296⟩,⟨(R u110 Z2383 110),(R Z6022 u68 68),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u63 Z3268 63),Z6907,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4618,(R Z7817 u58 58),(R u79 Z539 79)⟩,⟨Z1499,(R (R Z5459 u87 87) u96 96),Z1499,Z1499⟩,⟨(R u113 Z2632 113),Z6251,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3594,Z7051,Z3594,Z3594⟩⟩,⟨⟨(R u110 Z712 110),(R (R Z4817 u72 72) u90 90),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1817,(R (R Z5578 u90 90) u120 120),Z1817,Z1817⟩,⟨(R u49 Z2930 49),Z6590,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3830,Z7189,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4142,Z7424,(R u65 Z30 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4999 u120 120),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),(R Z5778 u36 36),(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨Z3175,(R (R Z6817 u58 58) u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u86 Z290 86),(R Z4476 u36 36),Z7692,(R u86 Z290 86)⟩,⟨Z1366,Z5132,Z1366,Z1366⟩,⟨(R u49 Z2512 49),Z6078,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3351,(R Z6970 u58 58),Z3351,Z3351⟩⟩,⟨⟨Z586,(R Z4700 u120 120),Z586,Z586⟩,⟨Z1536,(R Z5498 u87 87),Z1536,Z1536⟩,⟨(R u84 Z2688 84),Z6326,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3641,Z7102,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4853 u72 72) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1899,(R (R Z5614 u36 36) u120 120),Z1899,Z1899⟩,⟨(R (R Z3014 u90 90) u106 106),Z6667,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z3879,Z7229,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4184,Z7572,(R u65 Z68 65)⟩,⟨Z1142,Z5021,Z1142,Z1142⟩,⟨(R Z2240 u111 111),Z5823,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3216,(R Z6840 u68 68),Z3216,Z3216⟩⟩,⟨⟨(R u1 Z420 1),(R Z4530 u96 96),Z7725,(R u1 Z420 1)⟩,⟨Z1401,(R Z5155 u36 36),Z1401,Z1401⟩,⟨(R u113 Z2535 113),Z6131,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3456,Z6993,Z3456,Z3456⟩⟩,⟨⟨Z618,(R (R Z4741 u36 36) u72 72),Z618,Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5523 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6447 u58 58),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3708,Z7123,Z3708,Z3708⟩⟩,⟨⟨(R u79 Z785 79),(R Z4875 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u40 Z1936 40),(R (R Z5669 u36 36) u120 120),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u127 Z3057 127),(R Z6711 u58 58),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z3998 u72 72),Z7252,(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4371 u90 90),Z7630,(R Z139 u68 68)⟩,⟨Z1260,(R Z5055 u120 120),Z1260,Z1260⟩,⟨Z2288,(R Z5951 u58 58),Z2288,Z2288⟩,⟨(R u63 Z3242 63),(R (R Z6883 u58 58) u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4572 u36 36),Z7766,(R u42 Z472 42)⟩,⟨Z1455,(R (R Z5419 u87 87) u90 90),Z1455,Z1455⟩,⟨(R u113 Z2572 113),Z6191,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3517,(R Z7026 u58 58),Z3517,Z3517⟩⟩,⟨⟨Z671,(R (R Z4765 u72 72) u120 120),Z671,Z671⟩,⟨(R Z1762 u106 106),(R (R Z5546 u36 36) u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u86 Z2798 86),(R Z6530 u58 58),(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3763,(R Z7151 u58 58),Z3763,Z3763⟩⟩,⟨⟨(R Z888 u20 20),Z4912,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u40 Z1978 40),(R Z5717 u96 96),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3101,(R Z6736 u68 68),Z3101,Z3101⟩,⟨(R Z4042 u72 72),(R Z7291 u58 58),(R Z4042 u72 72),(R Z4042 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4104,Z7360,(R u1 Z18 1)⟩,⟨(R u84 (R Z1020 u68 68) 84),(R Z4974 u90 90),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z2122,(R Z5756 u36 36),Z2122,Z2122⟩,⟨(R u63 Z3128 63),(R Z6767 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4440,Z7665,(R u65 Z237 65)⟩,⟨Z1305,(R Z5110 u90 90),Z1305,Z1305⟩,⟨(R u112 (R u110 Z2390 110) 112),Z6030,(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,⟨(R u127 Z3291 127),Z6914,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4638 u120 120),Z7840,(R u79 Z550 79)⟩,⟨Z1504,(R (R Z5464 u36 36) u87 87),Z1504,Z1504⟩,⟨(R u113 Z2636 113),Z6270,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3602,Z7057,Z3602,Z3602⟩⟩,⟨⟨(R u110 Z717 110),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1858,(R (R Z5585 u90 90) u120 120),Z1858,Z1858⟩,⟨(R u113 Z2946 113),Z6606,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3859,Z7200,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z35,(R Z4152 u36 36),(R Z7443 u58 58),Z35⟩,⟨(R u86 Z1110 86),(R Z5004 u96 96),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2210,(R (R Z5786 u36 36) u120 120),Z2210,Z2210⟩,⟨(R Z3199 u58 58),(R Z6821 u68 68),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z300,Z4490,Z7697,Z300⟩,⟨Z1381,(R (R Z5138 u36 36) u96 96),Z1381,Z1381⟩,⟨(R u49 Z2518 49),Z6094,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3359,Z6976,Z3359,Z3359⟩⟩,⟨⟨Z591,Z4708,Z591,Z591⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5506 u87 87) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2700,(R Z6346 u58 58),Z2700,Z2700⟩,⟨Z3649,Z7107,Z3649,Z3649⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4859 u36 36) u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1913,Z5623,Z1913,Z1913⟩,⟨Z3018,Z6678,Z3018,Z3018⟩,⟨Z3883,Z7235,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4318 u87 87),Z7578,(R Z87 u68 68)⟩,⟨Z1236,Z5027,Z1236,Z1236⟩,⟨(R u42 Z2246 42),Z5831,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3221,(R (R Z6847 u58 58) u68 68),Z3221,Z3221⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4542 u96 96) u120 120),(R Z7732 u58 58),(R u65 Z434 65)⟩,⟨Z1410,(R Z5162 u120 120),Z1410,Z1410⟩,⟨(R u113 Z2540 113),Z6150,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3465,Z6999,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z632 15),(R Z4746 u72 72),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5531 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2755,Z6458,Z2755,Z2755⟩,⟨Z3716,Z7128,Z3716,Z3716⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4891 u72 72) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u110 Z1955 110),(R Z5684 u120 120),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z3068,(R Z6719 u68 68),Z3068,Z3068⟩,⟨(R (R Z4008 u72 72) u96 96),Z7260,(R (R Z4008 u72 72) u96 96),(R (R Z4008 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4379 u90 90) u96 96),Z7634,(R (R Z165 u20 20) u36 36)⟩,⟨Z1277,(R Z5090 u87 87),Z1277,Z1277⟩,⟨(R Z2318 u46 46),(R Z5962 u68 68),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3249 127),Z6890,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z486,(R Z4584 u36 36),(R Z7775 u58 58),Z486⟩,⟨Z1470,(R (R Z5430 u87 87) u90 90),Z1470,Z1470⟩,⟨(R u113 Z2576 113),Z6203,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3540,Z7034,Z3540,Z3540⟩⟩,⟨⟨Z692,(R (R Z4801 u72 72) u87 87),Z692,Z692⟩,⟨(R Z1787 u36 36),(R Z5553 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2814 63),Z6539,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3774,Z7164,Z3774,Z3774⟩⟩,⟨⟨Z917,Z4919,Z917,Z917⟩,⟨Z2022,(R Z5723 u96 96),Z2022,Z2022⟩,⟨Z3109,(R Z6743 u68 68),Z3109,Z3109⟩,⟨Z4052,Z7322,Z4052,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4116,Z7375,(R u65 Z22 65)⟩,⟨(R Z1048 u22 22),(R Z4980 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2134 u106 106),(R Z5762 u36 36),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3152 127),(R Z6783 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z247,Z4452,Z7679,Z247⟩,⟨Z1343,Z5115,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6042,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,Z6921,Z3318,Z3318⟩⟩,⟨⟨Z562,Z4674,(R Z7848 u58 58),Z562⟩,⟨Z1512,(R Z5476 u87 87),Z1512,Z1512⟩,⟨Z2658,(R Z6290 u58 58),Z2658,Z2658⟩,⟨Z3616,(R Z7067 u58 58),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4828 u36 36) u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5599 u96 96),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u113 Z2955 113),Z6622,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3864,Z7217,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4160,(R Z7452 u58 58),(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z5011 u96 96),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2218,Z5794,Z2218,Z2218⟩,⟨(R (R Z3203 u46 46) u58 58),(R Z6827 u68 68),(R (R Z3203 u46 46) u58 58),(R (R Z3203 u46 46) u58 58)⟩⟩,⟨⟨(R u79 Z341 79),Z4506,Z7707,(R u79 Z341 79)⟩,⟨Z1390,(R (R Z5145 u96 96) u120 120),Z1390,Z1390⟩,⟨(R u113 Z2527 113),Z6102,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3378,(R Z6981 u58 58),Z3378,Z3378⟩⟩,⟨⟨Z604,(R Z4728 u120 120),Z604,Z604⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5510 u90 90) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2719 49),Z6410,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3665,Z7112,Z3665,Z3665⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4865 u36 36) u72 72) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1922,(R (R Z5653 u36 36) u96 96),Z1922,Z1922⟩,⟨(R u63 Z3025 63),(R Z6685 u58 58),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R Z3895 u72 72),Z7239,(R Z3895 u72 72),(R Z3895 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4334 u87 87),(R Z7587 u58 58),(R u1 Z100 1)⟩,⟨Z1242,(R Z5033 u120 120),Z1242,Z1242⟩,⟨(R u112 Z2274 112),Z5856,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u63 Z3232 63),(R Z6869 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4550 u96 96),Z7745,(R u65 Z446 65)⟩,⟨(R u84 Z1428 84),Z5167,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2545 49),Z6163,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3491,(R Z7008 u58 58),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4753 u72 72) u87 87),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u42 Z1730 42),(R (R Z5536 u90 90) u96 96),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R Z2775 u22 22),(R Z6491 u58 58),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3724,Z7135,Z3724,Z3724⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4902 u72 72) u120 120),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u110 Z1959 110),Z5707,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R Z3092 u58 58),(R Z6725 u68 68),(R Z3092 u58 58),(R Z3092 u58 58)⟩,⟨(R Z4016 u72 72),(R Z7271 u58 58),(R Z4016 u72 72),(R Z4016 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4402 u90 90),Z7640,(R u1 Z195 1)⟩,⟨(R Z1285 u90 90),(R Z5096 u87 87),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u110 Z2328 110),(R Z5982 u68 68),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3254 127),Z6896,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4592,Z7794,(R (R Z508 u90 90) u106 106)⟩,⟨Z1480,(R (R Z5440 u87 87) u120 120),Z1480,Z1480⟩,⟨(R u49 Z2597 49),Z6223,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3563,Z7038,Z3563,Z3563⟩⟩,⟨⟨(R Z696 u46 46),(R (R Z4808 u72 72) u87 87),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1797,(R Z5558 u90 90),Z1797,Z1797⟩,⟨(R u127 Z2849 127),Z6559,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3799,(R Z7171 u58 58),Z3799,Z3799⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z4956 u36 36) u87 87),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z5729 u96 96) u120 120),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3113,(R Z6748 u68 68),Z3113,Z3113⟩,⟨Z4074,Z7333,Z4074,Z4074⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4086,Z7343,(R u1 Z5 1)⟩,⟨(R u84 Z1000 84),(R Z4966 u90 90),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R u40 (R Z2051 u36 36) 40) u48 48),(R Z5741 u96 96),(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R u40 (R Z2051 u36 36) 40) u48 48)⟩,⟨Z3120,(R Z6755 u68 68),Z3120,Z3120⟩⟩,⟨⟨(R u1 Z213 1),(R Z4426 u96 96),Z7646,(R u1 Z213 1)⟩,⟨Z1291,(R Z5102 u90 90),Z1291,Z1291⟩,⟨(R u112 (R u110 Z2377 110) 112),(R Z6006 u68 68),(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6904,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4612 u120 120),Z7810,(R u15 Z518 15)⟩,⟨Z1495,(R (R Z5451 u87 87) u120 120),Z1495,Z1495⟩,⟨(R u113 Z2622 113),Z6242,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3589,Z7044,Z3589,Z3589⟩⟩,⟨⟨(R u110 Z707 110),(R (R Z4814 u72 72) u90 90),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1813,(R Z5572 u90 90),Z1813,Z1813⟩,⟨(R Z2881 u24 24),Z6570,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3816,Z7185,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4136 u90 90),Z7412,(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z4989,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u42 Z2151 42),(R Z5774 u36 36),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 Z3164 127),(R Z6813 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4470 u96 96),(R Z7687 u58 58),(R Z272 u22 22)⟩,⟨Z1361,(R Z5127 u96 96),Z1361,Z1361⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6063,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3325,(R Z6945 u58 58),Z3325,Z3325⟩⟩,⟨⟨Z580,Z4690,Z580,Z580⟩,⟨(R Z1525 u22 22),(R Z5487 u87 87),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6310,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3633,Z7096,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4849 u36 36) u72 72) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1893,(R Z5608 u36 36),Z1893,Z1893⟩,⟨Z3002,Z6662,Z3002,Z3002⟩,⟨Z3875,(R Z7226 u58 58),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4178 u120 120),Z7567,(R u1 Z44 1)⟩,⟨(R u86 Z1122 86),(R (R Z5018 u36 36) u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2236 u111 111),(R Z5814 u120 120),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u110 Z3213 110),(R Z6836 u68 68),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨Z406,(R Z4520 u96 96),Z7721,Z406⟩,⟨Z1397,(R Z5151 u36 36),Z1397,Z1397⟩,⟨(R u113 Z2532 113),Z6126,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3437,Z6989,Z3437,Z3437⟩⟩,⟨⟨(R Z615 u68 68),(R Z4738 u72 72),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R Z1630 u24 24),(R Z5520 u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2738 113),Z6438,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3694,Z7118,Z3694,Z3694⟩⟩,⟨⟨(R u15 Z763 15),(R Z4871 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1930,(R Z5661 u96 96),Z1930,Z1930⟩,⟨(R u127 Z3050 127),(R Z6706 u58 58),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨(R Z3978 u72 72),Z7246,(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4366 u87 87),(R Z7604 u58 58),(R u65 Z128 65)⟩,⟨Z1256,Z5045,Z1256,Z1256⟩,⟨(R u112 Z2285 112),Z5911,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u63 Z3239 63),(R (R Z6877 u58 58) u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z459,(R Z4560 u36 36),Z7760,Z459⟩,⟨Z1447,(R Z5191 u120 120),Z1447,Z1447⟩,⟨(R u113 Z2569 113),Z6182,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3500,(R Z7015 u58 58),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z659 79),(R Z4759 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1759 u106 106),(R (R Z5542 u36 36) u90 90),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u86 Z2788 86),Z6514,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3739,Z7146,Z3739,Z3739⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),Z4909,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u110 Z1970 110),(R (R (R Z5714 u36 36) u96 96) u120 120),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R Z3097 u58 58),(R Z6731 u68 68),(R Z3097 u58 58),(R Z3097 u58 58)⟩,⟨(R Z4032 u72 72),Z7285,(R Z4032 u72 72),(R Z4032 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4098,(R Z7352 u58 58),(R u1 Z11 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z4970 u90 90),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u42 Z2084 42),(R Z5752 u96 96),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3124,(R Z6762 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z227 65),Z4434,(R Z7651 u58 58),(R u65 Z227 65)⟩,⟨Z1299,(R Z5106 u90 90),Z1299,Z1299⟩,⟨(R u110 Z2384 110),(R Z6023 u68 68),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u63 Z3269 63),Z6908,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4620,Z7834,(R u79 Z543 79)⟩,⟨Z1500,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1500,Z1500⟩,⟨(R u113 Z2633 113),Z6254,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3595,(R Z7052 u58 58),Z3595,Z3595⟩⟩,⟨⟨(R u110 Z713 110),(R (R Z4818 u72 72) u90 90),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1846,(R Z5579 u90 90),Z1846,Z1846⟩,⟨(R u49 Z2932 49),Z6594,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3832,Z7190,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4146 u96 96),Z7429,(R u65 Z31 65)⟩,⟨(R u86 Z1107 86),Z5001,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2189,(R (R Z5780 u36 36) u120 120),Z2189,Z2189⟩,⟨Z3177,(R Z6818 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u86 Z292 86),Z4478,Z7694,(R u86 Z292 86)⟩,⟨Z1369,(R Z5135 u120 120),Z1369,Z1369⟩,⟨(R u49 Z2514 49),Z6082,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,Z6971,Z3352,Z3352⟩⟩,⟨⟨Z587,Z4702,Z587,Z587⟩,⟨(R u86 Z1546 86),(R (R Z5500 u87 87) u120 120),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u84 Z2689 84),Z6330,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3642,Z7104,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1900,(R Z5615 u36 36),Z1900,Z1900⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6669 u58 58),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3880,Z7230,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4186,Z7575,(R u65 Z69 65)⟩,⟨(R Z1153 u24 24),Z5023,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2241 u111 111),(R Z5825 u120 120),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u110 Z3217 110),(R Z6842 u68 68),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4532 u96 96),(R Z7726 u58 58),(R u1 Z423 1)⟩,⟨Z1404,(R Z5156 u36 36),Z1404,Z1404⟩,⟨(R u113 Z2536 113),Z6134,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3458,Z6995,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z621 15),(R Z4742 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5524 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),Z6450,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3710,Z7125,Z3710,Z3710⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4877 u72 72),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u40 Z1937 40),(R Z5671 u36 36),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u127 Z3061 127),(R Z6713 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R Z4002 u72 72),Z7254,(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨Z146,(R Z4374 u90 90),(R Z7631 u58 58),Z146⟩,⟨Z1261,Z5056,Z1261,Z1261⟩,⟨(R Z2292 u106 106),(R Z5954 u68 68),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u63 Z3244 63),Z6884,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z4578 u36 36) u120 120),(R Z7767 u58 58),(R u42 Z475 42)⟩,⟨Z1464,(R (R (R Z5420 u87 87) u90 90) u96 96),Z1464,Z1464⟩,⟨(R u113 Z2573 113),Z6194,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3521,Z7028,Z3521,Z3521⟩⟩,⟨⟨Z676,(R Z4766 u72 72),Z676,Z676⟩,⟨(R Z1763 u106 106),(R (R (R Z5548 u36 36) u90 90) u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u86 Z2799 86),(R Z6531 u58 58),(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3765,Z7160,Z3765,Z3765⟩⟩,⟨⟨(R Z889 u22 22),Z4913,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u40 Z1980 40),(R Z5719 u96 96),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z3105,(R Z6737 u68 68),Z3105,Z3105⟩,⟨(R Z4044 u72 72),(R Z7292 u58 58),(R Z4044 u72 72),(R Z4044 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4110 u120 120),(R Z7361 u58 58),(R u65 Z19 65)⟩,⟨Z1023,(R (R Z4976 u90 90) u120 120),Z1023,Z1023⟩,⟨(R Z2130 u106 106),(R (R Z5758 u36 36) u120 120),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3137 63),(R Z6768 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4446,(R Z7666 u58 58),(R u65 Z238 65)⟩,⟨(R Z1311 u58 58),(R (R Z5112 u90 90) u120 120),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u110 Z2394 110),Z6031,(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z6915,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4640 u120 120),(R Z7841 u58 58),(R u79 Z551 79)⟩,⟨Z1506,(R (R Z5468 u36 36) u87 87),Z1506,Z1506⟩,⟨Z2645,Z6274,Z2645,Z2645⟩,⟨Z3613,Z7058,Z3613,Z3613⟩⟩,⟨⟨Z718,(R (R Z4824 u72 72) u90 90),Z718,Z718⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5586 u90 90),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2947 113),Z6610,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3860,(R Z7201 u58 58),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4154,Z7444,(R u1 Z36 1)⟩,⟨(R u86 Z1112 86),(R Z5006 u96 96),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2212,(R (R Z5787 u36 36) u120 120),Z2212,Z2212⟩,⟨(R (R Z3200 u46 46) u58 58),(R Z6823 u68 68),(R (R Z3200 u46 46) u58 58),(R (R Z3200 u46 46) u58 58)⟩⟩,⟨⟨(R u15 Z308 15),Z4494,Z7702,(R u15 Z308 15)⟩,⟨Z1382,(R Z5139 u96 96),Z1382,Z1382⟩,⟨(R u49 Z2524 49),Z6095,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,Z6977,Z3372,Z3372⟩⟩,⟨⟨Z594,(R Z4722 u120 120),Z594,Z594⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5507 u87 87) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2706 49),(R Z6347 u58 58),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3651,Z7108,Z3651,Z3651⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4860 u36 36) u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1918,Z5630,Z1918,Z1918⟩,⟨(R u63 Z3019 63),Z6679,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3884,Z7236,Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z88,(R Z4322 u87 87),Z7583,Z88⟩,⟨Z1238,Z5028,Z1238,Z1238⟩,⟨Z2252,(R Z5835 u120 120),Z2252,Z2252⟩,⟨(R u110 Z3222 110),(R (R Z6855 u58 58) u68 68),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4544 u96 96) u120 120),Z7736,(R u65 Z437 65)⟩,⟨Z1413,Z5163,Z1413,Z1413⟩,⟨Z2541,Z6158,Z2541,Z2541⟩,⟨Z3467,(R Z7000 u58 58),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4748 u72 72) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5532 u36 36) u90 90) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2764,Z6462,Z2764,Z2764⟩,⟨Z3718,Z7129,Z3718,Z3718⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4892 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1956,Z5686,Z1956,Z1956⟩,⟨Z3071,(R Z6720 u68 68),Z3071,Z3071⟩,⟨(R (R Z4010 u36 36) u72 72),Z7263,(R (R Z4010 u36 36) u72 72),(R (R Z4010 u36 36) u72 72)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4384 u36 36) u90 90),Z7635,(R (R Z166 u20 20) u36 36)⟩,⟨Z1280,(R (R Z5091 u87 87) u96 96),Z1280,Z1280⟩,⟨(R Z2319 u46 46),(R Z5966 u68 68),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3250 127),Z6891,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z496,(R Z4586 u36 36),Z7785,Z496⟩,⟨Z1471,(R Z5434 u87 87),Z1471,Z1471⟩,⟨(R u113 Z2577 113),Z6210,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3553,(R Z7035 u58 58),Z3553,Z3553⟩⟩,⟨⟨(R Z693 u46 46),(R (R (R Z4802 u72 72) u87 87) u96 96),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z1788 u36 36),(R Z5554 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2815 63),Z6546,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3793,Z7165,Z3793,Z3793⟩⟩,⟨⟨Z934,Z4920,Z934,Z934⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5724 u96 96),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3110,(R Z6745 u68 68),Z3110,Z3110⟩,⟨(R Z4062 u87 87),Z7330,(R Z4062 u87 87),(R Z4062 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4118,(R Z7387 u58 58),(R u65 Z23 65)⟩,⟨(R u86 Z1057 86),(R Z4981 u36 36),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2135,(R Z5763 u36 36),Z2135,Z2135⟩,⟨(R u127 Z3153 127),(R (R Z6792 u58 58) u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z262,(R Z4458 u120 120),Z7680,Z262⟩,⟨Z1349,(R Z5116 u96 96),Z1349,Z1349⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6050,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3319,Z6922,Z3319,Z3319⟩⟩,⟨⟨Z565,Z4676,(R Z7852 u58 58),Z565⟩,⟨Z1513,(R (R Z5478 u87 87) u120 120),Z1513,Z1513⟩,⟨(R Z2669 u20 20),(R Z6291 u58 58),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3618,Z7070,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z731 15),(R Z4836 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5600 u96 96),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u113 Z2956 113),Z6623,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3866,Z7219,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4166,(R Z7467 u58 58),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5012 u36 36),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2219,Z5795,Z2219,Z2219⟩,⟨Z3208,(R (R Z6828 u58 58) u68 68),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z344 79),Z4510,Z7709,(R u79 Z344 79)⟩,⟨Z1392,(R Z5146 u96 96),Z1392,Z1392⟩,⟨(R u113 Z2528 113),Z6106,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3380,Z6982,Z3380,Z3380⟩⟩,⟨⟨Z607,Z4730,Z607,Z607⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5511 u36 36) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2727 113),Z6414,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3668,Z7113,Z3668,Z3668⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4866 u36 36) u72 72),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1924,(R Z5654 u96 96),Z1924,Z1924⟩,⟨(R u63 Z3030 63),(R Z6686 u58 58),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3923,Z7240,Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4336 u87 87),Z7589,(R u1 Z102 1)⟩,⟨Z1245,Z5034,Z1245,Z1245⟩,⟨(R u112 Z2275 112),(R Z5860 u120 120),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u63 Z3233 63),(R Z6871 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4552 u96 96),Z7746,(R u65 Z447 65)⟩,⟨(R u84 Z1429 84),(R Z5169 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2547 49),(R Z6166 u58 58),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3493,Z7010,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4754 u72 72) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1735 u36 36),(R (R Z5537 u90 90) u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2776 u22 22),Z6494,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3733,(R Z7136 u58 58),Z3733,Z3733⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4903 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1960,(R (R Z5708 u36 36) u96 96),Z1960,Z1960⟩,⟨(R Z3093 u58 58),(R Z6726 u68 68),(R Z3093 u58 58),(R Z3093 u58 58)⟩,⟨(R Z4018 u72 72),Z7278,(R Z4018 u72 72),(R Z4018 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4410 u90 90) u120 120),Z7641,(R u1 Z199 1)⟩,⟨(R Z1286 u90 90),(R Z5097 u87 87),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u110 Z2329 110),(R Z5986 u68 68),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3256 127),Z6898,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4600,(R Z7795 u58 58),(R (R Z509 u90 90) u106 106)⟩,⟨Z1490,(R Z5442 u87 87),Z1490,Z1490⟩,⟨(R u49 Z2598 49),Z6226,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3566,Z7040,Z3566,Z3566⟩⟩,⟨⟨(R Z697 u46 46),(R (R (R Z4810 u72 72) u87 87) u120 120),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1798,(R Z5560 u90 90),Z1798,Z1798⟩,⟨(R (R Z2855 u87 87) u120 120),Z6562,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3800,(R Z7172 u58 58),Z3800,Z3800⟩⟩,⟨⟨(R u84 Z951 84),(R Z4961 u87 87),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u40 Z2033 40),(R Z5730 u96 96),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z3114,(R Z6749 u68 68),Z3114,Z3114⟩,⟨Z4076,Z7335,Z4076,Z4076⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4088,Z7344,(R u1 Z7 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4967 u90 90),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R u40 (R Z2052 u36 36) 40) u48 48),(R (R Z5744 u96 96) u120 120),(R (R u40 (R Z2052 u36 36) 40) u48 48),(R (R u40 (R Z2052 u36 36) 40) u48 48)⟩,⟨Z3121,(R Z6756 u68 68),Z3121,Z3121⟩⟩,⟨⟨(R u65 Z221 65),(R Z4428 u96 96),Z7647,(R u65 Z221 65)⟩,⟨Z1293,(R Z5103 u90 90),Z1293,Z1293⟩,⟨(R u112 (R u110 Z2378 110) 112),(R Z6010 u68 68),(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,⟨(R u63 Z3265 63),Z6905,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4614,(R Z7811 u58 58),(R u15 Z519 15)⟩,⟨Z1496,(R Z5453 u87 87),Z1496,Z1496⟩,⟨(R u113 Z2623 113),Z6246,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3591,Z7048,Z3591,Z3591⟩⟩,⟨⟨Z708,(R (R (R Z4815 u72 72) u90 90) u96 96),Z708,Z708⟩,⟨Z1814,(R (R Z5574 u90 90) u120 120),Z1814,Z1814⟩,⟨Z2912,Z6578,Z2912,Z2912⟩,⟨Z3817,Z7186,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4138,(R Z7422 u58 58),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4991 u96 96),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R (R u42 Z2158 42) u46 46),(R (R Z5776 u36 36) u120 120),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R u127 Z3165 127),(R Z6815 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4472 u96 96),Z7689,(R u86 Z281 86)⟩,⟨Z1363,(R Z5128 u36 36),Z1363,Z1363⟩,⟨(R u49 Z2509 49),Z6066,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3326,Z6960,Z3326,Z3326⟩⟩,⟨⟨Z581,Z4692,Z581,Z581⟩,⟨(R u86 Z1534 86),(R Z5494 u87 87),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u84 Z2682 84),Z6314,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3635,Z7097,Z3635,Z3635⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4850 u72 72) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1894,(R Z5611 u36 36),Z1894,Z1894⟩,⟨(R Z3012 u106 106),Z6663,(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3876,Z7227,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4180 u120 120),Z7568,(R u1 Z45 1)⟩,⟨(R u86 Z1127 86),(R Z5019 u36 36),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z2237 u111 111),(R Z5815 u120 120),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3214,(R Z6837 u68 68),Z3214,Z3214⟩⟩,⟨⟨(R u1 Z414 1),(R Z4522 u96 96),(R Z7722 u58 58),(R u1 Z414 1)⟩,⟨Z1398,(R Z5152 u36 36),Z1398,Z1398⟩,⟨(R u113 Z2533 113),Z6127,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3439,Z6990,Z3439,Z3439⟩⟩,⟨⟨(R Z616 u68 68),(R Z4739 u72 72),(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R Z1631 u24 24),(R (R Z5521 u90 90) u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2739 113),Z6442,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3696,Z7119,Z3696,Z3696⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4873 u72 72) u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1931,(R Z5662 u96 96),Z1931,Z1931⟩,⟨(R u127 Z3051 127),(R Z6707 u58 58),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨(R (R Z3990 u72 72) u87 87),(R Z7247 u58 58),(R (R Z3990 u72 72) u87 87),(R (R Z3990 u72 72) u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4368 u87 87),(R Z7611 u58 58),(R u65 Z129 65)⟩,⟨Z1257,Z5049,Z1257,Z1257⟩,⟨(R u112 Z2286 112),Z5915,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u63 Z3240 63),(R Z6881 u68 68),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z462,(R Z4568 u36 36),Z7761,Z462⟩,⟨Z1452,Z5192,Z1452,Z1452⟩,⟨(R u113 Z2570 113),Z6186,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3505,Z7024,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z660 79),(R Z4760 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1760 u106 106),(R (R Z5543 u36 36) u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u86 Z2789 86),Z6522,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3741,Z7147,Z3741,Z3741⟩⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R Z4910 u96 96),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R Z1973 u104 104),(R (R Z5715 u36 36) u96 96),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3099,(R Z6732 u68 68),Z3099,Z3099⟩,⟨(R (R Z4038 u72 72) u120 120),(R Z7286 u58 58),(R (R Z4038 u72 72) u120 120),(R (R Z4038 u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4100,Z7354,(R u1 Z12 1)⟩,⟨(R u84 Z1011 84),(R Z4971 u90 90),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u42 Z2090 42),(R Z5753 u36 36),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u63 Z3125 63),(R (R Z6763 u58 58) u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4436,Z7655,(R u65 Z232 65)⟩,⟨Z1300,(R Z5107 u90 90),Z1300,Z1300⟩,⟨(R u112 (R u110 Z2388 110) 112),(R (R Z6026 u58 58) u68 68),(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,⟨(R u63 Z3271 63),Z6909,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4628,Z7835,(R u79 Z544 79)⟩,⟨Z1501,(R (R Z5462 u87 87) u96 96),Z1501,Z1501⟩,⟨(R u113 Z2634 113),Z6258,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3596,Z7055,Z3596,Z3596⟩⟩,⟨⟨(R u110 Z715 110),(R (R Z4820 u72 72) u90 90),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1847,(R Z5580 u90 90),Z1847,Z1847⟩,⟨(R u113 Z2940 113),(R Z6598 u58 58),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3854,Z7191,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4148 u96 96),(R Z7433 u58 58),(R u65 Z32 65)⟩,⟨(R u86 Z1108 86),(R (R Z5002 u36 36) u96 96),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2191,(R Z5781 u36 36),Z2191,Z2191⟩,⟨Z3192,(R Z6819 u68 68),Z3192,Z3192⟩⟩,⟨⟨(R u86 Z293 86),Z4480,Z7695,(R u86 Z293 86)⟩,⟨Z1370,Z5136,Z1370,Z1370⟩,⟨(R u49 Z2515 49),Z6083,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3353,Z6972,Z3353,Z3353⟩⟩,⟨⟨Z588,Z4704,Z588,Z588⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5501 u87 87),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u84 Z2693 84),Z6338,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3644,Z7105,Z3644,Z3644⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4857 u72 72) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1901,(R Z5616 u36 36),Z1901,Z1901⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6670 u58 58),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z3881,Z7232,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4188,Z7576,(R u65 Z70 65)⟩,⟨(R Z1154 u24 24),Z5024,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2242,Z5827,Z2242,Z2242⟩,⟨(R u110 Z3219 110),(R Z6843 u68 68),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4534 u96 96),Z7730,(R u1 Z424 1)⟩,⟨Z1406,Z5157,Z1406,Z1406⟩,⟨(R u113 Z2537 113),Z6138,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3460,Z6996,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z622 15),(R Z4743 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5526 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2750,Z6451,Z2750,Z2750⟩,⟨Z3713,Z7126,Z3713,Z3713⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z4881 u72 72),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R u40 Z1940 40),Z5674,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u127 Z3062 127),(R Z6714 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z4004 u72 72),Z7255,(R Z4004 u72 72),(R Z4004 u72 72)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4375 u90 90),(R Z7632 u58 58),(R Z162 u20 20)⟩,⟨Z1273,(R (R Z5088 u87 87) u90 90),Z1273,Z1273⟩,⟨Z2295,(R Z5955 u68 68),Z2295,Z2295⟩,⟨(R u63 Z3247 63),Z6885,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z4580 u36 36) u120 120),(R Z7768 u58 58),(R u42 Z478 42)⟩,⟨Z1465,(R (R (R Z5421 u36 36) u87 87) u90 90),Z1465,Z1465⟩,⟨(R u113 Z2574 113),Z6198,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3524,Z7029,Z3524,Z3524⟩⟩,⟨⟨Z683,(R Z4767 u72 72),Z683,Z683⟩,⟨Z1765,(R (R Z5550 u36 36) u90 90),Z1765,Z1765⟩,⟨(R Z2800 u120 120),Z6534,(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3767,Z7161,Z3767,Z3767⟩⟩,⟨⟨(R u86 (R u84 Z902 84) 86),Z4915,(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨Z2015,(R Z5720 u96 96),Z2015,Z2015⟩,⟨Z3107,(R Z6738 u68 68),Z3107,Z3107⟩,⟨(R Z4046 u72 72),(R Z7306 u58 58),(R Z4046 u72 72),(R Z4046 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4112 u120 120),Z7365,(R u65 Z20 65)⟩,⟨Z1038,(R Z4977 u90 90),Z1038,Z1038⟩,⟨(R Z2131 u106 106),(R Z5759 u36 36),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3140 63),(R Z6781 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4448,Z7673,(R u65 Z239 65)⟩,⟨(R Z1314 u58 58),(R Z5113 u90 90),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R u110 (R Z2399 u106 106) 110),Z6034,(R u110 (R Z2399 u106 106) 110),(R u110 (R Z2399 u106 106) 110)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z6916 u58 58),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4646,(R Z7842 u58 58),(R u79 Z555 79)⟩,⟨Z1507,(R (R Z5472 u36 36) u87 87),Z1507,Z1507⟩,⟨Z2647,Z6282,Z2647,Z2647⟩,⟨Z3614,Z7060,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4825 u72 72) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5589,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u113 Z2952 113),Z6618,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3861,Z7215,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4156,Z7447,(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1113 86) 88),(R (R Z5009 u96 96) u120 120),(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨Z2214,(R Z5788 u36 36),Z2214,Z2214⟩,⟨(R Z3201 u46 46),(R Z6824 u68 68),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4502 u120 120),Z7703,(R u15 Z309 15)⟩,⟨Z1388,(R Z5140 u96 96),Z1388,Z1388⟩,⟨(R u113 Z2525 113),(R Z6098 u58 58),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3373,Z6979,Z3373,Z3373⟩⟩,⟨⟨Z595,(R Z4724 u120 120),Z595,Z595⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5508 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2707 49),Z6406,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3661,Z7109,Z3661,Z3661⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4862 u36 36) u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1919,(R Z5650 u120 120),Z1919,Z1919⟩,⟨(R u63 Z3023 63),Z6682,(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3885,(R Z7237 u58 58),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4326 u87 87) u96 96),Z7585,(R u1 Z91 1)⟩,⟨Z1239,Z5030,Z1239,Z1239⟩,⟨(R u42 Z2258 42),(R Z5836 u120 120),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u110 Z3223 110),(R Z6861 u68 68),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4546 u96 96),(R Z7740 u58 58),(R u65 Z440 65)⟩,⟨(R Z1415 u20 20),Z5164,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u49 Z2542 49),Z6159,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3488,Z7006,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z645 79),(R Z4749 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5533 u90 90) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2767,Z6482,Z2767,Z2767⟩,⟨Z3719,Z7132,Z3719,Z3719⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4893 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1957,Z5700,Z1957,Z1957⟩,⟨Z3079,(R Z6721 u68 68),Z3079,Z3079⟩,⟨(R (R Z4012 u36 36) u72 72),(R Z7264 u58 58),(R (R Z4012 u36 36) u72 72),(R (R Z4012 u36 36) u72 72)⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4386 u90 90),Z7637,(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1282 u90 90),(R (R Z5092 u36 36) u87 87),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u110 Z2326 110),(R Z5970 u68 68),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3252 127),Z6893,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4588 u36 36),(R Z7786 u58 58),(R Z506 u90 90)⟩,⟨Z1478,(R Z5437 u87 87),Z1478,Z1478⟩,⟨Z2593,Z6214,Z2593,Z2593⟩,⟨Z3555,(R Z7036 u58 58),Z3555,Z3555⟩⟩,⟨⟨(R Z694 u46 46),(R (R (R Z4803 u36 36) u72 72) u87 87),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1789 u36 36),(R (R Z5556 u90 90) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2826 63),Z6551,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3794,(R Z7166 u58 58),Z3794,Z3794⟩⟩,⟨⟨Z935,(R (R Z4952 u87 87) u90 90),Z935,Z935⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5726 u96 96),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z3111,(R Z6746 u68 68),Z3111,Z3111⟩,⟨Z4070,(R Z7331 u58 58),Z4070,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4120,(R Z7391 u58 58),(R u65 Z24 65)⟩,⟨(R u86 Z1058 86),Z4982,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u42 Z2138 42),(R (R Z5765 u36 36) u120 120),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z3154 127),(R Z6806 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4462,(R Z7681 u58 58),(R Z268 u22 22)⟩,⟨Z1350,(R Z5117 u36 36),Z1350,Z1350⟩,⟨(R u112 (R u110 Z2492 110) 112),Z6054,(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,⟨Z3320,(R Z6931 u58 58),Z3320,Z3320⟩⟩,⟨⟨Z567,(R Z4682 u120 120),Z567,Z567⟩,⟨Z1516,(R Z5479 u87 87),Z1516,Z1516⟩,⟨(R (R Z2670 u20 20) u36 36),Z6298,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3619,Z7071,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4838 u72 72) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,(R (R Z5605 u96 96) u120 120),Z1871,Z1871⟩,⟨(R u113 Z2958 113),(R Z6626 u58 58),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3868,Z7222,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4168,(R Z7478 u58 58),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z5013 u36 36),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2223,Z5802,Z2223,Z2223⟩,⟨(R u110 Z3209 110),(R Z6829 u68 68),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4512,Z7710,(R (R Z349 u72 72) u87 87)⟩,⟨Z1393,(R Z5147 u96 96),Z1393,Z1393⟩,⟨(R u113 Z2529 113),Z6110,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3417,Z6984,Z3417,Z3417⟩⟩,⟨⟨(R Z612 u68 68),Z4732,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R Z1627 u24 24),(R Z5512 u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2731 113),Z6418,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3689,Z7115,Z3689,Z3689⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4867 u36 36) u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z1925 40),(R Z5655 u96 96),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u63 Z3037 63),(R Z6687 u58 58),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R Z3931 u96 96),Z7242,(R Z3931 u96 96),(R Z3931 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4350 u87 87),Z7592,(R u1 Z104 1)⟩,⟨Z1247,Z5035,Z1247,Z1247⟩,⟨Z2276,(R Z5861 u120 120),Z2276,Z2276⟩,⟨(R u63 Z3235 63),(R Z6872 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4553 u36 36),(R Z7747 u58 58),(R u65 Z449 65)⟩,⟨Z1430,Z5178,Z1430,Z1430⟩,⟨(R u49 Z2548 49),(R Z6167 u58 58),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3495,Z7011,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z656 79),(R Z4756 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1751,(R (R (R Z5539 u90 90) u96 96) u120 120),Z1751,Z1751⟩,⟨(R Z2777 u22 22),Z6498,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3735,Z7139,Z3735,Z3735⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4906 u87 87),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u110 Z1967 110),(R (R Z5709 u36 36) u96 96),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R Z3094 u58 58),(R Z6728 u68 68),(R Z3094 u58 58),(R Z3094 u58 58)⟩,⟨(R Z4020 u72 72),Z7280,(R Z4020 u72 72),(R Z4020 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4411 u90 90) u120 120),(R Z7642 u58 58),(R u1 Z200 1)⟩,⟨Z1287,(R (R Z5099 u87 87) u120 120),Z1287,Z1287⟩,⟨(R u110 Z2330 110),(R Z5990 u68 68),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3257 127),Z6899,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4602,(R Z7796 u58 58),(R (R Z510 u90 90) u106 106)⟩,⟨Z1491,(R (R Z5443 u87 87) u96 96),Z1491,Z1491⟩,⟨(R u49 Z2609 49),(R Z6230 u58 58),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3572,Z7041,Z3572,Z3572⟩⟩,⟨⟨Z702,(R (R Z4811 u72 72) u87 87),Z702,Z702⟩,⟨Z1799,(R Z5561 u90 90),Z1799,Z1799⟩,⟨(R u40 Z2862 40),Z6563,(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3810,Z7177,Z3810,Z3810⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z4963 u87 87) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u40 Z2034 40),(R Z5731 u96 96),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z3116,(R Z6752 u68 68),Z3116,Z3116⟩,⟨(R Z4078 u96 96),Z7338,(R Z4078 u96 96),(R Z4078 u96 96)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32910 ok32910)
