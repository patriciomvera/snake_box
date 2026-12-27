import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s31798 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 108864805060676) (lf 57349)) (node (lf 778263) (lf 113260637323342) (lf 778263) (lf 778263)) (node (lf 129207314800843) (lf 136347495825460) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722712141) (lf 6936777489418304241676) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1122439) (lf 112163272884259) (lf 1122439) (lf 1122439)) (node (lf 10994736874783047434250) (lf 138546786975760) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1089990970954113218) (lf 860285394758287372) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1693423836756508728) (lf 7305757411287486660628) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 12013707411) (lf 107212853067804) (lf 12013707411) (lf 12013707411)) (node (lf 11437512781245968695318) (lf 918817894384107544) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 53332555816989) (lf 891817741525762098) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056415) (lf 118760812396580) (lf 2056415) (lf 2056415))) (node (node (lf 119309428072601) (lf 119857706909748) (lf 119309428072601) (lf 119309428072601)) (node (lf 12685107357) (lf 1116992771199516718) (lf 12685107357) (lf 12685107357)) (node (lf 1990891) (lf 7231754255613330292744) (lf 1990891) (lf 1990891)) (node (lf 3260709) (lf 8117450195821876772914) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597575) (lf 3162467) (lf 127556503011396) (lf 1597575)) (node (lf 1318945) (lf 1008926176385433690) (lf 1318945) (lf 1318945)) (node (lf 59928551661581) (lf 9150503897146556252218) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584210991) (lf 8117450174931155845132) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 10939121680) (lf 13624254603) (lf 13624254603)) (node (lf 1360112928808026126) (lf 1116994970222805008) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 12618104422856248672278) (lf 846758100181942292) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255332411) (lf 990910675210174484) (lf 8255332411) (lf 8255332411))) (node (node (lf 86321931657349) (lf 89620667564060) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772813337) (lf 927827290380156956) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718491165) (lf 14966816828) (lf 68725718491165) (lf 68725718491165)) (node (lf 8657969249) (lf 15838576676) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361555) (lf 918834390481076278) (lf 10537361555) (lf 10537361555)) (node (lf 581699) (lf 963883575726948398) (lf 581699) (lf 581699)) (node (lf 129757943210180) (lf 6936741458422261956616) (lf 129757943210180) (lf 129757943210180)) (node (lf 3457327) (lf 7453367412465659838520) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630683653) (lf 3408241) (lf 120959835799626) (lf 4630683653)) (node (lf 303139) (lf 138551552344176) (lf 303139) (lf 303139)) (node (lf 14832738445) (lf 9150593980134220103758) (lf 14832738445) (lf 14832738445)) (node (lf 16577880275) (lf 8707854071681992327180) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537246853) (lf 123156241842192) (lf 10537246853) (lf 10537246853)) (node (lf 92487031319406406267060242) (lf 7600761203478323494936) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 14564384921) (lf 103360468844580) (lf 14564384921) (lf 14564384921)) (node (lf 14020102025499227553852) (lf 909820588183601188) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10268893331) (lf 112163272884270) (lf 10268893331) (lf 10268893331)) (node (lf 33539064487979) (lf 9297978754052024352796) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 13289119814) (lf 794719) (lf 794719)) (node (lf 3482023) (lf 1044953871946678310) (lf 3482023) (lf 3482023))) (node (node (lf 85835946946058649289785356) (lf 927843788759089210) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12027736550504384708614) (lf 918834384642424884) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266164902) (lf 107761266884616) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 8707854095871248138296) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 127558113624156) (lf 10134560903)) (node (lf 10847144912192639614982) (lf 85764994203664) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893165199) (lf 860268901815189512) (lf 13893165199) (lf 13893165199)) (node (lf 16712130791) (lf 1062930883167944724) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143082815497) (lf 918823944382414872) (lf 18143082815497) (lf 18143082815497)) (node (lf 33538930286629) (lf 927825091356950552) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003542139091) (lf 1564708) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056891) (lf 118759872757796) (lf 1056891) (lf 1056891))) (node (node (lf 10330428900450345598996) (lf 136352529055790) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9224227824150620029098) (lf 9150593952646429409308) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248821465) (lf 1769663) (lf 17248821465) (lf 17248821465)) (node (lf 3277077) (lf 8117450191423830261802) (lf 3277077) (lf 3277077))) (node (node (lf 121506572181645) (lf 963882483530252364) (lf 121506572181645) (lf 121506572181645)) (node (lf 1908933) (lf 1117004865827602484) (lf 1908933) (lf 1908933)) (node (lf 7315742795) (lf 8559955859918876213260) (lf 7315742795) (lf 7315742795)) (node (lf 3293511) (lf 8560199080687033729084) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 90119) (lf 3391835) (lf 8707773037675025088580) (lf 90119)) (node (lf 1319055) (lf 1135020368882270286) (lf 1319055) (lf 1319055)) (node (lf 8634004080183119200394) (lf 7896125297933001785398) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016824881924623630630988) (lf 7453313345080875483148) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1253513) (lf 119859854393379) (lf 1253513) (lf 1253513)) (node (lf 1053944578863022218) (lf 113254932578320) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929206034056095482002) (lf 909832137485139980) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410315186392) (lf 8117414150532183326740) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12013756563) (lf 837759151358033948) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 963853890657894424) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605901) (lf 990896933328093234) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023615) (lf 13556596772) (lf 2023615) (lf 2023615))) (node (node (lf 7969822186296669536392) (lf 123151745310772) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 138551150198940) (lf 963872580610506798) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990819) (lf 8707493781512778776584) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 8117477217419641045042) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3342691) (lf 1044953874094161990) (lf 1335443)) (node (lf 6509830173) (lf 1117012567442522202) (lf 6509830173) (lf 6509830173)) (node (lf 13758980293) (lf 9298140900131284402234) (lf 13758980293) (lf 13758980293)) (node (lf 131407344877774) (lf 108861046964236) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 13624369291) (lf 100066497314832) (lf 13624369291) (lf 13624369291)) (node (lf 11142328842320922066958) (lf 1117004865827602448) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 135804116164807) (lf 945860935041040404) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599019) (lf 8707908119275567382548) (lf 16980599019) (lf 16980599019))) (node (node (lf 83572884127876) (lf 1134996726765027356) (lf 83572884127876) (lf 83572884127876)) (node (lf 66524279136281) (lf 1116978477548290076) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766861) (lf 945863686705791044) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249050849) (lf 972878685722312742) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550627475) (lf 981884785264377910) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 1008923970718318638) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 97865662087176) (lf 7047274535) (lf 7047274535)) (node (lf 3195187) (lf 8707746009480191049784) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13221568645) (lf 3539313) (lf 1062968273408983122) (lf 13221568645)) (node (lf 1368227) (lf 83565970915344) (lf 1368227) (lf 1368227)) (node (lf 130305886822541) (lf 1008926170815397978) (lf 130305886822541) (lf 130305886822541)) (node (lf 16309182643) (lf 129751768203276) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171471) (lf 136350381572112) (lf 1171471) (lf 1171471)) (node (lf 133603213598867) (lf 83566373748760) (lf 133603213598867) (lf 133603213598867)) (node (lf 136904298930329) (lf 108864469516324) (lf 136904298930329) (lf 136904298930329)) (node (lf 14020102025498287898684) (lf 846774590507466788) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 12282159251) (lf 117660831105070) (lf 12282159251) (lf 12282159251)) (node (lf 67623924949035) (lf 9297996768450533867548) (lf 67623924949035) (lf 67623924949035)) (node (lf 1843423) (lf 990902981514461258) (lf 1843423) (lf 1843423)) (node (lf 3227913) (lf 97867943788586) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663780156267462668) (lf 981886984287633466) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13893165191) (lf 1135007169977434164) (lf 13893165191) (lf 13893165191)) (node (lf 1621357445551800420) (lf 111059801817096) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3473729) (lf 7305793462074738245692) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208417415) (lf 3359103) (lf 11208417415) (lf 11208417415)) (node (lf 1515687) (lf 927827290380009488) (lf 1515687) (lf 1515687)) (node (lf 1695949) (lf 860285394489851912) (lf 1695949) (lf 1695949)) (node (lf 16577880247) (lf 91269397528596) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224996691971784712) (lf 963859940656201752) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 93089501971846011145191444) (lf 83570400329752) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 138003407855819) (lf 12819152934) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007727) (lf 891820483057057828) (lf 1007727) (lf 1007727))) (node (node (lf 101715094462613) (lf 100066497314868) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548349) (lf 112155286732846) (lf 1548349) (lf 1548349)) (node (lf 827459) (lf 14764728412) (lf 827459) (lf 827459)) (node (lf 3375389) (lf 120957688315946) (lf 3375389) (lf 3375389))) (node (node (lf 8117288054694580748428) (lf 1008918479804039244) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1908953) (lf 1117005965339246644) (lf 1908953) (lf 1908953)) (node (lf 16040960235) (lf 882782497342259212) (lf 16040960235) (lf 16040960235)) (node (lf 3293515) (lf 8560235109484052758588) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 115461874925636) (lf 1106053)) (node (lf 1269903) (lf 1008923977362178134) (lf 1269903) (lf 1269903)) (node (lf 51132458688581) (lf 8265123229802647207990) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726093) (lf 7231970430594467725324) (lf 15906726093) (lf 15906726093))) (node (node (lf 2885787659) (lf 10939662403) (lf 2885787659) (lf 2885787659)) (node (lf 15906201741) (lf 7516618768) (lf 15906201741) (lf 15906201741)) (node (lf 6241689621) (lf 1044940126306500620) (lf 6241689621) (lf 6241689621)) (node (lf 9445854497302006923448) (lf 972885281584218132) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 29139004465171) (lf 918841536836894748) (lf 29139004465171) (lf 29139004465171)) (node (lf 135801968320663) (lf 9150593950447406153752) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389402717) (lf 14966734898) (lf 8389402717) (lf 8389402717)) (node (lf 2105473) (lf 127557845188644) (lf 2105473) (lf 2105473))) (node (node (lf 1946378259) (lf 136347495333923) (lf 1946378259) (lf 1946378259)) (node (lf 8657543225) (lf 1116994970222805038) (lf 8657543225) (lf 8657543225)) (node (lf 7047258181) (lf 7231790284410349322248) (lf 7047258181) (lf 7047258181)) (node (lf 3162411) (lf 120958225186866) (lf 3162411) (lf 3162411)))) (node (node (node (lf 872488965) (lf 3342697) (lf 129755660517446) (lf 872488965)) (node (lf 270353) (lf 123158389456992) (lf 270353) (lf 270353)) (node (lf 121509793849541) (lf 8265123241897275113548) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657395039200723052) (lf 111060070252556) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 15944059559947) (lf 112161125400592) (lf 15944059559947) (lf 15944059559947)) (node (lf 63225610018867) (lf 1008926169741606928) (lf 63225610018867) (lf 63225610018867)) (node (lf 8191327264458147414166) (lf 1062972117538930708) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846315707) (lf 846767993437601828) (lf 16846315707) (lf 16846315707))) (node (node (lf 1677910035) (lf 4496719918) (lf 1677910035) (lf 1677910035)) (node (lf 8120639513) (lf 918820090991247388) (lf 8120639513) (lf 8120639513)) (node (lf 123709890863261) (lf 1062957277017636932) (lf 123709890863261) (lf 123709890863261)) (node (lf 3187075) (lf 8707709970787567370278) (lf 3187075) (lf 3187075))) (node (node (lf 14698373275) (lf 100066497790006) (lf 14698373275) (lf 14698373275)) (node (lf 5167947781) (lf 1135026961187029038) (lf 5167947781) (lf 5167947781)) (node (lf 16040927463) (lf 972880882732335112) (lf 16040927463) (lf 16040927463)) (node (lf 3359031) (lf 972888582535069752) (lf 3359031) (lf 3359031)))) (node (node (node (lf 882786900221427845) (lf 3449251) (lf 127557442535506) (lf 882786900221427845)) (node (lf 1315106070263537698) (lf 918817891967762448) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 43435743043599) (lf 1135030259722092640) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121147495) (lf 828743699055018004) (lf 8121147495) (lf 8121147495))) (node (node (lf 5301739535) (lf 878287699444989976) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376418857106) (lf 981868287690653720) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133398278219) (lf 14497079332) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224522429) (lf 882806686598234148) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14429905047) (lf 123156241842222) (lf 14429905047) (lf 14429905047)) (node (lf 11585104750433446215706) (lf 8265060165114212745244) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1843297) (lf 14966931530) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 8707691958588081111082) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230805) (lf 102265521045562) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466157489704943750) (lf 102262098051124) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016103) (lf 14496628744) (lf 16712016103) (lf 16712016103)) (node (lf 3178821) (lf 8560172059089269456956) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (node (lf 15637733513) (lf 100059182383120) (lf 15637733513) (lf 15637733513)) (node (lf 15034073292) (lf 118760074706952) (lf 15034073292) (lf 15034073292)) (node (lf 9150697582724241866934) (lf 972875385979420692) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422724115) (lf 1008913529116033048) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 8264961083723387158552) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 882810541734133802) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14093889000144529899614) (lf 1044942872669356068) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 119309428007063) (lf 107214866432052) (lf 119309428007063) (lf 119309428007063)) (node (lf 33539064504349) (lf 123151745187886) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892581) (lf 15570108511) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 8707691962986127622194) (lf 3522845) (lf 3522845))) (node (node (lf 8117414157133615890572) (lf 1117004870861127756) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1663051) (lf 1135024762163740724) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 990868890009763852) (lf 16040943819) (lf 16040943819)) (node (lf 3408207) (lf 1062968271932588092) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 8560280149878373056580) (lf 1597573)) (node (lf 1564823) (lf 1117010368419266646) (lf 1564823) (lf 1564823)) (node (lf 51132458688525) (lf 9298276005921082507318) (lf 51132458688525) (lf 51132458688525)) (node (lf 1135037413930598604) (lf 8707709956493916209164) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5033517067) (lf 83567380201488) (lf 5033517067) (lf 5033517067)) (node (lf 15906349197) (lf 963870381587218448) (lf 15906349197) (lf 15906349197)) (node (lf 1761367) (lf 14966423564) (lf 1761367) (lf 1761367)) (node (lf 8389615723) (lf 8117477200926966628372) (lf 8389615723) (lf 8389615723))) (node (node (lf 3556974613) (lf 981874339434151964) (lf 3556974613) (lf 3556974613)) (node (lf 9076653869361651826838) (lf 85765397004316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057693) (lf 14966784056) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056893) (lf 1062970465587003428) (lf 1056893) (lf 1056893))) (node (node (lf 6107127827) (lf 138546787147828) (lf 6107127827) (lf 6107127827)) (node (lf 175930450870304) (lf 1008918473160097838) (lf 175930450870304) (lf 175930450870304)) (node (lf 6778560549) (lf 945830694041714696) (lf 6778560549) (lf 6778560549)) (node (lf 3309867) (lf 972880885953560632) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3309933) (lf 990910678834053194) (lf 1409392645)) (node (lf 15100813469) (lf 1135030264486920288) (lf 15100813469) (lf 15100813469)) (node (lf 14832738501) (lf 9298167931624653324364) (lf 14832738501) (lf 14832738501)) (node (lf 7986896979) (lf 990910674673303564) (lf 7986896979) (lf 7986896979))) (node (node (lf 42333143965709) (lf 117658683621392) (lf 42333143965709) (lf 42333143965709)) (node (lf 63225878470707) (lf 702645107840745496) (lf 63225878470707) (lf 63225878470707)) (node (lf 15101272279) (lf 122606955348004) (lf 15101272279) (lf 15101272279)) (node (lf 2072701) (lf 11140382756) (lf 2072701) (lf 2072701))) (node (node (lf 3691175955) (lf 102265520603182) (lf 3691175955) (lf 3691175955)) (node (lf 136901614297241) (lf 85769423585308) (lf 136901614297241) (lf 136901614297241)) (node (lf 1008927827197264028) (lf 14966882372) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3293443) (lf 8117459196424061763622) (lf 3293443) (lf 3293443))) (node (node (lf 51129237069837) (lf 1135007172595253302) (lf 51129237069837) (lf 51129237069837)) (node (lf 1026932878448541828) (lf 136347495825454) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911015) (lf 7453367386077380771848) (lf 16040911015) (lf 16040911015)) (node (lf 3359035) (lf 972892980581646392) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 1062977069904658536) (lf 4764803079)) (node (lf 1368103) (lf 1008889885857349648) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 105015709261880) (lf 13893198023) (lf 13893198023)) (node (lf 7986896951) (lf 909808493555646484) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892706443) (lf 819744752580083736) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579221) (lf 1134990677302951960) (lf 31339638579221) (lf 31339638579221)) (node (lf 104575551798932480008470554) (lf 127556167467044) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153060609606779068) (lf 1062950674377408548) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 31337759301641) (lf 13087146030) (lf 31337759301641) (lf 31337759301641)) (node (lf 102816351084699) (lf 7896134290838605381660) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585337444088922144) (lf 14966997074) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3408145) (lf 8560136020396645777450) (lf 3408145) (lf 3408145))) (node (node (lf 103914654638229) (lf 1135009371618508858) (lf 103914654638229) (lf 103914654638229)) (node (lf 1908935) (lf 963882476215304244) (lf 1908935) (lf 1908935)) (node (lf 16712016101) (lf 666609713080860684) (lf 16712016101) (lf 16712016101)) (node (lf 3342661) (lf 972886383780216892) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1188959098322862084) (lf 107212852977692) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 127555698213000) (lf 119852807602192) (lf 127555698213000) (lf 127555698213000)) (node (lf 5839151123) (lf 12818907144) (lf 5839151123) (lf 5839151123)) (node (lf 13872528070710259417144) (lf 972878684514353172) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570256915) (lf 1116999920173121560) (lf 5570256915) (lf 5570256915)) (node (lf 30239992635415) (lf 9297996766251510611992) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 12819185706) (lf 1810525) (lf 1810525)) (node (lf 2105567) (lf 945864778902454308) (lf 2105567) (lf 2105567))) (node (node (lf 101715094446217) (lf 112163272884276) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107765) (lf 918834384642424878) (lf 8389107765) (lf 8389107765)) (node (lf 1876131) (lf 15839518828) (lf 1876131) (lf 1876131)) (node (lf 3522847) (lf 8707709977384637136946) (lf 3522847) (lf 3522847))) (node (node (lf 221207) (lf 981897979403911246) (lf 221207) (lf 221207)) (node (lf 99740291233316286277107722) (lf 1135026961187029044) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15772246187) (lf 6936723446222775697420) (lf 15772246187) (lf 15772246187)) (node (lf 3391829) (lf 120958896275516) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90117) (lf 3490135) (lf 7748542345840383574084) (lf 90117)) (node (lf 10551960966120767406094) (lf 113262784806990) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 120410416439435) (lf 138546787516468) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930661) (lf 97865930522636) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10268778629) (lf 112161125400643) (lf 10268778629) (lf 10268778629)) (node (lf 10994736881380117200906) (lf 100059182432272) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 981902380672499858) (lf 882810539720867852) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905775325369) (lf 7453331363877431509012) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161191059) (lf 89620667072540) (lf 14161191059) (lf 14161191059)) (node (lf 11437512781245968597014) (lf 9150503878454858579992) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 6241869901) (lf 909832140035276850) (lf 6241869901) (lf 6241869901)) (node (lf 2056383) (lf 990902974870536228) (lf 2056383) (lf 2056383))) (node (node (lf 6789122479188201341064) (lf 119859854393396) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16980091067) (lf 1135007169977434158) (lf 16980091067) (lf 16980091067)) (node (lf 1925315) (lf 7453115184498247565320) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 8560172053591711318066) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3195235) (lf 129755526299716) (lf 1204363)) (node (lf 2214830105) (lf 119857707090010) (lf 2214830105) (lf 2214830105)) (node (lf 59929625468941) (lf 9298077849736501100602) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449731119) (lf 8560172032700990390284) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 13086605328) (lf 11476787339) (lf 11476787339)) (node (lf 1360147563759878182) (lf 963882476215304208) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 12618104422856248573974) (lf 882810540257738772) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255266875) (lf 1062968269248233492) (lf 8255266875) (lf 8255266875))) (node (node (lf 702645114753925252) (lf 107212853608476) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524279136309) (lf 981870486713909276) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709890977997) (lf 891820491177246788) (lf 123709890977997) (lf 123709890977997)) (node (lf 1056881) (lf 6936741474914936373286) (lf 1056881) (lf 1056881))) (node (node (lf 10537361547) (lf 918841538581725238) (lf 10537361547) (lf 10537361547)) (node (lf 614467) (lf 1008919572671741998) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 6936777487219280986120) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 972885284000137272) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 127556905664586) (lf 4630814725)) (node (lf 319523) (lf 1135043456478969976) (lf 319523) (lf 319523)) (node (lf 15906480269) (lf 9298276019115222040654) (lf 15906480269) (lf 15906480269)) (node (lf 16577880243) (lf 120955675049996) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758472325) (lf 123158389325840) (lf 13758472325) (lf 13758472325)) (node (lf 102816619585683) (lf 8264843990133075312664) (lf 102816619585683) (lf 102816619585683)) (node (lf 136903762043033) (lf 122608163455012) (lf 136903762043033) (lf 136903762043033)) (node (lf 14020102025499227422780) (lf 118758664650788) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10268893319) (lf 113260637044782) (lf 10268893319) (lf 10268893319)) (node (lf 33539064422427) (lf 7527109337371195686940) (lf 33539064422427) (lf 33539064422427)) (node (lf 778331) (lf 13288333382) (lf 778331) (lf 778331)) (node (lf 3383707) (lf 14496874534) (lf 3383707) (lf 3383707))) (node (node (lf 85837127537679366701088780) (lf 927848738104918074) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98531217821735768159698950) (lf 1008906378532012084) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 972886380290555912) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 120958627840056) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208302727) (lf 3441021) (lf 129757136912476) (lf 11208302727)) (node (lf 12282290311) (lf 85765396856848) (lf 12282290311) (lf 12282290311)) (node (lf 16040714383) (lf 1004384089891045384) (lf 16040714383) (lf 16040714383)) (node (lf 16712130775) (lf 9932406804) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035172900632860393480) (lf 918817891968114712) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33538930286613) (lf 963853888912785432) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733439131) (lf 778276) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056887) (lf 990895278289027108) (lf 1056887) (lf 1056887))) (node (node (lf 10330428896601853558792) (lf 138546786975779) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227824150620029082) (lf 9298167905236374257692) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272225) (lf 1827032) (lf 15101272225) (lf 15101272225)) (node (lf 3293461) (lf 107763548586026) (lf 3293461) (lf 3293461))) (node (node (lf 121508719730837) (lf 981896879892283468) (lf 121508719730837) (lf 121508719730837)) (node (lf 1613961) (lf 1135019264605519924) (lf 1613961) (lf 1613961)) (node (lf 7315742763) (lf 81373255860236) (lf 7315742763) (lf 7315742763)) (node (lf 3342663) (lf 8707773033276978577468) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548871) (lf 3440987) (lf 111063828348996) (lf 548871)) (node (lf 1564833) (lf 981902377450422358) (lf 1564833) (lf 1564833)) (node (lf 8634058123378647646346) (lf 918834387058524214) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13429734148749317144652) (lf 8117396131735627300876) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1138699) (lf 119857706909763) (lf 1138699) (lf 1138699)) (node (lf 1548459) (lf 117653515960336) (lf 1548459) (lf 1548459)) (node (lf 6241804357) (lf 1004418175020449804) (lf 6241804357) (lf 6241804357)) (node (lf 1153058410315186360) (lf 8560136008302017871892) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161240211) (lf 918820090991108124) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669463) (lf 8265123213309972791320) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398229021) (lf 1044940128856637490) (lf 51133398229021) (lf 51133398229021)) (node (lf 1958111) (lf 118761349333028) (lf 1958111) (lf 1958111))) (node (node (lf 7969822190145161576584) (lf 123158389325876) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564859) (lf 981886979388424238) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 76974940848136) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227943) (lf 111062620389426) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 3178857) (lf 1062968272603676742) (lf 1597587)) (node (lf 2214797329) (lf 1135026963804553306) (lf 2214797329) (lf 2214797329)) (node (lf 14832738507) (lf 9298167921729048674362) (lf 14832738507) (lf 14832738507)) (node (lf 62129856946281) (lf 972888579582279692) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624500363) (lf 107214597963792) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 1135019264605519888) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 122610043224084) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599003) (lf 127553281785876) (lf 16980599003) (lf 16980599003))) (node (node (lf 85771907383428) (lf 1135014318951071772) (lf 85771907383428) (lf 85771907383428)) (node (lf 3825639449) (lf 1134992876326207516) (lf 3825639449) (lf 3825639449)) (node (lf 121510733389981) (lf 122610043617348) (lf 121510733389981) (lf 121510733389981)) (node (lf 17249018081) (lf 101166210285606) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698111123) (lf 981891933365026870) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 117655261069358) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 972878683709046792) (lf 7986798663) (lf 7986798663)) (node (lf 3227955) (lf 107764488110136) (lf 3227955) (lf 3227955)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 14497235026) (lf 10000375941)) (node (lf 1400995) (lf 83566373568528) (lf 1400995) (lf 1400995)) (node (lf 8707854107422429315212) (lf 9298167939321234718810) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1126035163082014898) (lf 747678904554389524) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1140973579) (lf 136352529055760) (lf 1140973579) (lf 1140973579)) (node (lf 837769598262853778) (lf 837753097467314200) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711884953) (lf 111063492804644) (lf 16711884953) (lf 16711884953)) (node (lf 139105067180253) (lf 882803388063301668) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429642899) (lf 119857706909742) (lf 14429642899) (lf 14429642899)) (node (lf 67623924883483) (lf 7600977378459460927516) (lf 67623924883483) (lf 67623924883483)) (node (lf 1827035) (lf 1044946177043005514) (lf 1827035) (lf 1827035)) (node (lf 3293449) (lf 6936804527508742930474) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663781805736230924) (lf 981891933633462330) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15503909063) (lf 918836583665713204) (lf 15503909063) (lf 15503909063)) (node (lf 1621361843598311524) (lf 115457848393736) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3506497) (lf 7453367414664683094076) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (node (lf 1368201) (lf 1008892084880637968) (lf 1368201) (lf 1368201)) (node (lf 15101190349) (lf 882810539452432392) (lf 15101190349) (lf 15101190349)) (node (lf 16577781975) (lf 6936741465019331723284) (lf 16577781975) (lf 16577781975))) (node (node (lf 1224996691971768328) (lf 963877532842246168) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11363464596172608782356) (lf 1116976278525083672) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 120410684874907) (lf 11140849702) (lf 120410684874907) (lf 120410684874907)) (node (lf 974959) (lf 909834881834975268) (lf 974959) (lf 974959))) (node (node (lf 119307280507029) (lf 107214597963828) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094124085) (lf 113254932578350) (lf 4094124085) (lf 4094124085)) (node (lf 876647) (lf 14967079004) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 6936804531906789441586) (lf 3391773) (lf 3391773))) (node (node (lf 8117414157133615939732) (lf 112161125695564) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1777801) (lf 1135020364117164084) (lf 1777801) (lf 1777801)) (node (lf 16846266603) (lf 891789696731217932) (lf 16846266603) (lf 16846266603)) (node (lf 3342667) (lf 115461338054716) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 990910678431400004) (lf 1138821)) (node (lf 1564827) (lf 117658683834454) (lf 1564827) (lf 1564827)) (node (lf 59928551710789) (lf 9150593966940080570422) (lf 59928551710789) (lf 59928551710789)) (node (lf 16980484325) (lf 7453331359479384997900) (lf 16980484325) (lf 16980484325))) (node (node (lf 5033271307) (lf 136352529055779) (lf 5033271307) (lf 5033271307)) (node (lf 1548429) (lf 136347495333904) (lf 1548429) (lf 1548429)) (node (lf 186923151409220) (lf 1062954524816015372) (lf 186923151409220) (lf 186923151409220)) (node (lf 1153058409375531192) (lf 107762072190996) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1946329107) (lf 927831143905607708) (lf 1946329107) (lf 1946329107)) (node (lf 7010591510958326464662) (lf 9298167903037351002136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321693) (lf 846777891391242296) (lf 6510321693) (lf 6510321693)) (node (lf 8658067577) (lf 129756868476964) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959660571) (lf 136347495456820) (lf 3959660571) (lf 3959660571)) (node (lf 175925887434784) (lf 1135009369000722478) (lf 175925887434784) (lf 175925887434784)) (node (lf 7047258149) (lf 81372987424776) (lf 7047258149) (lf 7047258149)) (node (lf 3195179) (lf 127555295051826) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409359877) (lf 3178861) (lf 972892981789605962) (lf 1409359877)) (node (lf 6509830161) (lf 1117015863829921888) (lf 6509830161) (lf 6509830161)) (node (lf 130305886871749) (lf 9298140910026889052236) (lf 130305886871749) (lf 130305886871749)) (node (lf 1657395039200723048) (lf 972892977628856332) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 42332338626571) (lf 112163272884240) (lf 42332338626571) (lf 42332338626571)) (node (lf 63225878454323) (lf 1117015860944044048) (lf 63225878454323) (lf 63225878454323)) (node (lf 9076798002144061571222) (lf 12819005460) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846250203) (lf 882796790993436708) (lf 16846250203) (lf 16846250203))) (node (node (lf 1677910023) (lf 13086654510) (lf 1677910023) (lf 1677910023)) (node (lf 11511308765289750364184) (lf 927827290380206108) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 139103322218653) (lf 1062972120760156228) (lf 139103322218653) (lf 139103322218653)) (node (lf 3195139) (lf 103365233573926) (lf 3195139) (lf 3195139))) (node (node (lf 8043618171440365453450) (lf 107214598438966) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940561512599404548) (lf 123152819290158) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577798375) (lf 8117414143935113560072) (lf 16577798375) (lf 16577798375)) (node (lf 3424567) (lf 8117477220718175928376) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 3473785) (lf 129756465823826) (lf 1105927)) (node (lf 1315106069256880132) (lf 927825091356721168) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12322848423038629232654) (lf 9298276029010826690656) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8121147479) (lf 846758097832935444) (lf 8121147479) (lf 8121147479))) (node (node (lf 3154239499) (lf 89620398587928) (lf 3154239499) (lf 3154239499)) (node (lf 8929061901273685835922) (lf 1008889885857529880) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398212635) (lf 14967046180) (lf 51133398212635) (lf 51133398212635)) (node (lf 139104127525053) (lf 891813885987192868) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 7896026202252887867526) (lf 123151745310766) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916399648939) (lf 918820093407363100) (lf 103916399648939) (lf 103916399648939)) (node (lf 1585337444088922204) (lf 122610043732050) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3293453) (lf 101166478721066) (lf 3293453) (lf 3293453))) (node (node (lf 121506572230797) (lf 107214866874426) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630405) (lf 1116994970222805044) (lf 1630405) (lf 1630405)) (node (lf 16712016103) (lf 8707854069482969071624) (lf 16712016103) (lf 16712016103)) (node (lf 3195205) (lf 8707746011679214305340) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13745036271623) (lf 3506559) (lf 13745036271623) (lf 13745036271623)) (node (lf 1515657) (lf 102258474074128) (lf 1515657) (lf 1515657)) (node (lf 1728595) (lf 122610043125768) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 97866467393556) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 89620399128600) (lf 5570207763) (lf 5570207763)) (node (lf 31339772698647) (lf 819738702581776408) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675162) (lf 1004410480452206634) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105595) (lf 1062957271447273508) (lf 2105595) (lf 2105595))) (node (node (lf 88520954912905) (lf 112155286732835) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723570860085) (lf 7516618798) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925349) (lf 15571083368) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 101167015591986) (lf 3359007) (lf 3359007))) (node (node (lf 270363) (lf 1135019267223158860) (lf 270363) (lf 270363)) (node (lf 50033081294923) (lf 1008926169741606964) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943787) (lf 1044912086343516172) (lf 16040943787) (lf 16040943787)) (node (lf 3457359) (lf 14497054780) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 8707854102468317904964) (lf 1138823)) (node (lf 1826967) (lf 1135024764781297750) (lf 1826967) (lf 1826967)) (node (lf 59928551710733) (lf 7600977394952135344186) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 103363488743436) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 107212584452112) (lf 9597722763) (lf 9597722763)) (node (lf 129754989936780) (lf 1008906378532012048) (lf 129754989936780) (lf 129754989936780)) (node (lf 65426781003847) (lf 105013292859412) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615707) (lf 972892978165727252) (lf 8389615707) (lf 8389615707))) (node (node (lf 3557007381) (lf 981891931620196380) (lf 3557007381) (lf 3557007381)) (node (lf 9076653868811560468630) (lf 819740897712652316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369933) (lf 118760075132988) (lf 8389369933) (lf 8389369933)) (node (lf 8658034801) (lf 14764703780) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959644171) (lf 138551552344116) (lf 3959644171) (lf 3959644171)) (node (lf 175930450837536) (lf 112157702848558) (lf 175930450837536) (lf 175930450837536)) (node (lf 15906709733) (lf 118756382900232) (lf 15906709733) (lf 15906709733)) (node (lf 3326251) (lf 8707709980683172020280) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483134469) (lf 3342701) (lf 1062968272872112202) (lf 2483134469)) (node (lf 15100813465) (lf 136350381572208) (lf 15100813465) (lf 15100813465)) (node (lf 15906480325) (lf 1117004865827897420) (lf 15906480325) (lf 15906480325)) (node (lf 7986896947) (lf 1062968268711362572) (lf 7986896947) (lf 7986896947))) (node (node (lf 9887797105876965343236) (lf 117660831105040) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 63225878437907) (lf 702645108243398680) (lf 63225878437907) (lf 63225878437907)) (node (lf 136904298930391) (lf 105015306240036) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727732019261) (lf 828755793682972708) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 5838659603) (lf 107214866432046) (lf 5838659603) (lf 5838659603)) (node (lf 16711622809) (lf 1116978477548339228) (lf 16711622809) (lf 16711622809)) (node (lf 1135030266232520860) (lf 909835989198389318) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3318163) (lf 108862791794726) (lf 3318163) (lf 3318163))) (node (node (lf 33537319477269) (lf 1135014320695902262) (lf 33537319477269) (lf 33537319477269)) (node (lf 1630279) (lf 138546787516462) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 972885280778911752) (lf 16577781959) (lf 16577781959)) (node (lf 3391803) (lf 115461069619256) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764852231) (lf 3219847) (lf 15571026024) (lf 4764852231)) (node (lf 30239724199943) (lf 83570400100368) (lf 30239724199943) (lf 30239724199943)) (node (lf 16040714443) (lf 107764958093380) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 118757188206612) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892706439) (lf 878301993096364056) (lf 13892706439) (lf 13892706439)) (node (lf 33538661834789) (lf 819738698689445912) (lf 33538661834789) (lf 33538661834789)) (node (lf 104576584825608357357961242) (lf 127558314950692) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513899808129212) (lf 12348489764) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 31337759285257) (lf 136347495284771) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109995) (lf 9150512887853136592924) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101305049) (lf 120960776134748) (lf 15101305049) (lf 15101305049)) (node (lf 3457297) (lf 103365502009386) (lf 3457297) (lf 3457297))) (node (node (lf 121506840682645) (lf 1135014320964337722) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630345) (lf 981896874993221684) (lf 1630345) (lf 1630345)) (node (lf 1908965) (lf 6789068428839538032652) (lf 1908965) (lf 1908965)) (node (lf 3162439) (lf 8117459208518689669180) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188963496369373188) (lf 89620667195420) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1400875) (lf 123151745138704) (lf 1400875) (lf 1400875)) (node (lf 7718264915) (lf 9127583752) (lf 7718264915) (lf 7718264915)) (node (lf 1693423836756623416) (lf 8707691946493453205524) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 5570453523) (lf 1134996726496591896) (lf 5570453523) (lf 5570453523)) (node (lf 65424633258023) (lf 7600977376260437671960) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510321755) (lf 11409285162) (lf 6510321755) (lf 6510321755)) (node (lf 2105535) (lf 118760543928356) (lf 2105535) (lf 2105535))) (node (node (lf 119307280490633) (lf 113262784528436) (lf 119307280490633) (lf 119307280490633)) (node (lf 8389107741) (lf 963870381587218478) (lf 8389107741) (lf 8389107741)) (node (lf 1925351) (lf 5460866824533992112136) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 103366038880306) (lf 3178789) (lf 3178789))) (node (node (lf 221199) (lf 981897981551394894) (lf 221199) (lf 221199)) (node (lf 99740291233317385788735498) (lf 123152819290164) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234301610) (lf 972868788372684812) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424597) (lf 127555966140476) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 286725) (lf 3539287) (lf 972888583340376132) (lf 286725)) (node (lf 1319067) (lf 1117005970372755534) (lf 1319067) (lf 1319067)) (node (lf 8634058124478226456770) (lf 1135043453861691444) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129722662989) (lf 6936804511016068513804) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10268778629) (lf 113260637044803) (lf 10268778629) (lf 10268778629)) (node (lf 12550758539) (lf 102258474123280) (lf 12550758539) (lf 12550758539)) (node (lf 1089988771729391762) (lf 1004410478438940684) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303956054201) (lf 7748479269057321205780) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12013723795) (lf 819744752848519196) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 9298077831044803428376) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369947) (lf 945860937054306354) (lf 8389369947) (lf 8389369947)) (node (lf 2023663) (lf 1044946171204288548) (lf 2023663) (lf 2023663))) (node (node (lf 7969714099905612644488) (lf 123151745187875) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 139100906021021) (lf 918836583665713198) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925283) (lf 972854494452875272) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 107764085456946) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335435) (lf 3228003) (lf 972888583474593862) (lf 1335435)) (node (lf 2214830097) (lf 119859854573658) (lf 2214830097) (lf 2214830097)) (node (lf 12249124504285601153092) (lf 8265123232001670463546) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040943823) (lf 8707745985290935238668) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624270987) (lf 10939170832) (lf 13624270987) (lf 13624270987)) (node (lf 1360147563759878158) (lf 981896874993221648) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 135804250415315) (lf 1004410478975811604) (lf 135804250415315) (lf 135804250415315)) (node (lf 8255135803) (lf 14496727060) (lf 8255135803) (lf 8255135803))) (node (node (lf 702645114753925252) (lf 1116982328255512604) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3825655833) (lf 1008892084880785436) (lf 3825655833) (lf 3825655833)) (node (lf 139103322218715) (lf 909834889686761540) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056865) (lf 6936777503711955402790) (lf 1056865) (lf 1056865))) (node (node (lf 12550643867) (lf 927848737836482614) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 1117005965339246638) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 7231925392399170682888) (lf 7986815079) (lf 7986815079)) (node (lf 3522863) (lf 8117450199120411656248) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 129755928952906) (lf 9463472261)) (node (lf 352291) (lf 1135043458626453624) (lf 352291) (lf 352291)) (node (lf 130306960629957) (lf 8265123247394833252438) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846315731) (lf 8707908114877520871436) (lf 16846315731) (lf 16846315731))) (node (node (lf 13758603405) (lf 10939662352) (lf 13758603405) (lf 13758603405)) (node (lf 133603213631667) (lf 702645112269930520) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711950553) (lf 107764957872164) (lf 16711950553) (lf 16711950553)) (node (lf 114852675792889672121417788) (lf 1044928579017981988) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282175639) (lf 113262784528430) (lf 12282175639) (lf 12282175639)) (node (lf 67624059232299) (lf 8264979100320919928860) (lf 67624059232299) (lf 67624059232299)) (node (lf 778327) (lf 14966898758) (lf 778327) (lf 778327)) (node (lf 3178761) (lf 120957419880486) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280084) (lf 963872585778118714) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14430101703) (lf 100063074762804) (lf 14430101703) (lf 14430101703)) (node (lf 66528037642343) (lf 972888579313844232) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408193) (lf 8707908139066776682552) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 3506557) (lf 129757942218856) (lf 11208351879)) (node (lf 15503646887) (lf 837755296490422288) (lf 15503646887) (lf 15503646887)) (node (lf 131405532717199) (lf 105012487553032) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130743) (lf 6936723450620822208532) (lf 16712130743) (lf 16712130743))) (node (node (lf 1224988445433233416) (lf 918841536568459288) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339638464533) (lf 981868287690702872) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003542139083) (lf 1826852) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056879) (lf 1062952873400696868) (lf 1056879) (lf 1056879))) (node (node (lf 10330428900450345582600) (lf 138549404860462) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9224227824150619963546) (lf 100059182432302) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9445746397716005191840) (lf 1044956072647655516) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3424537) (lf 8707773023381373927466) (lf 3424537) (lf 3424537))) (node (node (lf 121508719730829) (lf 981896882039767116) (lf 121508719730829) (lf 121508719730829)) (node (lf 15638143173) (lf 1008919572671742004) (lf 15638143173) (lf 15638143173)) (node (lf 8255266891) (lf 828739301008506892) (lf 8255266891) (lf 8255266891)) (node (lf 3162443) (lf 111063291478076) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 155659) (lf 3490139) (lf 972892981386952772) (lf 155659)) (node (lf 1826977) (lf 981902379597906006) (lf 1826977) (lf 1826977)) (node (lf 8634058124478159274122) (lf 9150503894947532996662) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788191944845590604) (lf 8707691942095406694412) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1006739467) (lf 123158389325859) (lf 1006739467) (lf 1006739467)) (node (lf 1400973) (lf 119852807651344) (lf 1400973) (lf 1400973)) (node (lf 6241804309) (lf 118760074739724) (lf 6241804309) (lf 6241804309)) (node (lf 1153058410315055288) (lf 8707709960891962720276) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14161436819) (lf 918823944650850332) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 9298140881439586730008) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 1062954527366152242) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 1044950569250865188) (lf 1958079) (lf 1958079))) (node (node (lf 7969822190145161560200) (lf 10939662388) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564855) (lf 1008908577555300398) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 666607514057605128) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 115460666966066) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 14497136710) (lf 7158066364012550996100)) (node (lf 270361) (lf 1135026965952036954) (lf 270361) (lf 270361)) (node (lf 15906480331) (lf 1135009369001164858) (lf 15906480331) (lf 15906480331)) (node (lf 70926084186217) (lf 8117477196528920117260) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7453250302387237781643) (lf 102265520603152) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32439284441139) (lf 981897974504865808) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116066455) (lf 1044940126843371540) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980598971) (lf 129752305074196) (lf 16980598971) (lf 16980598971))) (node (node (lf 85772108734596) (lf 3490037795) (lf 85772108734596) (lf 85772108734596)) (node (lf 8120639541) (lf 819740897712701468) (lf 8120639541) (lf 8120639541)) (node (lf 139103053766813) (lf 990899682979577924) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304157634784) (lf 7231970444888118886438) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 12550627467) (lf 1008906383028650038) (lf 12550627467) (lf 12550627467)) (node (lf 1728707) (lf 1008926169741606958) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 101164197019656) (lf 7986798631) (lf 7986798631)) (node (lf 3326259) (lf 972886383511781432) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 8707854110164899299410) (lf 13221601413)) (node (lf 1466531) (lf 819738698689216528) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 9298276025712291807322) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 765693303332306964) (lf 2023543) (lf 2023543))) (node (node (lf 1140973575) (lf 138549404860432) (lf 1140973575) (lf 1140973575)) (node (lf 1089973376620322978) (lf 918817891967942680) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1117015867454570648) (lf 115461539381284) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 139105067049149) (lf 118759201587236) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12282159239) (lf 119859854393390) (lf 12282159239) (lf 12282159239)) (node (lf 11584825526706189451290) (lf 7896125283639350624284) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1827031) (lf 1062960575552520266) (lf 1827031) (lf 1827031)) (node (lf 3326217) (lf 7231952432688632627242) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 1008908582051905594) (lf 86322065875085) (lf 86322065875085)) (node (lf 14430036103) (lf 963872580610506804) (lf 14430036103) (lf 14430036103)) (node (lf 1621361844068098150) (lf 990910674404868104) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3522881) (lf 972885284268572732) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (node (lf 1908903) (lf 1134992876326060048) (lf 1908903) (lf 1908903)) (node (lf 1843407) (lf 1004410478170505224) (lf 1843407) (lf 1843407)) (node (lf 16577781943) (lf 93468420816916) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 981874339165716504) (lf 1204243) (lf 1204243)) (node (lf 11363464596172608667668) (lf 1134990677303001112) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 138003407855771) (lf 14966636582) (lf 138003407855771) (lf 138003407855771)) (node (lf 974943) (lf 118760409694244) (lf 974943) (lf 974943))) (node (node (lf 101715094462601) (lf 102265520603188) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094124061) (lf 117653515960366) (lf 4094124061) (lf 4094124061)) (node (lf 843843) (lf 1062977068226936936) (lf 843843) (lf 843843)) (node (lf 3473693) (lf 7231952437086679138354) (lf 3473693) (lf 3473693))) (node (node (lf 8117414157133615939724) (lf 112163273179212) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1908873) (lf 1008923970718318644) (lf 1908873) (lf 1908873)) (node (lf 15906726091) (lf 909804095509135372) (lf 15906726091) (lf 15906726091)) (node (lf 3391821) (lf 990910677894529084) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1062968272469459012) (lf 1204357)) (node (lf 1826971) (lf 117660831318102) (lf 1826971) (lf 1826971)) (node (lf 42336231399437) (lf 9298167919530025418806) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 972880883000770572) (lf 15906676941) (lf 15906676941))) (node (node (lf 2885902347) (lf 83565232717840) (lf 2885902347) (lf 2885902347)) (node (lf 1941693) (lf 138546787024912) (lf 1941693) (lf 1941693)) (node (lf 186923151409172) (lf 12818939916) (lf 186923151409172) (lf 186923151409172)) (node (lf 2056315) (lf 108861583835156) (lf 2056315) (lf 2056315))) (node (node (lf 29139004497941) (lf 927848736091652124) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 1116976278525575192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057741) (lf 1004418177973239864) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658067569) (lf 1769508) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107144219) (lf 138546787024931) (lf 6107144219) (lf 6107144219)) (node (lf 175930450870328) (lf 963882476215304238) (lf 175930450870328) (lf 175930450870328)) (node (lf 7315693637) (lf 846751500763168776) (lf 7315693637) (lf 7315693637)) (node (lf 3244331) (lf 129754318340146) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 3195245) (lf 8117513259410799607882) (lf 2483101701)) (node (lf 794657) (lf 1117015865977405536) (lf 794657) (lf 794657)) (node (lf 130306960629963) (lf 1008918474234003532) (lf 130306960629963) (lf 130306960629963)) (node (lf 1657395039200706664) (lf 8117513225325939146764) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 15944059559941) (lf 113260637044752) (lf 15944059559941) (lf 15944059559941)) (node (lf 63225475784723) (lf 1135030259721961488) (lf 63225475784723) (lf 63225475784723)) (node (lf 9076798002144061472918) (lf 14966489108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846250171) (lf 891803990382395428) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691192343) (lf 100066497314862) (lf 3691192343) (lf 3691192343)) (node (lf 12416639129) (lf 963856087936040988) (lf 12416639129) (lf 12416639129)) (node (lf 139103053652125) (lf 13154902084) (lf 139103053652125) (lf 139103053652125)) (node (lf 3219847) (lf 107763280150566) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 1116992774085738550) (lf 1286173) (lf 1286173)) (node (lf 13758931077) (lf 1117015860944044078) (lf 13758931077) (lf 13758931077)) (node (lf 15638257831) (lf 8707709954294892953608) (lf 15638257831) (lf 15638257831)) (node (lf 3178809) (lf 8707773031077955321912) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1543577607) (lf 3506553) (lf 1062970472834891868) (lf 1543577607)) (node (lf 10773348927598900822020) (lf 963853888912556048) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12322920488879339945998) (lf 1135043453861691504) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8121147447) (lf 882786895388770324) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154239495) (lf 107212584632344) (lf 3154239495) (lf 3154239495)) (node (lf 33538930286643) (lf 83570400280600) (lf 33538930286643) (lf 33538930286643)) (node (lf 67626072694859) (lf 120959097602084) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606910172) (lf 118759604289572) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1253401) (lf 123158389325870) (lf 1253401) (lf 1253401)) (node (lf 103916399648923) (lf 9150503880653881835548) (lf 103916399648923) (lf 103916399648923)) (node (lf 12987084341976450695200) (lf 14094426194) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326221) (lf 7231970447087142141994) (lf 3326221) (lf 3326221))) (node (node (lf 121508719730843) (lf 1116994973108994106) (lf 121508719730843) (lf 121508719730843)) (node (lf 14564253893) (lf 1135009369000722484) (lf 14564253893) (lf 14564253893)) (node (lf 1908967) (lf 120955406614536) (lf 1908967) (lf 1908967)) (node (lf 3227973) (lf 107764756545596) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13745036271621) (lf 3539327) (lf 13745036271621) (lf 13745036271621)) (node (lf 1908921) (lf 112155286683664) (lf 1908921) (lf 1908921)) (node (lf 6107619411) (lf 990896930509520904) (lf 6107619411) (lf 6107619411)) (node (lf 66528440295481) (lf 7231952420594004721684) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3422740499) (lf 107212585173016) (lf 3422740499) (lf 3422740499)) (node (lf 65424767508519) (lf 9150404799263056248856) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956933029609626) (lf 118760074985514) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105591) (lf 13153894436) (lf 2105591) (lf 2105591))) (node (node (lf 101715631349909) (lf 112161125400628) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723570860061) (lf 136347495333934) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 15839256684) (lf 1990885) (lf 1990885)) (node (lf 3473695) (lf 972880885550907442) (lf 3473695) (lf 3473695))) (node (node (lf 270359) (lf 1135019269370642508) (lf 270359) (lf 270359)) (node (lf 99740291233317385855918146) (lf 119854284357684) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846250187) (lf 1062926485121433612) (lf 16846250187) (lf 16846250187)) (node (lf 3490127) (lf 8560280145480326545468) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 120959433146436) (lf 1204359)) (node (lf 1564815) (lf 1135024766928781398) (lf 1564815) (lf 1564815)) (node (lf 59929625468997) (lf 8043699252721969889338) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211047) (lf 7453367388276404027404) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403029131) (lf 89620666875920) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 1116992771199516688) (lf 25841409253391) (lf 25841409253391)) (node (lf 12618104422856248672326) (lf 860280997248581652) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389615675) (lf 8117513229723985657876) (lf 8389615675) (lf 8389615675))) (node (node (lf 83417800140907063963435012) (lf 1008895937198424092) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515577) (lf 837755296490569756) (lf 1515577) (lf 1515577)) (node (lf 6241755165) (lf 12819333180) (lf 6241755165) (lf 6241755165)) (node (lf 8658034785) (lf 1062977062656868388) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107127819) (lf 837769597188259894) (lf 6107127819) (lf 6107127819)) (node (lf 1597507) (lf 1117004865827602478) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 9127100424) (lf 15638241477) (lf 15638241477)) (node (lf 3359023) (lf 103366441533496) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 14497169482) (lf 4630618117)) (node (lf 123156108116120) (lf 136352529055856) (lf 123156108116120) (lf 123156108116120)) (node (lf 13758931085) (lf 1135019264605814860) (lf 13758931085) (lf 13758931085)) (node (lf 8255332403) (lf 14496661516) (lf 8255332403) (lf 8255332403))) (node (node (lf 9887797112474035109892) (lf 119857706909712) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 92487031301390908245950482) (lf 6715317487938654404632) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709622509721) (lf 105015708942372) (lf 123709622509721) (lf 123709622509721)) (node (lf 68726792364093) (lf 846770192460890148) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838659591) (lf 112161125400622) (lf 5838659591) (lf 5838659591)) (node (lf 136351858475160) (lf 1134992876326256668) (lf 136351858475160) (lf 136351858475160)) (node (lf 1135028616763637916) (lf 118760544919622) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3326211) (lf 8117477210822571278374) (lf 3326211) (lf 3326211))) (node (node (lf 33537050976269) (lf 918836589504331834) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027664488512300269574) (lf 1135043453861691438) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781927) (lf 8117450172732132589576) (lf 16577781927) (lf 16577781927)) (node (lf 3440955) (lf 990910677626093624) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4765048839) (lf 3375485) (lf 15839461484) (lf 4765048839)) (node (lf 56628540203047) (lf 1116976278524854288) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893197967) (lf 127556167467103) (lf 13893197967) (lf 13893197967)) (node (lf 7986667575) (lf 990873288056274964) (lf 7986667575) (lf 7986667575))) (node (node (lf 113259295359110) (lf 837759151089598488) (lf 113259295359110) (lf 113259295359110)) (node (lf 33538661834773) (lf 837753097467363352) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584825608357357895706) (lf 129755190755364) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1139548160517701820) (lf 882808885621522468) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 84626873552489231146975240) (lf 136350381572142) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001260109979) (lf 8265123215508996046876) (lf 138001260109979) (lf 138001260109979)) (node (lf 17248821469) (lf 129756869156972) (lf 17248821469) (lf 17248821469)) (node (lf 3490065) (lf 7453367404769078444074) (lf 3490065) (lf 3490065))) (node (node (lf 121506840682637) (lf 927853684363739212) (lf 121506840682637) (lf 121506840682637)) (node (lf 15638143175) (lf 1008918473160097844) (lf 15638143175) (lf 15638143175)) (node (lf 2040041) (lf 6936642381429482881036) (lf 2040041) (lf 2040041)) (node (lf 3211591) (lf 972888582803505212) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10268778631) (lf 13086605347) (lf 10268778631) (lf 10268778631)) (node (lf 32438747488267) (lf 7516569616) (lf 32438747488267) (lf 32438747488267)) (node (lf 63227757748243) (lf 14966390792) (lf 63227757748243) (lf 63227757748243)) (node (lf 1693419988264484920) (lf 101165002326036) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 10134659219) (lf 1135014318682636312) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 8043699234030272217112) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332555817037) (lf 846774592856358962) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056439) (lf 1044943972181000228) (lf 2056439) (lf 2056439))) (node (node (lf 119309428007061) (lf 117658683621428) (lf 119309428007061) (lf 119309428007061)) (node (lf 68723570810909) (lf 1008906378532012078) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990887) (lf 630578717038575624) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 7305793456577180106802) (lf 3195173) (lf 3195173))) (node (node (lf 778267) (lf 1008919577168183374) (lf 778267) (lf 778267)) (node (lf 120410416455883) (lf 1117015860944044084) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941613) (lf 6789167508031340363788) (lf 1941613) (lf 1941613)) (node (lf 3359063) (lf 7453376426261984362564) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 8117477227315245695044) (lf 548869)) (node (lf 1319063) (lf 1135020366734786638) (lf 1319063) (lf 1319063)) (node (lf 8043708269824413548682) (lf 7600977392753112088630) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727060930637) (lf 7231952416195958210572) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1122437) (lf 117660831105059) (lf 1122437) (lf 1122437)) (node (lf 15772115115) (lf 112155286732816) (lf 15772115115) (lf 15772115115)) (node (lf 1089990970752647314) (lf 891817738975625228) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136904835801273) (lf 972880883537641492) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161207443) (lf 878301993364799516) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 9150512885654113337368) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241869853) (lf 122610043469874) (lf 6241869853) (lf 6241869853)) (node (lf 2023647) (lf 1062960569982205988) (lf 2023647) (lf 2023647))) (node (node (lf 7969822190145161576596) (lf 123156241842228) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980091037) (lf 927843783054671918) (lf 16980091037) (lf 16980091037)) (node (lf 1990851) (lf 8117197971152999383048) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 108863597101106) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3309923) (lf 115462009143366) (lf 1597579)) (node (lf 270365) (lf 1117012565295038554) (lf 270365) (lf 270365)) (node (lf 12249124504285601153036) (lf 9150566947541339553850) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040911055) (lf 107761535320076) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 13086654480) (lf 11476885643) (lf 11476885643)) (node (lf 1360147563759845390) (lf 1008918473160097808) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 119311441748119) (lf 1004413777510744084) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599027) (lf 120956211920916) (lf 16980599027) (lf 16980599027))) (node (node (lf 85772108734610) (lf 1116999920441557020) (lf 85772108734610) (lf 85772108734610)) (node (lf 8120639543) (lf 85769423536156) (lf 8120639543) (lf 8120639543)) (node (lf 123709890977949) (lf 1004413780731969604) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050873) (lf 6936804525309719674918) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698127515) (lf 963877534855512118) (lf 14698127515) (lf 14698127515)) (node (lf 1614019) (lf 1135020364117164078) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 972875385174114312) (lf 7047274567) (lf 7047274567)) (node (lf 3162419) (lf 8560172056890246201400) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10000343173) (lf 3506545) (lf 990910679370924114) (lf 10000343173)) (node (lf 417827) (lf 702645106632753168) (lf 417827) (lf 417827)) (node (lf 121509793800333) (lf 9298167937122211463254) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846315699) (lf 127552744914956) (lf 16846315699) (lf 16846315699))) (node (node (lf 918820095354028164) (lf 13087146000) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 133602945163411) (lf 9150287705672744402968) (lf 133602945163411) (lf 133602945163411)) (node (lf 15101272217) (lf 122608700391460) (lf 15101272217) (lf 15101272217)) (node (lf 14020088513050138345532) (lf 11408850980) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14429659287) (lf 117658683621422) (lf 14429659287) (lf 14429659287)) (node (lf 32439015923739) (lf 837755300114546716) (lf 32439015923739) (lf 32439015923739)) (node (lf 778319) (lf 118760813355082) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 6936777505910978658346) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280076) (lf 963877535123947578) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15503843527) (lf 1116992771199516724) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642341) (lf 8707773004689676255240) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440961) (lf 129754720993336) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 3539325) (lf 13355835527) (lf 13355835527)) (node (lf 1035927981061849222) (lf 918820090991050768) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092016033906830) (lf 122604673597448) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880279) (lf 972868788909555732) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971784716) (lf 927848735823216664) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33538661720085) (lf 1008889885857579032) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510733373595) (lf 846767995786592294) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007735) (lf 12616957988) (lf 1007735) (lf 1007735))) (node (node (lf 84122774184073) (lf 138551552344110) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227823600260169882) (lf 102258474123310) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 14765514844) (lf 843877) (lf 843877)) (node (lf 3490073) (lf 14496907306) (lf 3490073) (lf 3490073))) (node (node (lf 6936696433977169445004) (lf 1008918477656555596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14564237449) (lf 113257214492724) (lf 14564237449) (lf 14564237449)) (node (lf 7181262891) (lf 846753699786424332) (lf 7181262891) (lf 7181262891)) (node (lf 3244363) (lf 8117513251714218213436) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 8117513256112264724548) (lf 77978150488493595035746308)) (node (lf 1269911) (lf 1008923975214694486) (lf 1269911) (lf 1269911)) (node (lf 1679437) (lf 8265105215404137693238) (lf 1679437) (lf 1679437)) (node (lf 16980484331) (lf 101164465455116) (lf 16980484331) (lf 16980484331))) (node (node (lf 1812045835) (lf 123156241842243) (lf 1812045835) (lf 1812045835)) (node (lf 1941675) (lf 123151745187856) (lf 1941675) (lf 1941675)) (node (lf 5570600981) (lf 122610043158540) (lf 5570600981) (lf 5570600981)) (node (lf 1121531562716496056) (lf 103364025614356) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1220629) (lf 918820090991370268) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 1008889886931681304) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321741) (lf 12819251250) (lf 6510321741) (lf 6510321741)) (node (lf 9445859000902036996286) (lf 14093533220) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269787) (lf 13087146036) (lf 1269787) (lf 1269787)) (node (lf 4094107681) (lf 102262098051118) (lf 4094107681) (lf 4094107681)) (node (lf 7315726437) (lf 6936642379230459625480) (lf 7315726437) (lf 7315726437)) (node (lf 3326247) (lf 14496972850) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1089541) (lf 3309929) (lf 120959567364166) (lf 1089541)) (node (lf 6509830169) (lf 123156241973344) (lf 6509830169) (lf 6509830169)) (node (lf 13758980237) (lf 8265105227498765598796) (lf 13758980237) (lf 13758980237)) (node (lf 1657386792662171752) (lf 8707773006888699510796) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1155085) (lf 107214866432016) (lf 1155085) (lf 1155085)) (node (lf 30240126951443) (lf 1117010363385823248) (lf 30240126951443) (lf 30240126951443)) (node (lf 9076798002144061571270) (lf 1062954525352886292) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315739) (lf 765703198936973348) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237015) (lf 10939170862) (lf 1237015) (lf 1237015)) (node (lf 66524279119897) (lf 837755296490618908) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103322218701) (lf 1044942878508122180) (lf 139103322218701) (lf 139103322218701)) (node (lf 3162371) (lf 972880884745601062) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 1008913531129298998) (lf 14698111115) (lf 14698111115)) (node (lf 6778626117) (lf 119854284357678) (lf 6778626117) (lf 6778626117)) (node (lf 6912794663) (lf 7453331357280361742344) (lf 6912794663) (lf 6912794663)) (node (lf 3424565) (lf 108863999754296) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 120960372670546) (lf 13221666949)) (node (lf 1315079680977813508) (lf 837753097467133968) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 61028197556295) (lf 1117015860944175200) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147507) (lf 801722100888141844) (lf 8121147507) (lf 8121147507))) (node (node (lf 3154255887) (lf 138551552344080) (lf 3154255887) (lf 3154255887)) (node (lf 1089971177395601554) (lf 927825091356901400) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1794139) (lf 122609640030244) (lf 1794139) (lf 1794139)) (node (lf 141304224653533) (lf 11945787428) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14429642887) (lf 123151745138723) (lf 14429642887) (lf 14429642887)) (node (lf 11585104750433446281242) (lf 8043699236229295472668) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1827023) (lf 13556768842) (lf 1827023) (lf 1827023)) (node (lf 3178765) (lf 8560118005998136262698) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186389) (lf 1008913531397734458) (lf 103914386186389) (lf 103914386186389)) (node (lf 127008023109831) (lf 1008908577555300404) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621361844068098148) (lf 1062968268442927112) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3547567) (lf 8117450201319434911804) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3441023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416508041) (lf 3490037776) (lf 12416508041) (lf 12416508041)) (node (lf 1843405) (lf 909832137216704520) (lf 1843405) (lf 1843405)) (node (lf 16577650871) (lf 6936777493816350752788) (lf 16577650871) (lf 16577650871))) (node (node (lf 1543675923) (lf 981891931351760920) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 7527091320773662916632) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 860285396771553322) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 909407) (lf 990899676335603748) (lf 909407) (lf 909407))) (node (node (lf 119307280507017) (lf 102259078152244) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107771) (lf 119852807651374) (lf 8389107771) (lf 8389107771)) (node (lf 106994141370981130044981282) (lf 15570821224) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 972878686527619122) (lf 3490077) (lf 3490077))) (node (node (lf 8117414155484147122316) (lf 1117004868713644108) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1044953874094915720) (lf 117655261069364) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15906726059) (lf 118756651335692) (lf 15906726059) (lf 15906726059)) (node (lf 3359055) (lf 1044953873423073340) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 14497120324) (lf 1335429)) (node (lf 1237135) (lf 1117010366271782998) (lf 1237135) (lf 1237135)) (node (lf 59929625469003) (lf 1116992771199991862) (lf 59929625469003) (lf 59929625469003)) (node (lf 16980484301) (lf 8117414146134136815628) (lf 16980484301) (lf 16980484301))) (node (node (lf 5033385995) (lf 89620398407696) (lf 5033385995) (lf 5033385995)) (node (lf 1941645) (lf 918834384642424848) (lf 1941645) (lf 1941645)) (node (lf 186923151294484) (lf 9396019212) (lf 186923151294484) (lf 186923151294484)) (node (lf 8389615731) (lf 972888580119150612) (lf 8389615731) (lf 8389615731))) (node (node (lf 1946361877) (lf 963877533110681628) (lf 1946361877) (lf 1946361877)) (node (lf 9076653869361651925142) (lf 1134990677303492632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555702301) (lf 12819300408) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658067553) (lf 1044956066809085988) (lf 8658067553) (lf 8658067553))) (node (node (lf 3959644179) (lf 138549404860468) (lf 3959644179) (lf 3959644179)) (node (lf 1441222253529727008) (lf 981896874993221678) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7315693605) (lf 882780298319003656) (lf 7315693605) (lf 7315693605)) (node (lf 3260715) (lf 7231970454783723536440) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630585349) (lf 3244397) (lf 115462277578826) (lf 4630585349)) (node (lf 10805813401) (lf 1135030262339436640) (lf 10805813401) (lf 10805813401)) (node (lf 121509793849485) (lf 9150593979034708475980) (lf 121509793849485) (lf 121509793849485)) (node (lf 1990771) (lf 115458116829196) (lf 1990771) (lf 1990771))) (node (node (lf 42332338626565) (lf 113262784528400) (lf 42332338626565) (lf 42332338626565)) (node (lf 32439284424723) (lf 1135043453861691408) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798001593970114710) (lf 105014769303588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 1044926379994693668) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838675991) (lf 107214597963822) (lf 5838675991) (lf 5838675991)) (node (lf 16711622839) (lf 1008892084880834588) (lf 16711622839) (lf 16711622839)) (node (lf 1135030266232520908) (lf 13154115652) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3227907) (lf 972886382303821862) (lf 3227907) (lf 3227907))) (node (node (lf 15944730714125) (lf 1116999922186387510) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369543813) (lf 1135030259721961518) (lf 15369543813) (lf 15369543813)) (node (lf 16040911047) (lf 103363220307976) (lf 16040911047) (lf 16040911047)) (node (lf 3277113) (lf 111063023042616) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617319431) (lf 3539321) (lf 14765719644) (lf 2617319431)) (node (lf 10773348927598900822020) (lf 981868287690473488) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12322920488879339913230) (lf 105013293342740) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986896983) (lf 891794094777729044) (lf 7986896983) (lf 7986896983))) (node (node (lf 5301985295) (lf 89620398637080) (lf 5301985295) (lf 5301985295)) (node (lf 31339638579237) (lf 1116976278525034520) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825608357357961290) (lf 122610311200804) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609606910140) (lf 990893079265738788) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 13745439023113) (lf 10939662382) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001394393267) (lf 9298077833243826683932) (lf 138001394393267) (lf 138001394393267)) (node (lf 12987084341976450695200) (lf 14093639762) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3375377) (lf 7453331375972059414570) (lf 3375377) (lf 3375377))) (node (node (lf 88521223348365) (lf 1116999922454822970) (lf 88521223348365) (lf 88521223348365)) (node (lf 1777863) (lf 927853678659469364) (lf 1777863) (lf 1777863)) (node (lf 16712016101) (lf 129751499767816) (lf 16712016101) (lf 16712016101)) (node (lf 3293509) (lf 7453376421863937851452) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9739988966106397196292) (lf 10939293712) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1908873) (lf 113254932529168) (lf 1908873) (lf 1908873)) (node (lf 7718232147) (lf 1044940126038065160) (lf 7718232147) (lf 7718232147)) (node (lf 1693423836756623464) (lf 7453313349478921994260) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 3422773267) (lf 1116982327987077144) (lf 3422773267) (lf 3422773267)) (node (lf 65424767508503) (lf 7527109335172172431384) (lf 65424767508503) (lf 65424767508503)) (node (lf 9224371956382669815962) (lf 1044940128319766570) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105583) (lf 909835981346619428) (lf 2105583) (lf 2105583))) (node (node (lf 119307817394325) (lf 112155286855732) (lf 119307817394325) (lf 119307817394325)) (node (lf 4094074909) (lf 138546787024942) (lf 4094074909) (lf 4094074909)) (node (lf 1876163) (lf 15838576735) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 8560136024794692288562) (lf 3490079) (lf 3490079))) (node (node (lf 270351) (lf 963883583041880142) (lf 270351) (lf 270351)) (node (lf 99740291179273090748661770) (lf 1117012562409111604) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250155) (lf 9395535884) (lf 16846250155) (lf 16846250155)) (node (lf 3539279) (lf 8707854098070271393852) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 8707908145663846449220) (lf 1335431)) (node (lf 8191210140627507527822) (lf 1008926174237950042) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132458639373) (lf 918836586081779770) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211023) (lf 972885281047347212) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 107212852920336) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810471) (lf 1008908577555300368) (lf 61026049810471) (lf 61026049810471)) (node (lf 12617996332616565440534) (lf 860285395295158292) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8255332443) (lf 115458653700116) (lf 8255332443) (lf 8255332443))) (node (node (lf 86321931657363) (lf 1008913529384468508) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825655861) (lf 918820090991198236) (lf 3825655861) (lf 3825655861)) (node (lf 8389369885) (lf 12617244732) (lf 8389369885) (lf 8389369885)) (node (lf 1056889) (lf 15570108452) (lf 1056889) (lf 1056889))) (node (node (lf 6107389979) (lf 878304194132918326) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 1135019264605519918) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 6789167505832317108232) (lf 15906676933) (lf 15906676933)) (node (lf 3440943) (lf 7305793459875714990136) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2483200005) (lf 3375473) (lf 8707854105766852788298) (lf 2483200005)) (node (lf 1335331) (lf 138549404860528) (lf 1335331) (lf 1335331)) (node (lf 15906611405) (lf 8265123242996786741326) (lf 15906611405) (lf 15906611405)) (node (lf 7718199347) (lf 8560280119092047478796) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246859) (lf 119859854393360) (lf 10537246859) (lf 10537246859)) (node (lf 92487031319405306755432466) (lf 7526974227183351070744) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16711885015) (lf 105015977410596) (lf 16711885015) (lf 16711885015)) (node (lf 14020102025499227553884) (lf 882798990016725028) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 5838921751) (lf 112155286855726) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 7527091322972686172188) (lf 1531963) (lf 1531963)) (node (lf 1135030266232406172) (lf 990900782491205702) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3350935) (lf 115459861659686) (lf 3350935) (lf 3350935))) (node (node (lf 51131384569869) (lf 918841538850160698) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736546106338197510) (lf 837769590141796404) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15503777959) (lf 8707745983091911983112) (lf 15503777959) (lf 15503777959)) (node (lf 3277117) (lf 14497022008) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9597689991) (lf 3391869) (lf 8707908158857985982556) (lf 9597689991)) (node (lf 10847144907794593103878) (lf 1134990677302771728) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714439) (lf 860264503768612872) (lf 16040714439) (lf 16040714439)) (node (lf 16712130803) (lf 1044916484390027284) (lf 16712130803) (lf 16712130803))) (node (node (lf 9346855575561) (lf 918817891967852568) (lf 9346855575561) (lf 9346855575561)) (node (lf 29140480991253) (lf 918817891967991832) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733439179) (lf 129757338239012) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060608667254972) (lf 909830483788398628) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 10330320810210796666888) (lf 136347495456814) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 7010609527555859234970) (lf 9298140883638609985564) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101304993) (lf 129757339123820) (lf 15101304993) (lf 15101304993)) (node (lf 3522833) (lf 972885283060613162) (lf 3522833) (lf 3522833))) (node (node (lf 103914386137229) (lf 927853686511222860) (lf 103914386137229) (lf 103914386137229)) (node (lf 1777861) (lf 112157702848564) (lf 1777861) (lf 1777861)) (node (lf 8255283307) (lf 972858892767887372) (lf 8255283307) (lf 8255283307)) (node (lf 3227975) (lf 8117477222917199183932) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10268778631) (lf 13086654499) (lf 10268778631) (lf 10268778631)) (node (lf 58827831894059) (lf 136347495284752) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605361344659) (lf 105012755988492) (lf 133605361344659) (lf 133605361344659)) (node (lf 13872528070710259417144) (lf 7231970434992514236436) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10403094675) (lf 89620667023388) (lf 10403094675) (lf 10403094675)) (node (lf 11437512781245968695334) (lf 8265060162915189489688) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 68725987057755) (lf 882810542271004722) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056431) (lf 13288128548) (lf 2056431) (lf 2056431))) (node (node (lf 119307817394313) (lf 117660831105076) (lf 119307817394313) (lf 119307817394313)) (node (lf 11658900734477227950108) (lf 100063074762798) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1892547) (lf 6936606350433440595976) (lf 1892547) (lf 1892547)) (node (lf 3227941) (lf 972885283597484082) (lf 3227941) (lf 3227941))) (node (node (lf 188431) (lf 1008919579315667022) (lf 188431) (lf 188431)) (node (lf 129207314784459) (lf 1135030259721961524) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930667) (lf 6789203536828359393292) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408215) (lf 8117459212916736180292) (lf 3408215) (lf 3408215)))))))
set_option maxRecDepth 524288 in
private def p31798 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12160868484a2530fbc22c83d0a24f1504392855520de0e62892c19508ea1362891c3ab0bf2162a890c549098e08ec394856486c70e2c1b1511f840a083c0c1511d898e08ec2b2479b8f821e6a1dcc4310771446e106821b030544668888237041e07aa88bc103090d44562a685490999444e2de85b90e1d0af612382bca22308dc0c1510f875a040c242510d8d5a0d8a885c3ad090920be2d380590b9601ec417874b90221d2a841c7090e0e420a867c6330f3b433c3ce5109819e0a9a002c5ad0c760bec2b78261000a20a21b2c38b06c9441e1c586ad06c944160d281eca2071c4c36151018b22172a720c24501220a0a717c3ef08be0f42716d09307dd38967168e251c42104c7204e259c5a38bc2088e249c5f105c716ce2f1c5a107470e4af58f221d3a56dcaf515b60c941988bc695b72bd4575832715b543fe37e86f30d2143f638a86c2a16b0e8c2f390b521f1406e20c8415203543ee102820f030943e6122809905051f5e40887d6a1ef0814107818a8ec720443b14825883a107c6c44795823607123adc2330e42150431080cf067e204c40c886b108a1dcc3ce88690eb6210c87a82a701ce03a4318863304f616a402b80910062178c2c782830f321e54408884b0e7220943c5800f0ade098409c865904061bc40c7869506c943d631080cf0549210638a869b0c0e1424362863110be218442050f38e320e5a2abc5410e42155a39fc0c5017e1cfc032802ca1e34364393870ea1df026414047a790b21e9a0c6cef50b2e408a0c4c189040e0632876c10d091143ae34987d2a1d300dc1d942c7805a42741638316a1cf028420350e58f86438e435879ca1c315042ab81c321bf20543b5c8610ed543760a3818aa1b7433c3f750d98d521a9c2c550d78be218a286ac1fb01cd434e355852d0db543460ca84dca197188431950c78142102a861c52d217b0e1c36e50b78a8208d478b855720df1f2c40dc81d10353c5e11a839a9dfb1a940cf834e83e3192408682ce83df07bc10281f09d6715bc759860c84ab164c12a4efb8b5e01741e04ec5a0f6216e03c87478efa1a4e42d87468d1f1a4c37a868e9d6f20dc3bf4eb39066216441042518482094212bc2410076095a757c5e30c15393611b818699b70ecc30687d5106f212c41b473b8fae1cec3f4c78320f51f960f087dd8096031a3d4c66f02a20c5a3c9c24104ad1e3e3f288590ef5094e01e82450b32094a3c3c17302ce087a3b0c6470d6e0b42259c66f02a212ca39ac781107a1d8236fc767103a2152096c6ab09e5049e0968015024d03f61d580fc81ff178420b860c81fb17e40558408813f1ad41b0400781fe03f410f4001800242f4003803507be4312003d0bd006e00d486140038b96431c3c34001819e03440648035006642f400386df00020a347264001800e1b7c01a843d013e0e9c1ef83d3051a00bc77d8f1700021f743c787350f26000c65c8cb70e7d027e01780c7013e0f7c1e98efb1e2e1f7439a879300063b0a3c7ceaf1d6a000c8658f168dbf00dc01a8ec500061e4c39a87dd1e2e3ba41eb8eec800f00d401980070dbe0f8472f46df800e0e9c017843d0dbe0ee41d38035005e16743d48cdb19b23adc3f4873f839a075c05f821f01fa1cfa36fc03500020f8477e46dd8dba1bcc36f4007806a00dc778878f000d1cfe12480c7005a073439f478f806e00d400090b68e7f075c837400784da3aca002c73f0f1d00060038005000216bc12f83bf0f1a1f8640887e0a19f21ac41f50cd90b21f92865d0b90f251f6e1d383b88e631cc43ed50c98fb6431e42c882aa18b0a5c7894e5787a63bfa726ce4d00061e4c39a87dd1e2e0f4c72b479190b21e42861c2971de5430635e860ca17f008c09550bd806200d401b8de907be37ba001c0050006178c14050bb828e087a78bc00700023c162d383be9be711141dc482d8e6a20b23f4cdf3006a00bc0038005000616742cf8f1d0bc610f414080c70f32028439d8f050fd20fdc1fd8417099e3c5c29c855b1e2142e639a87dc9d8b0a3475f47a9851a3b123c4c78910b61ea285bc3d91dd13bf61e98efca16b0fdc859d0a90f3137ce01b8035006237a41f08df2a1631834857c7e510b220ca856c85b0f1142ae080812aa1531cec3f450a790b21e1a3dac78710b21ed23d5c7ab214b212c3ca50a3820604aa850c0eb213f20640a7c8450eb5052e0a5814f005942760a681490059426e0a181410059426635581a709e51d0e06780e88e8318843908543019e08cc2ab881310321d0c3a088070eb6210c26e80e7083618c284bc0a30511425608082ce95eb0cb418f832b15e9424e23483d0a123081c10781eca11f0694162835ea11b42347d284151f65423620c841f1f41422e11b8145031542268448fb508423e82844c41b082a3ea2843c4211f95421637d86f9210707440ed821ea103082410881eca0ff122c7dd507da0fa386420f8ff6a0fb108420e8e16a0f709041295077849215f4162826685ab0b5483b8ee705ae3dea83ac6fb0de60a141b242d5a0ea0b541708ecea0f311d44f050779f3a41d676d82db1ee541ce195832d11f141c6032906f80d2087a836c335028a0622835c04b025535ee8358d7b006200d46ec4d7ba0d6363401d8d7aa0d700cc01c803f1af941a68348e3b083e4152834c421083a38e2833c235072d) (ReplayFast.packedGroup 6 0x1c5430382312335474623791d1070e47328ebc6ab23ab069c8cb51d3846a0da4893517da2fa18c28e8cc0517fa0da45499195846646528e6cc01239a2a4a8e7c621235d473659d822506d2463c3e5875d0ede47345f080b90a3a43528e6d1cd08de2ff28e6cc0116761c841148369231e472e3e5881b0ab146be39191aea39307ec8d851c78f0a1f628e2d0e30ead470e10b8182a3831a941f984dca37f08ec2b251bd81ae115a8ddc2270a32449a8dcc6b709ed46de0c881c4978f0c645e351b5828a0c5a8c1c61f230546ce06791b18732462c07351afa31e46b68bf8630a333181c38a8521032a1a6c1f986c5233213723b8c77110cd46ae0cf84dca353082410b8184a34f051418c50d5a1aa071a8d2c7190731468e0d384f4a343187c22a519f832a14348cec69b09b9466e1cc87c50f9220f442186310dd2146c36251998f8221928cbc3fd09e93ade2cb82571d6e18328cac511224d464e87182a4a32306c435b84f48c6b045c0e2462f8c6a1b94317518f844e46363918398a3171d743e551898e4a0e628c3c81b0f454616837916aa307034422a5181908618ca86fc1c721be45aa8bfc7cd109145f68ba85588ecf1d9c3e5517b832a1a6c8bcc47509b545de8b591759036211a8b9c7ef0ead45c631182a6a2df1a6c26d5143842e062a89dc83d102944a68b39125a13e03a2877c3b30fae1dda3cdc79b0ef143a609b8160a1c31cf4409406180be018410f50d18e721dda850d0a122cd42d610188288ebf039c318875f1091424e1e284b4a11f0344074501b821a19241684f05830a3b16008801d0255336e41e86c88eb70e2c3ad473f80961cfa43ac3ab22510b1e1c682c690e70e7c66d474189fa1d02438c65322850016121800490df08a4870486b806a3b12430c5432249155638e855490bf150c89d48598836406a428c09921690ee61d583b890970e7c87448458bce43ba40ec54321a120461d08f0484ab090412a424f8482093a141c24505050a06122828087f70e8c1fd474384621d0a406c38d211d0f061d083c084c3090c130425f8486097a1fbc3a307ed0b0612382c0857f091c15f47cf8752424a1d9c39f07650ef61d083bc877f0e841df43c387420f0a26cc54309b113762a184dc88ab151c22a44d78a86135a3b9c7cf0ee51f363e787cc8f4b1f3c3d2475f8f9e1d7a101c81d04051dbe40e876e8feb20743fa47c1903a20323aec81d0eb91d9e40e8766801f1f0400747858f821e123aac7c10ea91d363e0874c8f5b1f043d6473990221ce23a9c8110ea5210e42288428fe721143f947a1908a1e823fdc8510ff51ebe42887ae90032144400483d90c2217a404c86110111fe643087f88fdb21843f647bb90c21eea411c86b10451cf6435873c900f21ac40347fd90d61ff23f7c86b0fdd1ee643587b88f6321ac3d847bf907a1efa3dbc83d0f6d1f9e42587e68ea3212c3a8482190b22082397c8590e5d1bc643886f090db21d4378486990da1bc2414c8730de1209e43786f0904721a4378456f904615ba410c8210add1de6414856e8eef209c2b742038eee080a3bac77504051dce3bc82028e7b1dcc101400f8e7a003a39cc739001d1cde39b800e8e671ccc007472f8e5e003a8b6c04f0fb5136e2a184da893b151424e44a18a8a128224fc545093d128e2a284a288a7151c22944578a8e115a1fcc3a307f10fd61d183f4a2d715042aa45538a82154a6f9c3a71be545a611a91509ccf0e2c733412d8a9604b288ec5492239448e1259122a21b0e2c8865117875a445a8b3c2330aad3c5e3928f16a1f3179c87c50e78756439a876c64921d9431e1d590c684af165c12b4761849a1d8277dc3a11df5027e1c5809ea13314b484c44678a9e119a277c54b09dd10361d5840c880f0eac20344058756101284ac24d21290c561c6831486330e3418c431b871a0c6a240c3ad09010d9e1c5836686c30e2c1b0435f87160d7a133c24904cd425e12590968597093416542cf849a0b3a244c3ad0911120e1d68482896f153425b44b58a9a12d2189c38d06250c5e1c6831685a7093416942cd849a0b32168c24d05a10a26125828887a30ea41e8440987561022205c3ab0815121e1d68486895f153425744b18a9a12c22b2c5490ac913de2a584f689e7152c27944f18a9613c227ac54b09e9454e1d491529e7f130479f44b38a9a12ca0f8c24d03e11ea61c687a8a2cb078c093516382c2458640b876590a21d928afc1fb03814576288913ca2b7073c10f4803903a200a3d9c8510f6545660d281e68b6b16f42da868a9be7167c6f951578476131c0c5515580c601b41f7515380da16fc1e851518a821c942aa5075835a41d28a7c7250a26045c89a90df228d45361b69148a2971aac29686d8890b0eb424251498a2644f279fc1471e7d451e113836d228b064c0e251438e3a151489d8475100e2024435886110261ffc2aa81f50941450638e8513226a44fe114881f038a1dc63e78770a27b08d4893513b833e1a9423a84da9ccf1ab41b045598a8215626fdce671e5e06f46fd5139871a05141895137902e213e428884ea26b150411485130aa938c620984211c6144ce753901d091e413a898c6f50dfa1b52242c649090944be0d180bf03cd3cfe2a6866b079612d2734ce691e7e123c79a512d996a35642478d38a2573a3c7f5848f1fa9)) (q (ReplayFast.packedGroup 6 0x13c024804d04ce15ec2be85a30baa0a241ef8c8d0e12086425a910b07160e341698d3d074203cc6568c611936327464f8ca90b260164120809101f64b6483d40f399ea0e840488c7101e60f7c66840f380b20e2c1c682d30482342c398872f078203cc078849922163412685c77b252a41ec16f85931a154b6639c8782a5af0e3496ac5bf00da099a933c09324ce02f2969c78504a14b465f481c4a59f16748b652cd81261e0c3a980bca597137c86352c98132179c1fc52c7812602f2962c0150046031a961c55b0a7d4b0621083b2a57f11243ed52bd87160e3495dc10d0c920b4a95cc5ed0c314ade3d2886c97ab0db45ea52b5812202f2959c5e31c814ac60f0906aa55f1bec3848688965f2cbc1b78b3ca55b19cc19e52ab8b4e01641e052a98df61c2434552a78b4e4402952c10302514a8e2ee868aa5431884318529f86f243ca94ec69d10454a6e39191b1846246c294cc7cd10d94a5e23a83f30a0640d28fdc64723f50bfe32a82ad06460bfa362c69d0d894a5601f824ea52702e411281c6a52308ec0a385650dea12d2947c5c3244e0fba8ffc0d723fd4a362108e90a517051c0c247f3846603443f98558a51301ec3a38792a50f08bc0b08765102e1562942c1b10d6e13ca918c71724614a0e395868ca5031cac93d518ba3160e6a93fc1930d3a0d3a93ec383220d49ee11c8564a4f308cc5f052778466156293ac1370ca612823ddc7bb10d11de63c28778a4e744ec36452718c3e18c23b6c8430ed92156329926d10aa206c401855903ea1282937c151096d49b6329867aa4d706840f3503f9c4a21648038421207d49a60858107043d40ee81d8e3b082a4052834d0692025302609a81371811499e28683f8a4cb1a6c28290fca4c708b41bc871906560e5a930c38b034a087a92fc1a506c948a609f9228a4bb48dc16a525b809e04a25e3c385178d462611a9188a4b31a948d551d78a52475a92bc1a52219495618f8a9ca4a714cc928c2392209493e11890f50e46438c3e1839aa49b06542838794a497089438a80b916e945864119160a1ab08943ae876f21a9492684f80e68eeb1dd407350e18a8204dc8708558a48349040d582caa48f015c130524183e249041665245822a088c0e251ed845247b2921c69b0d89490632384f28ec31bf43b083168293052418947f388aa1fcc40c523f818a0e04882523d862619a41684efd855a3bf291dc2ad069d48e64238630a46f0404165523582a212d2919c147096948c68b5922fa2761b0a916c0d1019e2e92915c3ad075613c2914c65d0601489e03880e8a44b188412c9108a44705f40935221828e424a90fc19509b54876416856ea153115c22a85a721520fe290dc197069d48661418057242f1ce43cc51b7822246da90ac82d0fa5484e35a828706c947f61c591fca423011c030802ca41f05f4266520ba27645aa8f9c7650f8e0e6a8cbc6ab232d47660d3852703d9466e34a836495270a1454950b7a3e61152602c23703d93006404881497ef0e640e38be98ede1f2a5f0c0d101cd2f4e42884dc96eb181c8fb47fd8ffa204c2ac4a93858600b24c8c1a1034600b23acca93046230043918b7524161d623bac14f0ee91d664c88a930eb208e460090b717c22fa431080cf17ee02bc5e98423083218c486d845497ef1d7c07386070eae47646024bd3a33644140f68bd3031e069c5fb920123821fc640487f0a417300454980cf216e2f844c8875924162fa62368be8a4171884293853317ee301490086070fde458641f8630a16f11bc4c84bfd8c2e1b725e3c1a5220d2bae2ac916102c9264e1dd845693232bac6028bfd18022a4c119875916ea033c9058be1132202bc073814f1032143c8b34991a41e466c848850f0c421c8411985412336264c4c89167216e449c409875b063a438c5e990f522120d1412c88230c9a0bd45e3520fa336264c4c884f90a5a459c5fb875b17a61d060cf86a50e81482e3908233036a103c9058558a41b1bd437e86daa4171884409881921c6053c42190f523de1d0c31886330122178c018858f017a482630692078eaa20ea902c28905352bae5fe8c0115262dd428882332336264c4c89167224e1d6c57552038e320dbc8d846678cce1c3a900c3f323ff188c22a51fd8d620d8c8fdc6430e1d47e631182a4a3eb172c8f8c82d0ef942a68548776a3cb438c87a45f78bee0a2259dc6b506c92bae1b78bd28eb32cec8f28be10a3a47c48f291f9180a1ca46008a9316762f8405c822523362dd406780e70eae1d640a790e30ed61f2487a827b0e4647d48fb839b17a617f418e86ad220e1b6c0c78205041e156c0e1810f022e061c57551f998022a4c59d8be10172089438a860716ea47de06786210ebd47d60c9836d038d46961bd91a4a3e745cc07351f195262cec8f28be117fa300428b80b9044a459c40c814f01ce033c5ba51ef819e039a8f2d1e5167547b628c91e98e2e45aa8f2c46f15262ff4112919b1326264460091eb180a47941b691e917a547ae1bd91baa3d32dd4067875b22ce06fc28080e717ee1d5c0d890e3220e479e13d90f4a3cb2a4c5fe91e3844a144c89350bb8a9a42ea8f0c71923bf0e648eec6c523b720f43e251d98fde11541f883f317ee1aac8d151d18242047c016519ba3362a4a8e6c4bd21b9466e8e6838723a22f846008369180a) (ReplayFast.packedGroup 6 0xe34269cbbf06da2cb223ec2310ee9114611892028893429c12f409784a634d404b8cb2887b103c063425387160e3491b42478c0e1d7a07fc06301f3096413c4097a57a123c6aa406399d24b7407c80ff012e11f4224859300c633a46408443197503e607f8247012e11f4224859300c633a496b80f9087a18f421684d31a02343467f8cef1022094a21ec09719d24b7468140f981fe11f41238035012e11242c98ce925ae03e42698d011a1a4b7c67f40f981260e8c07f847d048e00d403880970892164c1208c9f19d24b5c2fe859d04aa1dec3c1877d0e621d2c3eb882d18ca33fc6918c5b25f64af42d383c1077e4b9c39780790b92172c694813b0c3e114411580f90e36080c91c40ff88fa091c01a80970892164c031840f087610f4214843909a634346408d031a121784049907b0ef61e0c3bf90cd0ea620dc07f44d3a5ba33a2123cce925ba025c6348ce8812f018c04b843d09a6025c305847d0892164c031840f19d24b5c214843920f6091c3bd87830efe321c69d8d3f219a1d4c41b880481ff0fe405e850d01fd091e674826b09a6182c23e84490b2641ec1238c5f0efe20dc3c187530ef643340318097087210a4305847d0892164c2078c7518de201607f85e124cd091e23e860b0892164c83d877f106e1dec39885a70742018c04b84390852134c02c83c10a8a091c4028d5b1a8e33d407f828b0d7a346a402c3df012d134e269809707be3572269c0970876018a04bc0970c1611f42248593048233a496b84d300e241ec3bd87830efa1cc43a587d7105a319462d8d2319064bec1d085a725ce4bbc1e080790b9608ac09b872f01be03dc07d8773100a49d2269c60b08fa11242c9907b0c1611f4224859300c6103c3c187d7076642dc67440978c1633a463b90b7089233a496b8d230b4e316c057847d0b26018c207805920f61dec3c18731219a1d2c1e083bf25ce01e4115813701a2110c21784411a62349469687750bc2134c04b83f898ef182c23e84490b2641ec23e84490b26018c635c40f1a79182e674826b08fa00d401d804300c631ac21e8c5e889333a41358c9f18ee182c2248cbf1a5e31943ec878518fe11f265fc60b087a018a224c47d193e018c9768597089235b2305cc9f0c1635b465f8c9f00c610ec9764cbf993e182c6b6847d18ee00d483d8c9f00c61e0c3eb8c65087634ba632c47d006a018c20783b28c17327c648847d18ee00d4031840f0b2e31943058d4b012632fc3bd87830efe43343a987d7106e0fe405e860d0a1a359421c83b31a5d32fe23e8cbd8b2e31fe01a907a8c17327c632847d1922165c63b803500c6103c31e8cf720f602443bd87830efe1e443a98837050202ec305860d0c421c54867910898cb178c2f08cf70c7a352a23ecce904d632f423e8c65006231fa65ed2e908fa018c97a8cbc88fb11f46688063197b10f46624cb78b4e172223ed2f918fe33740318cd1198a327c66c8ce925ae332465f8cb70bc610a41098703087213d404882450b1e169c135826918ca32f402c847d0e8a20ac97383310b9511f61d0873110421cbc1e0863708fa03b424c8489199932fe64f8cd90b1e33446628063081e18f46658093087233541458cbf037e1af405e920701fd4bee63580591a454be666880630876331297bc7990ea64ad2668cc9f19b21644031840f19d24b5c13583b30fa620b43ec874d0fa21cc46648c6500b2169c95392e7078219cc0aa849919a211bc266406399d209b403152f5808600dc63252f38b020a22978c1e1018d4bbe048809319e218f4692479b8fc21dda137c5e70f3643e2031c06304de4bb697685930b223312976cd2f0b323362137c06304de33a2975c57b0c314b4e9698830a5d309ac67452e587160e3408082d2a5c704dc93686df8dbe05826b7d2a10f3a4422137c26f19c13506226847084df167496b8d411a6a35bc972826f25d219cc02192e30f254ba6021838d067a05543c987830e9631e4973c05900f54b9602186fb071a1c24345826b18f201643c987830e9601ec0aa8adb1a2d167669a859d19c14ab60aa92ac8b3b4b9416d82df05ae16726b3c011003a04a22cec04325ae35046b78d1d1966345c2d3826f18f201642ce83b31ace488c6b04d6783c6077c6b3841f19294b9696e8d0ea5c71df441692a6a5c301640ad807a99774b5c6a08d3525ba32ec686804320f62044634c26b18d14b7e408907aa5bb0e2c1c692db859a0b2c2be801d04cd487604880baa16f09ac6354d3d8f061f5c1d94d0b8e760eca682c57b04cd204601b87830fae212c21084130b4e01643bd87830efa1cc43a5882d102201ec03c85c90456034431590b68c7b0e2c31dc5f901560a222cec38d0fb21f4c3a68785105a01ec12a85cb02aa0cbc339833d1a2d091e2d38059048e178c83d877b0f061df439888210e9620b440883c10c7e18f431d807b0b92172c30f92750e3603ce401882880c733a496b838b071a03cc2b8858d0ae615d42ce859f04ce014c00d801d00c60a241698c791a8235bc6878ce11aea33e41d085a7048e00d42f1907b0ef61cc441083c10c7e12648858d54995b48742e54ca98bc6208264fc26d19d1327600a87da81e703cc6744c9b8b2647d412a47478e8e01ea646c74720f531c62a380d70405318685c873281e74b5c1c5838d0fb600440098015005e))) (q (q (ReplayFast.packedGroup 6 0x449e1199126a2f7141c8bd53518a0e21822aac5410aa94d3e2cc934e9ce305347384cff828a33fa640c04319014a4625e9290a4ff0dd493f51a5844e46928ecc23923b1465e2949196a39b08ec8e651d58a564752422c2451089419e3929066a133152c84c534f80860eca9a6c1a506cd4d2e2c8884aa69302442f18280a68f137c2055345800e04aa9a1c4fb22d14d06023817b025148d63379234a67f16c42d9870ea4e7195418051ed8e42181c93991eca67b1104011801503ba031a99dc1a709e54ce62f4859b0b154cde033821e9ce3098c18c445381a2114a72dd3371ce20b6c72d533785ce0b747665335872643948845333825207a2998cf8705be3a52646cf9305be3aaa03bcc8d00ed4cbe8fd82d0a65b08b40b0532b8a0245aa475c8e911d6162a994c227046208b45235327a64e10742098fdea64f3f3c20b8fcaa64b046456353238a263a82990c4750a0e3a7298fc36b06da2cda98ec36b06da2cd298dc2ad05d54c662fc80ab0a6a14b420546258c4a162a98bc0cf2492459a98ac0d10c3e115a989c42b262302a4273840aa61f1bdc37f86d4a61b1c9c344530b90be30048a8530984520712983c71d24d932762ba8c9c8ffb1c7411787fd24e94b863f08782a4df00cc970511b8df215242a68707223649ba982c03519dd18263ea88370c114c0e0f08538a5af02240c552898b4e16a4676526f8d16133291cc03500ae4856646807aa143429c3a24d51820234a6025812899bf1d343f14cd7806a015c9444ccf84664282654c2450b1e32a2663c32b19730584633c767072d11f623e8d29196a337c6a8847d1ae6319c66b8cb924de331a65ccd310916333a633d2bd197248e46638421007a163c1d985e30122108401e8c669af348548804cdf99be35466a892d71af14c060118122a5f7015c43552d7a5ea11f4207803b1ae6164c21492d70f061f5c1d98d38a5af00ec9824d519a5211f2658c1010245319e2a4854b260511f697d854b0a9211f46bc8d51083632c404985e11ae6163c96b86b90c1a20e43a980bd036a14e4980930718cd4b5e97d847d1af235cc2c78cb11aa2024c2f0841b26024c1c2a4854b0a6e319e21c8cc725ae319c1f58cd2a60315242a587830efe1d4c98053079ae635e465893058b1e41ea981c7d90faa1d54980c837017a18340da9266a5af35cc97d847d1af2106c2f080931962163c2a4854b109621cc3ec86b90eaa4b5a658c03b006200f466383e318cd32ae0bc81288e771954411447da5f611f4672803b1ae6164c96f8d390e76354420a83b2994f08d4392839b20de45a223ed2fb194e32ac652803d1ae6164420a83b325ea10fc65880930faa20dc2a4854b260206d429d86b908f94c06652803d1ae61644929d2530765348e2a4820d042a152c69152fba5f632d2655c3df19554bee97d92ff87be358a97ec17d22294bee6988d591ad6122c69c4d458fea1152676c54d0a9e33b48a98d44a5f3040416852f58a92153c23852efa2ea18c2974c03b20f54afe02e85af077d0136026859f257d111e0268df3088d494e3ec87550179111e38086f90a92152c223853724a614e296fc44525bb167c8b652d78a7606d405e4d238a72348c0f352cb8b02122295ec54b0a9e4a5605585f9081934a62168d28a47310c491c526f885248e2933c6b90a75494e0f286d6a473152c2a78407080a004c901c5730fb547e60808128a3bf141458951c981ae47e28c0c7010df245b40f1859f0dad43b611490b79aaa45aa858c7510e913596391861f0462357669e839a9ab71c848b38d55a2ea18ca6a5c0bb0ea21cda3ddc6a50f763bf26a3c723072934f68c087c89a77476c3614d318a9a152c697c103090534b61d690ec9a53152c2a78d258bda1012691c5490a961b4c29b4d1b8e2e1b22686c7290a6649ea5fbc5210172089438a837b23922fda684c6b703620d92681c7190d36477a680d1370cf533fe19a83188b9348542e44cf9a0ee0b3a67ac33f25651fa63a987e899e31aac2774cef8b2641ea674c5ed081133562fc840a99a306040b8821e999b14dc0d3853e999714dc29f8cc9834e13da662c5a900ae097a1fbc0930bc20fda65fc5a700b20efa65dc5a9248d32ce2d385ca995f42b43994ca38ab6418a1fbc41b07ed327e37e86f50dad324e337926e990f024c2f0841b21620fda641c38524a5320601d80351b0131fe14281ad06bd31a607d82db057e31a43c94c77a15a1df263ac59900861e4a637c8570cf531a63d3877a837706ec1498c9498bb104c6494c5ba34a1cf43e14c59844e2fda62bc78512df1664021907a837734740dd8c9488fb104c2f0860c8377338404b81bb1946025c67f80f1007e0b6c62d806304860e2c1c6828d19e20d044b78b67177e0a7417c825b252a1dec3978a85012a11f20ddcd0f03760a3467c41bb85b61664021806307160e341a0879316ce2efc3bd87830f021df414e82f90f221d8c3df882d0376315c14b8a85195e08c42f18283012a1dd20ddc34107160e345df806316ce0bec17c82f1053a096c1cf824301e21cbc04a81bb18b211f454241bb87160e345df806316ce09740dd833d15ba19cc116811706fe1c641cd87cb0b96080c2ee8c5c8377055419d811d0eb206ec62f48578f9a215a632c4372595317e38f867b100b215c3e6839a8ebf1c7c1cd460b8716) (ReplayFast.packedGroup 6 0x45fc8c654798e4618c2a21c3a9074e0fba561c235045a089c56148f9a88623e266dc37919b650129cbc5b7272d51de3d7931aa8eb332429b5137a26e4c1aa1ac20f042e02b484d52738be2116c202470b8e1a1c2c2f98289286a028c10f50dfa4e607e41a7503f8466437a804c5112461389671e841b20792166712903f10b2108c20f9008a8e748748e054718cfa498a6a2cd450f95437e05c851721bd336e2908cda8cfb215c33e546fa036324aa36c05d04c1385e05c850b1c2d18d628f8634a8d7181c3625469840e1592532c37706d62992a33c5272345519606880cf1745518e3898231065a4a7c42b926ca8c312f40c34ca399464172a2fc5e90c31517611a8558a8b7144c9c95459834a0e041b154578c26162aa2ac83d0d7d4e8e39293a2a44313049105453821a121aa28c5250da9513ea27832b065a2972a27c7590662292aa26c32d064e2d925c0c31f1701495692a832d064e2a0a92ad2550eb129b6536837906f6298a536ca6d06ee2a52a25c76f0391512600b8025018d511e1e4806ea88b178c43948db864e236aa21c325136d510614280aca86b029ca1a4e91808600fc748543f826a26c2a1ece151fba10547e6543b8c0e418aa1cc5b707a150de1a08850a64b046c992485b806a216c1274f3780b2015c79b53f18a8a4fc2a1ac5f3051150ce4089304a85715c4a15543185ba3dcaa17ce71058d4a36257928c96930dac1bb8379169150b62d48f36997304dc65c4e2f9c5e16dc1f7542b8ae618a2a14cc0306f62ce2607c655181d309e0ca8193184d4d5e1bc9356a84f2c641bd8b76968f2d1c59c836d17a12d1e1bb836b168d50961bb83791655506e38686ff0e161bdca0d54238be2102204ec09d0136087aa10c01100260372a0fc10906aa0b2aa0ec2ad2451506e8898266a8332b0c08d8ae6a7f30cc49fc5417825e0c6aa0ac1950405504e34d8c24a823145427f8bdaa81f0eb49428a2ca283458c0fc81172281503602c84a2a7db144c9f6540b86ee4932a04d201280f1fd43e55405844e0ddc1cb54039a1214e29e1c51127854e4e1969392a803089c1bd90f327ff215c9b653fd8afa160431453fb845a1c7c94f851b06f231bc3e286e7107a440a9f4c54723821a949f4538584464e141cb53f9822e08b41bd851f21e64e163e387cb0eca1dbc9c246df826a195436f53f786561d629fac1c5038210648ff4c6f866231bc93147718a3e1dc29f9c3d7096d4fc6329929ca7df09241268314a7db088c8b58817102a1d943b59385a70a05829f5c85d0d854fa64048868a7cf3efc2ad8fc2a7cb00d442d93048c4b189c31253df82a24f7c6494e199fc638647e953e3865632e26f1c11b0172378a65cc22d19714f8608c86dea7bf192418d539b863e4e6a65cc11506ee32e29eec04b024912be1d683a9095d4f6e12683ad0c92162a9adc32726b5458e117811722c644d29ecc59720f54a360a584b49cb3395472c84131cc11a06751928d1bbd19f634086e30cf94f5e0088266a7ab069c24353d386de1a7436153d181ba087a9e0c71d0a1e4f029d1c23506ee4e8a9e7c3850dad4f362118e1ea797442c27b53c9a3821fc490053c78232045c58c47718d861dc40e253b3909e20f49d953c58f660c029e1c37926bd4f066808552a77f156c34451858e4a08b428a918524c54ef608b81c8a77714b48d146df8dbe19ea3ddc5430f754ee638e8558a76f008c00e80dca417054418d4d1ba416346a9dac13f094144fe08b81191671337e89f916a991b323478f407980b24aac66f80788f1f1e3c6ce53b38d821b9c33d53b18e2e4ebe288916aa75b11d425053ab8a320dec9af53a9897248d2999c02303464cca9d3c20f06351cce3498732a74b13d427781ab22154e8e28b918520cd4e863b3932ca73f1c842ac539d8e42154a998d3311dfd4e6e1bb935ca7330d6410f5397878a18a2633c22d022a0ddc633816299b7336c3e25395a112383470384131c114e4e1bb935ea72306c40d48486a71f00d4982805910b54e360a88318889311243bd4d0b8086342a9c5c3df1a19038e84f80e2a713089c1bd90f2a43b20243e247e980761fa490e478f9b260b7c6d441cb8f1e0fe20e4c1c903e6072a0b2c6ff0dee1b5a0b1c16503ea058a9c3c11b22814e160fc81c4a70704647395381a7021d645e2832915d14e069c0832f06462bca9c0cc1706422c52783cef31bea1054783537f8a521b529bec65525314dee8648cbea6f306c41b35377883a37a29bac857072d4dce26284c706794dc69ae8bfaa6df0464176536d8e2619ea9b5c22f0ab14da6209884a9df71a6c41147e18f1a1f8477d5367883611529b2c0331b2d4d8e08c8160a6bb08d49ae53618d3e0fe29afd16920de419a9aec7252396419a9adc6550cfd4d6601b807921d743ac4255137a26e15629abc32d1f39384e70984131c214d569aa8eeb083637a29aac421082637b270cc4151c3139268119045082a3922850d0a100f117262e483b2a6a717844395339909a19ea39fc2490e7d01de01a807698d318fc634426f874609ba575c22f15d5438611790e0858f161c16348738b2a21ca99ac23126694c2e27d930a8b3b4bb42ce48118b2a20426b7c6211add46ce11891b28b6316c499c532b84524caa98bc233262d460629a9180a403035c90051c1833e47028f7c23123dd)) (q (ReplayFast.packedGroup 6 0xe94018858f048a02442f1856f0eee42e439c84792555560e1f58f7eab034c4c10f44e58bea1394205557f8c760a2c1b1557daa06121aabdc0a508ba101aabcc4e5299955de27381d10a7155d61ef8f8e9b4f0f8c6d3557389be121a6d3c3df1b4d39ce73982df05ce3dea739ce8f05b639caa0ac4cb2a7542be06882270a8e52246b287cb282a42ba96bc23b028a0cd496b54f58cca53d2857c7c910861f2c3fa875d0e4608c4938861f01a2163c22a80e70bc202c430690af07f155c62898ca6aadf089405c91f6a19f188486790f4aadb0db48c7556b864a45faa37d46f0f5154560448a4a90771834a8a883a965f2d245975569818a07b2ab3c093037e106405e55658b361862ab1c04b01424bc2a75c2ad1ed5199e2a68666a2b747ec16942478e2a091a256c5750c310d360c9834c83ef12b41e840eb800e04a4095816b22b5039607281f701d519fe38d87c70f92213c42194eb0cfd558609a8772aabf082c10c81848ff345ac24b87f91029557638c81950a1a3162600d16b18021372aadc6e7069d55661eb8466a8d71c54a355175a2ea459aaabc43f0c311ec61b987b0a32707dc8c9883ea1b7436c9005555834e14b4869829703d9554e3328690aaa318846aac7211aaa53c2aa7c4e109013eee7dd8e7c91cb192464948e191ca23840164b03aa9e4fdc581554f865a0cc456f554d88ea49d28f9c22d23e5552e20783a72a8632baa85c0fb2a151eb63d68830a85750aca2f45d98bda102a2e9c5d30bb2162a36fc8db13e227d44d188e5045a1c4c36f554984960a6aaa3cf8505be3a4aaa2c5911e3d550e2c185770c3155063328316aa7f26440f3553d898e54ee0448188995f156c42c425f995e097aa9cd2b30f221deca4b4039807206f405e50499d4640542479048aa6f08b41188a58aa6b178c3065533848a024439754a9848652a2a98c599008641ec3c187d70766103c97a53b38e320cb487987c727661f1268dc7171a3554be739848f1f1947c62cf92b8a1bf164c98291f119651126224907a8f630c8c15686550d3a1ec4426936c8f631ec43dc90dea8ef51dc3de506fa9e241bca44552d834e08e429381eaaa3b141442f4d51a4ae06948828d5103d5487e283921e8fff20243ff41af835e5472a95c0a5081154a60a39527846e0612a92c8632a47213c9b65401864e5002a90c1b10d6e0d8aa8fc7cd0731424e33184bf212554760d5802ca3bb47741cb551b8d5613da8dcc1b123711ace35786b30b154c060099300aa331ca436c55178cc61a22a8ac785292d544e2a385430bc20fd2a88c7312555543e02c83bcaa1b1e4404a8283032e1cbaa85c63f05792ff629a8bfcaa13007413182ca87f317841fc54e9898653a2a65c0d72995541e1c686650e1d33560558cd4a0e341c41335505a3f60b32a81c6450c821c3a71bce431c4e122c71b5501883e4d2aa7fc223044a2942a7ec2310ecd53ee34d85050d7d48be9178552a2e3035c8b8548b86f6522a8e5c725239553e6330865f0b15515e3079456a31708c48c554f78cca0ce494154f58672469a8c5d18b01d11d9e3298c5e8baf1d9ca4445d18ba2175aa79c6fd097e4c32a78c72124ed44de38e832d226d53be13b868e8baf175c86c54ed8e4e1b52a75c6eb0c6553a633184b488ff11fc27b4c678656319aa73c5bb0e1d539687d81e8a9c71cac2648564a0a3122c82854e1846252aaa6fc3352115537611883988f3b1884318879d054d532e31191ff29960a9aa6dc50508ea413a95bc5470c464adc15354d9a316039aa6bc14503051cd601f87930e6a047233ec2310cf952e6a5c9020a9ab187ca5554d381a24a6aa68c50522652ff61c38bfca99f0de438c8d3b24c553362fa8404a39708d48e554cb8fea1e8a8d6c723235a0e52a64c24100ae4b6696c824ea1db1c8487654c783f61152a62c45b01f9530e2cf843b0c3152d62cf84450c3121c627d88708be717cca5a4f1d8b323c72a4dc5fd29354f7e33793dea37b188c8de4255806a0952a4bc59725d14eee35593baa71b19bc9c65257870a495a716d4431c5938bea218e2ea73f525c9cf51c7a38e095a71cd0131c72105481c44e389c606caa60ca1508ea2892a5fcfcd294a3b82a5ec3c5246952ee0248df2a97341442478eaaa93b100c29c4edf9dbe379a9ced49d1cc54bbe39092ef273945de39091770c6145fe8bf9488a96f324c26654b58b7218a2a59c117270952c601894af884221caa56c5b708be18a2a55d18d22ff45fca3c4edf9dba105476f4dcb8916372a850c057214152a602e90d0a94f015c02c8eb4a94b31d48e3934ea0cb164c8324f1d8b2a164478e54a38b26165c2cc901e9f773eac2478fbaa9430174121809921a1527e6c98dc1091e372aa4ec48f1e1d52461b69490a16f1c8485b54538052093473381b2a413426c0c546498c92514a6c8c03f1b2102ee2f18091241202eaa4dc595031952661b689cea92f1c846aa4d3d8e4634f48c7549587d209e2a49c4c121b952460c98c58a91f0ca436f548d845a0cc4a44467d8e3e19f41cd48f9a4d2120a46dc8db11f1522e0ca850126115226391839a981f194c6074d0b8b32342a46dc33111b5521e9ce9175a2ea18baa42c22d02bd472e8e58f16a2fb1c848be5323822e4c8aa41c23529031c942ac906f231151fe37b87050d1551f62d48c9aa8f7) (ReplayFast.packedGroup 6 0x387e1d383ab2a96387aaedc0cf12a932be6578caaa28b0dd48a249a587520eb44d28c9313ed56be1d483ad2b5d4c1e38e83a9075a19ec98395c98caa5722aecc3a9075a24dc6498948abaf0ea41d686530caa56a2aeaca0d192626aaa2ad45510294f169e287bcaba71c9438c8a38aba30decaae5499a932247a15fc63f057d560e11b81e7041e061aa0ac33b2829510e51091b9139d4da63918632a5f718844aa52f1819e2502968c089288547de20a8fe4a1d7185c36b5073a5a2537281dc0b9262d404e0158021004e0064468853111c13ee64e391b914190716113819503893ec634d87190d853a6e10a870e92d725ac649897e8f57199418a42bf81f60d0415f87ab21f10fee0d2835e86a7003c3f583fa8533112401583a700320eac78a83531f623ee481d907321d6404c81c841320aa0a647f682e105ce3a6c0948ea0a1d7143cacb93eb2b2e34342818a20a0e7565c4c190570a1213f44cd8d0d131540ee7dc8fb11f7b0784ae640e38466038c8a84fb986a63eb61d383ab1ddb36ac80b4e3985ce3a92715c40f1693009c00c80c6965f2cbc5a44e1faa8632ae81d9073200a106c70f44d19c7238ac80284191c3d0d4e78a84d11dda25e4224802b00320d4c65595cc9ddb134478a8fb1070e00ac00c8eed02525732776c46f1f5a266c4c595cd0a223bb482b4fad88920d4c0bc95cc86a7161c01583a707563efc16b8f8f207a405c168934f067e0d4c3e88fad1ecd13467f984d11f6300ac00c812b2b993a6e7de81791d41134678a844900560e9c00c83ab1d361344802934f0fb21e1463a82e105ce3ec46558e969d37112401583a700320eb4806934f0fb21e1463a82e105ce3ee46558e9a89a33c54015801909a243ac4bc852b130611d4ae6897f2b4604a2875c2e105ce112401580191d4a32ac7df44d1874e0eacacb90eb09a22794062844b08de185c5108511145943ae1d38d0b20254316013801908824bc2839c41320e538ae208841f1c5541ce2108e2a9f5b1e4487c4f298b4e35e2776c02b0032560a6ddc59526d136ae71e89b7882a40f242dc6211281201631089608cfb43ac03d462f8dfa1bcc346444987520e9c1f7862f08de2014224831d22ae05140aa85dd04da216c4db89a3065a19f242dc3a9064e0c7c4f88dbb1b563cdc01a8747049d20161d483a707de1774317846f005600840138019089241cc46d82ef0cfa238419889f08cfb0ea41d383ef0892170c136867d0c5e11b46dd8f371b56201442d4dab874e0eac7768f01082a104c8628dee900b1c8c01a824f0ef61e0c853874b00f60cc44b08a050c4218cc423883f0fea438c98a946d22e111261d483a707de09b413a867d0e460eac6d58f291f463ec47d68ed51e6e00dc2d78d0b0b321054209844925f608c48fb467d87520e9c1f785c3118e201447a85dd147a0cc433e480587520e9c1f7862f118e170c11885dd25ae28f44d9871f064e20149ad4dbb874e0eac6dd8dc5082610546e782971b0918be1d483a707de18bc518872528ba207c3e68f170bba28f4196898e8c5f0ea41d383ef0c5e1774ad5462f87520e9c1f785c30c5e230c11885dd146a2554310863310921f34643d489065a262a317c72128ba1c841d483a707de170c40c814f108618cc317861b0c42187cae883a707520eac23884671282228c06486050c0e08cc0738c8708424012ae8c72107520e9c1f785c31032210c31995cf8c3e18842348944a8db16bca3655cd874e0eb4ae5d0171d4a123c82555c99376324c50e55c78a5233c2ae2c6ff0db1546e1d583ad2a35570e06795c18466039aadfc0af01cd4926119924922d556de0a395b6ab7b149467855bb874e0ea448f8927098a0fbaadcc23322ed510e2ee9442ab6f0ea41d684bd096156d61d483ad026a04dcad9c9af19262842ad8cc93134556be4558c93117556b638e8552ab5756ac51a8721147956ae38d871d146156a64838c93122d33c61d583ad19e1207628f8511123d1fc68d087f11039569e0a384b09fd312fc33184ae8ee3046c3b84fd19fd23fd42458fd0ab4b149cacb55a387520eb40a384c10961538e11d94e2999f02e466755a18a56565aacfc20f040e07aaacec48f1d41566e062844aab330cc43b35597834e48aa9f5c51b0a0628b28bdc69b22f61c4c40393eaab2b191424053558c0e45da783c23724c12f569aa8f06965f0dec5974b49965e2d245ea55938a3e2d42ac8c36f2011563e77a8fab05ca3a4a0d9c015002607540d942dd9ce6398c16e8eceab1b1b3c365870eab171164674515987024562a20c461284138760d69440992335b42108c908d8b0dbc3624d4d884210546a64ded9c3a37b401e8eea9c3b00ec0218e1c8bd317a42f5870eab130b847f955878c2a18442c55399861a4e6289fd13f158a046c57455858cca1c9c3484af395e60c94ac254a3a9463c74779858f1de1561618f8ae895e72f141958af2ab07078c09555478b76198c1e853b98b2216a42e45301817e4c0297bc4352571482e80d87a89f0708cc9dc466f8cde482a6bccd7926953df6aa38ef49d97137c3244da5a5ee4aca3f1cecb2aea1084ac18da508463e0420787e32b0a0fa41eb855b1f063df46a08cbeab0b55d42108f7e9d971084aba8785292e3b2aac1c4212aea560aac0d26909be23e4ab984a70b0256021d2c0590b4e)))) (q (q (q (ReplayFast.packedGroup 6 0x201401583a700320eb4443847b0a7a0e9434e837510f2279439994d122f60494adb89e090f30e941ba869d03ea06d423d853d110e201438983a707560eb4820904f203a1b0c20a848f289621921d2c1f5036a11ec29e888713ea0e9482b8a2d036a00ac00c83ad10ce049447e8117264212e450e4867898e415a23dc1f508f61a7443c89f488f711ec0fa888710cd21e643c847a910f147428f89f490cf07d4402887913ea1c4c1ba86c310ce1f348d2487990f207d470f4879836a2d2223dc1f5124e1a5423d480fa64e3f8c7e984111fed1cce4f489f50452402223dc1f5036a15dc01385830032031c30c81f5036a14fc1d383ab2bc6216411489f506ea40220fac1f519e213e4a8d818f075a4264ade880508f6247c44f871d046645ac40f89010e6615041d483ad21c25584ad4473388f60eb40fa9099113e2404ade891f0466201438e8cf109f245ac40c814f1026571c488854110f2546c0c7839d11a2568c48b873d01d2039c02a80b3016e04ec258c73300f511ee0fa95c72b7a11ec8a689e888f707d4ade95ab03ea33c427c951b031e56f4113836d08f6043c66f9073118511ee1b6802703ea571c00c83ad2132031ca8d818f2b7a201423d898b207e229a23dc32d2746378c46141f583ea11ec40788ef08de067c3528543100a0ea41d688b30a0e089497889ed110e1f04101885f025e278425c84b091df203c23d86a503ea11bc4774949874e0eac30b959a91df1ca440289110a66343445bc54300560084013801913da221c88e84b910062384aa689e0914711b423789de901f11ec0fa880f114611b445b48e78e3655ba45bc027081e00640da80c70a160eb445b95e5017211242ad894908ea38d2451c47b101e142c0fa83f3036a00ac00c95e50892156c26381251145203e23d850308f6067c35281f511de14cc686880f0f9a448440285870aee160c2bf88e6901f07d4686847b101e470442f894988da12e44fb48e788da12e44738475298252344754945845a5222473c3ab075a136c81a880b07e620044fb927511cd23be23d81f511de2456263829891df00ac00c81252bce228c1f9846d1229228e1d383ab075a401c81a848f1d31224e38f83312965222638f885f2a3e203a443c71b07520eb442d88290ca61954434d5b113c11cee30f93e888f707d439482990ab6201488e84b911de283445f822b2b3107d640283a9075a1cec0fa8a31144a21c427d8a15192626cc193935f06da2ff449141f58e76103cad586b9100a0e740fa88891442232c2a0894d117e188411994f12aa2204c8be85c50b8e208c35086a31d6507d6ad5880507520eb42a186a5033e11eca6392fb104620a43e1880310d226bc6498a1108ea12840fa8c8690d3150cad592fb100a531c414880310da1d0450888c32bb6568c478822b2ac11d0623a93b488f756ac23d86a50a86201443884fb2b5e19543a08823102656b23a0c621114511ee0cf86a504664c2c40294f11026201c1198543081e1ae427d8c0109b611ec3a0888710d219544118621129121a6a7888191086204c1ce8809104618c46ad86510bc2171c7594741a9e2207c409823307520eb43a088091046193425b812f0ee6033caec48098c4257623a0d4f110261954ae788228e7756ac40283a9075a0e944f489ed10b6279445988710a8213ec35291670e7627821d2c80507520eb41d28a31144a256446388710a82067c0678233142a3e0c649881f13665584ad188f4874b350444995ab100a0e942a186a50e82531c4aa92fb11861bc44348503019e053c42188090c6246ac42f841b14220a6407384c1045623c23a0c19f0d4a150cad5880507520eac27e8553103e206c3a088290c36188423388a32bca03244388233089257644a49561098223523a0c6530caa57643a095ae874b20141d383a907560eb4510894d119622fc28785410aa6033caa8862104664c5c409881922ee438c411814f0836108415286a101d23ff41d2900291970ea41d686530caa575239dcc9310261cec4d14893ab5620144ff8a0313f6150443884fb0d4a26942a98655103620a43108944900b25844658805143228d444989f10a1e08cc8a8881910861c949508a3c900b232c4028a3c924f0eac1d684f7199a13ba402ca19146a201444989f10a1e2584302cd5b0c0a1c8411991511032053c1d383a907564c5c0678421083603a43f98ffd197e43246594893943228d42a08893073a28f4ad58805148a204c40c90e30fde053c421892710462584465823321ea4a8406795510bc603a42c785a508d2172c502882b237a1cc441086572555249e4938a290d4a275c5228a19146a13ec51e889312c244f41b488cb24630e743ad4a45943228d44938a2909f656ac2a94927948a56844934a45943228d4ae38a450a220eb41d591b913ae1a74114837524612866236846f140a27c4af284490ab612e450c9297145233c4af5529787560eb494b55eb93e228f452295432bd3146ca1d55e78ab60a62af2c3eb0531578e1d383ab089621644f45137846a44da480c0cf120157261d483ad0ca65722af0c379065a419aaefc3ab075a208c94e869b288557761d583ad0d3a1a6c4b891b9130525ae1d483ad0ca619544b555b3826e4cb2892c2332249531e1d483ad0ca61954ad9519d8fea1f041f994c72339552e2a285431419) (ReplayFast.packedGroup 6 0x270c4ff87132372150428895ad13f6205c409881510361a6c400884f100e20f4a7d862b134a194c23a84a103f245ba315c7130caa19dc414862b14051b7e16988a289ab0eac82043b187561ccc82043af8caa0c9c33d42d3900a0b4c1d895ab14620eb41d581e513a646e41d794c1144a140c26a43af85a60eb41d78a15076228c4ad583ab03ca274c8dc8a250a06201426ac553102e213c1d483ad192626cc32a95a311ea0ca433d43af85a60ec451895ab075e0eb41d581e513a646e45128503100a194c2a987fd10aa205c47a831d10021fec11b84a1092a04bc087818707d644421d8c2d3076211b450143b185a60eb41d581e513a646e451283f30762530425c903c87630b4c1d683ab03ca274c8dc8a250a0640d42ad9032875f0b4c1d683ab03ca274c8dc8a250a0620144918195075e28c41d88a0307e60a6425c94c1142a13644058801098e49d447a43b185a60ebc2368a30875f0b4c1d683ab03ca274c8dc8a2512460654281840f100a009c1d380190aa21c7429c80c7118e0ec405c8e21091e21ba169c2d309aa0eac1d383a485a70ebc16984f9081e07942fe828f0532156c36f8539178e273c977862112751b7e1d483ab075a46e4a8d89cf04224bbc30d861f08ce270a26ac3af05a6103c0f280af09f2009c00c828d018e14cc5e389cf115e4c5c49d43af85a6103c1d383ab075a550c1d78607074a408c829848f218a3ab21d7c2d3081e07941d583ad13b646e429b88ef0a790b4e20783a707560b4caa1885909aa50ec146829307520eb426a83af03ca276ca078475143a324c2c3802b0dbe0694167835e8dbf0eac1d38e2b10b1135620788870a36200c49542d385a6135414a82970dbe140c40483b08dbf1ab4678880511961b6439486de90b74234705480985a61ab426a8295051e2f1c2fe88050a0611d4a8c83a9075a202497d8a11123e324c11389af064e45fa404cca725de0c9c40444d585a6103c1d383ab10b2009c00c828d178e031a169ccf103ca0e9c1d589cb05a6216414986dc875f0e9c1d583ad206a403c209904c85a7140c0f2858700560ea41d685fd052a0a5c1d88475075e271c64982d287630e9c1d583ad206a403c20a8e34875f140c402871b03ca0e9c1d58475109a19541d88f89200e3f7c7818ded075e31a21d8c54309aa0ec449d46df93061b7c510484d87520eb44e38c93133d11ee0f2880506d24e1c23d46df865a4f02362c6fd0db111ee1c18970876318848b041f58d8a44ec8b441e5900a11ec36f851b03ca07d441394c70e26209c9e989af10c60c9ca9143a59c9238c4805841b1c4d07d60f286df08f6146c40283a503ea0ec44269056876311ec36f81e5067e00ac2c382d30a3600840138583073a0e9c2bf83a907560eb414482670ab64104827901d205e3e447b48f450c7e03ec1d783b10b5e179ca5041f58a361c4caeb8907064e54949e941e58dbe11ec28d802b074e00641d681e503ea565c899905724560494107817b02fa455c43341f5abce07941d483ad19261b7c23d851b100a103c38981f5005614fc493884d099a051441393d31422218c427926d063a1d82426cfbd1f591cce2ad903c83cb0eb436f847b0a360e9c1d581e52082407420a84131c6e0a5c83141e5875a11ec36f840f03ea0e9c29e85371c3e07940f0836f22551b7e23d83a9075a1ccc45f95a511a2279436f8c9313c2536c23a855b20951b7e468847b0e6622fcad289e503ea0e9440283a7075a268c32a887113c256dc42694d1021e1b7a426d5a513ca268c32a887113c256dc2a187130d3a404c194936d109a208c42d89ec91a311bc39948bf8e66201423d8713074a575c1b7891511a20cc4116937526d91cce3998867874a11ec413891e8e6722fcacb8733117e565c402847b0e261a742c3833f0056009c2c1851110ce0b4c1448f911ed20d0491748bf917e11ec41389e8917f14ac23d8733104f1a7411a95908e6711ec402873310ce1a7451089af0a8628c4a63871325f6209c42795a326da0ca4478473390ce11ec40287331422531c51089af10e31d043ff951c90cf0ea41d68c932a96201423d87130d3a219c50894c7144254743e0882925f628c2433c3a9075a324c399c73308f61a744339009046622ea433c37312fd1cce23d880510e21ccc1b989828e6721c434e9009046622fa23dc3a503ea20141d483ad12561ccc6498a1d08f627d42378a3910e25684516447b83ea0ea41d68733192628741d2892b100a103c401847b145a21c442f84751472202c400927511fa219c477ce1f03c2156cae6480389f2565c9f5473b8e361cea399c73308f707d41d2892b2b2e2014ad28a390e3a150427c847b2b92259c2a988131202208a399c1f513760e9449588050e6628e451688ef12ce24042a1847b2b9220a44018741143a21e625c82988e6707d45168543074a24ac23d88052b921c7427d95ad129a204a23dc3ab075a1a543528cc914590e9640281f5074a11ec43c8a3904521c74399916b1026207c3e689590d2a0eac1d686a5145a13dc40a876b06da453c833914711fa0c740878089223d256638e85412b92253641189671203188452048ef8e36290243cc46f07491cce289846f147111ee28f81f506ea06d419f83a7075a11ec1c4912a88f71a74402871306ea1b0c432876f021e451a1d2c1b503ea)) (q (ReplayFast.packedGroup 6 0x796116801903ca2844148948106de28720f2c22d00320eac1d68545026e079446195db0522574c51c836f29ba1f2c3e082032a3a063c51084f705a71bcc34541e58e4a5204985836f05a628b40f284f92b2d0b4e00c82918e4e1a2a0f2c0190ce6233c51695970a5609e44b38a4113ea09646b786210c0900ae3a191c52211009e192802b004e22ac49b81c3135e0eb41d591b913560cfc00c934309f6205c40988191002438c403814f03ca12fc4d3813708ea128424f86e70dd6135c88482a528da1e2c85290f883cb112403887428387070c00c40278656009c453419986d24622013c02700560cac18e8198833b1994194419992660a4400c83ad075646e41d48c932a9625fc09b89830cca0b4c0cc819d03ca47243d1881b24ee0ec44c541e5867e00641ce881903c90e76311887f073a053c1d8898b0fe643e43a1879900e601d439c43b180320ca6262928285a708b400c873d1026079693b898b0387131414c412584b20a9a013c02b06560c741d683ab23720ea4649954b045a24cc4bf897b026e0a44013818f0e7a204c0924027852200640f28217004e09640e142918e46263a0e1c29103861e8a148c2a70c42263a0f2c3a90756119c4c7861b0dfe1c8c0f287a30f960a94a6e827b06d20d920f2c98f0e46070e40d8125a8ba11b44c54039832a316a015c32b114e033c49940278cca0c6200cc805004e0cc41d683ab03ca46e40928027007208bc402871d05220064aeb81c31a02155200cc1e50762495c01381550522161c015801907520eb409482cf296e57320f2c027007208bc40283b105a607944df844f2b8e272c27d8555102e1d941948161023225c223dc6f50d890ca601383311009049640280390e3a009c1d882d303ca04944df91352b8e205c4e58801089e458c194954d1099113e01381e5026a04dc42641258056009c0aa8019036a049401c822f100a1c7414882d307520eac1d691b9089e14e408b9323099a324ca4789a2889f0ec435683ad100a00e438e802702aa0a441d483312282458c0978299099a0da425b86f521d60ec201cc2911186009c11595b5100a531c38f833127c2262a013c3b1004e12bc01c43a7865a53f201cc3b1004e571c14880390387070c27d85131235070e48f8507144100e614888050072070c2278291118620141d3831d29f90e9e148880500560e9c00c83ad0256262c1968fba83871c742aa91350466227a01cc1c300720ec401395c708ea246c40282910762009cae38a212726260a0e1c1e508f6568c0e188a288f70a442278587005615dc2c1857f00320ea41d6849c8387568c45d8917032a11ec148844f0466201438e8819108620543b588130fde205c3fd802707621ae41698497038602d42348a1513ee034430f863126a6468201cc2910b0e00ac2bb85830afe00641d483ad0072113c249849d91d60494649889b0466127418e906f11e912761d383ad11b63eea249c039102e568c48b87fb092a11ee08d897e889f23c4ad18a108073204c4038817109e1fec40083b1004e571c14882d3100a0e74329849d0072223448f8a2126a2487c2f286e10d3e19dc24a84930b4e164402090ee80730ec401395c70072246c1d880272b8e205c3fd84950236260a154c0370cf900e64028653102e213c38e8801093a19dc2d38813100e12840fc84db0d3e1ba426c85e503fe438c3fd82d3073a125424980410b220ecc3e8882104860914154887c804f0a441d882d303ca20140158021004e0e741d3801907560eb44df888113d2200c47091b909f6568c4f0844f0ca622cc1198555102e20043fd84d50942244429c80c703f204ec09e900f1c6a00f4058873708f61d447f380390929135616981e5137e0ec41c288050ca60a444f4880309f61c741d687fb109e25e47f5867b05c61252257c53512910a4643c829108de113e169907910050a461d8872905a6079423789bf0d5a113c48883850a66320c5e382910db5113eaf382d31006141c0da83b1005600840138019075a44844708125022e3a721d8c6df076228e4169846f13e90ec61d888b709a90ec626a84af100a1c4c315854705a60ea41d685050d3653ec1d8886710ba113c41186530caa21a423784d5895e201438986df0c56151c16981e507520eac1d689e9139e531c8dc8a210a0a53ec404885d2bbe113c26a843f208912be36f81e507560eb42578505288612bc28288b6895f215443184af0d3622da257c80510c60ec43158867089e1c4c2a386c310ba208c3268653110e12e4257488785a6221a45bc46f1005228e1d583ad1f71221e23789e090cf0ea4816855b205d218e40287130dbe18ac2a381e507560eb44e794c72372288434d86c310ba577c311895490ab215436f83791315215635d829905a620142ad856108de22dc4014809a05e10fc81846df9012201436f85112b5a204c38e862b0a8e2154aee89330c46208a42ac96b1009202e34c86970add202640286df0a2256b4399c81f0f9a578236fc1e5100a0eac1d689db237228b427d95ad102e213c983832d133518ae36f82d30c561ccc23489e88e6718ac39982d308d227d2399c62b0e6611a4401c2d303ca0eac1d689bf23722792399c8050a2256b440a883d0e3a18ac16981e50d361b0c1b48469137e22044a089ed246222ca315c6df03ca20141d583ad1412) (ReplayFast.packedGroup 6 0x3dc16083471b46491c63b88a28583267445089d481ef09346ca8ec9248e1e241a380f70581228e38c8035049e41ec1bc85970d810bee45c8871142502563e190e303f615fc1528095054e0934125818f06be1ee4124866f05f621dc45688a906de065c1a388af1d9222ac6d142fb849a092433787c321c607ec2bf82a70e3207f441185ad0496063c1af87b910e226c44e888910caa0bec1b78ec91b463ddc457887d806a326a438c7c910861f2c3ae857f049651e444091ee8ee30df43b841f3918607cc2bf824d0492092c38c8805114622944be898d046253742a286210f961f0c871887d031e232c1af831510e225b243ec57f114a033c1268249117e21f410141f3849a0924125866f118e22ec0c7835f03e6265c4dc89d906d6229a0f9c24d049219bc46388bb03e61c6440283990f860b54465d0e3049a092c0c7835f0afe22944b4898d12da43d4310869d068e208c88482f51ed5231e12682491186201467e8ce71a26330417882d712d1230e12682d5132d22ee12682490cde15fc12588bb132e28fc46689b90c421c8c118831f29121f2c3e188b71186208c1b5869506c2276245dc24d049219bc40288bb044e46943e587c321c60b5445f48c38afe0934124824b063e3dac7938f4b05f20a7410148bf8afe09344528969131a033c3108203054e0be41798f6a9177201438c824d049219bc2bf82d5114a25a44c6890329ba188431587c3116e4a744b6480586f2201245bc7c321c61f2c067823122120bf410148b38e3253748d2889c90ff0d3c43f8350915f15fc126823f0492092c1568f471d923c947bb834f1b4609fc12d9305006a54343bd48ab806a5322453c31f29d5228e12682d4900b2014315837906f6240a450c24d04920cdc3d5489f8f961fd48ff489b882a223601e92b4910f0934124824b06c20d7c37e93a6910317f40f2487f84fe001243ec12f062521e60a394e890e3193494e460984921822434c34905f20bec85a486784620082431c0d12315217e456836d11392156126824b269921364268a1f0a0e2472426c51309f6246240ec231291120262629280900b265c1b7896c9007519c29386f310b20f7c93d471d8d3a14241f991aa88ab092c14d83690b0a00942048803118a280449080d1046202e407391b10eae1b9438c87ef147e115438e83f31445200e125829b06d2161401284090e821c743c588b5119a227430f8607235d1e2e3c589131252181c3ffc23129a91e2e05c94d317ee281a3a0c3690f160e0c3ff87410172534c503955d13f11ffe45a88cd117a466444e478b8f1622d445e889d115a142c113947323191e2e3a080b929a627e44e0850b0e4652423a0c9131232187c06883f3046235148c6471d8af2005c29287db10b11b7e1b794dc8db71ffc42f46c98cba21c2363c44128911b16885933a8b0f1a748f0457f8afe19dc49c858711fe0e1c362892f0d920dac7fc853326be2542362c57f0b0e23fc1c38bfd127a143c281895112961ca48a54587925e046c4978377044e255c39186c7072e1f1c3d7857f0cee24e42c382ea8cef093412583831ccd161e4978377044e255c39186c7072e1f2c3b7824d0492451c15689350cee25442c386fd063604bc0a293e311a519de12682490cde251c27c8377044e255c39186c7072e1f1c3b2857f0a2e56cc49e88d30c2e0514898831a8b0f24bc1bb822712ae1c8c36383970f961dbc8a3858709f215fc39482950da9161e27c857f0dba185c49e86050a1625444a587290d561b622bfc95712ca1b1447f822706f624bc33b87cb0f921dbc42186df1296112449c83890b0e15fc36d89508b0f043c2c346df844e19dc3e2883d0cfb0dec33e46db86f6089c3918193228e070429080af127a552423585fd24e2250a362c6c50d9324bc363c24906560cb418f88d312ba53d449a46c58d8a1f1441e89650c5624e41b7895711421b1c8ca89508d8f1a741b787230d82181c237893c8d8b2594315893906de351c4ab467d8a1a3ec233bc379049a09248799263063a0c7c4699139126918ae126824b07020fea304c33b0bba09e2302c5172279179630b80c52a91175eaad83008b0f09342c1ce731dcd11260d884488aff0dec28c8229228a522c98489391296063c22445778e3e462a2b5c6c90dc21b1a26dc11702322cc226cc61f0041135e2b5860889ab1c1437b8688896f19842e044af8e3234ec1ca449f86f22d5a24ec28b06cd124e2d794a8889f141c28f851318951126126824b0d6e0d9a14cc4f709e21aac29f41c3a6520e4a010c7231ab90066224829900321314010898a82c308b40b0402789923432010c2990032131414c84490386008400c80270996284447881370232230c11581618bae0582224c02123950ec62878ca6838700840e191cb14610eb626494f6875719743a043a98c42436ca3c40218032008426592d08043008444d8021038623c447a94f11032210c0a7881321c61c84119948106d2235495090f523de17f41cec27b03cb02bc14d4021abca0082013cfe90031008618e8019004215fc2ee802704ce09e2013c0190cca006422485dd098a12fc013831d0ce608b41ce81e50752230cadd94990522064c08b95d31472207483943a9845a0064a40914f06de0a44495439d915e273c39285591026438c49d89d3244a09e2092c6210249))) (q (q (ReplayFast.packedGroup 6 0x92c04a8e6701e201de03b824d0496025473388ad118a55b43e1857f0e46217c3108139032621dc452811b03e6071c7378e5304e60b5c7ce41f38052005c09541c78f7215fc1268249049639ac6508e6f1cca394c7458d8f0692164c02b887f104504e60e3857f00ee231431085c31a7901de0e3809500ee1ca409c81f3053904e61268249027219bc1c6857f038e0894067809500ee15241258e67003e00942678543032a514c13f86210e4646343e587c3040604bc18d864d10461a944e2813711ba08ec23693d084ff15fc067824d049209fca6e83930e3e0c743d58a3a84ff0934124866f1426150c3e58203025e04dc189833511e509f6438918c8273071c04a80770e5204e42fe827d04fe0a7651186ab0a4a1b6213fd1cf0afd09f609c85fd0afe071c8e78297038e26c413e80951c2e185c4f5427d832a150c0e3822500ee0254297944913d602e417c413980ee025412586dd0a5e04e20f9c22501ef463407b857e838f093412580951cce071a09cd449053501de126824b012a399c03b8139038f0db41bb896c827301dc126824b012a399c078c90906d6240a03bc1c706a201dc4828725012a15fc12586051342185c14d80af236622a203bc351046a07cc126824b012a399c03b890904fa15fc078829d0e4a093412580951cce18144de8617053602bc8d888ac81e3093412580951cce15fc8c4860502721f2c4de81fb019e0354069876f01e109f6126824b012a399c2bf862113a101de2bf824d049201dc79282ad04fa18844c6427d849a092403b8f25056e0ae40f98349068e15fc13e827f06a21504012824b002e1c948c481390f961f0c06780d50ede208c32d829f05363cc421e82491d62165c1a8823503e6025435c823f1d6621ec0788882853f09247588095047e17f430b82970b5a37e401d86051106352a09cd18921ca0a9a03bc1f30afe09f413f8351046a150404a86b9049a08fc14f829d04ba1464764872523121f0c03b86a303260d2c207861710f6208c7bc86590b2e3aca03bd1890f960934764857f04b608d42a08095047e080c09a813905e63dac39b85fd0c2e0a5c700827504e600ec7bb8da30b264c1403b877b0dde220c3974737849a3b247bc859704960a6c057872504e6368c8d880768a3315fc14e829f0a820d1c392886886a324741a8857f118228bc067929a86a3025412580af0536185c4f380b91181071e28c88c10a3224740e389e7049a092c04a8e67139a07cc2bf8249017251246fc829f145e21c4ab641c7849a09243378a0f0a8a089c12580951cce27340c9857f0c2e0a6c05788c1019e071c3e594dd07261c7c18e87ab1465071e04a824d04921dbc10181c7025e0d4228cc24d049602547338519031e1a8c30b829b015e46243e5875d0e6e242444e819f24f224648cb89128e6f063c126824b012a399c0c98195115a272493c919713811a8e126824b012a399c35189bd03262432351c72503f61a8c8d8913d0172108c2d646ef8e4a46c405c85ac8d471a8c0c9889c8d47093412580951cce181448440f184923ac41268f25012a1ae411f824b081e185c14d8f31015e178c2cb81c110ee1834078803f106e1cda28cc519227916b611a86a30afd146604a85190c2e17f42bf82350b5a1a8e27f89208b5b15fc28b91cf13d5146604a824b053602bc28c84f90db9146628c91271139146611481c70ed61f148c444ff8c4252aa1a8c31b09f2483217cc57f019e09341248df91c020be43ba41f389fe07cc48e857f118228bc87a90e52ad907ce27f857f049608d40f9889d1242033c31090f50f46438c3ae883f01ce2204a3c41f3812a15fc126824904960db40c98f231e8e46243e190e30f720d4437486a50d461a8415280cf01aa034c43b88bd03e618147a588b105e2185c29488a9241a0c5227fc24d04960254733857f1212273411488ad019e274431090f50f4621c440d875d2312459c0df80e683e7092c75e824d1e8e0924791823f04ea09cc7ac8da10b52164c01a87770ade1ce485682b7248d066e0f98519033507ce48c84ff1239066e2868a1e832f1f2c1c940958afe07cc18e8095147e233431087230462066a04ac1f3012a089c118822d113a225c3158335067622b445488a50f62232204ac71903e60c74126824b0736025434a86e90d3a0d844e888711159025638c81f3063a0e6c3e18095066a0cec40281970f121bbc2d688c88f1315fc124824b1eb60a7c79946ef8f861c644388a3b0b5b195468f8822832f1f0c38c857f032e26c407bc62110e1025638c81f3063a0e6c3e1857f012a065c07b8621063a066e438839a81ef03dc4d841978afe093412488c5115218843378887114222e445693f11191025638c81f3063a0e6c04a87cb032e066c44b88770f861ee43e5876f03e609d41398805114a22bc45684490c5622f444e82fb8a1a49120cdc39b10e215fc067839b0f9623cc09a820318e21504500846d145d065e2bf86ef0c42231447980cf026a080a04ac7c30f721f1c3d981f304ea09cc18e857f049a092c0fc818f06be0254375862113a22314448836f032e066c07b89b1060622bc14f8ebd1156368207bc24d049219bc4508a131476518c4c64095849a092c0c7835f03fa07ec3e2883d0f86438c38c81f304ea09cc2bf82a7054a208c2d6809505f619743298657100a) (ReplayFast.packedGroup 6 0x7cc4fe888f146e151c39194e1253608c4a6e86070bfe1f2c3e1875d0fea438c3a19183262a43d415388bf0062015c04985cd017a1b1c10141f38af2066c22880bb004e0da438e878b03e51c762bc8451033602ec013838108de1c742bf80cf0c42009c1b48a0713e61c8ca70929b29ba106c44f471d8e2a15fc0678621004e0da411f94e12536537430386030bfe1f2c3e189bd13ba220c3ae87f521c61ee434e85470e86460c87a82a7104600c402b80930e391d0630394e08e3b02f443f86c7aa1a1d3a2bcc0bb004e1b1c2bc838712251b1e0138387123915e62bf819b019e114405d8621004e0da42bc872329c24a6ca6e87cb0fea460c20d81f388de24320cdc0bb08a2009c44e88c10336071e1c388cc83371c542bf8621114a066c3e4884328f2181c23788b08337009c1b4824d04920e54931831d063e225c89c88a8817715fc22886210336071c45a88ad0176233438a81930afe035c2a3802706d20934124822707321f2c3e18c7121c64a7409782a70c9a0bf418d88a88177064c43b81b50afe18840138369049a08fc35c8227114a07cc69e8723239e0e6408d858f0f961f0c3b787f521c607049fa91ff237a47242f385a701763acc01d82b31c9d071e2bf80cf08a2188401383690492071c35c8d3d0e46538494d94dd0b86163c05c80b50f961f0c3ae90e30e8643d4153807100ae54d42d48279106620e441a8639a14e1d2c2c2c82d04c20bbc2e592ad00f5071e0cd8027036a0e220cdc1b508a2009c1b4819b038e19dc2c284550e4653742d5c7cb0ede02520e3c027070623320cdc19b0d7206d42c2419b88a21c54224833f036a15fc310802706d2089c3a0819b116a22f42a380d7032a1a6c2868d0307321fc430187cb0f861f043fa90e3104645bc8de91c90b56071a0cdc449036a18e40cd850d08de278a31cc33f0d8d071e31c81c68d8f15fc06787150c42009c1b4823f29c24a6ca6e85ff016202d43e587c30ede1d743fa90e3236e1d0c87a82a700ae39043cc873907424c544424455889219dc515445188a211544908a2f0af228fc013836922b915e61c3802688ab1144517802706d24522228c45108aa28fc490802706d20e242248719116615e451144558e5228042288921118a009c1c189d1131a064c38e88030da614bc363845513d5200e11d94e30aca28ec25e832d29fa284a38ec8c5124208942bf8623004e0da4479832b03864cd43e587f518e246f42e6c137026a17322c2c903132e009c1b4838908921c648d289810af31f1434d850d107a1b0a228c585004a009c1c3846f08120e042bf8579118a28044f589d10c3228fc06786a308a21f2c05787c110061c7451148f58eee0612478c06b266d23be05c90d491d71c5419686c123b6351a46ec1b10d6e4a14242836290cf0cb443348db846e447c0f348d7a8ee3bf246ac0db0059052e06080bf0295234e11991288f37010c3a38c74877f1e6c1df48d18d561b5a467c7150c0e490a465c24125b1231e08c832b026e230e9d08392917f03a407380590062024c03d90b1017922ee28a93548fc30e1c0f745cf809e4a922e6c7e128d9159e2e785670b9916de2db94e68db71b6c1d548af865a4ffc94f40198032561a455c01928ad174e00c85d28d67006435941af803206ba453c0192a7d228e00c89908ba300642e84889803253e2443c0192411220600c943490f700645494625803218922d8c0190b6121c600c91d090cb0064908473f80321cfa42fc01921e1201600c90d88f13006484e47778032426a0a5c019029500b600c802c8b1700642c5477586f64e248ed856a8d7f142430f86070e2a1a6c8ce88650d7d175e3e387c30f661ee42eb4435886a34923b5c0270cee0e1c4844737825a0e22397c12b03111bbe1098e9a83eb1c640fa46df8e2a2dd2352c23107351a8e38c86de8cbf18849b442dd86d20b7232dc23520dd0d4638f8350858f1624163419f8b12067a32cc72528b907de2dd81f68c6b1914aa74609898e4b5a2f2c5992a8911fe11a9536886710cc8f841ab835611fa2d6c65f2619146638c8cda86a30cc465c4223844618d2163c669285d0ae638c8c6e853f0cbc9fd429d8e324f4a13fc32f26dd09be28a91ec838f0914137419f8cd20b1a07bc0db288d0256113940a80ef1c7c9ad4027838e0ae401388b100ee0d2446040778afe009c4628621038e01dc04a853301ee225c11694ab0bfa1b7207bc09505f201da013c2b9053a071c03b8095046203dc4f5835104721ca4aaa8a230a86067c13f829f004e284c51d8503111109fe03b809501ee0ae44f583510a6608c42bf80cf11e610f40f780af052e09fca1f8774887b00a400b812886a3071c51783498a1e44f207bc231038e03da17cc4c71a190ae603b85e501290ade8719108853f12f4686427f8afe033c03b8095049a0924299920d282e1dd20e3c095049a092c733857f04fe071c2bf824d04920dac452898d046218844389489063a0a7c4b488a122721d64a4688d6853f01dc04a8325064e235c0138758838f0a741b58987114a071c4c6429d849a092c04a8e670afe09fe45689d112da08c4310887129120cb418f82c084fb022430441c7846615fc31080cf049653c48be88190bfa053cadf829a82730cc48e540f187d2343203bc077113a03c42bf89210c4208c413e40f1849a)) (q (ReplayFast.packedGroup 6 0x7e391813f004e15fc14a81fd04fa002c05d83691a8e1f0c3e487b91086080412e801f137208fc23489a0803f009c09f81c7001607f41b48d470f92210c3e387af01760ab41578469004e0da41568029003e009400b82b10676238408c82ea855f009c1b4857f049a4a843f191b284bb009c1b483870e4e241477e89190d56097436a890d0a4a0ec448e42018016009c1b48d470f861ee43e5876f038e08c419f829504fa06d416083890e4e08044d0825d249a26a2100c193004e0da4156834f0d2a1b5427c8794827f009c14a81fd0016071c1b4813f07061dac39382c11a8e26f410089c904bb1aac9bf42018f961dbc112802706d2493209fc57f0c4207f413e800b038e033c0138369049a092c10089b913b208c43918d470c5611543e587c31252150c0ca88b70406208c09a813f0d2a23ec50d83670676130ca7790f6840315fc00581c7004e0da438a82010712351c0da87c91086097411fc7150c0e4a82100c27d0016071c05d844d089218ac11f8201055e246416091eb13c611ac50f42af8e2a15fc310802706d20654420825d8afe493c31080cf004e0da48d994e1231600c46d2423f804e0da42bf89a9120a351c92782c10f9621443e0919e840318ac22481fd0016071c2bf8621004e0da46a382010dda22da100c02706d2351c3e387b30afe188499a825d0f861f2c9278715019e08fc17d82010a860c0448c888b2366538469e918b0c060aba17dc2310e2a15fc31080cf0406208c09a813f0d36282c47689190cc6130c19d91eb2506287a0fec27d001600140e3802706d215fc51d89b50c4207f417d89d50892289c2a186770e46351c52187c3116e3bea17dc1fd04fa00144da8a3b0016071c05d82ad0afe188401383690e46351c99a87c30bae080417e929d14860e1c49282c108d227ba160c723004e0da42bf82b5817246ca0fec57f000a28ec310827d136a002c05d802706d207e40fe818f05821c8c6a387c70f861ecc17d8a17056a275415683010c9a4882191c74f25690bee126824b0cba208ca0e869506ce2752160c9b5067a0ac44ea82b5889218ac513819512490ac6126832084fb002c002857f038e033c05d844d004e0da412682490cde228413e8a3b142e18842a282310e46351c92787cb0f860ac4101834b1046193467f88c711ed0ac6124824d0cde228450b812f026e0c4c19a88f684fb0bbc01383690afe22841608a3b089218ac33b8d47249e289c4928a430f9614340ca924b0d361f045e9400b800a0934124831d00161eac89c832b11ed002e195800b063e2362005c00504fa0c7c4da4005865a071c01382fb04e609d414a82930646001400582b120b6093411f82490496171c2e28f671c7a41747c78f43055f015c157400b8afe1884067802706d24cd42bb88670ada15a400583a1073e0fdc72b8ef4856315fc0678576855f00c404885e3056a32ec15782b121a10ad63c690ad0e720ad42b743f7a60a00d43bd87830c721df2002c02706d2224438f94dd0f8e213c126824904963d9c6e8905d1f1e3d0c78a867b0b2e178c02b80048647009c1b4824d04920c8c38f94dd29fa1f1c509884f0cde0ebc4d843238e3619cc0138369049a09241188d470cb653f43e38765109e19ec1d7864d06460cf4337831b11d204bc9b14323866a131c4d642ff826e331a17dc2b901761134013824d04923dcc76d8f2b052a0a4c7e38e0f292e1dec3c890a7219a4acc1fb82ad1f6e51b422c8fae8573092c7a941c7849a09240e382fb11920bfc45483152272193444b832f05721d0217fc2ff117a231417d88c90e3615fc310802706d20c8c32a87bb115a009c1b4862b0cee2274466869b0a1a12ba17fc2fb1192071c1268249089222b417f913911520c8c190c2ad1ee50bfe0e382fb11921124456824d0492225c190832f11521d0418a864d0573009c1c382b911990bee0e38029002e228445482fb089222b419082ff0c5e1a3c13b8189025606240138589005208dc0f190dd0d890c86156824d112e0c847b942ff804e0da438e42fb838e009c1b488bd05f60bfc244871d8992520c4604489838e22f417d82ff114222a42c480290492005c44b83210bba12fc13c848902520f9c7dd42ff914222a40138369049a18bc347885504ee22b41568efd0f7a200417f889706423dba17fc23721ba0eac45c42fb917a228445481c7118a0bec2e182770e3a1d0417f862f0e5d1d0644e8029002e225c09181151cf91cbe0138369049a092c87b818906ce043c46b88ac8e3b22844548029002e0c8444b872f05ff22742bf86210992230442690ec85f7227445088a9038e231412482790d1e01c40138369063e1c8c6a38c670f96225c40d84c9265623020e3c8c5004e0da418e82731a8e1f1c3e587c50f66213c3b7883d038e2324450833b1152225c17f88ad089219dc1c088bd119a22740ca82fa85ff225c1268029002e0ab412dc1292705071e391831d0afe009c0e383351152195438e88cd070622b415682ff04b6093433c8ecf27ca36a238ec0270f6222b42248381117a19f444e41c78ce6009c1268249112e0cf433788b90ca60d4415c81c711391b1e337833c8b9b15fc310802706d21d0451b4579819e234a228c60722fd07ce28b903a817702ec013819b86d2520a05dc57f08a218840138369047e02ec0cd80cf0af2) (q (ReplayFast.packedGroup 6 0x222e333912282c704640b1488595d22fbc3fe8bfa91074cc47be8f290f1d21fe3418685041921de05180dc90cf08dc0f3486591121a2a42fc16b02ee080242ac5c11009214641a86fd05212136332868a9073096403182010f1211f241ac7270dad200e3c482008fe3084410481ea85a71bf416947bd83ba074c10042c98592162a3ddd3190ab61e6623384708b9316442e445b1a7fa16c20bfc6b106c505be0b7817f04011e5645182008f17040401647878f0e292c08d8a468f0f045c08c8a628ef3201436a476b8eee39323b1c3270eb11d1e056802c89df1acc27741cb8bc2072a3a0c35506b20a6a39fc40d059d1cbe16d8f8c89db13b437746c58d6613d20d6d01b232234b20b9cea505be3e3a0b3c1ad035200b2030c04b02ce05cc04e86c5018e0734030471d8152102a387c59b25ed1c1e10491c28e030e340a282008df3342432446ed82320cac392837727d91b16002809d009621c4063468d8e5214942b2467b8a3e440a2b5c51f0ad519de11d814728c118e622c915280d301a403282008c5f008c094462b8892073410045e99d4e3a7c2458e928b9b029c10045b78812101c2fa84f2896b0f6c1f584b4801b00344784589801a16da2bfc00d2a0915b600685e88ad30034abe4567801a3c1a2a7c00d2b191536006939881d70034075454b801a33422a4c00d22b514660069580893b003447c449b801a4cba04ec00d01391226006950288fb00348384455801a541a224c00d2689111e00687868883003499f440d801a47ea1a5c00d24c10976006926884af00344324255801a47f2030c00d00c1087e00691128437003439f4215801a217a003c00d000d0836006870e8403003410f411d870e069c2968c0480671cac25d9516801b358c1f58c7d081a003418e821b1ad615242a580330a6e14e408e83e52302446a08ec40d001a339401a831d04ba34e463a87830e9604740aa92e70695047637c870725464452019cce504ba103ca528d39043610e46b5400d99ca54c463e80350892346412e800d006635cc65a928902fa115488a40338d0e0f9497e8ca4801b00cc224810f1a3231f4006821b1ad610fc691400d843635ac100800d08723212006c21b1ad6003421c8d32801b103c01a825d0a92153412b87830ec61d4c10681b5017a003408e8155099a19cc3438d732512326a106c21b1ad610e4207821b1ad615242a5926704ba095c3bf88370b2e54d475b8cf30bc24af46934201821e086c6b58549041a08542a585370a720e1c0f3403398fa11241f48d732512086c6b5844704ba15242a68441040209540198ce5099a11563398c9a84ab086c6b585490a964c0a100cd730402112468c825d02aa05f40198ce50e8e0952224cc73081b334c01a825d043635ac2a4854f081a1664238840f088210fc1d98c8f238e357a206c21b1ad615242a78d2b087211c21a7c77d105a32da1a5c25d19da34e42cc8cd685ff17542c542c1818a14da12ec25d05fe086c6b58d630582078c91142c1a5fe0b0489643018842342a12ecce51a420b9c6b1825d1a2232d408082ff043635ac0be92b1222a3264343847c858311cc69882c085ff0c0468c425d84ba0b6c672425d85560bfc12e821b1ad6078c1808d192446358a17fc2ff19850ce618f8a4c86030c046724321808e0224658430186420c0408082e11a42086c6b581e30a92152c29c812b081e013c6858d3886030c04688432199ca0b9465a40338066010401b8c62806732940198c6c86030b5c67242ff9a420b6c68842fd893a0e2217dd2cb08190b062a5854d04ba34b46ac421b8df21c0427c821b05821b5210dc21b0a92152c22782fb09f614145b142fb8a9615242278b5f0a222d72160c2fb1ab234c497a8cb509220b0217dd2f509160b0621d8d3885730154258421b84364bd427c820d042a03140f4421b85820e1c69882c103be043c17e850505f615242a682b917fe322c23e821b1a2a354c0be86870999086e2a4821b0e0e0c7418f8c1504da0c6217ec2fb05820da497a84f9043615242a6820d042a1c1c2a5854f187e3114062923f070e07a46128bf3189634c434e871905fa0c7418f8c11063209645d68d5919da035c24d92b685fb152c2a48c4b0e320bf4087854b0a922fcc2a68c4505fe2c2c68c854b0a922fcc612833902fa48dc60882ad1a0d0bfe11682fe85fb15242a68d19241e358a17dc19b05834bd427c820d042a55a215cc5490a9a152c623847518950ac61588c310a0a30e2158c51109f630ca157c137250d09f60058be284bb32d468882df19c9096e28984fb169d080602b805919d907f624386a70db1071e06281ee827f0cbca3841238e0a1bdc34640bb865a00a63038518803f07c48dc400ba8222f742848bf2800b00144528005001602ec0138369132e0e1c481898d058225d42359483130d002e35c8005017611a4236800b12ea007c2e68a2e803f15fc38b82330a2a45ac40c8843047e2632005c8a5000b071c00f813f1242089413e89b103fa002c00280bb089a009c1b4824d07261f1c3e587af0f8200a415c832113a2112433b8a23147e57448cf80b910a100a6490802706d20934014801704e609d419d88f3024604543c78c8d0ace20c43c2930505d904fe13e801f136207f40058027049a00a400b838113a20ab4158833b04b623ca012c779292d) (ReplayFast.packedGroup 6 0x28b6256853d1a120b32515cf0b1d863c0415f8ecc943712b450d853c945317b49894a27882a3c22512d2b5017a024c7ab4a23a56a02f40498ec094433c6c16d8f90943f3fcc50ecf8f05b63c52384c6fd0e0a1c24333471d8bda1c7247fc8ff059d286e68482d08df31be495d49058bda11744824a1983e2009c29c86cb1a1206bc2bf845b09ed285e484858289ab135439f8582942b461c8b84a138a2a13f41988c4c942321c48884a0f8eb20cc45704825904a36fc2118d8093e727cc46d4a0d8d6613da505c0a510e1282648e95931871281e200866c93ef27dc3ac832717852816547832d1565280e215853e94033a3c16c8f7a84ab09544ec89c493ff028c42f49fd880214e24fdc8050dad27e60068201014600b24fbc31f065a304a4fac66d234d27ce06080bf0eee44422e6c0a30b99271612a89c493e3040424d435586aa0c4a19cc33911491b265e08bcb17b22f6c3648be293df007406e810493db117410049eb99562c0a4f4c4211b79223e4478e7c93bb145448d488b842e243220bc88b0656105a250c9dd0942107c2108fc08943383420e8e0a827704ec25049e7a4be3424a664937a0fa38447e984231f9d1296252947491171d641988ae6882f0cb458844118822105c20e89368b931bf42e044119f523f042088fb489af0ecc26b85c88c7b18f444549e59f4a529476b49e395f646f456649e1a58a4f7220bcfa5082e3e824efc09d018d27767d48fa50846381a4edc48909012766143858a93af14e4462829893ab3e8c6858ed493a7041416749d193823efa4e7c30b07dd086610582190315273610491429397169425149c98cda0c624e3c4132071271659d858a89c7006c00e84e30019270e310917c9383562478a49bf820a0b424ded489073626ee38f8c4e91f7113c28888fa93732f3c1b78bfe936b0dac1bc8c22936739b476382df1e9126c61c489ad0a7526be979829a935b2334145952093570dac1bc8ca718550a7628d829c935351948c549a7a73a3bd24d2c56d2ac9268e98788549343046c08c8abe893f127c598837b17c5160e16e8582893f0ddc24f499f9efe403480282bf1ebd2676a1e94be91a7083c469499b835e13da2fdc7050bf5239647284cc926b0b449fe849a820b041449a48ad800e04a22f4d133115a17a24cbc72b2aa507561aa81d507112606674885ba11a216c4c084111c1126462c991f520f5263e9a385812ae513b6276891e91ff042408288ff059926362f8840a8beb1c8c43145f18be217d24c5c33127ed261e1c686650ad9260e2b892ea9303423470348658c2621924bfc6e923c125f639593be92f71c9c36c48b5871a22d22d6c5ad115525e6395847092eb14b40f749718dfa1bcc344496d99aa548431d496b8e0a1bfc325862492d3122c8254967887e4b0a458d017294a22c473149658e4e22224accb53186a4eac61e44ad8b0212b2422c84521664b22469c20703cd00e61138038919f08b44ac48a7804e229a3b3c22d0ecd1abe10c88d282c70cbc0b145098a12233a1d7c71f075d10de2e894f283ef10dcab1406b80d607da0d5c6af03552586043808112bb0014016421f84b2087a1a9c3a306a5097e11290728487090c12f40398a8600e24acc6212ad5255e122950c92ab0e146a8454d871a15324a8c23729c921ee126887a929b146c5b142c985ce39f20d4c1a90591251e4a3837906f62cda4a5c31727de1e224a4c02710e2219a476c8ed04920c4a456c48d115a40424a3cb6306ee2ffa4a1ce2520b924f649d893d12831d8c5e0493d865a30349cd8b54927730dc1968bdc927324e4573831f15e124e6192832b178524de2098fb28593009c1648364920b2414100493582120802499c933263e0ddc5e74933a63e2d12497c1a906bd24ae11683790e324772494cbe90391249e72d8e871dc20b7c7ba49259bde106c78042c9850e0b241b14921924236ca491c9231b06104c6c44923884210546e340a7814e0a2248ec50f123924867fa8ee321be3f6a48fc25d0ad12476288851316ad246e38b945522d5199e333820c92330de49d949178152101a48ac2270735244e00985d892231c7c1ca421f80c6087a463c22d118d243610780ad0f11242624295ca920f0d940d4873f06c124160d7871c9207035c95b490184b630c42838b5084b7143c12d466b8cd6170247fc38b040123f6025844891f713ec5af430b80d6051c1e841538616054a47ccca717b9124e1d0849291af23e4709435987160d6446b48f98836421a47bc53911a214fa479cf9b1c0a10847cb45b38b6619c2478c66302a523b6336831691d319b48da48e189520832450d3c71572046c56446b18b32526c790436786ce1ac445046b58d621ad42e948d98d620d9a2fdc6fd0bf5222644486888b6b16d4345866504cd17ee2fd866c91af0804469c1050e7d233635b9378919300341e848c58912442a460c3d722a622f690584b29173008c06e45b78b6e216245bc65528011b4636686d08ffb1ff454748b58cda08321abc6fd06ae0c5a459c4c12a5122c62488f1a915b12442f448a98bd61ac42c546678cce19ac2c5417382e63c52452ca4b064a2a0a255c4ab0401228635a858a913f335442c489d8912225e12e910a8da31b441064891846e07a2447cfc309223eaa336c66d0cd2162a27ac6b3035e13d22fac5f50419)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x156c21f818102fa229c29c81af1a12133c29f86cf02e211c422684f9063a241450c854b0532160c23188c511f203b46188edf188a09047e48fcb1c223cb47aa805d0126179c1a945898bda4c44ac580a5217512a6309860f0d9652b425485890cce01ac78283d0913705a410047558eaa3b1c76794371e111d569a782db0fb23d247c58e030eaa226a622d1f71c3530fe2c18169210530ae6158e1b1faa3b7c20a8fd71fc2437c6d74c2b947a304e16e8ef496c721fc22d8cc8933b0a54013828f0c261b2c296854f178e118c3128c11093a192a470c1db03a20802254c6cb0a9e1624314406791c20e340818273051e0a5414b843f16c612b44c1827507de2674134855d08da157c19a8bf107a200740338011095204a44db44e38a7a049c68484e3136d2fc63378a17947212ca4cec5371a1213e41f7831d08e20f1422c8a1711f226741d88b7496c70e341398295004e184c30786cb0d9e19b410694ad147f09d41f748e1866e2382513cef71bd6105477448e182060a3c14a8269066a238250ecbf10ece2bb2506ca4b0ece2a2a317c0130c5d26de73494b9293e269c2d48057184a0fda470c55b182522c63378a3919251d1e977871b16e235bc54744e1a22e13844708c0c8e5f260c95c8a0c8a07140c4cf899c8a0738f44ce8a2b136e529227ac47107970f2423084590e8d0b765138df6820f1cb41e54103852a0b740838275051e0c745ed8ff316ae040c940897112f6472c5ba43cd895a11c4849910e82070a5c14a826905ba041c5ed828f147213d40f7810304ea09cc19e8121079913d6848866f06361bd40fe42dd820e09d4147829505ba25c44bd84ed97b63fcc5ab8b2e85bb13d413a810704e60fbc134828f052a0a5c18e8bdb1fe6405c2768b5714720b7419e88b1081e140c6d5846d071a19bc2f6958b1a4a52b40118c2b0e522312281cb63095513d6083831d024e13b6147829517b63fcc5ab8a3909da448459744ed852a3fcc50e84ab994e24ca1e6c1ef079a47642378d0d147d0f361f79081212207bc01384ab0e5a07f41e683c5005a228c238842d015912ae1f786130c2e11c452180f7078a116427a8d2e895312ac38284a9118912ae2b694ad118a13b4255448b8c2e290c37c4107852a0a5c08381ef02fa06d413a826904e60a3c18e85030ce60cdc3428683098a12fc0fe8c3909151be60138613100a1b62245c3d70c8a28ec6408c2520f61e0c3eb848b081e10b439786f8987348dc84a8c338c8e497a245ca3b0bfa12b484a8c011442122c5e98c051c36437ca8090009803472c42acbc316e22b9c4678bfa8c8b009c309885483fb07bc013810303fa34bc88781a70afa15d4256864503da1b148ea820b21ae3032281c1ef02fa420484881b5067a0e3460984b90472476424e81ed220a001c0d18129005e0e34177846f08da15842ec893506361bf436c8a3b184a41ec3bd90a70a0628845e98c05091632ec79945038df2300428d850317f130066ea8ff920c2390c65d8c01082a3cf2609c4cd0cde28e461946f99476320461287930f061d4c3eb86f917a630149a58e27144a4ad4ab38f5c8df337547fc906126963002274c0271825041e91184e9020e0cdc19d84c5047a0a3c14a82970bd21be45b18b570c810d76100835d137d30ce1eb8c92820f13a4911828f052a17a45ab8a390b06041c2638b5d0c832cbc7fc4107852a0a3c91185e9147213a4134833d0cde1334619848109061904083831a98670a5414785e9147211bc615c66f0bd212b48858023020e0c6c37e93a508da33a242ac6d90dfe2152274c60f0c260a5c139922300a209a41478295063a17a45ab8a390b0630ac27484c716ba3fe4618d1cb126530ae4bd84bf121b1aacaca44e99472009c19e838d0cda0c6c3378207042e2434266849d09d25462614c67f128930962f285932041070e3b287c703852d268e58b48982b3b9c6858fd498271ca436c86fd0dfe20141eb85c08e5f1cbc5104a3b94763c6a1b0c36106be1bcc102856498230b2c2bf82cd020a118c9fe4c0d8912443a44bc4b908de11b4256910b276e225a602d051204130067c08f61201e0afc8034bdb92d2415a5afc51b0a3a140c5af4bd39b9637024b4c969202d287614a8ff3051e0a5c50e8b5d07f608dc0f681a71526185c5ba84fb89f614445fc4a9395262f6c27d8bdc975b0dac6144b7593720de41b58c2a96c70a54093858316b92b7656e836f15d907f68a581fc96af34243248b5696bb2d7428785130a222cc430b8b3c96bb2cdc28f851d17fe185c5ee4b5786c20d7c3229390969f18848bf49019202140c28e8b5c968b002c5ff4ab18a0a2d145588c3f0ffe31225a4d17f18a12d161b7850518492c465b1850516b92bc6356857e9487290c1f74ae18dfa1c143334a938a1e140c5f94a4583da068c4384a43878e11c20a0d095059e05040c24a17942e4be450f4a3994721922520c1ef220a4be251fc4ad222d1abe84a86af030928e6684901a879718441e59397081a0062510ca211ff11cbe397848b14751cbe7e88e1b144a1d4c3c18cef14723b7237cc6f90bd2049c882923689170b6c397848b1f0928f616d8f871f26437c6d44a3b9dea28e62458f0e946f02e407242478c3e091a51ac48127fa276a519ca2d0d9628be5178a31859a4ff42bf4a2f86ca241c10893fd13a5) (ReplayFast.packedGroup 6 0x1f6c00a8049079e08ec890846d235243ec346928b09f22d3c38091070596160c3ac8a4329fa16221e7c01d0b3e03b43078005079e09d448943cf803a167c3ed8049005e45b430780ed051e0a5414b8005063a0cf4134827505de0e343368bf107a61ca4307897108da18a42d18ff31e2a38e412787590ef628f48538dfb28da491c6e143098ece2b7a076c0ed003a0f3c219828f052a167c21d83df07a6530c20c945f095a119c1088b3b066e0b3414a82970b3e45b42d68645165e0c2220cc43b08e103b600e843b01d90c2614a829703de0a5450f8b5d1fd908760d180ac81db00741ef8295052e03b45af81ef079e0a3c396801d0b3e517c30c8307165e10cc2fe831d07c626948d4821c860f17ac1c5809f060e241a10ec419043903b61e7872d003a10cc14a8297088a4b7ca5a85eb061214fc66680ed03ce133410584a50ad919162d6853e86130f3c00e8445296a12b439684330bd64b7c222828f052a0a5c6f9853f199a14dc00a81e710ce3324105833d221615b41848bf0860f0e34183856c879f0a54002801d0b3e183c1348275135611ec1e7872711120f5432243cf803a0f7c14a89ab04e6185c1478297003a0c745b183cf066a43ec88389ec94872db45f78a43239e2cd24f6c1ef0b3e17f43ed80150596160c4738b5d194d0f3e14a829713562d8c0f7827504d2007418e833d0b3e183c1e7847b000a0f4c2e0858b13da2f324d5c60f003a1b3c57c801d07be26aa558d25f280526ae00e92df04e6185c1478295052e0c744d5833521f6441c4338ab0982323bc3e54ab1a5be13e42fe8df3002a0b2c2c18ab093570c7419e89ab23963044612cff31c723c52608c75915ce1d9c5f64bcd98623fca5b1c61716bf4b7400e421f843e4f5a57cc0050b3e0f7c57c4b4f8b3e0f7c002860f0e4e2be61f0888895c32d1c8bb89329563329c47344199c2a3f7420c8fec950708ec2638184948b2d7c82b4a43a63a2f3251ecb350ece2aea4d5c3d307be48d22a4c00507a6152423846c59a5e069c362406f9356420403749a587a61e624a4c5610e59179661285e51de91f3e4a48c148c8f0e2c16545bb8dea2b842dd87ce803f007c16645b3895a16cc4d243658596191c1b24a2b96da4a845f74a1991ca19aa38bc7170eee03da4f6c66d058a4e9c88649d78f9a20722c4ca8315122a145488a870b122a323feca8b0ffa292a4dec0591e7126de82d8f43197637424d5c027148a25424cec99d11cd267e95c8666933b2f7c4e18b6892e3153c32248e78eb22dc459b8bfb17ba239c547448b88e2183c01383d7295a0f1422c83c7091622ac4eb81ab0a7122e67628449117204aa4b2c4c707dd256611c8531247d25266228fd492271cac44449018472029e0f69105014d23562ae856d2aad2316394855b07ae191242ac03700823632402cccd129214fa3aac0bf018200b239dc0bf01821c5e11b887111e91c365ae8ff884b7096c48046ef8a222ac2362d10f1a5e15f436246c782fa47e2357cb2f16ae17a2325c8ab100a192a335c6c70999199eaac84708b5b084410481e688c311841f744a98c5e04a43c4810106350d7625483ee860b0c14183835d0dde08022c4c6550e75152e1b5837915f1152627084668a071884414421d92b208748e586211731087610e895889cb2d245db862118a1138e38f87170e423152270c0d911a912a62b694ad041910d61628e66879f1bdcae243cb820a15221e4c91312090d4e8e58bfb169e2dc2185c14f0f9226f2129d4bf145652944cf421da65245fa0d7c3cf0cd5040e98889ec81db14fc666817d10cd019e0d582ca803b09d4033810304e60a54013828f052e10fc07683ef043a0074109820b255e079c19e82530242047c1e584710a4e343421a84ad222e06ba00ec21d04e609d407683ef020610fc033828f052a0a5c1a9855d08da157c2938d0d086a260c256942b061625c44be833b145e198caa389db00220074281812909a90c2e19e830b0d5e061427081ae86a70874139827501da0fbc081843f00ce13e41478295052e17f418e8a4308e20f242308459078a117c2548537095a333468482cd015a252419e89711992443c1a944a984ea019c0818295004e0a3c14b86cf0a5a2f1c2a785ad13b615fc19e8c3f0a050876139827501da0fbc0818067051e0a5414b821d0aba11b42af8d61020610fc13a826900ce09cc14a8027051e0a5c25484e50d120cec271954689cb10fca1584ad130628cc19e830b030a3b1427083d1035e10fc2c444a98c26183c2548965067908761f7843f004e290c238853f0a7211641e2845f0d9e22ac68481ab059606bc6b088c4835f287c28140ed820610fc13a826900ce13e4139828f052a0a5c2fe831d0ab60f5c23880ed067a12fc0d784e50426082c10e870d03ce119c31785ed081614b46008d1d071626aa272c295051e09cc0818067035e156c27281db09f217f418e81810b0628e44db44e5836a019c19e86830d0a19cc081843f0ab611c42268273051e0a5414b85fd063a267429b84ad199a342416681e70c5e443c5b184e5180230ac60a8755147a3bd20d7c33d0d0a10fc2ad8471063a488c29c823d1a1206bc27c85fd18220d4e2c18181994e2152076c43f0ab611c41eb817d030205c426080511af603dc453853901da06be10e870d08ce137c4db40ed804e)) (q (ReplayFast.packedGroup 6 0x17f400280ed01120624260871f29ae08842ac8819108628ac0a788171002447c322841504f2096413183df052e0a3c0c48707048a11c4028818916ba1c1c0aa85fd000a183c45588e90c6e067c9ed805b079f52742f4413d8112055414b85fd0352239c3ac871f086613045ae8553102e206440088431456194c09e92dd0aea184c887853f07a104f62fe81a901da01dc3ac871f0866239c5ae85531032210c25284c11456053c40b88010112191414b828f07d209e412c83cf042204f4122d45f133d04f6108865325ba05542fe80050c1e22ac474863727b6016cabb83d080b711c422683d70ca6199c122861b027a1d1c2518a9100b2016c11980e8879f10cc0bb80770e0200140d480ed0bfa239c96e87590e3e2d742a9881910860fa425284c11456194c40b88010112191414b828f08e20f5c231845d089a0f3c39689c5091512965b492a117bd122e29f8640879f05541c6860f115619b431b854f048a0f3c6ea443380ee051404481a901da062c11090f70c8a0a5c2fe88e7071a267424585db0b3e09e48aa83ef08e20f14219448b811203b4002829721ee19141c6841504f2098c23894bd08674b7443a84d107de14fc367848a882b0a3c13689f50c1e2cec5979482857f2c0c2d1944e80ef06a4076807715b60a3c7ce8c311a1214e412d8fc280ef06a4076808900ee0afc20a85830866167c1f287db04f2004400a8cf925b510ce2c181f11f76160c0f889a708330b941708e8e882b17f45ae88e7194e239c3ac83bfa4aa08cc1938b6513862f1203bcec5057e13040448155035203b403b82d524ba425483b949480ef0efc96e8ec501da17f43ac8b5d11ce1c7c03b95ad0b86205c40c82791002210c12c8267283628ac031857d130616f4329910f0a9e0f466ea824f079f0154a0642bf857e049c0d485fd184a2b6c8e588e6857f06a40768089031243dc15f84ad212a0a3c1af841880ef1d6403b88e6857f06a4076808903124b7487b85fd051e49f492e875911ce2d7403b85c3057e0fba03bd5ad102e213ca43807717890efe962906a8747247489e424f9476320412787830e9601ec16ecbd31ba909162f283cf07a20b747788ebf1dd6289c12285e70746169c1df43d19902093c3c1874b00f6370420a8dc8879f362c1e782dd1bd10f3e3cd8e2684a7001427a83ee835306a41e7804904a60a5c1e883df071a049c4b38563112e17a21e8c98307a20f9c2cf83e50fb64f5c13c43d195b6260c1b083e907d609e4133896708da006c4c04361893e30520d6ca011f3906a612981a9051e06b41f184ec835b094c2b681a900920f441b0828f130609e413185ef0b3e10cc3448005035a13bc252456d87a206a4024866f04da15b418a83130dea51a22b6d38d07c224221e8c049079e2b6c7df41a9809219bc12981a907a209ac9c6856d07c624222b6c56d029225821e8c253009217ac0d4828f130609e413186710f520f447f994b5013e2cba338c1a90bd6012413c826304a60a3c1c6830f0ce2167c46a4671930617be34483d08bd709dc12995650bde1c3c0d480490cde001414b826d0bd60c4c44583e100a117aeab285ef0bb617ac1618a1a8bd7001425682d120360424397853c83530f3c1298adb03520a3c516856d12c23fcc4978b2e835301244c181a904f24b5413383ef002237ca0d4c049095a260c2ed95650bd617bc0d4809f165e3e620d4c2cf03520b321b0c28f06c210621e8c3ef08da0f42337c3cf024d16ce2d182e11825134e263823b08da134a2b6cc7f0831134e4e7818a879f182404484c70476094c25680490312273410c90f7000e0b3c1e786f306c610621e7c4ad0c12260c04491cd0ce2131c11d818b043215b488e846d0b6652d44e7425384a60f3c0248fbe84a7094c337912100920f3c39482d5051e08ec23680890c1208645194253852e0a3c3ac860f0e5219bc23691210a4a10141e786cb0476012404486092a7a08648e690f7145e4b74697910704a60c9c269943c8cdf17f41e780490cde3efa346c3e104f11a2650b87a88cdf2c0ca2789c10b4519162ea826504f10f3e309860f000a0f3c336872907d2156c46282650df1168e3ac84450e361204ab784d586622b22240c331157511161988ae8879f131c56d8127009212e439483df0ab61be436c857d0d5612047dd42bfa5aa09e2109c1050595012600e843b01da012411c8295052e4764147801d0b3e084c339872b098a34348b687db07c2530c219945f130616b48ac926b002200bc9578987123e0b2c26a8267057e3fec773947d1e650afe7b3904b207a0afc7c7421381da012411c8295052e00742fe831d25ba07bc2d688d322b2079c2998213095a52ec541833d137e09a42c1831b0cde1d643268a0d143a1c4c9b68853108653f4515430995be2f045b488cf17bd012600e843b003a0f7c024430786122f62024c3cf060e00742cf8619051e0a548b687db009243ec59d8418860f0f3c2568983003a167c30c945f01da0a3c14a84450ce61cac4c3846d060e2cbc166827304d209d4344866322da1f6c2c1801107a23f646d88ee11fde3cbc2d7887c888b00741e7828f052a0cf413484448b131ba48d644458b3e18642f584ad08661f6c5f88015088a286c9d284a59fe6291424f4445813e10665978ff2879f03b41478295003a167c2fe831d22da) (ReplayFast.packedGroup 6 0xa3c14b808922ae134c848870f110103c611b80f1225e03043b5419f84b2018c10d40ad852e016c00380d9095a067c10f92dd023e048411b8005015a07b40d388a3090e01fc0298155049d02b614b828f023e048411b81d10a6e4b7425680050112524c885872f0b3602b413c816b04b2018c0968200843f001414b80f0833f08dc00282d5027a4be4080909502420694380812d89c211c2003c297033e04b410f805b057e001c8ec82390bfa094c18481ed0e3a4b7442d400781b212b410f82e325f20a5c02d82bf033e1d6409682530f520e348ec8239000a420484881ed000e0c4c0d1871d04c600b4027885b060d0b8e14b805b057e08e4096825322090afe0cf812d0bfa06a20cfc0d9095a087c16a92f900b60a3c92f81a50dfa342414b92e5212a040409685fd033e08e4520862f02520afc171423d9db6342c7d5419f8a6e42440f68319044209640cf91cb26ae13920cfc23d033e0be44e18ab285f3067c3108d6f0e2a2d2211ecbbd15ae2ed48c28b9c833f472c627412d843e036402d819f052e0a3c3ac84ad0bfa2b6ca278445025a1c6c11c82c91ade4a8412c88490f9a0be48488a4104790be6222871b03a218bc171833115ba5372171c3fb05862cec4b0956504f10b2626a8758825b1d64581812d082e145409c8aec833f016c06c84ad043e0b5497c81a525ca42540808983000a0a3c14b925f1a122cec45495650b3e067c11c81ed0c5e04a44b08279057f0c34470846d2841067e58184170a6e067c7fc8515142613f4586421f80b60a5c46981ef027a036425685fd043e08e48ac926b05a208f4129429997c60dbc5e5425389f24f9a11ec75915b6513c22283130e3609646b784d4843f016c14b81ef09f204f406c85fd025a06a623f8352827b04f420c8ee705c6398a09ecf9d05923b6a096c759082e513c2228b03046656e4374862113ba2dda06cc04901b103c611b89f3225e49ac042c08500fe00b206cc05b01b24e2c06c805b000a03c4096808925ba0622096c13d000a016c06c80f10bfa04747df40f1851e2f1c14b861307ca0f9c1ea92dd04f227cc0f784cd0d9e1b2c3ed946f043d036602d86130bfa036411c8d0d01e20be4394853312aa11b4274914b0df2349414b82650fc22b6c92e885b0611047620b944f0466060206cc05b0bfa0a5c09e80d9023a08dc04490f7211607b427c8252823b0a3c14b813d01b2047402d8bc70bfa0014317812d035211ec8488317047906a62fe86cf0d9614b411e86130c1e19b43d488b5062a34bc2dc864a825b35843ac85fd2036040497c8fbf12d22f6c4b086a70c86105ca2784450d9e0d742e19174823b016c309860f0bfa07bc46984f92b9628e4476825281b304f402d828f178e0a5c309860f0bfa001409681a9023a03644748a9304a71d6412983bf13ed094e653824586a608c454740d9823e048411b92f9246e0b1c1c681a303da1c0436780d9126906a609e85fd035213343d4823d95b630020d4c12d00b60a3c5e3901b246e42640a641818eb2105c09c80ec825b04f402d828f178e0a5c309860f0bfa07bc4ba88d309f21b3c09682370112060a096c005099a1c24096831715b6060209ec9d108e20b5402d828f178e001409e92f90c864974738838d0202406c84c829707d60f5c1f48279061a06a411b812114220f24270821c83530a3c5e3925d05aa406c84c88e4827b0a3c5e382d52036426414b88d313a204b61f583d707d2444447292db04f103b657489c3159102b687b8252810311c41ec846680ef145c667405b827a02b402d81a901da01dc16a8471047a02040968f9d165e0a3c684814d87ae2392040c08104c6053407b423d835203b402d847105aa001403b860f0c2619b4738823d058a0afc096c13d07be04b211ec66d0b1618942ea8265078e1702096c1a901da016c096847105aa04f4056823d000a01dc1c685fd1606513c14b83e907d609e4028830d120a16cc3e7419f85c23c6c77a841f1bed04f602d81a901da2742096c127015b016c0d480ed051e0b5451c812d015a167c309853f0bd102b60d480ed025a0224383813d048a06a4076805b025a11c4044911f0e0e01dc32282d5052e0a3c09e80050c1e441c45589f52a120f7c16a8a3900a2067c1e780ac825b0a3c02d81a901da0b5451c829725ba04040958013025a15d430992f90a7e0d8468485d904b60f4442d412d827a4b74147805b035203b403b80890c8a00140968211048a22ac14c8435057f30c47ce4299851e03b416a8a39071a17f4002860f115619b421a832d082a0a6415f9482853317f427c854f0c360a64a41441592662ed45b091cf189d0afe1708a3a85330e3c570412d81da0b54080812b00263b1496e828f14720e34002885f057e0374307866d053204b412d8fc307a328ec1708ff8853314e42a78465053104f603b808920da016c0d480ed05aa0a3c1c6813d0ae615d42ed859f0c264be41f7872d1a1211c4a5683c5181a14e45ed413d80ee0224836805b035203b416a864521ee001415f80890c8a0b5430793db096600144fa828f21ee441ca84813c857f12b4396945f04aa4be209ec08920da4b741c6860f0cda27d41368e2f0a9e2f6a02dc1a90bfa239c02d82bf2395016e14785fd035203b403b88e70eb2022409e94d70442267402d859f0c2614fc357870c80b7))) (q (q (ReplayFast.packedGroup 6 0x39a2ddc0270b7518de06280c10fb5189638f86788ba31b542e886248c57445c35386d48a670e1c29986dd0c4f0e1c00c462585a61b5230dc03b259a4ba230bd2b5240e54d2309d0e7122e07a22f2c61f0bc918468858bda860b0c1447f460f83e24a1492045fb832a45e22f7c45511e117b613d8259054117ae262812e8bcf1c54303927088a3187c2284475866230a2079c6530d3611d407992748bcb03441158331291a17668bf87cb0eba1fd49b380e68b93502435245c19a1a049a2ddc5d1106916e62f182828b6f00f492945b5a8f6197a2d9c235045a2bfa2d8caff06562f722d1cd4d18ba32222cec59d20d1167e192832b178116762ce93cd2029039684f80e48b3b107c20e8e3a8b37149c93d4587806a4852016c121023e092c01688a313fd15b629a81ee80bf017c06e44ed89da50b481445638fba1f9493d454fa7e613322a0c235045a2b9a27dc72702ca2bc441a44938126178424944f78bd2156cae544f5812602447b244ed8b4e16bc7a044eb8daa44c44d144e98b520982273ca070bf513960e7889a89ab09d40c444d39a163702268c597107512b635684a58e521b5a21dc43b25b9128e01385a113f5110e0b48442879f248c1e7448b8b2e100a240c63b10b111ee356883487f3024c1fc44799f2a3c8416f8eac831b1ac40c64467849201b401644638d6e4a1450184f688870144440442da27a2fea082c105085910d618f832d182d10ce3b18bc4885b274c9fe83cc884f1ec45c2442589ce245a20cc8d71c310bee17d8e231c8a107471f42fb85f6407c20f905e85f7108c21090188153042c05484eb05f51056942873688073c7c2c9858f1e410fee6538bfa86cb2dc4a658be482830d940a043f78e061b5a1f3c2850eed0f5636b85c913f50f4675484211bc10f3e6df8db9083636021e6c6470e7d0d766538a8e8017002c5a2427d852a0062005c27d001613f45fc43098d3a504a15ec20d0b821aca110c4810eb1087e08f819e843308645ff851b17b90866287851117c507f65378a8d150a4f2454441e7980a41820d4cfc31ff20b8478d418187920be416a838b081900660248018820f164c1fb4019820e10ec0038019025d04762c992d30b95041e00c812f000e185c00c812f023a02240038611000a041c13c8309000a001c10c843f08de11a439685b109122f6a097c5dd0d1d041e00c800504b209b4135806322aa1a3c1f7811d000e16fc96a84d30c2218542dd8e2d020e46d2076c4fb17fe14145f9401987be0fac14b81fd0996131400c80ed051e0f5c0978127027a2d72097c5dd05a625ec3398921024e1aba00cc29703fa132c07681ef0c5e1774169828f24be420484881b512f651fc26284bf0ce617f400283eb07ae0f7c2f281a9081e185421684690302468c0f383c9003200bc0978a3a83cf079c27d86ef17fd079e51d82dd20c2529486f8ffe835313141e6866726761762076c43f01d904be685907b0f061d4c0978a251c2104be1708faa81db001410f85dd025e1314076853e825f183c09740ed84a6087c26284710bba51fc169829701da199c108821701b616b42da87270a6e0f3427b40ed843e177400285ed01da04be367886481db087c262847108ba28a41f8828f0bba0b4c55882970bfa14dc4c184ad09be100c2628471089a0f7c12983d707d6177495484cb097e19cc27c80ed021e4be40ed88e105aa0d74034847d025e00bc2da82ef0e2206a40f38a8f15ce08ac1e841e78aa6205c40a88190eca1fec3f68843094a28ac2138425073e079c63a877b0f021e9c3db8333290a125423c950b079e3e4c9c78f8683cf08840f38d98844311dc23c8ecf1e3e3bfc15e87ad254d079e77c8f0d26f64a9a076c1e7027a08841e8872501d90f465ff8bcf16ea161a076c55901da205c40c8801108628ac09b89a72972527c86f89cb10f90f3e059807311950f2692e813c878f03f44f343bf86621d9a0d7c627035d0936126878a871f14d43dd4361881e16da1aec24910710b8e025862a858f0de4475424f865624aa10fc1fd0886001a10dc8fb162107f6003843b051e087c003811d098e130404481fd023a0224263801d04a60964031800708d2185c3968155081e0b1c0bb8ec51172508442f818f04361d645ae82e313ca2cbc536894716ae15041c78555049e375440f8055019a1dca10dc01504360b52163c13d0d5e0b8a0fec6170e5a007430a8155000a236c11b8121212207f491f81ed057e068c029801924ba093a00cc61113920b1c13280188613166c17f41818d8a15d4887411d800e11bc21d801d0302103c2fe811c860f04f465882d485f304f484a82d4823b274408e89d485c73f54a528ee68503024495a8af505010afe45181ec84a70faca4a421f887e001a0c0c0070876001c2378180838f41fc7d541818bfa060408e81a88303001c0c0801d000a0b540e3812684370074002846907d2508413c859d126a41dc00c864513a5071e080828f038e425461982ca838f007408086170e5a0e34147846907d624d4322880d003106060c0846f000d030e06180508303007400385fd087e071c09e8ac303020d4a084d55f21f60fbc94588c881e30b3c1668109220d03668e58bcf17e62fb436d8bc2815b0cd4a6b405b87d23582003c04901b2260c02d8005000e02b426380f125ba001426380f10242) (ReplayFast.packedGroup 6 0xdd40f0896f0efa20b41058275254a0cf40f386730b524402105c20b052e1bec2b2806304b2094a1bac04b06ea4c04063437588de0a5e149837503c20d7c69a8ce1012e1bec0ee8d1d05b6166402182970f2631ac47b42f19a3a07740318d1705e2182a1bac35f1a6a3384031829712de1dec3988375081e11c422692bf1aea104c20e8d4908b234fa1bacd3506db342c670435f87be35821aecd050511000e0018cba85771a8415d921a86a71d641938bc8861309944fa4271800a1cea042c237000a219c935808521f5095e18484ae824744f45ee405f846e017c265833b030e02ae11b80050702456489780c10eed017e19d8121023e132c0d2838b046e017c05180ab088e026c1c09080815702ac265908b070209c2055c23707160694265811f02420a14051c00504ae221a02fc4cb03c6048c055846903c609c40908237000a017c1f3834a80bf2734051805e84e3069461c835e8247048408f84cb034a0e2c11b800529ea422c380806909c221dc13890ff24bd02ae0f18121023e132c11b800506ba13841a5877718fe078c1c582cf1872048c2be85750c8602ac1a9435d800a078c1c583c706ba0b3c61c81230afa15d43218353842a0d4a1aec1a5000a0d8c1adc6b521fd0d4e0f882cf06b6190c9418cca860b1034182434f8a3651aa1a0c723064e195494c881c862716ec428430b86160db41bb8bca86172d0c1b58b308593045c494425182ee05ac4ef41dd9d9e09443c187d72aea3e140ee840f269d077676795751f0a09f47ca81dd0602380a0eec1dd00260054025830b05923e2a185cecf2aea3e14021827d1f2a165c12887830fae0ecc20e952f131e3e42164c2510f061f5caba8f8504fa3e540ee80451b7636a20eed5751f0a3b3c13e8f9504a21e0c3eb81dd1f16104c9a741dd84fa3e541468f490bc63b3caba8f850b2e09443bf88371a1e028406382931ef60b247c881f703ba54bc7c784df2af61462164c41d218109461288f931d9e0f844b78f8484a33b3c4b793051b4e3e120e9c593069e4c120d6c59300b2161a0a5c091214a1d4441b92b3017a0dd4a9a413b8f2e1efc1bf40e7931a008c2b44081810e3efc29983870c4e020464f8291099a1b740b2802707ae039c2a7821702960e3c14d40e7870e021c09d81f124ae094407381ad286239f2073c1d317fa14cc1c38081010e189c0b286dd193e0a4437d84cd02760f5c25381f124ae09441f584f90a820b2405787bd01920d741fd80e7029e1f24a4442c9a4ae13e406d83870a661ae42d6838f11f20fec47983d906a618041fb8341194e2f3a128c62721860e1c36e862f03c226bc88b413b8a6604ea0e9c3870c4e02040e980db004e16844fd826504a1074e04080db0c4e021c5fe838702ca1b5c354853303a616843568c9f05221b7427c83c90a821d641fd835d0e36094496a826b07de0b24844866701921904924830a8593430c1c386dd17fa4c64863829a84a3059401383d507b609e20e9c6d70d5a1b7427c83c911f1021e3138081070e021c4288ada834311641f7414d85920cb41958ad6810f14cc043813b827613343d481490a5a05320a4c627217904ee04080e38e4e2132043c0812b0a14cc20b838d0c4e036c0408387004e11d409d84b3010e052405780c5017e513c58187890a1e074c038896101c6068406487bd0402411c0eb959c83a709e41f791530c7211843de89c720a9052609d84b3010e11d431380db0102074c09491f9029209941358d6704a1074e259808721320e3431380db070e009c3f0856d03a62c0a043c62701b6020400880c1010e09e413282519c5a21d44f5413b88ea14cc20b862701b602041c386b90276004c01780c10536528c13d847f289e09441898649090a4eec29690d3246a0fc42ce871107762c0c8eb85591026342c87187ef1e263c4422984d7141e43d41968ba48627495c3d482890b02443a128c0c101b60e1c028897511a609ac324831282770e1c95282510276249c80d810d14721214142938d08ce48d2128c08120b504ee3ac92a508ea14cc20b83871e2a3fcc33a85910a66150423980db0d7206d41288e910f061e0422287d70f7e0ecc1bf850f0aae0cfc1988817203620043fd87a9092a2b8c09d873488eb036c80b41d3a09210842098475091e3a5c0e9868088eb38cc81981d3817e074c0ee957b10050fde7a88dfd1b3e52c47a643d99eda3dc42108dfe81b709f41c3853317fa059436e80db05364c641ec916d0ae60f4c3cc804f17fa14cc84b9257020215221f6c6dd11c242141fb43d9870e2ff40b280db053616b436e93190a66269206dc0db17fa430c1c386370ae6431c36e81e1015e0594040853307a60f7c23889a5089a03246128c9f261a163436e84f907b209a47df8759289e105c38f924887b33d0c78a82510ef61cc495f902c81b70e1c36e81dd03c202fc060802707be0f8c47a4081870e189c36e808103ba078405f80c1015e16ec27c8c9f2186170c01383e107d20f642ea85db07da23d494689fb0e221bec61285330eb2572c239849d110a1ff4064847524922b9a040c3870c4e16ec1c386270dba0a6c98c816517fa14cc06d85ad0101036e1c380270c4e0a6c32380a30a662ff436e931908e2036c43892cf07d232ac581827513a9191e1c386270dba2ff414d931902ca14cc040464188fe)) (q (ReplayFast.packedGroup 6 0x3ec5ef8bd700fe0e520a0cc1d1846306c6108c1f072a150c34d861f26f903066058a97180e021640e807fa80e4c52030c27500a6078c2e194e3070218240ef83690a6611bc030823d07ee495411885b516f22e745b48427173d018613e859c80a711bc2998237000a014c05780c1017e1ddc042811f00c207342b182e30146138438886f301920c74304807f24be050415f87db0ae61254a3380a7143e03ee5438a950a3607f2053c23129b102160028053018202fc3bb840c80ff0a34029c23700a644bc042405388de09f414d8237024201fc0e8808905b61f6c9678571014e014c31b85cc80a70554237827d046e0a6c090807f03a2022407d82db0fb616342b880a70a92476466a81b5000a21c402984931fba106c6f385871afd15266da8ee524723cc2249cfe51dce186c70d42db81f611bc13e829b23b2335431c40fb88de14cc13e829b00fe074404491d919aa03ec15f828519560a6215fc121046e0014443887104ea00344b240fb846e11bc13e829b00fe074409087db0ae2029c08f91d90aea121c2b9858d259e3354090811f08de09f411b800502aa182413c9095063a05a42e6824b0a9221c438b833f00a60afc0ee864301f6161c16d835481f736747878f091bee3bfc75c80310c7e03ec24942bf82aa0afc78985871b9d190e79085871bad0afe0aa8475057e362c6fb81ad1c510afe3f1841b206e3724784803118d1029e304847c80ff04848ec846f0a6609f414d8cd5046e441415f807f053221643ed8573014d01fe03f823703da43dc84891d908de09f414d8cd504d218e41e9806e8c73106460a407d800a020c03e839e8c6f05a413c44b5828e12d486e46358b4a0c0a16bc2d703b918b676d862b83a60b7c0ee460b8b2e3b6a246d3051d75110624681d280b7016c22043e780b60f9a300c05b1159028e02d80a284a3016c12845cd80b61732073c05b01cd13ee02d84fa860b016c182402d80b600b2272c05b09c9041602d81048bf7016c47e45f580b628d2109c05b042517c602d8a30857b016c15e45d980b623822d7c05b11710f2e02d83ca8207016c08145ad80b627c22d1c05b13b5092e02d824a8b27016c4c6459180b617c22c2c05b0da115fe02d885e82df016c0b7456d80b621fa034c05b00d1003602d800c8ad3016c2bf40eb80b603aa28cc05b0a31127602d849c8937016c24d409d80b6027223ec05b08f9112602d84488aa3016c85d425d80b6097210ac05b0429083602d820c8403016c100444f80b6227210dc44f0435153e02c82a8892312440e9448980b64ff4244454b80b624d401189ee8a93016c2e6828881e303c47334541802642fa29dc2310c3e03442ec881c8a0f016c6b380dd115911de56f831f15dd0e7e02d82370f290e360da812703a60e2e0da811713422b7a1b6c0150586252a1afc6d50d5618aa1aacbdf17ae17d4543427784ee39fc1ef8e8684ef0d546c7826b00b639941cf827d1d1a394c1af8e8100ba16bc13b8e8b06023774685840f083a104c1468e891d0639ac4b7877b0e6232a41f383c108ee3a121afc35507b6363a13bc27706ab394c1aa8e8b04fa3a349828e8710220f5c740435587d23a1a13bc2771b1d060e03e8182837706ec1bb837b179106ee59683791681059e107835481ff0e0c25640e19f9a3fc41808ee0800716a4001409780fa020c0b34063a3e64cb202dc35f012e016c1398c7880b7016c031825904f20fac6b04097812e34d402d92ed0376038403880ff00c616a402b838d052a0db466e84211af24ab4154436d80c607962d48057020d0386057806300ae00dc1cf8cd903ca0384145829525d233dc6488d6d0ef61e0c3bf80910f2254cc3a98837017a044c28341e5815e0a2c14a8cf719221fa20ddc27d037503fe02d80fe8377079404bc1bb012e32520f2c38b03ca18ec69a80af0b460db2283c4211d5e4d24959888d2a6a147c38a91450eda432a220c4410d21100e391891487cb06341f28402801f02c4039800e89bf18d4ae544d7889611a494a448da0ae123482544d589c645aa268d0170922415a254c621054d129e898930c892b0294270840888eb410c209902107be416a239c52d0c910b8e04b82e28397165c0e544678a0e17ea030c09700c11136394844c845f14441174087863a021a229c55108fd01be11b806e868f0d1c434443d887a12a2081c42b0205092e12589f884ab009c12a42bf804e0afa14cc9b5053111363559450845f08bc8f4444786761a3a218c04f21450bfe2ed82fe859f41dc2c58265059d1036044952687f71c8c38c8c3c87ef30ec1938c0a811f023c2db43e798ca137c2c0957b090e4cf412e41d39d4a0fac6c983d71d2a074c1f48eaa83a709f475681d31d2650cc73143d980ae00dc2ca934b0b521f449dc9359055235e4853862d0456523c65d43d584ee13520e5c41b0126525c0e585e10836186c28684d0878f09cc33b41d387be3a92033c059006a161c83d886b21be074c115877b0e364b8ca88401f8a7e14ec21881f1003e46e4033438f80b23184955437f88363a5a1bac54b15b9027e04f88cd03c614f20e3c1c71f850bc61958a5e852f1f443ec87d3214e1d342c2420b83c21b7204bcce10416025c0be8d60812f0a5c1af8293012e0e2c1c683c905e10a5e10582970df6078488e420b86be34d4031838d0096) (ReplayFast.packedGroup 6 0x11c005827883b714744a6400b8cc61cac25f897904fa132c23f87270dee1bcc388831d009e012c009800b221e34bc24285812a8226b41038217240a199c28c836929060e642d887c5107a076c10c832b0a362c4a0edc5d1085a2ffc1a78bce8017049c005916506e633340ed850308ba18ec2a6957e8017049c99d812704fa11fc158845d19aa076414d830d06d2520c1cc85b10f8a20f4336800b065610fa336c5d1085a2fcc2848bfe8563199c42c90810b620ac48e94663863a04ba2cfc2270462298a23bc59f08ed19561958ac68c9f04841c4464b8996049a323c4bb117916b625d928086af1bf41ab85ad062d190ea1085ae89db116c276463f82d205d41004037806e32046cb80311bd10e4e11883930f961d74847874316d512260498127071609da09bc13702c1121e244848684bb4edc12e458d8b1a208231bc1932475186e07e85f90205182e66a8502808b06240139583008a1daa2a3c17d0a8d10fe8ef8b0a800f10fc369800701c7177407145d185ae3c6a2cec75b29e116562e1807101f1163632786970e260ee499c40a188da02822bbc5870c163f1a279c1c705ae28ea0ecc4f30536073c0ec8200885310a41f745758bba265a250cb0114a2534c57d40418086215201fc041007e4d92208c4a121ce10422b7cadb067a00f22b1c56314da509c4a395512851158ea418563166e08945474563a9062dc42da8bfa8a9308c42da43e785ca0f9a2a3c10124b51516342872c8217042c9ea421d843a04f2173c2e703a5130e18e82788933022487b443d887a0cf21f3c3df1f7d00f61f3803d04fa39ea1f3c3e71ce90c2600285710af60c2201ece511a1600f41f3c3df1cf100f62078e751f76223c21084131bb60f9c73b4037807a00dc0218d7c86e7156c6654341826e4eb20a3c00506e5028e1f1868c8127024c5a68147014653f453341478986028a049c0a301262d440a38139157d024e0a3932901461c7c55f833107361f2442187cb0fea299c2368b4b01a21264485890f16a6151c30f92712342359498a80a70bc217142e383bb2556024c9d487df21722cfc3f3856f26c20d02051c0a3063a472c2a240a381462afc2a291cb06562cc2051c0a316a9151e5338b530e46218c5a5454596aa2d4425a8abf16a6151419b8b3f026a0c7425a8abf09b605822a2c5eb16a912d619d84c9025d051e0a384b516a9051e0a384c3865a2cc20a3c71f14ce08c41cd87cb1036051c93b8b50828f051c04491cc828f11b45338b53063a20743e587f50eba08ec25e8231028e2d2c06893150a8a35941dd8071251e569c2188184896b299c5a98663098621e41dd854704762c7c2368621019e2d2c25a84568a8f2d442a3881f0f9a299c39194dd06160da4485890f0eb62c7a2a3c65916a112d625a87f7063a275a2a2c23101a2218c84785770dca1d5c5aa87ef132621e22a1c485271a07c228ac729237d140e13e829a81cb03947c144fd85322dd400584fd0a2a2eb2279c1d705c513be38f80a68137026c11e862e89db08343598592813b012c04e89e0806b00d46c844d18e9e4b1a172c2e503a50ffe1ff84ee839736146e28d9b1b9e072c6e6416f8afe05bc02844b3958e0cb455d4495a13e53c2249c013266510be225847080ff4464acf807e807700ec28140f3807603ca1a0c03b06810d1e01d8346884f00ec85a42038076080a206c03b0e79101601d877287eb00ec37843c3807621b21dec03b10510ee601d882286e71c9c2e8429780ae16a414b42df8d5a4f3a16dc121073d0afe0a2839e8417077c1054271a02e13442488ea0847b05a40ba82e2843b0c142c141f7885e0f9a0f4cec500a6359a0a0cc9307ae12ca063c527034e08e40f440a1aaf21574106409d818e05a40ba809c807700ec13e8d7680bb00f402e403b8076338a02ec595258100ee01d8c970142017201dc03b014234dc0a0877b0e6208f46a190cd043a353c21787830fae4d3c20e8d6907ce07dc1eb95ca847b151c2a2950e843b104ca894141997a00ea050c0a107c235c2050c03b0a8e4c143bd8731197e0f4c6a1403b98f6028464b803b00bb0c0469b403b8142325c01d859707c235c41e98d4300ba09ac675405d8b4e151c2a2805d20f64b841e140a181420f8c69b40a18282353c050842f043a10746b487e507ce074c2478d56843b0f6c6a18293051a347c67d85e30086165c2a385450766529443987d106e61e4439885b900120ef20a0c5470a86178420983f518ae1faa084c27d050e0a6a083ced108423b6207dc2cb193a0b32051c4cb025d01fe3f8807c80c30a4ca964053898e014c1c0853308de08dc304808900c2549c45991a90286084c13889510a4e01fc0e981dd0d920b7c78a407f88de022403081892a4e050c138895108da08dc293807f080e1014009857b0ae60ee413a810880ff09f44a140618112014c23782370242078c0e785650de611b403087db07a615cc2ba9291221e13cc202807f014503066ea8f1b035a40ba051c1cf03be048408f8237139a028c145821c80ff11bc02981cf046e01841e981210fb615c41f08609011211f42768dd11e6e3c5482d81071e85018602981e308da08dc2b286f30e22538c1c08609246e073c0ef808906d211bc299827d000a01841f783bb001a21c496a8279063a1394052946710b207740608141055a)))) (q (q (q (ReplayFast.packedGroup 6 0x2a52084c31d013f033c04f402f8096011c0038121002a05bc00584530ce6103c087802f03fe033c1bc86210e42292c9b58511102e206c85b92ef0eca1aec0af83bd0ff216946bc409faaa253c42e18125102500be023831d0096001c090801502de002c390809f06d2114c0da840f005e0de40848a4b0316461c9b5410986de570ca7889c3102636948f2400b8096011c0038121002a05bc043831d031e072412d800b065611bc5ff8047063a012c0278007024200540b7818f010e072412d836f00160cac1b48939179e09f42ee86450212069413c85a102fd002e1b4837500162c4c1bc8ae684b7033c118872329ba16d43e185c3024b438c092827883930724107c46f15a50726195846f16e1063e0038121031e11bc52c418f800e0cac2378a8e813f18843ab875d21c6211c04f84a882df2bcc3328087063a05bc1958c0316e62a44067832917f6457411783691026438c0c5c5dd0a0617b413c416f94b62c5c57482310e320de4a6e87cb10360ca49d78b0e802b048400a80fd93162ba41968b14813f096413c85c30c650056090814d289e033c003831d008e00542e1827904b212a43d1881b08de53c420b40158242513c0a6800708de554420b400b847214c48824007863a012c00580070b8609b400a8121010e513c56d814d271a027c07e8381034a484cab2829b04f61c8c86740fd846216d44c58374813f262c5748b15074e2c2200ac015000e09b418e8127013e469c078d1390cd24be204fc0070b86002c92a8217013e0da42a481a0813f013c023800b000e09b400a812702aa027c10b92550b86012c009827d0a0617dc25289f701c355440d0409f965e0e247738fd51b6e3ccc2cc9238802b001c136800b063a011c027804b021e004c0708369052a0a2c1c18127031a005492a809f0b0203c42a1941f01fa14f429f91b908da102207ec155082a2f6c51d82dd07ba131c2c3923904b626f2078c581063a26b446c853d0816063c107885922ae024c1fd825b04bd027e00380e1009e011c136828b0706049c00a85db0baa170c18e8017212a0bfc4d68367013e445c1078a3b22ae0b5c2b14015863a44e4162831d028a4e3400a80f1063a094a078c31d031608ec29f861081c3013c02580f1024e0724281828f0832335407e845d036205bc0708e3c8393001c136800b063a012c00b81c9234e19a4281828705fd07262e19255042e0c440e44217a89a2e043ac41c98722433c0d0c435086503c6003826d00160c7402580170126049c17c82270a0604242ed827b13ea0fdc92a872321ea438c3e1839906ee2502003c0f1000e1824148800b1605001e148800b16060a4410b80f1063a011c13c800b009e012c00b8015002204841a481a10a7e001c14d835d039106861a48291042e011c005804f0096140c0e488dd232213040d080fc8393048418581c886930a4410b81210a72013c025827d0a06335436e849f0c710be65ce832d16d10a4610b829102420be41a48539069d0d2618e800b01e2085c14882f90692011c13c827d06c2012c00992050b024be464f91b486c3012c281827d009e005c00a801106bb0a1c4d685a1059d0d260a2804704f20994027804b002a004c00888050e5a0d3c3b0827d0a060d2442c85a1298a18f446e434f809e012c13e889f0a050be6078860905230a4404381268523085c027804b05220be41a4c27d0902140a17cc00b008e012c18e827904b2085c09384f90692476430582f88693513c0a680cf08fe105c26a881321c60a84188c27b0a050be6027804b04fa32ba148c047009e0c7413c80f1042e049c13281a5242605fc13e85a082ff005c00a80110b160b3c0bf4217842e0da418e804704f203c4132800b05221cb417c8b03127604841d142f9852a013c2d0828b008e012c00b801305f20554090853f10b20bec23884ed08b2139c10d80c085f3049c8b2885908e21174276831103b10a4610b829501e20c7402382790016013c02582910c12049c8b28239039e0e0442c82f908b2230217cc859063a004c008946f08da0fbc06e942306c2252422742918c122c0a10bc36901e2002c1c18387024e18240e4c29105f2072428e834e8393043c10b83490f961dbc1a781c9228e02e454f434f96c20cb459b4349873246344dd42f986920a46049893b0a2644f449d40f1863a011c13c800b009e012c008826728364b542bd857d0b7a0a4484a8adb13ee055409080f106d20a5417c8585069e4524049434f8a1e030417d42f9852a0da456d812113ee013c0258013069e247429f89ad0ba2048c205885881e3002c1488adb024205544fb8011063a011c13c82670afa4b54025801305f224f428780f1100a03042b140f180160a440278047063a004413c826700960d742be909501e226b44b69257051e14e442c893c86bb0c7402382790022012c009835d0a050a4618e804704f24b540058047009e0a421a7c64f15b50a464b28ada80170c7402380110016177413c82670cc20a441a7872b0d150a46008804704f20a44133411d823a3c6a1a7c00b063a177433182d3069e0da41b1864f290624e21b1c3810c950d3e008804704f2099c2be90950ae215ec30c941b0096004c14d920512da0d8c108866685231984148400b8bba199418e800b0d150ac61458900842f089c11a823108fe0484535400b863a) (ReplayFast.packedGroup 6 0x304006810f063a009c04a83fb1812018a013c00d039a07840ef801d0ce61a1c10580bf018a012c95281d70c021314134812907be168434186850d8e009c9db896b057a12dc2c98255101e13f40f38a2100de047200ec04d0039030602586c7097e12e400682690cd502f66c389e91ba501be2d385a91e7101b61218302802f48f48d3400d823e048400b816900da0744958800d02f205f4070823700920a6c125806f011710e41f7406f80da048408f801702d2014c2ec8005025901b600b804900da003400b817d023e04840298237000a01bc096823c80df44140f6829b03460a242b9858122da042c5ed406d802e00340bc817d046e012491f80c504d20a6c037863b07a6112a006c01702ea00140e7823700da003443880a50242047c27081df03c6014c1e9827d085d01b600b8005023e04840ba84e102f205f4070806d014a0fbc2149203081101b600b81e3023e04840ba829504d2001427081df02f205f402981b502aa0a2c238840f03963cdc71e803100f61d2434987510efa02f451193d909e901a6078831880cb0304830402d86de2f4200bc0170996005c0708446802f047c0908053046e001418480890622096400b806d00d21c7c074808b00ca2a3c5b8949317da194ca7e89f704c60afc4518871005a13840528be512061a5434d869d17e62f3c46682c5279501968e5823504b2047c0908005064e03ac10884e100ca21dc0c08511104e346c48d8a8506d2466a0c0c2350a22209c9d88d1b1236204c1b486950dd2438c92f910916cd03ae0b5812100a608dc002857f073e0d2c0d38263177e03b40fa408b81d2014c18480690e3e01b40b5831104b2047c090800517fe022c27091cb073e098c1a340e9802e01a4196827d1f8d023619691ca80d309f411b875900da05ac188811f02420014074806901d6138404640eb80a611c2034c21f0242014c11b800506d2078c0e780eb00d221c405283df10b2520c61b40e98eb201b4188821f0612014c1ef84690e5a03a40c0850304c600b20c0c29b0be60602074c21f024208dc00281e3039e03ac2258069141501b600b806d011203841f7843b20b9005e00b806d011217f40aa8faf1b5a01642bb8eda811b0e7c1a582630791005e1848053002e02345ff832d18a5023600b8005023e0484046831104c60afc27082590612138c0748c43156e0d4c5de40e986120c4412c808d000a047c0908263057e138400b84e3065a022e5f58a9506a62dda00bc00506220234131887102420afc05280892116087c036830901d2005c271800504c621c409082bf014a087c2fe808b07be0e92045c00504c621c404580e1021e06d41a4834e86a7285493b434f8a22125c3fd88170aa50d262fe8f1d0b6d005e002811f024202341888263057e138412c808900a608dc50280170eb22f945b8871f2926188c8b88bed21c61e8432987c307ea1aeca6e401780a628141888259011a098c002811f02420afc270832d18822ed48b883790e32005a074c0e102aa17f47148e471b1601642c783df1c4e0e94154408d8bfa0c24070810f00a649544fb823309c60d1c28893b10ff2206478e814f042e033cae0925500a627dc2108233036a05542db8009011a0aa4074434786a60c7c1968c1886531e4485387510b7232ec05e83470fc501b60448237292601b216dc42107b101b618882db024208dc0a285bf000a01b4451847c8623022418842db823e0484002806d22a6138416d430981120c24188c0e104f10c26184831121150c26070830904f20c4610f816b04fa0e1c281802d00ca0fb2184c0e104f2036c96a83ee81c3022413a83e929be014c2ee85c31f7e49544fb80e1042d0be619d812e85e30b5c7df42d986e218da0c1c42b0c35038e19b80e280b7050c0c140438cc2016a01ac04300690b3e011836c85230cd4184424984920b3a0b6c16d088501be848806e851f0e841c7420d8bde0832143c1b108c509461ac83ca8447012c128417582ea13920eec1d303ba0b6431641c98a4230420c7c23f0dbe20fc05790e323ce0a6a0c5c6070a3605fe4bf94aa82df095404bc09721ed057e8d2837b17d2088a04ac095160a05bc1b78af7159a0da40bf815f0b662bfc58088df11c6155c3ad8a5082ff0254582815f0a222bfa0b7c15f14a20254582919515fd057e04a8b05024a024c8d287c5107a1f2c3fa875d06f653fc528815f16021c5446f88e308da2bec250861f0ffe423c98a8d3d016a180c97385a70d26202c361415f812a2c14092851f0125052615589ac824b29440da8b01012a2c1438a8231159a033c56f837929ba1f2c3ae87f508da2bec4f188bf2305005604981270029025604a808114a22c040498adf06ee463c3e488430f86438c3e5875d0e462b343109109219616543a14095824a2b7c18e8b010a66024c20187cb0ede09f404a844d15f9049618e8aff194e13e409281490125049657f831d2ae100be13e80fe802f4394a6e4015871600f2005c121010e002c0178125002e00541958a6e802f0cac5bb4015800e0484043804b009e011c00b801502de002c01781250e424dac40f87cd23120da418e832b064a1a8c5b28b67034a484c0af827904ca05fc30a85a082bf09b42e982c50f5504965648ad902130de48ae402f8096011c090801502de002c0438109005e4572084c10905e2)) (q (ReplayFast.packedGroup 6 0x4e143918c3a802b14cc58180148383025404981170616224c61d8aa9184e070212ac621019e095417942e587d63c54138c2bb07d609f482e83e305ca405c18094a504e2572c71e841303ee40f221bc00d112110d6297834e87ff02e451b80a70196033400084b0826f0464195813680c301840634187846e00340c341dfa702077a1fcc42b13fa11c21d7cb1929222d9a1d5c42b08b649cc2928470873b04542db431397fe181c5fd4153801a0c4a079caab15522a940798aa2814b0e1c1054023986e2a9c1d38c2e8037006c01180a502a608021bfcddf06fe3a8a1aec0d1019e48b4a328139159d0afe1ce82bf141d093e063861281372ab434d840f08e2026c529824f1511026e029809b14d10c8e6d682bb87d63efa0bcc41b07f104868478d65035a021204ec4c7013a05e413e8cab07c20f4c0908dc51b0a106c6e74121813a055471e8121057640ac0d68f128577106c81281ad1249097e98881032a5608020e0c72304bd068e23681a2822304440e0406f92ae0c8c0678193032201ba0a5c5e3012200c403d84b10e8a1d243c8882102960aec2dc41a38362022411d8053034608242a8424781a2091a197c72726fd0c4e0bb85ae85bf1bac01041c385663aca06cc4cb097e082c1b480d901c60ffca41847f12722fb457381c321d1036626584bf04161c9c16f808704fa0da407180d90daa1aac9b8832f128a4d743e3880117862fcc1d58bec81b313e429680d884171c9c189831d00920cdc46888350dba327c2dd86ad09f24c349b983af01b20c4c1ae8337009220d435486ad09f60cec2c1820b0c5e48121aec313009220d419b8c9f0b764c349b986dd09f21ab419d831d24460d742558276862709f418944338f0e228401fc723007d0a26994918d0f960a24218c51d11dd0a26144853b15820464599442f949614bc292809515ca08948b9920086e3298c8a68a84802f051400b42098412190a04dc50b013508961128370885b0cdc2ba442980920a6a1abc6f306ad109e00e906a883f17f4245409d803a027217bc57305ed0b7e31382de8417189c10540ab801a02aa111c00d0445107631390c2823b04746eb43858c4e0e12007c075001d0ac614682b08823103c20844198a7642ba1abc6ff06ad028623780a087db137c13840f38e2603ca17bc57b07d90bd654783791569095617a82f704a9105624a95c08083089c11a8040881312144d341cda89e0732202d12529e1100e43781fb24910ce6452832b06710ffea41824281870ed406143fb819e1012020c23114d500fe310812c806b010401a803e87ef107472e412188ea4162002c0050241025e002809682df00140b7435b800a0d6a1f6c00507fd0f76002875487970014275404d800a01321cfc005073d0bfe00282fe879300143bc416d800a05b21e1c00513350af600282bc877b00142e943af800a10da1d1c005110d08560028214874300142c5439d8656283a1c8cc9f06310aae155945885d705241754385870a1b7204dc2272ba2026c1bd841b1a050e3e28f93bc871717342fb870b0ad90dce2ff858c84af428465d407f801a01fa0f0c53503c103a66538256809f013c074437181722f820b4c231019e05a21b6c71904620e643e587f50eba187ca6987ff211e4c5469e80b50c0620ba179c0cf0786109c3d282f322110d9e2be8265212905a60b494dc86c704c4099873886c35094a13435d994e090a1acc38308f50d4e09382430079058608c8160858f0b1c1bc8588869f136c04a434ba39630d21a4cf191be21084777432fa6ba2b9a188cdf5083e3bca106d579084a101c939957b0402006c011820c85a3181c0bf418187e60602090c12113b20b42184c91106071f1c42783ae8277024409d8da485f31e3492342d98122485c9a442c5882e03f4110814d03e6513a15fc32d160d0ab65e8925917e90a261448abb064a2cb2144c32b063e2af2110c22109660cbc32a4107820e379212ec46f0129095610187a30951092e39086210c66464c9cf412d819e1a94053812d0f85090ea0c811702322cda0cbc8ef032d08f631288570ebd084630f8210807f00fc72a421f8c42084638d863283eb132c17c41ed8a2e49220f0c0c50fc1077e093913f0079076e0c9832b044e0ddc09a82ad0bae0e5c37086e3278a0b620ebc00d2221074637086e90c650436086849a839f173c0068430810714cc09392230a29016e006823700b6236c04188a6839b049c3c3803c8277181c09d85b88397003445941a3847612f49454045801a08dc89780448303065405c929318b21da4370880709b905d60678225234a0dec0b4c7cb04b61d74913412da1c60e74152412580a60492095c61f0e421fca094d0ab001a47e2090c581058a0a2208fc5a90b4e3cea08ec3eb20b9042e2cb906481e32b045ad83bf16b103ae260848481d3040492d800d02550396057807101c9038648e81db1411030612e8486817f003411b81ea817b08c416386e922fd026e8d2921d233d01be88492190549013600689f280970034a0a4027904a02f200ec26900de0074006804b23f2026c0268026813700740f0804b001a4a945ed406f803a07840eb800d00964a042b286f5087900b61bc802c804f077c0f0820b20ae287c0628218803b03040eb800d00960074266809b001a11b4283401d87ae0cdc062801d0416) (ReplayFast.packedGroup 6 0x1a444a38b7520ea0b3c4ae800b0185023e5478bfb00420c740378ae7012e0cc41928b71000618840ad815900e2105c2ee840f01b22ffc13c82592212023c871883f0cbd023e1bd80cf0c4208c439191090f3a1e7c3d1858f0d7a1fec3ae8203092e023c8f740038c4208c4391839909fe16d43e1858f00060ada037ca8f17f61c8c010831d03ea2dc4037802b06d205a2015c759004227dc5fd831d09822fb432981450112075c59b8b71151e09f4015817517fd00ae067862104621c8c35c808504b244243ce802b0f3e1e8c87187a10ff61d743e183f523de46342ef8031037a06fca578496810b327c67f406f804207d44fb8145063a061c5fd8b710c421d645478231011254ec4e6806904b2098c88490e30f8620fc8c6821f06d224cc4a385c3003611a45478b7117f6188488487a30eba47bc05787f517ca0d941f89315077638741f783b5049901a6a9d8089028a0a440348cff0dea1c1413c85c30bb616d41b4816e804300845b84039903a1f2c3fa91830bc200c46b280850b4e01642c780d10f861ee416c8281108a052c0988039083100861228a8f17f620743e488430f861ee487187cb0eba08c40108985131218840678743249e197c88491ef006209ec04885e30b1e16a402b80af085202840a5806f081a04d41b182f880df442402b8091006201ba050ca8f062602e41c38b3680430aec5fd8b710c422a3c11880210b8620743e190e301f2442204bcbfb151e08ac0aa8323082e177404b8757029e438c3e4918d06d2082c4a389b916e243d413d809d85a6497a04bca8f0e862dc2041c369041501ae00a8609068d0066262872b002a00640358a6d152a4a042cd860708da13e454683a9013501ae310823100d6181c8bf831d0bd501ae262801515da10b45e483250a7600ba00cc723002a188400c80cf29ba538494d87cb0c0e106c3fa9183005f11b45f5401994962a54116860709fd005600c8015005e156c2e0402f805e0c7413e8015021e0064292852f09f214cc236806b013a024c19d822705e603fc3e5830b0ede07148a38c1c80d755ec212863e805f005400c855b0abe14bc2998541024e02241d180071f7d006e04b910c802b00541f084f7003211b4292855f0e52030200ac06b0032156c292852f09f214cc236801b0d1e00540e6802f091209dc17f8fbf010608840c082be805f01ac299802f0eb20bfc01e8377044100be035802e81070cb41988ae4805f14cc23680190ab63efc11082bf065a0cc4217814c802b00642ad801b0d1e11b4035855f09f21ca42998369002a07341c1802f0eb2074c38f913f29ba1f2c47782210a762cca017c54b03b9005600c855b0d1e01ac2978014803711b400c85250abe1ca405180190a5e00bc1498369021a0f4c041846d00d6156c292855f09f214cc19e923501e20eac05084250036101a078c27d01e244fc1bf40f182864ca418e81970a7603c20a1c27d0f0e0dfa017c10d07a60064041831d08da01ac2ad827d0a4a13e4299833d246a050c13b802f168e051c53281fc828f14ec01f8acf174a0efc5d04143886644fa086c0830a660064035843504fa149429784f90381020e18e806b003214bc299897d041600cc3328369010610d404994ff012a30244614083803214bc10582930a4a1ca41b4855f08da01ac106897d0cca156c13e853306fe44fc144878680d701ac1e3801900d60f8c08685250e52168c27b406b81060064297855b03120a4c6bd855f030a4a2c29291a90e520434182858506d213e4299846d00d6050c0fa83e104fa3c54085902d03120c740aa81730eb21e4c2cf871f072e1e0c3e5874b0f824b9c1aa8147151a2a2c5448a6307e621820a3c59f072e1f2c47788631665050e00c855f0ab60614041810d0b0a11b40358a3f0311043600c83ab0106156c2af810d028606240c28293051605b20a1c10d00321c142ad83db24660064292855f09ee1274241846d276d043600c855b0abe0f8c94581850286043422f9438821b00641f1855b0312020c297855f030a05141c180fb052635ec292831d07c20da40aa827d09f205cc78a902d021641ec3c1874b08da4b9c1aa839303f9028e06084f6810700642af855b01060f8c29291a904fa14bc394853302ca12b410e846d07a640b413e83e11e2a042c7f983e303120c740aa84f9014602bc1858b470e4607f405380cf075d028e78a8d7b0f261e0c3a592e71ba1020e00c855b07aa09f439484a31e7e00642ad827d0e520fb436b401981061b7400c8083852a028c134808329da1aa4353810d077a129a086c4c50107028c394911d01060cf40a38565040e44c436a930f06361ab40868440828f1ca41ef83d707d216841e540a3a242077c051814704b61ca420981c703be4e3456d425b8a66049a0e3c46f03be1ca429981c708da0aec346844d0821071e1a7803d06be028c0e341df8e52099488e8533024e051c1728729223a14cc0ef812706d215bc12d81cc85ff4c943ac42658e520bfc103856507d20f7c13287290b420f2217fc72922620c5c36a844d0d521a9c1ab864904ca0bfc1e485a107be110221dc43907663b440d68f9e84b7096c45044238692108c9bb44398fb21f543c28837087254d47e293051db110e62468f4e88271b5448685e885e71d7ca448c3a83832c0c04a85330126070425683691126))) (q (q (ReplayFast.packedGroup 6 0x1d3c39883bf07810086000802100d311bc5ef402180761c6400182310002014c02d8759088a0e5c3e2883d081e008414e8bd080b71c6401d800100a6000c118872b098a11bc2cd928109f201340168bdf17ea0fcc2168af3072e1f2c3e082ad00430e04010402d8ce6000c118800102fe00b4303831d033a11da026c00304622f9c1688bd680770004029801500762f9c5f5800917ae181c026801916d501360018be704620afc8bf862116d500ee0008053002a00ec5768043808601162378be28087000400a8c030006179429d8759063a0c942628575179100ee004836f00060da40008053002a00841ba8bd10532179429d8759064a131400c842d16c9008638c8003000208e402980210ce61cac262859b00760c740168bdf17ea17245b9403b834a484c1ad945924be010c3148455079a4edc128402d8006207429d8d6512e625dc00d809480431c6400180d10002014c0da82310eb2008430f802d103a14ec6b2886309de45fc3e5897312ee02542e385c500ea1fd41b984d1234100b6001800100a608c44c58b03048e1afc05791d915c9008638c80030002014c3ac844504fa2dcc311812c8037034430f872304621f2c3e187c90eba1fd4421908f08ae49c403985a70c0617fc65685cb0d2e20ac1dc87310cae0f02004c46f0001000e0018001002a2a5428d846f150d000e0008a91002a2a5413e8ca308de181c5434001803600240108003046a155c40f87cd000200b43ac8a6f224e20741b4831d029a0134072805a805b00b40048a6e805b0004052801b0006008411a8557103e1f34004827d224e20741b4831d16ee0dbc5b3805f15920c945b28665059e39c41ee829b06d2199418e82cf1ce20f740d29213050a257400588d3063255041358249076e0142000c00100122c6200dc0030a2200240008b190006008432c881f0f9a08d427c827d005a086454a80ed018a520c1b4801b07e20ff40958bea805b02941c387590ebe0c7403f80868013000c004850f0a220004010802d019e08d43108659080a35544e18415102600c42c790e30c2e43d2016ca63152a2ff45434009804218840008003046a329c89e90b722ee155c18e83690b86204c40d90e30012298c01682a304f600ec1058a9506de0274542403b863a513c044804c805b170c12c84c3005a262ca8a402d86d20c74001823500421884390827d04162a5445d836f0d762a1c542803b018a017c326829b06720a1416789608013155c40990e31036207c3109177216e1c8498b857921ea4424018813b06860d141fd803b04aa056433a83330f6a32ea000c0030a2600043ac8009000608a40108557036a44f48f58369041629b44cc89950eb62cba004c0010eb2000c11480210a26155c40f87cd001206641054009800647ac5bb4001800608a401085130aae207c3e688191086204c871881b036a0114000840f011e01bc8f5914d231200241b0808f0006008411485130aae206c40990e31032210c0228001081e01bc8f5914d001200b430f846916d500b6001914d004208a428985571036204c871881910860114000840f011e01bc8f5800916ce24c44968a6f029e201c3f787211aaa18c42e386750772177c034860d16de20cc0d891970e6243340168b6a80131c84310865f1386171c33a803b0bbe18344198791214e01dc141800901a613a42544077854a0a8c06a826080df171430e90ec805b08a40959315211e49e40bc92ab00d2119a000c0032ae2000c28982290042155c40f87cd23120da40da800106162a1c4b989770b3a2da2000c0030a2619cc03782290042155c40f87cd23120da44c5831d1026438c0da827d058a00041b8925514de1884044808504b20a9c15180c904f6441c28182050bf6447a000c0030a26008439081f3017201dc016892d1262100c06580cd0002044c258408faae2000a037c1b50006144c037849f024501be00181b5004201bc54a81f306c2520a037c37b04dd01a62ef869b0d3e3aca022c003064e55c2016c0b903d900860108ae900061c945488045180647ac59c915d046e00341b4802d015606948ac8567017e02bc06484f924910116022802115d2000c3928a91046609f4a4183690cb2204c40c881f21c6053c3e6839b063a06840a28b7323de02bc02d8b4700d2327c3a091b480d32a445b980cf24fa09ec1508259072101160108ae90006520c015c3690416300c1bd802d00be2ce2010c0030e4a2a4411980210eb200ac5f78559102e204c40c881f1002438c0a791cb0f9a1c94548831d16e61d0ca6e807106d2082c2ee8c03005a2a445b980cf04f2096488482a10dd609ec1a08d0917e900ae010875902aa000c392936b1026438c015831d15e64e340a8825916e645c48498be68057472c00140218272000a00dc52b034e07bc27881cf0895000e547823117f61c8c0018bdd00360e643e4884300422ffc11f8b7080432a3c1188bfb0e46006c1cc87cb00062f74010838708622cda010cbfb0e46000c5ee8021063a2a3c1058417005601145b882b5166d006e54782310006008418e8bfb06d201bc10589f7082e00ac24c80452a762dc4499800700d2006c883826310f501be1b48a8f0462000c5ee8bfb04fa2ffc0c78b708007008418e8bfb151e01bc57384171272025c19883250cca17740388e7116e2000c1b4808f0416) (ReplayFast.packedGroup 6 0xa4c0878037004e134c6ce4037831a0c7401b82fb00b207940338f3a80b30d242118310806f0c740c680371a16016481040379d723bd478f83d91e41002e1ef800a803b042c83d400b80220a54149807f0022001c8b2800b254a000409484f28027027c20b40118002007416a810126820074008826d04a5004600e800105aa09e41b3804f0202001c13e85a100220c1c9ee80050535004600e800105aa013c13e85a104f20d9c080819f053604a4002c01100260014133401d80b609a4003801d002a082c20e8a19067900761ef804900b60074134827504e60c740038001021e00dc27c8093012e156c1bc8ca718a1025e27c800106f2329c2ad82f5007e2eda049cdb71ff63b9c042c1e51e6500de0248037126e305201bc001063a00dc8e5837906d631449288c2c80f30de45dd40378092000401b831d00f200fc32d837906d62edc9288b9280f3000400c807901070de45404079a122012414d827b063a188403c82f50472476415891050bf20e2c23783a5097203ca03cc725250e2bac157824b026a04cc03c825727ca3ad202dc007024d01660338d0b2001001e003817d04a5001e136805b00b20da40be817707be0034762854109961304263827d02f6055400080830046001c207846901ba15fc0548a3b05ba079c68581ad2001001e238845d0892001c03f402388962164a418022810705ec1ef805b00b20a2c0be8177001a3b14263827d02d6055404280970a7e024c35c8082812f00347628541098e11a40a980dd0afe025c0ea89b0812f0e0c29481b2812714fc00385390d9a428c1e1408587f210ac12f4083806e020c20780852729023e5da83a71751016e0bb800d1d8a15040b5822305c611a406e405982fa05dc1ef800d0a821304263817b02d60554000826d05aa03ac13e94a30536000403f805903521b74070821b00b60bdc902405983060e9460a82e11dea367415480591dfd021ea5382a8810b11c41fc81028107528c6d680830876212c7d34083887236b203fce0f1f8e3eac1808eda80ef0b7c11e401b8036359203ac0df081a055c07782b880db01ac318858f198a18d42e5406b8dd618740364069a04e123c800405b91ba135a026c31d09820cd46078c5e808b04c4147404388d62e9201dc1dd000100c64d382e7225500b609e8000803300b4523801914ae065452d93290e4600c400a8a5f0d361dc4000403194b200ec018802d148e47ac89e808314bd00ee52d8723005a291c00c8a570002513c2d594048063006452b802d148e14042868a59002a297a00cc001005a291c00c8a5f06fa00c452c8a5b14921884267889511324ca48d291cf0b6a1f2c3e186030c0e17fc3fa90e30f720254291846b14a6035c8e491ff07e202648c890a9149e0acc93f40318032297c01691eb148d006600a8a59006202540168a470032020c3024031802a296413e86ab065e006652e8019000100b601d80a514be00b4018403b800200b452c801914b900b600a8a5f00020de4022803b005a010c52b8505095e0c74a2786470671010e293801514be00b42d68042808b005452f869d0076293a021ca5d005a00ec5278a5b00021ec4526846d0a4e09f402195e90129010e062802f834e08e40a882010a4e031c24981e901b900b60168a5b0c0e0972016c02f14b611b4529861f235a0c7452a85eb0076293c34e802f14b61c5452e86530d8221741dc861f005900ee0178a5b149218840188959012a00ec4208a56807706941c092130a4e0ac46844031805e457452c402f86f20002016c46d14a500ae3178d2908160e9200cc0190ce600bc015802d08a61ccc2aa402f94be513c9e1402d8032144452f802b962e0086196865a8033000c3398009148e2b14110865a8013021c8e54003823606d409381d280030004001846f0031000e0048723000600ac0108001002a2074a6e898b064a131421681ba803300240158021000600643ac802f01261794016402f8f961d74017802b000600240aa8bf7071900be00080150042000c59e8be3017247bc5bb402d8042016c000401980020054010800900560554016849f00320d82016c7cb0eba000c0108001002a00b459e8be3044a00ba016c0010f92210c0048021005a024c2f3805a805b00240018bf7000200ac0aa851f005a11b45eb4009805600840018001002a300c59c837b00621f2c004876f17be02e41c7403180020054601802116720dec38c94dd000500ae000801500761d6401584b515d900ae015800100761d640108003006212d4000402b800200ec3ac8021000600546018ae9167200ac23791a503922f7a01dc0210006000400a803b18062ce423691a517ce1f2c3ae822500d100ee33980030002005401d8aed00d611b45f5853b008900ee01080010076010c026806f88de024a026c043000600041bd91a50f961f143e487f5107a210c004897312ee147c33d92650ad611b486a804d0dd21a5c34c81d10c0602c406890a880870084001800117ee010c02dc46d1665010e0108003000214ec1938609165900ee0008021000600c655d8bf708de0e32010c00108da0004029801500422bb40218bea804300ec001823100422f9c004818b17ad008602d87590e3200ec0da80030462034401087ff29a6537430387cb0f921d743fa8843211e468498a82110062016445f92c70b4e)) (q (ReplayFast.packedGroup 6 0xa4010801900062b4c00a846f002100860148021002a0d840128033002a0d840008a611656182458d87b10016017c03740338052008400a8361000200940198099002a2a040178723065a0e5421887ca806700bc3918029004200541b08001004a0cb41ca87c5107a1f1c3d980bb0cfa11bc5cb860916f21ec400581a3172a05249144025802a003c0178a7f16522ef45fb8b9d06da010a010c00f004a00265da800900410096000800f005e0cb4012865b011900960008029065a0104017872314f6254c4a78b25103a0ddc3e387cb0f861ebc3ae8033173200e45db802508d22e8c4d494d3024202c405a807505d900960fd832d103a1f1441e87c70f5e0ddc39182c700ee029c2ff86030b8a06e40db910305da1a5c0124033903a1f2c3ae872307fe064401940398d7200a4592800114f60cb4017803903f210640314039800200a45928377011200e400583831b6e1ae4196802f14f6253c4a9804100aa018e2348ba280ab20743e5875d0f8e1ebc3e1837729a6106409080b1016a01d402a82e901ea12c201cc6b900020cb40178a7b103a1f0c3dc87cb0fea1d740148b2506ee253c4a98041032600cc5cc846917461ffca699183262a423c6b280390bc2169c2e381c3069900ce40e87cb0eba1dbc1bb8723017204441ff40298052003c029803300960e1c11b800d01b602240568036809700845db403380a60004007809314f602240e5808e80530004007802f029a006456b800315a6005456c8029024a181c05e4029801e083c001c0030041003e0fa800f041600cc014804b000100ce0fa80670052003c105802f00662b64569872b08de004404a859b08da2b4435f8ace806700bc000813702320cac03385dd0e463efc0318337026a2df40198b7a80cf00bc014800f0416131426584bf0002012c56981371751012e01794830cb60de41958ad88053003c105802914f62a04033804b003208bc40f87cd24c60002033c02914f6003c105807d150100a6262842d14e2000418f872b001e082c540802f0052298423792810b3629d423684f914f2181c35f809a805300bc237802914e9003e007819b14f613142168a71013a2a040178001063e019c1c08a610a3e1dd4303846f14e9019e000800f033602745408a7b098a002c1c4869d00964a0400c84f9299d003e0cd809d06d200bc39194dd0f8a20f404b800f0702002c34e90fd09f220240cd800f00020e04005804b005e1c8c1b494dd0f8e1ebc3b2823115a60cac08c90e926362ea45be84bf00cd003e00784b5033602740078097098a00bc216836900f201ac000831f07121c8ca6e87c5107a49940368b970f8e1ebc45082ea80db11bc007406b88de2de2007c19b001e2df419b81f515a600041958352801f066c04e809706d219cc0fa8b25129e254c017872329ba1f2442187cb0ede1f1c3d9876504622b4c08b838f02be0c9409a815d016202d40c88073001e01ac39c88311a7a1e34036409d84fa005407181f5014a0d645be8ad3164a00040ed800a812f00bc391836929ba1f0c3dc819b176e1cac262842d1706025c03c809988de2e7a04bc3690702166c00580011dfa2ec203cc02f0e4653743e4884300f22cac2f3846d164101e6017872329ba1f2c3ae8bf7044a016a02fc02f0e4653743e2883d04622cac303850902fe2c8c4d684f90c1d00be000802f177600545d9805f15aa01e4593945b03ea2ee203cc05f15aa00bc5dd8015176602940068bb903c20cb41d88b9a80bf00bc5dd8015176605543768003014a2c9a017ca7d0462017c56a8097164e026403c83690702002c000869d0656498c3e387650f5e0464874931b299e2eac5bf851b0a0a2e6c5d7829308d600ba03cc05f15aa1ae400080790232074c0038ff28133024c5d9409786f6025c8ae8bb2812f017c56a809716fe0c9453e809f08de2e6a04bc37b012e46ec5d9409781322ee419b819c80bf1ae402f80211766014c04e8b2680bf025c5bf83ad00bd025e04b80a11771025e02f84c90676000418f8fbe80bf017c59391eb1765017e02f8053012e2eca050c6b90ce622dc0108b2700a62eca04fc51b06f602e41649388813b2ee404cd1a50f8a20f41bd8a7d046219ec37388af0001025e005948306d6000203ed1eb14c1019e19b88bc804301f4033400b80162e44010807d171a026458e805315962e3c5398097170a17942368b86812f002c5c88021012d02665398b8f00422e4c5fb8b8500162e4404bc07d08de2e32010cb8f00162e44539801500422e32005c09900162e4c04b80008017002c0528b1c813300545c9809d163a0264000409d94e62e3c5fb846f1709002e539801500162e3204cc099012e02945c94099971e0054395805317262b2c1bc9263118e1f145c4883d097649942cd8b8a812f04245c6406781262ef2004c08d00122ca4289912706ee0002004c08d1772000c00681e1173a0ec418e8067042d000e001800916522b5c37680008007002409c8ab90006000203ec08d01262eec010c0210001019e033807c807b3efc003803c811b29fc046800081270424000407d801a08dc0a2807d29ad019e064870700e2101202dc46d174d00b600089d1000e00b201bc0010b0607c4018401195b22ae45fb80948017082c1b491e2800f0f5c003812707be001c008800b04d209d41f5829522ca) (q (ReplayFast.packedGroup 6 0x144134800500a6055423880f7073e11745ea80090695005e0028bd5003e046404a400d802e0044000826900420a4c002800707be00d4a51831d004600746c68e4b1cbe395414b83b3001a39640fb89a68047001c2c184b9090a00c2010c0010022005c00cc293000e0f7c2c180eb0061005e00b8011000e09a418e801b003e006489f8787053609ec9278002803f0014a518d7b1b1a392c7308e5f1bb2395414b805c80330044003801b002e0cd401b401784d2004400380190036008400f831d002e0072010c0051b1a392c7308e5f1bb20b6c72a4017800e005a00fc019002203ac00d8005000e269a00ec2430f0e196c89f40198002004400d828b000e35ec0028df71efa11e44d9801900ba1ae43e883890f2233d200cc005003237da00dc3df002100667be847913661084a224011800a3c52006c00507ee3982002c011000e0034000800505e1003613a82690022001c006905a802300043158005800a0a4c0088005800a0064134801b009e0072006c00d1e8607946e8401d984a000200dc001000a0f84006854705ce36dc0428ffa802300140278011003209a400283e1009200346bd801d0ef6429c00d82ef136d006e00c800507c200346bd801f002209a419e867320b60f4c00d401f800a0f4c0088005003e013c0068019066a08ec0f891a908da04142ae8440803f00140278019066a07c40aa8011000a0f84006802307060e04143801f0041008e006800507c207c407d808b0881008610d80648037047c4c840198002001402783e680230f7c002c011009200640028101084e38f482e8301202d0016002800100320b9c7f94019802200140068007009209d4a51826900020b9c6db82771e66015c08c8586802f13dc25c848480230014016400b899a0f1420088e4800b0064005941f246e001c0028275001a0e04093863f08c20822005c005066a0064003812722ca0e0480d8bda800b00641458293000e001491b833f04fa00440104005800a09b400c8543020209b400682931902001c13e818d20f61e0c3eb800b002e0cfc010905d00ba38f2005c0070036049a002c019000e003413c915506ce099c00c81290526001c13e85a1001a09e48aa83ef06ce002c080830d061e0014a2081d9024e455c011833f07060924010872d0b223bb46854023801a000413e8369117a0e2471788750b0a008a010d0231c4e54e47b1401b83c62f6a005c5dd00160066149801904ea006400d826900920004010818d1a160e9401281e5247204641e84025892239a47658f448043003408e83011b15006e00c801b04ea40840f282691e69006e0068dc0803309f400c80111a160e941eb807f001a342c00d80350b3241ec3c1874b0922074c93780691d9640ba00dc027079e3b2ca4f4019ab1e0002008ce3d06024172006c27304e201c40068322801f101420b400d808e000409482d68017001c3474009800618840448053001a08dc0e580ad0012000492a872300162acc5578a9d1e2e19743e387c30f660ee4a0e92290d2a0aac550400b8112000411b800d015a072c029800b153644dc54c400b811208dc00680ad24aa002c00780db070e00da007d25500a60bd4184400b86063c5a004c00304fa002418e800b070e00fa005c00300120c74927827b046e0034029800b034a0e048ac81eb1a120b02005c0030c421c8c004831d0d4a1f0c87191090f96206c9278231019e09f401f800900a61cb40008275063a022411b800d015a06d413e83690526002c1668569283e17c410982cb08ca10dc8d481ab09f245ac02680e918a5002e6bd84790f1e323420f8057247201ec6fb87450e9202441944009811208dc00680ad03ae1c1c05582130075000e001846f0016000c00a800f002208b40178009177a062c5ce4009800600540078011131600bc1168009150229d4228846d14ed0026004800b001e00444c5802f128a1f1c42787af0eca08b4000827f02c60a7c9b6813f12320904982893f0dd619442e383730ef500260018015001e00444c58009005d002e0018015001e00444c58001005e0d841b583790106002c4ac8009973e14ec02d40038032003c008898b005e25143e3876502aa000c0008009164a006c0b1802106f20092010c7c7001e0084012cbfd00950086007801102aa000c0178009129e254c3d7898b045a0004457813f12321bac32885c706e61dec982827e80370064007801102aa000c5928b990042009453d80b3016e00bc4c5894f12a600244a287c70f5e1d94000801b06c609fc0b1867f0f064c12012c00f002205540018b9904fa00041b4836b06f2002c0258385034a020406d92570a5a11cc909833d058600ac0184021801e00440aa800314f600bc4c589450f961d7432081ff0037003c008898b000205840174019801e00444c5802f128a1f2c3ae876f02aa000c116800106ee045400c8a7b00362e6405c915f0c81006e0078019003600440aa8003000200241a8894f14f6262c01789450f961fd43ae822d0e4611a41ae8ba313521364320841900424c5200dc00f00224fe40044019801e00444c5802f128a005400c8a7f12b6257c5de8bf7173a11ac00d8ba480330054008800106ee003c4c5802f128a1f2c3fa875d045a0d4400c8a8112c611b45d394d308324c548478d65004302c405a804480334fe4008c00f005e) (ReplayFast.packedGroup 4 0x83e90021000613e8009005a00041f580090d1e0a4c0008009057601c40448adb0006001c00a82e507c600140f1846f002e2c0a002c26b06420012003d44f019e003c07e40058712059c18a86fd05f900060048001000a0f7c25f80070035001600c8001800a0a2c14980010012002c00883df2946000c00e80131d7600f46f2800d020e3b44048839c803b001c260801a802703f4009944e8017002400880070015006e002840900750066004812e802f001402c400d800a528c08383d7000a36b4769854f1da1002e002803b097212141ef89a6801309cc004801107be00040058269000e003400b8019097e001414984090b0500661eb833d099a0a4c14688b0802f001c25c855b08da158403085f50bd1002e004801100320002004c005003600240008011000e00341eb82690016103c23780170ce612fc20488831919005e003833d0cd6133447281410a56406c1c081ee80170f5c0038017003a11c422d80070b42002c3428683096e085415e80e70a6e17a2005c33d0cd6133400593df035e0e8200ec2390ab611b41274009800a000400680110012001c0f0801b04d20f940298545081e08dc0aa83d708d200748ac854a803b00143c780871ef90026008817109960034003831d0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31798 : (runProg 6 (evenMask 217) (s31798,get4 s31798 0) p31798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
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
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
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
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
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
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h42 h44 h58 h82 h84 h86 h88 h90 h100 h104 h106 h122
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s31798 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R (R Z7740 u58 58) u122 122),(R u1 Z3 1)⟩,⟨(R u15 Z737 15),(R Z4638 u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1911,(R (R Z5584 u90 90) u120 120),Z1911,Z1911⟩,⟨Z2756,Z6960,Z2756,Z2756⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3938,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R Z1046 u22 22),(R (R Z4812 u72 72) u87 87),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2130 u106 106),Z6050,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3097 u44 44) u58 58),Z7119,(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4132 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1364 u31 31),(R Z5026 u120 120),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2352,Z6414,Z2352,Z2352⟩,⟨(R u127 Z3255 127),(R (R Z7267 u44 44) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z610,(R Z4402 u90 90),Z610,Z610⟩,⟨(R u86 Z1534 86),(R Z5441 u87 87),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2534 113),Z6721,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3493,Z7593,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3765,(R (R Z7767 u58 58) u122 122),(R u65 Z27 65)⟩,⟨Z758,Z4696,Z758,Z758⟩,⟨Z1943,Z5678,Z1943,Z1943⟩,⟨(R u63 Z2815 63),Z6997,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3990 u72 72) u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1150 u24 24) u31 31),(R Z4847 u72 72),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R Z2212 u44 44),Z6127,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3137 63),(R Z7163 u44 44),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z496,(R Z4178 u120 120),Z496,Z496⟩,⟨Z1397,(R Z5094 u87 87),Z1397,Z1397⟩,⟨Z2368,(R (R Z6532 u58 58) u122 122),Z2368,Z2368⟩,⟨(R u63 Z3272 63),(R (R (R Z7292 u58 58) u82 82) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4434,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5482 u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2593 u82 82) u122 122),Z6782,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3540,Z7644,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,(R (R Z7814 u58 58) u122 122),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4728 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1965 104),Z5833,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u113 Z2952 113),Z7032,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4034 u72 72),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1261,Z4913,Z1261,Z1261⟩,⟨(R u100 Z2277 100),(R Z6191 u82 82),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R Z3199 u58 58),(R Z7194 u82 82),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4336 u87 87),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1452,Z5126,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6598 u58 58) u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3335,(R Z7389 u44 44),Z3335,Z3335⟩⟩,⟨⟨Z692,Z4482,Z692,Z692⟩,⟨(R Z1789 u36 36),(R Z5512 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2645,(R (R Z6847 u58 58) u122 122),Z2645,Z2645⟩,⟨Z3613,Z7683,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R (R Z7850 u58 58) u122 122),(R u65 Z116 65)⟩,⟨(R Z941 u20 20),(R (R Z4753 u72 72) u87 87),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2010 104),Z5958,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3049 127),(R Z7051 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z364,Z4086,Z364,Z364⟩,⟨Z1299,(R Z4971 u90 90),Z1299,Z1299⟩,⟨Z2327,(R (R (R Z6230 u58 58) u82 82) u122 122),Z2327,Z2327⟩,⟨(R u63 Z3232 63),(R (R Z7243 u44 44) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4364 u87 87),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1495,Z5188,Z1495,Z1495⟩,⟨(R u104 Z2497 104),(R (R (R Z6686 u44 44) u58 58) u122 122),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3417,Z7449,Z3417,Z3417⟩⟩,⟨⟨Z715,Z4600,Z715,Z715⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5557 u90 90),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u49 Z2706 49),Z6898,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3649,Z7709,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3735,Z7746,(R u1 Z8 1)⟩,⟨(R u79 Z744 79),Z4648,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1920,Z5619,Z1920,Z1920⟩,⟨Z2774,Z6974,Z2774,Z2774⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3954,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z1075 u87 87),(R (R Z4818 u72 72) u90 90),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2135,Z6070,Z2135,Z2135⟩,⟨(R Z3118 u122 122),Z7124,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u65 Z449 65),Z4142,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1376,(R Z5044 u120 120),Z1376,Z1376⟩,⟨Z2356,Z6434,Z2356,Z2356⟩,⟨(R u127 Z3259 127),(R (R (R Z7271 u58 58) u82 82) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z615,(R Z4407 u90 90),Z615,Z615⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5448 u87 87),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2538 113),Z6729,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3500,Z7608,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3774,(R Z7788 u44 44),(R u65 Z31 65)⟩,⟨(R u15 Z762 15),Z4704,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z1951 104),Z5701,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z7008 u58 58) u122 122),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z238 65),(R Z3998 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1155 u31 31),(R Z4874 u72 72),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2229,Z6146,Z2229,Z2229⟩,⟨(R u127 Z3152 127),Z7170,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4186,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1404,(R Z5100 u87 87),Z1404,Z1404⟩,⟨Z2382,Z6546,Z2382,Z2382⟩,⟨(R u127 Z3293 127),(R Z7338 u44 44),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4450,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5495 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),(R (R Z6817 u58 58) u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3555,Z7650,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3832,(R Z7835 u44 44),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4736 u72 72) u87 87),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1969,(R Z5863 u120 120),Z1969,Z1969⟩,⟨(R u113 Z2958 113),(R (R Z7036 u58 58) u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z300,(R Z4042 u72 72),Z300,Z300⟩,⟨Z1280,(R (R Z4952 u87 87) u90 90),Z1280,Z1280⟩,⟨Z2287,(R Z6198 u82 82),Z2287,Z2287⟩,⟨(R Z3203 u58 58),(R Z7216 u82 82),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4348 u87 87),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1465,Z5137,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6614,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3353,(R (R Z7422 u58 58) u122 122),Z3353,Z3353⟩⟩,⟨⟨Z696,Z4494,Z696,Z696⟩,⟨(R u100 Z1798 100),(R Z5520 u90 90),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z6862 u58 58) u122 122),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3617,Z7688,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4760 u72 72),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z5978,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u127 Z3057 127),(R (R Z7067 u58 58) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4098,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1309,(R (R Z4976 u90 90) u120 120),Z1309,Z1309⟩,⟨Z2338,(R (R Z6290 u58 58) u122 122),Z2338,Z2338⟩,⟨(R u63 Z3238 63),(R Z7248 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z594,(R Z4370 u90 90),Z594,Z594⟩,⟨Z1500,(R (R Z5422 u87 87) u90 90),Z1500,Z1500⟩,⟨(R u49 Z2512 49),(R (R Z6699 u58 58) u122 122),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3451,(R (R Z7485 u58 58) u122 122),Z3451,Z3451⟩⟩,⟨⟨Z719,Z4608,Z719,Z719⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5564 u90 90),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u113 Z2727 113),(R Z6907 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3668,Z7720,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R (R Z7758 u58 58) u122 122),(R u65 Z19 65)⟩,⟨(R u79 Z748 79),Z4680,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1929,Z5643,Z1929,Z1929⟩,⟨(R u86 Z2789 86),Z6982,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u1 Z200 1),(R Z3963 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1112 86),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u42 Z2154 42),Z6090,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3122,(R Z7132 u44 44),Z3122,Z3122⟩⟩,⟨⟨Z465,Z4156,Z465,Z465⟩,⟨Z1387,Z5052,Z1387,Z1387⟩,⟨(R u42 Z2360 42),(R (R Z6448 u58 58) u122 122),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3264,(R (R Z7284 u44 44) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z619 15),(R Z4413 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u32 Z1619 32),(R Z5452 u87 87),(R u32 Z1619 32),(R u32 Z1619 32)⟩,⟨(R u49 Z2544 49),Z6738,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3517,(R (R Z7629 u58 58) u122 122),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,(R (R Z7796 u58 58) u122 122),(R u1 Z36 1)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z4712 u120 120),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1955,Z5807,Z1955,Z1955⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7015 u58 58) u122 122),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z249,(R Z4014 u72 72),Z249,Z249⟩,⟨Z1239,(R Z4894 u72 72),Z1239,Z1239⟩,⟨Z2237,Z6164,Z2237,Z2237⟩,⟨(R u127 Z3163 127),(R Z7177 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4315 u87 87) u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u32 Z1413 32),(R Z5106 u90 90),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2389,Z6562,Z2389,Z2389⟩,⟨Z3318,Z7351,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z660 79),(R Z4458 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u42 Z1730 42),(R Z5502 u87 87),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u113 Z2621 113),(R Z6834 u44 44),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3572,(R Z7662 u44 44),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3861,(R (R Z7841 u58 58) u122 122),(R Z87 u82 82)⟩,⟨(R (R Z886 u20 20) u22 22),(R Z4742 u72 72),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1990,(R Z5870 u120 120),Z1990,Z1990⟩,⟨(R u63 Z3023 63),(R Z7041 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4052,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1286 u90 90),(R Z4961 u87 87),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2300,(R (R Z6214 u44 44) u82 82),Z2300,Z2300⟩,⟨Z3219,(R Z7228 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z557 79),(R Z4354 u87 87),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1471 u31 31),Z5161,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2454,(R (R Z6628 u58 58) u122 122),Z2454,Z2454⟩,⟨Z3375,Z7432,Z3375,Z3375⟩⟩,⟨⟨Z704,(R Z4502 u120 120),Z704,Z704⟩,⟨Z1817,(R (R Z5529 u90 90) u120 120),Z1817,Z1817⟩,⟨(R u100 Z2681 100),(R (R (R Z6877 u44 44) u58 58) u122 122),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3632,Z7694,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,Z3884,Z141,Z141⟩,⟨(R u84 Z1006 84),(R (R Z4800 u72 72) u87 87),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),(R Z6010 u44 44),(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,⟨Z3068,(R Z7102 u44 44),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z414 1),Z4108,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,Z4987,Z1343,Z1343⟩,⟨Z2343,Z6310,Z2343,Z2343⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7254 u82 82),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z601,(R Z4376 u90 90),Z601,Z601⟩,⟨Z1506,(R (R Z5427 u87 87) u90 90),Z1506,Z1506⟩,⟨(R u113 Z2525 113),(R (R Z6707 u58 58) u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3458,Z7576,Z3458,Z3458⟩⟩,⟨⟨Z723,Z4616,Z723,Z723⟩,⟨Z1871,(R Z5576 u90 90),Z1871,Z1871⟩,⟨(R u113 Z2738 113),(R Z6913 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3682,(R Z7725 u44 44),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,Z7763,(R u65 Z23 65)⟩,⟨(R u79 Z752 79),Z4688,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1933,Z5652,Z1933,Z1933⟩,⟨(R Z2800 u120 120),Z6990,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u1 Z213 1),(R Z3975 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1122 86),(R Z4832 u72 72),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2189,(R (R Z6100 u58 58) u122 122),Z2189,Z2189⟩,⟨(R u63 Z3126 63),Z7148,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u42 Z475 42),Z4170,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1392,(R (R Z5088 u87 87) u90 90),Z1392,Z1392⟩,⟨Z2364,(R (R Z6492 u58 58) u122 122),Z2364,Z2364⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7288 u82 82),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4419 u90 90),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),(R Z5477 u87 87),(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R u49 Z2551 49),(R Z6758 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3524,(R Z7638 u44 44),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R Z7808 u44 44),(R u1 Z40 1)⟩,⟨(R u79 Z788 79),Z4720,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z1961 104),Z5813,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u49 Z2926 49),(R Z7027 u44 44),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z262,(R Z4026 u72 72),Z262,Z262⟩,⟨Z1248,(R Z4906 u87 87),Z1248,Z1248⟩,⟨(R u100 Z2273 100),(R Z6176 u82 82),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3177,(R (R (R Z7187 u58 58) u82 82) u122 122),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z524 15),(R Z4322 u87 87),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1430,(R (R Z5112 u90 90) u120 120),Z1430,Z1430⟩,⟨(R Z2396 u106 106),(R (R Z6568 u58 58) u122 122),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3325,Z7366,Z3325,Z3325⟩⟩,⟨⟨Z680,Z4466,Z680,Z680⟩,⟨(R Z1763 u106 106),(R (R Z5506 u87 87) u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2633 113),Z6840,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3589,(R Z7673 u44 44),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R Z7846 u44 44),(R u1 Z92 1)⟩,⟨Z917,(R Z4747 u72 72),Z917,Z917⟩,⟨(R u104 Z2004 104),Z5907,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3031 63),(R Z7045 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4070,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1291,(R Z4965 u87 87),Z1291,Z1291⟩,⟨Z2317,(R Z6222 u82 82),Z2317,Z2317⟩,⟨(R Z3226 u122 122),(R Z7236 u82 82),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z573,(R (R Z4360 u87 87) u120 120),Z573,Z573⟩,⟨Z1490,Z5166,Z1490,Z1490⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6672 u58 58) u122 122),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3393,Z7441,Z3393,Z3393⟩⟩,⟨⟨Z709,Z4510,Z709,Z709⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5553 u90 90),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u84 Z2688 84),(R Z6884 u82 82),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3641,(R Z7700 u44 44),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3902,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z4808 u72 72) u87 87),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u42 Z2087 42),(R (R Z6026 u58 58) u122 122),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R Z3093 u58 58),(R Z7113 u44 44),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u1 Z424 1),Z4116,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1355,Z5001,Z1355,Z1355⟩,⟨Z2348,(R (R Z6346 u58 58) u122 122),Z2348,Z2348⟩,⟨(R u127 Z3251 127),(R Z7259 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z605,(R Z4388 u90 90),Z605,Z605⟩,⟨(R u32 Z1513 32),(R Z5434 u87 87),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u113 Z2529 113),(R (R Z6712 u58 58) u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3467,Z7586,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z731 15),Z4630,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1896,(R Z5580 u90 90),Z1896,Z1896⟩,⟨(R u113 Z2745 113),Z6921,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3708,(R (R Z7729 u58 58) u122 122),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,Z7742,(R u1 Z4 1)⟩,⟨(R (R u15 Z741 15) u31 31),(R Z4640 u120 120),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1912,(R (R Z5585 u90 90) u120 120),Z1912,Z1912⟩,⟨Z2764,(R (R Z6970 u58 58) u122 122),Z2764,Z2764⟩⟩,⟨⟨(R u84 Z181 84),Z3939,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1048 u22 22),(R (R Z4813 u72 72) u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2131 u106 106),Z6062,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3107,Z7120,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z441 65),(R Z4134 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1366 u31 31),Z5027,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u42 Z2353 42),Z6418,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u127 Z3256 127),(R Z7268 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z612,(R Z4404 u90 90),Z612,Z612⟩,⟨(R u86 Z1535 86),(R Z5442 u87 87),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2535 113),Z6723,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3495,Z7594,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3767,(R (R Z7768 u58 58) u122 122),(R u65 Z28 65)⟩,⟨(R u15 Z759 15),(R Z4698 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1944,Z5679,Z1944,Z1944⟩,⟨(R u63 Z2826 63),Z6998,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3992 u72 72) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1151 u24 24) u31 31),(R Z4870 u72 72),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨(R Z2214 u44 44),Z6130,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3139 63),(R Z7165 u44 44),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4180 u120 120),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1398,(R Z5097 u87 87),Z1398,Z1398⟩,⟨Z2376,Z6534,Z2376,Z2376⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7296,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4436,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5484 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,Z6807,Z2594,Z2594⟩,⟨Z3542,(R Z7647 u44 44),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R (R Z7816 u58 58) u122 122),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4730,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1966 104),Z5837,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u113 Z2953 113),(R (R Z7033 u58 58) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4036 u72 72),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1273,Z4917,Z1273,Z1273⟩,⟨Z2278,(R Z6192 u82 82),Z2278,Z2278⟩,⟨(R Z3200 u58 58),(R (R Z7197 u44 44) u82 82),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4338 u87 87),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1455,Z5129,Z1455,Z1455⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6599 u58 58) u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3341,(R (R (R Z7391 u44 44) u58 58) u122 122),Z3341,Z3341⟩⟩,⟨⟨Z693,Z4484,Z693,Z693⟩,⟨Z1791,(R Z5517 u90 90),Z1791,Z1791⟩,⟨Z2647,(R Z6851 u44 44),Z2647,Z2647⟩,⟨Z3614,(R (R Z7684 u58 58) u122 122),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R (R Z7851 u58 58) u122 122),(R u65 Z117 65)⟩,⟨(R u84 Z951 84),(R (R Z4754 u72 72) u90 90),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z2013 104),Z5960,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3050 127),(R (R (R Z7052 u58 58) u82 82) u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4087,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1300,(R Z4973 u90 90),Z1300,Z1300⟩,⟨Z2328,(R (R (R Z6231 u58 58) u82 82) u122 122),Z2328,Z2328⟩,⟨(R u63 Z3233 63),(R Z7244 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4365 u87 87),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1496,Z5189,Z1496,Z1496⟩,⟨(R u104 Z2498 104),(R (R (R Z6688 u44 44) u58 58) u122 122),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3418,(R (R Z7452 u58 58) u122 122),Z3418,Z3418⟩⟩,⟨⟨Z716,Z4602,Z716,Z716⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5558 u90 90),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u49 Z2707 49),(R (R Z6900 u58 58) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3651,Z7710,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3737,(R (R Z7747 u58 58) u122 122),(R u1 Z11 1)⟩,⟨(R u79 Z745 79),Z4674,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1922,(R Z5622 u120 120),Z1922,Z1922⟩,⟨(R Z2776 u22 22),Z6978,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z194,Z3955,Z194,Z194⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4820 u72 72) u90 90),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u42 Z2141 42),Z6080,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R Z3119 u122 122),Z7125,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u65 Z450 65),Z4153,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1377,Z5047,Z1377,Z1377⟩,⟨Z2357,Z6438,Z2357,Z2357⟩,⟨(R u127 Z3260 127),(R (R Z7278 u44 44) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z616,(R Z4408 u90 90),Z616,Z616⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5449 u87 87),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2540 113),(R (R Z6730 u58 58) u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3501,(R (R Z7611 u58 58) u122 122),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,(R Z7789 u44 44),(R u65 Z32 65)⟩,⟨(R u15 Z763 15),Z4706,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z1952 104),Z5704,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2860,(R Z7011 u44 44),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z239 65),(R Z4000 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1235,(R Z4875 u72 72),Z1235,Z1235⟩,⟨Z2230,(R Z6152 u44 44),Z2230,Z2230⟩,⟨(R u127 Z3153 127),(R (R Z7171 u58 58) u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4188,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u32 Z1406 32),(R Z5101 u87 87),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2383,(R Z6552 u44 44),Z2383,Z2383⟩,⟨(R u127 Z3296 127),(R (R Z7342 u58 58) u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4452,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5496 u87 87) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2608 49),(R Z6824 u44 44),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3557,(R (R Z7651 u58 58) u122 122),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R (R (R Z7836 u44 44) u58 58) u122 122),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4737 u72 72) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1975,Z5865,Z1975,Z1975⟩,⟨(R Z2961 u122 122),(R Z7037 u82 82),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4044 u72 72),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1282 u90 90),(R Z4954 u87 87),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u100 Z2288 100),(R Z6202 u82 82),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3211,(R Z7217 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z551 79),(R Z4350 u87 87),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1467,Z5157,Z1467,Z1467⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6618,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3357,Z7423,Z3357,Z3357⟩⟩,⟨⟨Z697,Z4496,Z697,Z697⟩,⟨(R u100 Z1799 100),(R Z5523 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z6873 u58 58) u122 122),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3618,Z7689,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4764 u72 72),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2058 104),Z5990,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u127 Z3061 127),Z7071,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4100,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1311 u58 58),(R Z4977 u90 90),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2339,(R (R Z6291 u58 58) u122 122),Z2339,Z2339⟩,⟨(R u63 Z3241 63),(R Z7249 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z595,(R Z4372 u90 90),Z595,Z595⟩,⟨(R u32 Z1501 32),(R (R Z5423 u87 87) u90 90),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u49 Z2514 49),(R (R Z6700 u58 58) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3452,Z7567,Z3452,Z3452⟩⟩,⟨⟨Z720,(R Z4610 u120 120),Z720,Z720⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5565 u90 90),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u113 Z2731 113),(R Z6908 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3670,(R (R Z7722 u58 58) u122 122),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R Z7759 u44 44),(R u65 Z20 65)⟩,⟨(R u79 Z749 79),(R Z4682 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1930,Z5648,Z1930,Z1930⟩,⟨(R u86 Z2797 86),Z6984,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u1 Z201 1),Z3966,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4824 u72 72) u90 90),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R (R (R u42 Z2157 42) u44 44) u58 58),Z6094,(R (R (R u42 Z2157 42) u44 44) u58 58),(R (R (R u42 Z2157 42) u44 44) u58 58)⟩,⟨(R Z3123 u122 122),(R (R Z7136 u58 58) u122 122),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u42 Z466 42),Z4158,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1388,Z5053,Z1388,Z1388⟩,⟨(R u42 Z2361 42),Z6451,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3265 63),(R (R Z7285 u44 44) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4415 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),(R Z5453 u87 87),(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨(R u49 Z2545 49),(R (R Z6747 u58 58) u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3519,(R (R Z7631 u58 58) u122 122),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3810,(R Z7803 u44 44),(R u1 Z37 1)⟩,⟨(R u15 Z767 15),Z4714,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1956,Z5810,Z1956,Z1956⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7022 u44 44),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z251,(R Z4016 u72 72),Z251,Z251⟩,⟨Z1242,(R Z4899 u72 72),Z1242,Z1242⟩,⟨Z2238,(R (R Z6166 u58 58) u122 122),Z2238,Z2238⟩,⟨(R u127 Z3164 127),(R Z7178 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4316 u87 87) u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1418 u20 20),(R Z5107 u90 90),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2390,Z6564,Z2390,Z2390⟩,⟨Z3319,(R (R Z7352 u58 58) u122 122),Z3319,Z3319⟩⟩,⟨⟨Z669,(R Z4460 u120 120),Z669,Z669⟩,⟨(R Z1735 u36 36),(R (R Z5503 u87 87) u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2622 113),Z6835,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3575,Z7663,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3862,(R (R Z7842 u58 58) u122 122),Z88⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4743 u72 72),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z1999 u40 40),Z5871,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z3024 63),(R Z7042 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4062 u87 87),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1287,(R Z4962 u87 87),Z1287,Z1287⟩,⟨Z2304,(R (R Z6216 u44 44) u82 82),Z2304,Z2304⟩,⟨Z3223,(R Z7229 u82 82),Z3223,Z3223⟩⟩,⟨⟨Z562,(R Z4355 u87 87),Z562,Z562⟩,⟨Z1478,(R Z5162 u120 120),Z1478,Z1478⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6656 u44 44),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3378,(R (R Z7433 u58 58) u122 122),Z3378,Z3378⟩⟩,⟨⟨Z706,(R Z4504 u120 120),Z706,Z706⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5530 u90 90),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u84 Z2682 84),Z6879,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3633,Z7695,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z146,Z3885,Z146,Z146⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z4801 u72 72) u87 87),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2083,(R Z6012 u44 44),Z2083,Z2083⟩,⟨Z3071,(R (R Z7106 u58 58) u122 122),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),(R Z4110 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1349,(R Z4988 u120 120),Z1349,Z1349⟩,⟨Z2344,Z6312,Z2344,Z2344⟩,⟨(R u127 Z3248 127),(R Z7255 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z602,(R Z4385 u90 90),Z602,Z602⟩,⟨Z1507,(R (R (R Z5428 u87 87) u90 90) u120 120),Z1507,Z1507⟩,⟨(R u113 Z2526 113),(R (R Z6708 u58 58) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3460,(R (R Z7577 u58 58) u122 122),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z726 15),Z4618,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1873,(R Z5577 u90 90),Z1873,Z1873⟩,⟨(R u113 Z2739 113),(R Z6914 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3684,(R (R (R Z7726 u44 44) u58 58) u122 122),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,Z7764,(R u65 Z24 65)⟩,⟨(R u79 Z753 79),Z4690,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1934,Z5672,Z1934,Z1934⟩,⟨Z2806,(R (R Z6991 u58 58) u122 122),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z221 65),(R Z3976 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4834 u72 72),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2203,(R Z6102 u82 82),Z2203,Z2203⟩,⟨(R u63 Z3127 63),(R Z7158 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u42 Z478 42),Z4172,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1393,(R Z5089 u87 87),Z1393,Z1393⟩,⟨(R u42 Z2365 42),(R Z6514 u44 44),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u63 Z3269 63),(R (R (R Z7289 u58 58) u82 82) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4420 u90 90),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),(R (R Z5478 u87 87) u120 120),(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R u113 Z2568 113),(R (R Z6759 u44 44) u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3525,Z7641,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3817,(R Z7810 u44 44),(R u1 Z41 1)⟩,⟨(R u79 Z791 79),(R Z4722 u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z1962 104),(R Z5814 u120 120),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u49 Z2927 49),(R Z7029 u44 44),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4028 u72 72),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1254,(R Z4907 u90 90),Z1254,Z1254⟩,⟨Z2274,(R Z6182 u82 82),Z2274,Z2274⟩,⟨Z3186,(R Z7190 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z525 15),(R Z4324 u87 87),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u84 Z1440 84),(R Z5113 u90 90),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2397 u106 106),Z6570,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3326,(R (R Z7369 u58 58) u122 122),Z3326,Z3326⟩⟩,⟨⟨Z683,Z4468,Z683,Z683⟩,⟨Z1765,(R (R Z5507 u87 87) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2634 113),(R Z6843 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3591,(R (R Z7677 u58 58) u122 122),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R (R (R Z7847 u44 44) u58 58) u122 122),(R u1 Z101 1)⟩,⟨Z934,(R (R Z4748 u72 72) u120 120),Z934,Z934⟩,⟨(R u104 Z2006 104),Z5915,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3036 63),(R (R Z7048 u44 44) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4072,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1293,(R Z4966 u90 90),Z1293,Z1293⟩,⟨Z2318,(R Z6224 u82 82),Z2318,Z2318⟩,⟨Z3227,(R (R (R Z7237 u58 58) u82 82) u122 122),Z3227,Z3227⟩⟩,⟨⟨Z579,(R Z4361 u87 87),Z579,Z579⟩,⟨Z1491,Z5170,Z1491,Z1491⟩,⟨(R u104 Z2491 104),(R Z6674 u44 44),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3395,(R (R Z7443 u58 58) u122 122),Z3395,Z3395⟩⟩,⟨⟨Z710,Z4512,Z710,Z710⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5554 u90 90),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u100 (R u84 Z2689 84) 100),Z6889,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,⟨Z3642,Z7701,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3903,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1023,(R (R Z4809 u72 72) u87 87),Z1023,Z1023⟩,⟨(R u42 Z2089 42),(R (R Z6027 u58 58) u122 122),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R (R Z3094 u44 44) u58 58),Z7116,(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R u1 Z426 1),Z4118,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1356,Z5021,Z1356,Z1356⟩,⟨(R u42 Z2349 42),(R (R Z6347 u58 58) u122 122),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3252 127),(R (R Z7260 u44 44) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z606,(R Z4392 u90 90),Z606,Z606⟩,⟨(R u32 Z1516 32),(R Z5437 u87 87),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2530 113),Z6713,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3488,(R (R Z7587 u58 58) u122 122),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z732 15),Z4632,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1897,(R (R Z5581 u90 90) u120 120),Z1897,Z1897⟩,⟨Z2750,(R Z6927 u44 44),Z2750,Z2750⟩,⟨Z3710,(R (R Z7731 u58 58) u122 122),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3724,(R Z7743 u44 44),(R u1 Z6 1)⟩,⟨(R u79 Z742 79),Z4644,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1918,(R Z5586 u90 90),Z1918,Z1918⟩,⟨Z2765,Z6971,Z2765,Z2765⟩⟩,⟨⟨(R u100 Z182 100),Z3943,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u86 Z1057 86),(R (R Z4814 u72 72) u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2133 u106 106),Z6064,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3116,Z7122,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z446 65),Z4138,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,Z5028,Z1370,Z1370⟩,⟨(R u42 Z2354 42),Z6426,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3257 127),(R Z7269 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z613,(R Z4405 u90 90),Z613,Z613⟩,⟨Z1536,(R Z5445 u87 87),Z1536,Z1536⟩,⟨(R u113 Z2536 113),(R Z6726 u44 44),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3496,(R (R Z7596 u58 58) u122 122),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3769,(R Z7771 u44 44),(R u65 Z29 65)⟩,⟨(R u15 Z760 15),(R Z4700 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1945 u40 40),Z5698,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u127 Z2846 127),Z6999,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3994 u72 72) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z4871 u72 72),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2218,Z6132,Z2218,Z2218⟩,⟨(R u63 Z3140 63),(R (R (R Z7166 u44 44) u58 58) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z507 u106 106),Z4182,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u32 Z1400 32),(R Z5098 u87 87),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2377,Z6538,Z2377,Z2377⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7321,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4440,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5486 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2596 49),Z6808,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3543,Z7648,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R (R Z7817 u58 58) u122 122),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4732,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1967,Z5853,Z1967,Z1967⟩,⟨(R u113 Z2955 113),Z7034,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z4038 u72 72) u120 120),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1274,(R Z4918 u120 120),Z1274,Z1274⟩,⟨(R u100 Z2285 100),(R Z6194 u82 82),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3201,(R Z7199 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z544 79),(R Z4340 u87 87),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1456,Z5134,Z1456,Z1456⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6600 u58 58) u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3351,(R (R Z7394 u58 58) u122 122),Z3351,Z3351⟩⟩,⟨⟨Z694,Z4490,Z694,Z694⟩,⟨(R u100 Z1796 100),(R (R Z5518 u90 90) u120 120),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2652,(R Z6858 u44 44),Z2652,Z2652⟩,⟨Z3615,Z7685,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R (R Z7852 u58 58) u122 122),(R u65 Z126 65)⟩,⟨(R u84 Z952 84),(R Z4756 u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2019,(R Z5962 u82 82),Z2019,Z2019⟩,⟨(R u127 Z3051 127),Z7057,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4088,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1302,(R Z4974 u90 90),Z1302,Z1302⟩,⟨Z2329,(R (R (R Z6232 u58 58) u82 82) u122 122),Z2329,Z2329⟩,⟨(R u63 Z3234 63),(R Z7246 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4366 u87 87),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1497,(R (R Z5418 u87 87) u90 90),Z1497,Z1497⟩,⟨Z2503,Z6690,Z2503,Z2503⟩,⟨Z3434,Z7466,Z3434,Z3434⟩⟩,⟨⟨Z717,Z4604,Z717,Z717⟩,⟨(R u100 Z1858 100),(R Z5562 u90 90),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2717 49),(R Z6905 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3661,(R (R Z7711 u58 58) u122 122),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R Z7754 u44 44),(R u1 Z12 1)⟩,⟨(R u79 Z746 79),Z4676,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1923,Z5623,Z1923,Z1923⟩,⟨(R Z2778 u22 22),Z6980,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z195 1),Z3958,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4821 u72 72) u90 90),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u42 Z2143 42),(R Z6082 u44 44),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R Z3120 u122 122),Z7126,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z452 65),Z4154,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1381,Z5050,Z1381,Z1381⟩,⟨Z2358,Z6442,Z2358,Z2358⟩,⟨(R u127 Z3261 127),(R Z7280 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z617,(R (R Z4410 u90 90) u120 120),Z617,Z617⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5450 u87 87),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,(R Z6731 u82 82),Z2541,Z2541⟩,⟨Z3505,(R (R Z7622 u58 58) u122 122),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,(R (R (R Z7790 u44 44) u58 58) u122 122),(R u65 Z34 65)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4708,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u104 Z1953 104),(R Z5706 u120 120),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2870,Z7012,Z2870,Z2870⟩⟩,⟨⟨Z244,(R Z4002 u72 72),Z244,Z244⟩,⟨Z1236,(R Z4878 u72 72),Z1236,Z1236⟩,⟨Z2235,Z6158,Z2235,Z2235⟩,⟨(R u127 Z3154 127),(R (R Z7172 u58 58) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z4313 u87 87) u90 90),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u32 Z1407 32),(R Z5102 u90 90),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2384,Z6554,Z2384,Z2384⟩,⟨(R (R Z3316 u96 96) u120 120),Z7343,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z658 79),Z4454,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5499 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2609 49),(R (R Z6828 u58 58) u122 122),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3561,(R Z7655 u44 44),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,Z7838,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4738 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,Z5868,Z1977,Z1977⟩,⟨Z3018,(R Z7038 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z305 15),(R Z4046 u72 72),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1283 u90 90),(R Z4957 u87 87),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2291 u106 106),(R Z6210 u82 82),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3213,(R (R Z7222 u44 44) u82 82),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z555 79),(R Z4352 u87 87),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1468 u31 31),Z5159,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6622,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3359,Z7424,Z3359,Z3359⟩⟩,⟨⟨Z702,Z4498,Z702,Z702⟩,⟨(R u100 Z1800 100),(R Z5526 u90 90),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6874 u44 44),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3619,(R Z7692 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4767 u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5992,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u127 Z3062 127),(R (R Z7081 u58 58) u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z406,Z4102,Z406,Z406⟩,⟨(R Z1314 u58 58),(R Z4978 u90 90),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2340,(R (R Z6292 u58 58) u122 122),Z2340,Z2340⟩,⟨(R u63 Z3242 63),(R (R Z7252 u44 44) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z599,(R Z4374 u90 90),Z599,Z599⟩,⟨(R u32 Z1503 32),(R (R Z5425 u87 87) u90 90),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2516 49),Z6702,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3455,Z7568,Z3455,Z3455⟩⟩,⟨⟨Z721,(R Z4612 u120 120),Z721,Z721⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5573 u90 90),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2732 113),(R Z6909 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3672,(R Z7723 u44 44),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R Z7761 u44 44),(R u65 Z21 65)⟩,⟨(R u79 Z750 79),(R Z4684 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1931,Z5649,Z1931,Z1931⟩,⟨(R u86 Z2798 86),(R Z6987 u44 44),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u1 Z211 1),(R Z3973 u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z4825 u72 72) u90 90),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R (R (R u42 Z2159 42) u44 44) u58 58),(R (R Z6098 u58 58) u122 122),(R (R (R u42 Z2159 42) u44 44) u58 58),(R (R (R u42 Z2159 42) u44 44) u58 58)⟩,⟨Z3124,(R (R Z7144 u58 58) u122 122),Z3124,Z3124⟩⟩,⟨⟨Z471,Z4160,Z471,Z471⟩,⟨Z1389,(R Z5054 u120 120),Z1389,Z1389⟩,⟨Z2362,Z6472,Z2362,Z2362⟩,⟨(R u63 Z3266 63),(R (R (R (R Z7286 u44 44) u58 58) u82 82) u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4417 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),(R Z5475 u87 87),(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨(R u49 Z2547 49),(R Z6753 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3521,(R (R Z7632 u58 58) u122 122),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3811,Z7804,(R u1 Z38 1)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4716,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1958,(R Z5811 u120 120),Z1958,Z1958⟩,⟨(R (R Z2885 u24 24) u40 40),Z7023,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z258,(R Z4018 u72 72),Z258,Z258⟩,⟨Z1245,(R Z4900 u72 72),Z1245,Z1245⟩,⟨Z2240,(R (R Z6168 u58 58) u122 122),Z2240,Z2240⟩,⟨(R u127 Z3165 127),(R Z7179 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4318 u87 87),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u84 Z1428 84),(R Z5109 u90 90),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2394,(R (R Z6566 u58 58) u122 122),Z2394,Z2394⟩,⟨Z3320,(R (R Z7361 u58 58) u122 122),Z3320,Z3320⟩⟩,⟨⟨Z671,Z4462,Z671,Z671⟩,⟨(R u100 Z1751 100),(R Z5504 u87 87),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2624 113),Z6837,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3581,Z7665,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3863,(R Z7844 u44 44),(R u1 Z90 1)⟩,⟨(R Z888 u20 20),(R Z4745 u72 72),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z2001 u40 40),(R Z5872 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3025 63),(R Z7043 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4064 u87 87),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1289,(R (R Z4963 u87 87) u120 120),Z1289,Z1289⟩,⟨Z2312,(R Z6218 u82 82),Z2312,Z2312⟩,⟨(R Z3224 u122 122),(R (R Z7233 u44 44) u82 82),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z565,(R Z4356 u87 87),Z565,Z565⟩,⟨Z1479,Z5163,Z1479,Z1479⟩,⟨(R Z2477 u44 44),(R (R Z6670 u58 58) u122 122),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3380,Z7434,Z3380,Z3380⟩⟩,⟨⟨Z707,Z4506,Z707,Z707⟩,⟨(R u100 Z1846 100),(R Z5531 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u100 (R u84 Z2683 84) 100),(R (R Z6880 u58 58) u122 122),(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,⟨Z3635,(R (R Z7696 u58 58) u122 122),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z152,Z3886,Z152,Z152⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z4804 u72 72) u87 87),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u42 Z2084 42),Z6014,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3080,Z7108,Z3080,Z3080⟩⟩,⟨⟨(R u1 Z420 1),(R Z4112 u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1350,Z4989,Z1350,Z1350⟩,⟨Z2345,(R Z6330 u44 44),Z2345,Z2345⟩,⟨(R u127 Z3249 127),(R (R (R Z7256 u58 58) u82 82) u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z603,(R Z4386 u90 90),Z603,Z603⟩,⟨Z1510,(R (R Z5429 u87 87) u90 90),Z1510,Z1510⟩,⟨(R u113 Z2527 113),(R (R Z6710 u58 58) u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3464,(R Z7583 u44 44),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z727 15),Z4620,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1892,(R (R Z5578 u90 90) u120 120),Z1892,Z1892⟩,⟨(R u113 Z2743 113),(R Z6915 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3686,Z7727,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R (R Z7765 u58 58) u122 122),(R u65 Z25 65)⟩,⟨(R u79 Z754 79),Z4692,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1941,Z5675,Z1941,Z1941⟩,⟨(R u63 Z2811 63),Z6993,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3978 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1141,(R Z4836 u72 72),Z1141,Z1141⟩,⟨(R Z2210 u44 44),Z6110,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3128 63),Z7159,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z480,Z4174,Z480,Z480⟩,⟨Z1394,(R Z5090 u87 87),Z1394,Z1394⟩,⟨(R u42 Z2366 42),(R (R Z6530 u58 58) u122 122),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u63 Z3270 63),(R Z7290 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4422,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1659,(R Z5479 u87 87),Z1659,Z1659⟩,⟨(R u113 Z2570 113),(R (R (R Z6763 u58 58) u82 82) u122 122),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3536,(R (R Z7642 u58 58) u122 122),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R (R (R Z7811 u44 44) u58 58) u122 122),(R u1 Z42 1)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z4724 u120 120),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u104 Z1963 104),(R Z5815 u120 120),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u49 Z2930 49),(R (R (R Z7030 u44 44) u58 58) u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4030 u72 72),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1259,Z4908,Z1259,Z1259⟩,⟨Z2275,(R Z6186 u82 82),Z2275,Z2275⟩,⟨Z3197,(R Z7191 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z530 15),(R Z4334 u87 87),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5114 u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R Z2399 u106 106),(R Z6582 u44 44),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3327,Z7373,Z3327,Z3327⟩⟩,⟨⟨Z688,Z4478,Z688,Z688⟩,⟨(R Z1787 u36 36),(R Z5508 u87 87),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2635 113),Z6844,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3593,(R Z7678 u44 44),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R (R (R Z7848 u44 44) u58 58) u122 122),(R u1 Z104 1)⟩,⟨Z935,(R Z4749 u72 72),Z935,Z935⟩,⟨(R u104 Z2007 104),Z5943,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3037 63),(R Z7049 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4074,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1294,(R Z4967 u90 90),Z1294,Z1294⟩,⟨Z2319,(R Z6226 u82 82),Z2319,Z2319⟩,⟨(R Z3228 u122 122),(R Z7238 u82 82),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z586,(R Z4362 u87 87),Z586,Z586⟩,⟨Z1492,Z5183,Z1492,Z1492⟩,⟨(R u104 Z2494 104),(R Z6682 u44 44),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3397,Z7445,Z3397,Z3397⟩⟩,⟨⟨Z712,Z4590,Z712,Z712⟩,⟨(R u100 Z1852 100),(R Z5555 u90 90),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u100 (R u84 Z2693 84) 100),Z6890,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,⟨Z3644,(R Z7707 u44 44),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z3914 u87 87),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1037,(R (R (R Z4810 u72 72) u87 87) u120 120),Z1037,Z1037⟩,⟨Z2099,(R (R Z6028 u58 58) u122 122),Z2099,Z2099⟩,⟨(R (R Z3095 u44 44) u58 58),(R (R Z7117 u58 58) u122 122),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u65 Z434 65),Z4120,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1361,Z5024,Z1361,Z1361⟩,⟨Z2350,Z6407,Z2350,Z2350⟩,⟨(R u127 Z3253 127),(R Z7262 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z607,(R Z4398 u90 90),Z607,Z607⟩,⟨Z1519,(R Z5439 u87 87),Z1519,Z1519⟩,⟨(R u113 Z2531 113),(R Z6714 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3489,Z7588,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z734 15),Z4634,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1899,(R Z5582 u90 90),Z1899,Z1899⟩,⟨Z2753,Z6934,Z2753,Z2753⟩,⟨Z3716,Z7733,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,Z7744,(R u1 Z7 1)⟩,⟨(R u79 Z743 79),Z4646,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1919,Z5617,Z1919,Z1919⟩,⟨Z2767,Z6972,Z2767,Z2767⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3950,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u86 Z1058 86),(R (R Z4817 u72 72) u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2134 u106 106),Z6066,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3117,(R Z7123 u44 44),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z447 65),Z4140,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1371,Z5034,Z1371,Z1371⟩,⟨(R u42 Z2355 42),(R Z6432 u44 44),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3258 127),(R Z7270 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z614,(R Z4406 u90 90),Z614,Z614⟩,⟨(R u86 Z1546 86),(R Z5446 u87 87),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2537 113),Z6727,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3498,(R (R Z7604 u58 58) u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3773,(R (R Z7786 u58 58) u122 122),(R u65 Z30 65)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4702,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1948 u40 40),Z5700,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2849 127),(R (R Z7000 u58 58) u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z3996 u72 72) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z4872 u72 72),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2219,Z6140,Z2219,Z2219⟩,⟨(R u127 Z3151 127),(R (R Z7169 u58 58) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4184,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u32 Z1401 32),(R (R Z5099 u87 87) u120 120),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2378,Z6540,Z2378,Z2378⟩,⟨(R u127 Z3291 127),Z7332,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4448,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5487 u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6813 u44 44),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3553,Z7649,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3831,(R Z7833 u44 44),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4733 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1968,Z5859,Z1968,Z1968⟩,⟨(R u113 Z2956 113),(R (R Z7035 u58 58) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4040 u72 72) u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1277,Z4919,Z1277,Z1277⟩,⟨(R u100 Z2286 100),(R Z6196 u82 82),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R Z3202 u58 58),(R (R (R Z7201 u58 58) u82 82) u122 122),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4346 u87 87),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1464,(R Z5135 u120 120),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6610 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3352,Z7412,Z3352,Z3352⟩⟩,⟨⟨Z695,Z4492,Z695,Z695⟩,⟨(R u100 Z1797 100),(R Z5519 u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2658,Z6861,Z2658,Z2658⟩,⟨Z3616,(R (R Z7687 u58 58) u122 122),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z969 u87 87),(R Z4759 u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2029,(R Z5964 u82 82),Z2029,Z2029⟩,⟨(R u127 Z3056 127),(R Z7063 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4092,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1305,(R Z4975 u90 90),Z1305,Z1305⟩,⟨Z2330,Z6251,Z2330,Z2330⟩,⟨(R u63 Z3237 63),(R (R (R Z7247 u58 58) u82 82) u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z593,(R Z4368 u87 87),Z593,Z593⟩,⟨Z1499,(R (R Z5419 u87 87) u90 90),Z1499,Z1499⟩,⟨(R u49 Z2509 49),(R (R Z6698 u58 58) u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3437,(R (R (R Z7482 u44 44) u58 58) u122 122),Z3437,Z3437⟩⟩,⟨⟨Z718,Z4606,Z718,Z718⟩,⟨(R u100 Z1859 100),(R (R Z5563 u90 90) u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2719 49),(R Z6906 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3665,Z7719,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,Z7755,(R u1 Z18 1)⟩,⟨(R u79 Z747 79),Z4678,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1924,Z5639,Z1924,Z1924⟩,⟨(R u86 Z2788 86),(R (R Z6981 u58 58) u122 122),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u1 Z199 1),Z3959,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4822 u72 72) u90 90),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u42 Z2145 42),(R Z6084 u44 44),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z3121 u122 122),(R (R Z7127 u58 58) u122 122),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z459,Z4155,Z459,Z459⟩,⟨Z1382,(R Z5051 u120 120),Z1382,Z1382⟩,⟨(R u42 Z2359 42),(R (R Z6446 u58 58) u122 122),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u127 Z3263 127),(R (R (R Z7282 u58 58) u82 82) u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z618,(R (R Z4412 u90 90) u120 120),Z618,Z618⟩,⟨(R u32 Z1618 32),(R (R Z5451 u87 87) u120 120),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u49 Z2542 49),Z6737,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3506,(R (R (R Z7626 u44 44) u58 58) u122 122),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z35,Z3799,(R (R Z7793 u58 58) u122 122),Z35⟩,⟨(R u15 Z765 15),(R Z4710 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z1954 104),Z5803,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7014,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z247,(R Z4004 u72 72),Z247,Z247⟩,⟨Z1238,(R Z4892 u72 72),Z1238,Z1238⟩,⟨Z2236,Z6162,Z2236,Z2236⟩,⟨(R u127 Z3162 127),(R Z7173 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z512,(R (R Z4314 u87 87) u90 90),Z512,Z512⟩,⟨Z1410,(R Z5103 u90 90),Z1410,Z1410⟩,⟨Z2388,Z6558,Z2388,Z2388⟩,⟨Z3317,(R Z7348 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z659 79),Z4456,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u42 Z1729 42),(R (R Z5500 u87 87) u120 120),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u49 Z2610 49),Z6831,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3566,(R (R Z7659 u58 58) u122 122),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R (R Z7839 u58 58) u122 122),(R u65 Z70 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4739 u72 72),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1989,(R Z5869 u120 120),Z1989,Z1989⟩,⟨(R u63 Z3019 63),(R Z7040 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4048 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1285 u90 90),(R Z4958 u87 87),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2295,(R Z6212 u82 82),Z2295,Z2295⟩,⟨Z3217,(R (R (R Z7226 u58 58) u82 82) u122 122),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z556 79),(R Z4353 u87 87),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1470 u31 31),Z5160,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6627 u58 58) u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3372,Z7431,Z3372,Z3372⟩⟩,⟨⟨Z703,Z4500,Z703,Z703⟩,⟨Z1808,(R Z5528 u90 90),Z1808,Z1808⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6876 u44 44),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3620,Z7693,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,Z3883,Z139,Z139⟩,⟨(R u84 Z1004 84),(R (R (R Z4799 u72 72) u87 87) u90 90),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5998,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u127 Z3063 127),Z7096,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4104,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1341,Z4982,Z1341,Z1341⟩,⟨Z2342,Z6298,Z2342,Z2342⟩,⟨(R u63 Z3244 63),(R Z7253 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z600,(R Z4375 u90 90),Z600,Z600⟩,⟨(R u32 Z1504 32),(R (R Z5426 u87 87) u90 90),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2524 49),(R (R Z6706 u58 58) u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,(R Z7573 u44 44),Z3456,Z3456⟩⟩,⟨⟨Z722,Z4614,Z722,Z722⟩,⟨(R u100 Z1868 100),(R (R Z5574 u90 90) u120 120),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2733 113),(R (R Z6912 u44 44) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3680,(R Z7724 u44 44),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R (R (R Z7762 u44 44) u58 58) u122 122),(R u65 Z22 65)⟩,⟨(R u79 Z751 79),Z4686,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1932,(R Z5650 u120 120),Z1932,Z1932⟩,⟨(R u86 Z2799 86),Z6988,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u1 Z212 1),(R Z3974 u72 72),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4829 u72 72),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R (R (R u42 Z2162 42) u44 44) u58 58),(R (R Z6099 u58 58) u122 122),(R (R (R u42 Z2162 42) u44 44) u58 58),(R (R (R u42 Z2162 42) u44 44) u58 58)⟩,⟨(R u63 Z3125 63),(R Z7147 u44 44),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u42 Z472 42),Z4168,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1390,(R Z5055 u120 120),Z1390,Z1390⟩,⟨Z2363,(R (R Z6490 u58 58) u122 122),Z2363,Z2363⟩,⟨(R u63 Z3267 63),(R Z7287 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4418 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5476 u87 87),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2548 49),(R Z6754 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3522,Z7633,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,(R (R Z7807 u58 58) u122 122),(R u1 Z39 1)⟩,⟨(R u79 Z785 79),Z4718,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1959,Z5812,Z1959,Z1959⟩,⟨Z2912,(R (R Z7026 u58 58) u122 122),Z2912,Z2912⟩⟩,⟨⟨Z260,(R Z4020 u72 72),Z260,Z260⟩,⟨Z1247,(R Z4903 u72 72),Z1247,Z1247⟩,⟨Z2241,(R Z6174 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3166 127),(R Z7185 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4320 u87 87),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u84 Z1429 84),(R Z5111 u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2395 u106 106),(R (R Z6567 u58 58) u122 122),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3321,(R Z7365 u44 44),Z3321,Z3321⟩⟩,⟨⟨Z676,Z4464,Z676,Z676⟩,⟨(R u100 Z1754 100),(R Z5505 u87 87),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2632 113),(R (R Z6838 u58 58) u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3585,(R (R Z7666 u58 58) u122 122),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3864,(R (R (R Z7845 u44 44) u58 58) u122 122),(R u1 Z91 1)⟩,⟨(R Z889 u22 22),(R Z4746 u72 72),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z2002 u40 40),Z5883,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3030 63),(R Z7044 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4066 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1290,(R Z4964 u87 87),Z1290,Z1290⟩,⟨Z2316,(R Z6220 u82 82),Z2316,Z2316⟩,⟨(R Z3225 u122 122),(R Z7234 u82 82),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z567,(R (R Z4358 u87 87) u120 120),Z567,Z567⟩,⟨Z1480,Z5164,Z1480,Z1480⟩,⟨(R Z2478 u40 40),(R (R Z6671 u58 58) u122 122),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3392,Z7436,Z3392,Z3392⟩⟩,⟨⟨Z708,Z4508,Z708,Z708⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5551 u90 90),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u100 Z2687 100),(R (R Z6883 u58 58) u122 122),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3639,Z7697,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3895 u72 72),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4805 u72 72) u87 87),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u42 Z2086 42),Z6018,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R (R Z3092 u44 44) u58 58),Z7110,(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨(R u1 Z423 1),Z4114,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1351,Z4993,Z1351,Z1351⟩,⟨Z2347,Z6338,Z2347,Z2347⟩,⟨(R u127 Z3250 127),(R Z7257 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z604,(R Z4387 u90 90),Z604,Z604⟩,⟨(R u32 Z1512 32),(R (R Z5430 u87 87) u90 90),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u113 Z2528 113),(R (R Z6711 u58 58) u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3465,Z7585,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z728 15),Z4628,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1894,(R Z5579 u90 90),Z1894,Z1894⟩,⟨(R u113 Z2744 113),(R (R (R Z6916 u58 58) u82 82) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3688,Z7728,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,Z7766,(R u65 Z26 65)⟩,⟨(R u79 Z757 79),Z4694,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1942,(R Z5677 u120 120),Z1942,Z1942⟩,⟨(R u63 Z2814 63),(R Z6996 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3980 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1142,(R Z4845 u72 72),Z1142,Z1142⟩,⟨(R Z2211 u44 44),Z6118,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3136 63),(R (R Z7162 u58 58) u122 122),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z486,Z4176,Z486,Z486⟩,⟨(R u32 Z1395 32),(R Z5093 u87 87),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u42 Z2367 42),(R (R Z6531 u58 58) u122 122),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R (R Z7291 u58 58) u82 82) u122 122),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4424,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5480 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2573 113),Z6781,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3539,Z7643,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,Z7813,(R u1 Z43 1)⟩,⟨Z811,(R Z4726 u120 120),Z811,Z811⟩,⟨(R u104 Z1964 104),Z5828,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u49 Z2932 49),Z7031,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4032 u72 72),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1260,Z4912,Z1260,Z1260⟩,⟨(R u100 Z2276 100),(R Z6190 u82 82),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R Z3198 u58 58),(R Z7192 u82 82),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4335 u87 87),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1447,Z5118,Z1447,Z1447⟩,⟨(R Z2400 u106 106),Z6586,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3328,(R (R Z7387 u58 58) u122 122),Z3328,Z3328⟩⟩,⟨⟨Z691,Z4480,Z691,Z691⟩,⟨(R Z1788 u36 36),(R Z5509 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2636 113),Z6846,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3602,(R (R (R Z7681 u44 44) u58 58) u122 122),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,Z7849,(R u65 Z115 65)⟩,⟨(R Z940 u20 20),(R Z4750 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2009 104),Z5954,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3045 127),(R Z7050 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z354,Z4085,Z354,Z354⟩,⟨Z1296,(R Z4970 u90 90),Z1296,Z1296⟩,⟨Z2326,(R Z6228 u82 82),Z2326,Z2326⟩,⟨(R Z3229 u122 122),(R Z7240 u82 82),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4363 u87 87),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1494,Z5186,Z1494,Z1494⟩,⟨(R u104 Z2495 104),(R Z6684 u44 44),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3399,(R Z7448 u44 44),Z3399,Z3399⟩⟩,⟨⟨Z714,Z4592,Z714,Z714⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R Z5556 u90 90) u120 120),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u49 Z2705 49),(R Z6896 u44 44),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3645,Z7708,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z3918 u90 90),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1038,(R (R Z4811 u72 72) u87 87),Z1038,Z1038⟩,⟨Z2128,(R Z6034 u82 82),Z2128,Z2128⟩,⟨(R Z3096 u44 44),Z7118,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4130 u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1363 u31 31),Z5025,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2351,Z6410,Z2351,Z2351⟩,⟨(R u127 Z3254 127),(R (R (R Z7264 u58 58) u82 82) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z609,(R Z4400 u90 90),Z609,Z609⟩,⟨(R Z1525 u22 22),(R (R Z5440 u87 87) u120 120),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2532 113),Z6720,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3491,(R Z7592 u44 44),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z735 15),Z4636,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1905,(R Z5583 u90 90),Z1905,Z1905⟩,⟨Z2755,Z6959,Z2755,Z2755⟩,⟨Z3718,Z7737,Z3718,Z3718⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31798 ok31798)
